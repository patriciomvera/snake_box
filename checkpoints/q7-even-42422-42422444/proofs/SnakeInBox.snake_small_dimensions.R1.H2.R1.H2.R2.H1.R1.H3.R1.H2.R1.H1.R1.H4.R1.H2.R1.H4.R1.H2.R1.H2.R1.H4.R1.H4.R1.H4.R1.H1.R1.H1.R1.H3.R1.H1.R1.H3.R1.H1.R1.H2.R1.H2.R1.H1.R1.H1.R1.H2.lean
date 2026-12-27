import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035911486239457304) (lf 57349) (lf 57349)) (node (lf 6375858207) (lf 900814491930394668) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 8855464095949909688410) (lf 13624713411) (lf 13624713411)) (node (lf 57181383442500) (lf 1130525565414785092) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 13490069641) (lf 1117002667811340360) (lf 13490069641) (lf 13490069641)) (node (lf 12148056227) (lf 1008905279691817012) (lf 12148056227) (lf 12148056227)) (node (lf 7047028745) (lf 137997836484616) (lf 7047028745) (lf 7047028745)) (node (lf 69826438324303) (lf 882780300735184904) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 7822230218754297856024) (lf 10134659219) (lf 10134659219)) (node (lf 129753983303844) (lf 136347495776314) (lf 129753983303844) (lf 129753983303844)) (node (lf 7583948873) (lf 1130493676490096662) (lf 7583948873) (lf 7583948873)) (node (lf 2105581) (lf 999900282278887444) (lf 2105581) (lf 2105581))) (node (node (lf 88520954929289) (lf 8855247889082935050268) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819161239) (lf 8486529204579442917448) (lf 12819161239) (lf 12819161239)) (node (lf 1117015867118911640) (lf 1130534359360454692) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3244321) (lf 101166076461092) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597573) (lf 900814488306286599) (lf 1597573) (lf 1597573)) (node (lf 53328528777241) (lf 1008900882987483180) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926090784102505085681668) (lf 9150612004428334268512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780423) (lf 1130534363252768862) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552868493) (lf 116556688949259) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368103) (lf 900825483422728250) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1130534357481406472) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584211049) (lf 7231790286609372577804) (lf 7584211049) (lf 7584211049))) (node (node (lf 29138736029701) (lf 8486367048604578218008) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819226795) (lf 954868682575216704) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 1130534358420930582) (lf 5704933395) (lf 5704933395)) (node (lf 17249018049) (lf 8191246163922941165590) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 900805695837372444) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 9150539935839179931724) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224362949183415074970) (lf 1103512761730449446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211569) (lf 1071947978162110502) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 1116991671687872519) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454621) (lf 98963160514612) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 1117018059967381604) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 828747002958528520) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187975) (lf 1035953265466703883) (lf 1187975) (lf 1187975)) (node (lf 12416491657) (lf 109959619084346) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 1130507969470382092) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 828753600296828940) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 8412670144302153367576) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 8855473088855513284672) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 1103472079396962336) (lf 14295916741) (lf 14295916741)) (node (lf 3178761) (lf 101165405372442) (lf 3178761) (lf 3178761))) (node (node (lf 119857371898002) (lf 9150593952646429409308) (lf 119857371898002) (lf 119857371898002)) (node (lf 69823350956079) (lf 9150666036628746534988) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451407) (lf 138001460478000) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293511) (lf 909831590682116158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 954868679756480523) (lf 188423) (lf 188423)) (node (lf 11208532131) (lf 7822338320538517733428) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 1130480481410842632) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177957) (lf 747672311913824264) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731785) (lf 6641530511643681980440) (lf 2214731785) (lf 2214731785)) (node (lf 95669055742114) (lf 119855223881786) (lf 95669055742114) (lf 95669055742114)) (node (lf 5302214727) (lf 134700106907668) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 828747003763834900) (lf 2007221) (lf 2007221))) (node (node (lf 10268893331) (lf 8855464059666025971736) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 918844283602698312) (lf 99517816152213) (lf 99517816152213)) (node (lf 1745097) (lf 134700912672800) (lf 1745097) (lf 1745097)) (node (lf 3293455) (lf 87967909937184) (lf 3293455) (lf 3293455))) (node (node (lf 121506572181645) (lf 9150395803058917769260) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197744825) (lf 1026937271729553492) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821409) (lf 138002266783818) (lf 17248821409) (lf 17248821409)) (node (lf 3162479) (lf 1071961172301643838) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548869) (lf 83571944439832) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 9150503889449974857772) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 8855473103149164445786) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 1103503967784779846) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 221195) (lf 112157300195339) (lf 221195) (lf 221195)) (node (lf 125906229436579) (lf 8486529193584326639668) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495625) (lf 1130507969201946632) (lf 13490495625) (lf 13490495625)) (node (lf 110620845065368920025317422) (lf 909801898499457032) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 8486313005409049673752) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 136347898544186) (lf 1433647) (lf 1433647)) (node (lf 7584096333) (lf 134700241125398) (lf 7584096333) (lf 7584096333)) (node (lf 1941725) (lf 6125039690877872898070) (lf 1941725) (lf 1941725))) (node (node (lf 12416393367) (lf 981870486714007580) (lf 12416393367) (lf 12416393367)) (node (lf 104465954029718) (lf 1026930674659786824) (lf 104465954029718) (lf 104465954029718)) (node (lf 52232909840411) (lf 134702523793446) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 828755801064947750) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 1080958476085461003) (lf 1335443) (lf 1335443)) (node (lf 53330676293649) (lf 8855473077860397006892) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853827) (lf 9150621011627589025888) (lf 117111478853827) (lf 117111478853827)) (node (lf 4353927054535982596134) (lf 5903588682303826657288) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 774704907479523460) (lf 119853881704459) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1324114368627269638) (lf 105560230330426) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 113263389532354) (lf 1130488178260787212) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129789796400) (lf 666609717644263436) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 83418980732527781374738436) (lf 7527172385566955733016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 9150566950839874437184) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1130496975293464602) (lf 14295916739) (lf 14295916739)) (node (lf 1157561459784024256) (lf 828750302701420570) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 50031738707987) (lf 8043735265026314502172) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 981896877409255500) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 138001058709546) (lf 14832853197) (lf 14832853197)) (node (lf 3326257) (lf 101166479114282) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 109960223064122) (lf 10000343173) (lf 10000343173)) (node (lf 8264866511433774596240) (lf 8265006135112823734324) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8412634141899923931268) (lf 1117018060370149476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 6272613635771236352008) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1302663) (lf 126450951569419) (lf 1302663) (lf 1302663)) (node (lf 101166211170440) (lf 1080976068271767610) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886822541) (lf 1130525561656688652) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 882806691430170636) (lf 2007251) (lf 2007251))) (node (node (lf 7822122132367603810436) (lf 954846692342661144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840803) (lf 1116998268758081600) (lf 3959840803) (lf 3959840803)) (node (lf 14295802005) (lf 1130496975696117792) (lf 14295802005) (lf 14295802005)) (node (lf 3293449) (lf 1071941381092343834) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 1026906485403975708) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608856825886) (lf 8855419056655101018196) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321435) (lf 134703730999344) (lf 15101321435) (lf 15101321435)) (node (lf 3211601) (lf 909834889216999492) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 1026926274868150283) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 8265096207105371308084) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1130485978969063432) (lf 15503843527) (lf 15503843527)) (node (lf 15906676909) (lf 891787497708060680) (lf 15906676909) (lf 15906676909))) (node (node (lf 270353) (lf 8412417942723020161048) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 1080987063388209210) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1130507970007253012) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7231844334202947633172) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 9150620972045170425880) (lf 1237139) (lf 1237139)) (node (lf 9002839869819446395028) (lf 8855392028460266979400) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2040033) (lf 1103473179177041956) (lf 2040033) (lf 2040033)) (node (lf 3162391) (lf 909828290536620064) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 981879282807029804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922744) (lf 1035944470984310868) (lf 140750441922744) (lf 140750441922744)) (node (lf 7181475939) (lf 134706147819630) (lf 7181475939) (lf 7181475939)) (node (lf 3342703) (lf 1071964470836527172) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 864776894657298439) (lf 548875) (lf 548875)) (node (lf 12819095703) (lf 8855392013067104190508) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1117012562409242714) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 1103512763877933126) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42334217805837) (lf 1008922871206674439) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148056197) (lf 8855473082258443518004) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 1130512367248523272) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058031) (lf 5682263784414951669772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 810731504266543128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 900825485704495168) (lf 7449485359) (lf 7449485359)) (node (lf 12396644405983100600336) (lf 1103489670912180246) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 69826975096895) (lf 720658410730946582) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 101715094446217) (lf 8412580074508629049372) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 1035937873914544200) (lf 12416622745) (lf 12416622745)) (node (lf 51683154018330) (lf 1103489671985922086) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260711) (lf 891813892429758502) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 864790088797028363) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 1116987273641803820) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182403) (lf 123153758896224) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857387704518) (lf 5903624711100845686792) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 918828892453707908) (lf 1026943869403299936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433767) (lf 918844280247222330) (lf 1433767) (lf 1433767)) (node (lf 1679437) (lf 1103473177566429196) (lf 1679437) (lf 1679437)) (node (lf 140753663541484) (lf 6272586616372495335436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516339626131) (lf 8486403077401597247512) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 8855446067257749012544) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 1130507970409906202) (lf 1728659) (lf 1728659)) (node (lf 3219847) (lf 828755800259641370) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 9150539909450900865052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 8855464088253328293964) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 1130514568553513002) (lf 15101304989) (lf 15101304989)) (node (lf 3178821) (lf 107764488110128) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 7114014727) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671490523280) (lf 864790092957876276) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630279) (lf 9150666050922397696102) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 720650714149552136) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1695903) (lf 126452293746699) (lf 1695903) (lf 1695903)) (node (lf 32438747504683) (lf 1008922871206674490) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472097464460) (lf 1130485979774369812) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056371) (lf 7453340366678639755276) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309060) (lf 9150566928849641881624) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 1116998269160849472) (lf 12148170899) (lf 12148170899)) (node (lf 1827015) (lf 138001058627616) (lf 1827015) (lf 1827015)) (node (lf 3244301) (lf 7305649331493499338784) (lf 3244301) (lf 3244301))) (node (node (lf 15944663597068) (lf 1035913684658733084) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575583) (lf 8486511196778003169364) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 16442523696) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162463) (lf 108864000032838) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9739988966106397196292) (lf 105562176995392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8338730055520019054755) (lf 9150539922645040398388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 1130491476527284232) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929895) (lf 891813890416492552) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715081) (lf 702645113209454616) (lf 10805715081) (lf 10805715081)) (node (lf 26941055082509) (lf 125351439925306) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1130514567077117972) (lf 16040714443) (lf 16040714443)) (node (lf 991336) (lf 7453223277486374420500) (lf 991336) (lf 991336))) (node (node (lf 13745439023113) (lf 9150666008041444212760) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416606375) (lf 8486484168583169130568) (lf 12416606375) (lf 12416606375)) (node (lf 2039961) (lf 134701180649508) (lf 2039961) (lf 2039961)) (node (lf 3293463) (lf 7305793446681575456800) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 7379562415175108132908) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 9150666041026793046100) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130514569895690302) (lf 15369789603) (lf 15369789603)) (node (lf 83571943604235) (lf 1071965570348154950) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949679992307723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 8855419034664868462636) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 1117012562812010586) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 138002266128458) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000834017453136398098442) (lf 1035944469373550603) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 125906229502117) (lf 98964503085108) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 1130525561388253192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436039342) (lf 6272559594774731063308) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 29139004465171) (lf 1080947480969297944) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243495) (lf 9150503900445091135552) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473472743178256) (lf 1130525562327777302) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 69826907979838) (lf 882806692101259286) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 10805780617) (lf 9150449837458353291292) (lf 10805780617) (lf 10805780617)) (node (lf 1515673) (lf 9150666034429723279432) (lf 1515673) (lf 1515673)) (node (lf 120410684874907) (lf 1130514568285077542) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 1071957877524906022) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 1026919677798285323) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 1116987274044571692) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111478853765) (lf 1035953265735155812) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071983720075411622) (lf 5903633718300100444168) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253959) (lf 1080987064931844192) (lf 253959) (lf 253959)) (node (lf 15503581351) (lf 1035937872303685690) (lf 15503581351) (lf 15503581351)) (node (lf 5167947789) (lf 134699570036748) (lf 5167947789) (lf 5167947789)) (node (lf 974931) (lf 8781343810401557757964) (lf 974931) (lf 974931))) (node (node (lf 99516071190661) (lf 900803496814116888) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124826914795126800) (lf 8855464081656258527296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704925252) (lf 1130525562596212762) (lf 5704925252) (lf 5704925252)) (node (lf 3285391) (lf 765696606027989018) (lf 3285391) (lf 3285391))) (node (node (lf 86871888846994) (lf 9150566931048665137180) (lf 86871888846994) (lf 86871888846994)) (node (lf 32438948806682) (lf 9150621000632472748108) (lf 32438948806682) (lf 32438948806682)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 130854232637488) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 136347495383047) (lf 13221798021) (lf 13221798021)) (node (lf 2886000675) (lf 8486403092794760036404) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 131949851967594) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 60480320979018) (lf 738665112659066888) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1140957193) (lf 1117024657037197319) (lf 1140957193) (lf 1140957193)) (node (lf 90068884478223274941366282) (lf 1035947767908483130) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647243) (lf 1103472078591655956) (lf 647243) (lf 647243)) (node (lf 1126034062429536434) (lf 5903633724897170210836) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1252013892092182534) (lf 8855446045267516456984) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 3557179428) (lf 8412634141893413404744) (lf 3557179428) (lf 3557179428)) (node (lf 14161600663) (lf 1103490771094913056) (lf 14161600663) (lf 14161600663)) (node (lf 3162383) (lf 7305658338692754096160) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 1080949680932519964) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362584112) (lf 1008922873220038740) (lf 4362584112) (lf 4362584112)) (node (lf 15101321437) (lf 138001461477438) (lf 15101321437) (lf 15101321437)) (node (lf 3318163) (lf 122058139566174) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907717) (lf 1035937874518523976) (lf 9731907717) (lf 9731907717)) (node (lf 55528894341157) (lf 9150566944242804670516) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 1130494775062216712) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574823) (lf 1071957875511640072) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 810731499703140376) (lf 1812111379) (lf 1812111379)) (node (lf 95119232770189) (lf 1080990361923141690) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998051014) (lf 1130534358286712852) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105595) (lf 101165002260500) (lf 2105595) (lf 2105595))) (node (node (lf 17593863929864) (lf 8043591149838238384156) (lf 17593863929864) (lf 17593863929864)) (node (lf 12416508055) (lf 8412724213885960978504) (lf 12416508055) (lf 12416508055)) (node (lf 16711852233) (lf 1130514568150859812) (lf 16711852233) (lf 16711852233)) (node (lf 3244315) (lf 909815092638990368) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 864785694911365164) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 8855446081551400173658) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1130534361105285182) (lf 1876069) (lf 1876069)) (lf 864774695634010123))))) (node (node (node (node (node (lf 90117) (lf 1035911484024225803) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 8043699245025388494892) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 9150612001129799385178) (lf 14161584323) (lf 14161584323)) (node (lf 57181383442468) (lf 134703328591940) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 13490135177) (lf 1117002666804314123) (lf 13490135177) (lf 13490135177)) (node (lf 15369281699) (lf 8855446060660679245876) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 134702523547656) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324271) (lf 7453376393276635529224) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403094675) (lf 8043591147639215128600) (lf 10403094675) (lf 10403094675)) (node (lf 129753983303820) (lf 8456585274) (lf 129753983303820) (lf 129753983303820)) (node (lf 7584096335) (lf 1103473178237517846) (lf 7584096335) (lf 7584096335)) (node (lf 2105565) (lf 101165002719252) (lf 2105565) (lf 2105565))) (node (node (lf 101715631349911) (lf 9150395794262824747036) (lf 101715631349911) (lf 101715631349911)) (node (lf 104465954128038) (lf 1026930673317609544) (lf 104465954128038) (lf 104465954128038)) (node (lf 1794139) (lf 1130496976098770982) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 1071957877390688292) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 981879282806915079) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 9150611975841031946284) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681079912863791333380) (lf 1026943868799320160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65428391780391) (lf 134706147213416) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 95118293049477) (lf 1008926169741606923) (lf 95118293049477) (lf 95118293049477)) (node (lf 1324083581831888902) (lf 981890277923356730) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 120410416439491) (lf 1103463281961631756) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913457) (lf 7305577262904345001996) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 8855301930079440338968) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 8265123235300205346880) (lf 16040452267) (lf 16040452267)) (node (lf 6107586579) (lf 1130491477735243802) (lf 6107586579) (lf 6107586579)) (node (lf 17248952545) (lf 891795196571336726) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738724379) (lf 8486421093999130017820) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184565) (lf 8265123241897275113548) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956382669815962) (lf 1130534359494672422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244337) (lf 101166478655530) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 1116991671687872523) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454617) (lf 1116991671687921716) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182341) (lf 125352782151780) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243913) (lf 7305604282303086018568) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302673) (lf 125351439925259) (lf 1302673) (lf 1302673)) (node (lf 101166211170440) (lf 981896874993221690) (lf 101166211170440) (lf 101166211170440)) (node (lf 121509793849485) (lf 1103490769752735756) (lf 121509793849485) (lf 121509793849485)) (node (lf 64877763379250) (lf 828755799320117260) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 117110136348821) (lf 8486457120597125791768) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 9150620994035402981440) (lf 3959857203) (lf 3959857203)) (node (lf 14295916693) (lf 1130493677161185312) (lf 14295916693) (lf 14295916693)) (node (lf 3211529) (lf 7453340374375221149722) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1008892086894460956) (lf 1286173) (lf 1286173)) (node (lf 69823350956063) (lf 1080976069211586636) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913153249393756454942) (lf 134703328297008) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342663) (lf 104465953521726) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 981890277923356679) (lf 319495) (lf 319495)) (node (lf 11476967587) (lf 8265060178308352278580) (lf 11476967587) (lf 11476967587)) (node (lf 15503794375) (lf 1103463281693196296) (lf 15503794375) (lf 15503794375)) (node (lf 16175177933) (lf 765686706665242632) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473609) (lf 7379400274593406222360) (lf 3288473609) (lf 3288473609)) (node (lf 11678351531) (lf 1026943867054456890) (lf 11678351531) (lf 11678351531)) (node (lf 6375989323) (lf 137998641790996) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 6051252713483388846100) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671562903) (lf 9150611964845915668504) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 8043735289215570313288) (lf 101716973625493) (lf 101716973625493)) (node (lf 2040021) (lf 137999447556128) (lf 2040021) (lf 2040021)) (node (lf 3326223) (lf 855785095008075808) (lf 3326223) (lf 3326223))) (node (node (lf 720662262378037388) (lf 864785690750566444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744801) (lf 1035944469642133588) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564941984) (lf 138003608961118) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244399) (lf 8191246189211708604484) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286727) (lf 83571339624459) (lf 286727) (lf 286727)) (node (lf 10671579287) (lf 918828890439909420) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 9150621008329054142554) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260036) (lf 1130525565549002822) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 352267) (lf 1080976069815566412) (lf 352267) (lf 352267)) (node (lf 12148121765) (lf 8855464075059188760628) (lf 12148121765) (lf 12148121765)) (node (lf 110514207752328) (lf 1103489669972656136) (lf 110514207752328) (lf 110514207752328)) (node (lf 110621361578709332567638062) (lf 999873891047030792) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12013723795) (lf 810731502924365848) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 7822320312737077985344) (lf 3288719403) (lf 3288719403)) (node (lf 7583932433) (lf 137998776008726) (lf 7583932433) (lf 7583932433)) (node (lf 1153058959936815324) (lf 828750302432985110) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 88520954912905) (lf 1008892084880883740) (lf 88520954912905) (lf 88520954912905)) (node (lf 104465551376534) (lf 1035937872572366920) (lf 104465551376534) (lf 104465551376534)) (node (lf 50033349713947) (lf 138001058676774) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 101166210220070) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 1116987273641295879) (lf 1597587) (lf 1597587)) (node (lf 87045020344130017658339344) (lf 9150620983040286703660) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907571876035) (lf 1035951068054077536) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 828739306377019400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918820095555379332) (lf 1080983764853276683) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10847144907794593103878) (lf 1080969471201902650) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860593524939) (lf 1130491476795719692) (lf 119860593524939) (lf 119860593524939)) (node (lf 140753663541484) (lf 8781316788803793485836) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321931657363) (lf 7822320290746845429784) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416622125) (lf 981890280339488832) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 134700509560858) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 7453205266386399789082) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 8412670146501176623132) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115755) (lf 9150593979034708475980) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853149) (lf 1130507971483648042) (lf 14832853149) (lf 14832853149)) (node (lf 3277119) (lf 1071957877793341482) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 116553870163979) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671624773784) (lf 8412580087702768582708) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8412670170696942895236) (lf 1080990361923174502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 828750301493461000) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433735) (lf 1080990361923141643) (lf 1433735) (lf 1433735)) (node (lf 12349390984) (lf 1117004865827602490) (lf 12349390984) (lf 12349390984)) (node (lf 1062970472097464516) (lf 134699570495500) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007219) (lf 909828289194442764) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309074) (lf 8265123213309972791320) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959840787) (lf 105561572851776) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 134700912214048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 6125057710773940551712) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 1035913683316555804) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732696719620923834398) (lf 9150566961834990714964) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321375) (lf 138002265882672) (lf 15101321375) (lf 15101321375)) (node (lf 3244369) (lf 107764488405060) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 105560230330379) (lf 1368199) (lf 1368199)) (node (lf 15235080355) (lf 8412670159695316156468) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1103466580228128776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 74773770403848) (lf 15906480301) (lf 15906480301))) (node (node (lf 401425) (lf 8486204919017992585240) (lf 401425) (lf 401425)) (node (lf 26941055131685) (lf 1117015860944044090) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1103489670777962516) (lf 7449862223) (lf 7449862223)) (node (lf 8121139304) (lf 7305631310497920057364) (lf 8121139304) (lf 8121139304))) (node (node (lf 1302679) (lf 1035911485635477528) (lf 1302679) (lf 1302679)) (node (lf 1098977826827436180) (lf 9150539933640156676168) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843353) (lf 1130494776941264932) (lf 1843353) (lf 1843353)) (node (lf 3211543) (lf 101165808025632) (lf 3211543) (lf 3211543))) (node (node (lf 990879889489035404) (lf 1008900880973905964) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027620231119008) (lf 1080980466318524500) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181492323) (lf 138004682702958) (lf 7181492323) (lf 7181492323)) (node (lf 3252619) (lf 909835983359918150) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 864776894657298443) (lf 286739) (lf 286739)) (node (lf 14966579351) (lf 9150539918246993887276) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 119855224012890) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 1130534361642156102) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 80999653353768227677749252) (lf 1008922873824018516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15369412773) (lf 9150620987438333214772) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 1103492968507588616) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436235982) (lf 5903624713299868942348) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1220629) (lf 900803493190123544) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 9150485886046581620800) (lf 3154468903) (lf 3154468903)) (node (lf 12396716463577138528272) (lf 1103490770423824406) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 69826438225983) (lf 828752501456273430) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268876937) (lf 8486367050803601473564) (lf 10268876937) (lf 10268876937)) (node (lf 16711622837) (lf 1080973869248757832) (lf 16711622837) (lf 16711622837)) (node (lf 50033282596890) (lf 1130511269750145062) (lf 50033282596890) (lf 50033282596890)) (node (lf 3309863) (lf 909828290939273254) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 954862082686615563) (lf 872488965) (lf 872488965)) (node (lf 106113677910173) (lf 94566456573996) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747322053) (lf 9150666047623862812768) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857387704486) (lf 828743704423596040) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 253969) (lf 1035951068658057312) (lf 253969) (lf 253969)) (node (lf 15503581351) (lf 954873077803057210) (lf 15503581351) (lf 15503581351)) (node (lf 5167996997) (lf 1130494775330652172) (lf 5167996997) (lf 5167996997)) (node (lf 17181843694) (lf 828747003226963980) (lf 17181843694) (lf 17181843694))) (node (node (lf 117108525670547) (lf 900803495471939608) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672337) (lf 9150593972437638709312) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 1130511268944838682) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 7010528444612839030810) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 954848891365916700) (lf 87421711769747) (lf 87421711769747)) (node (lf 34088820293674) (lf 9150611993433217990732) (lf 34088820293674) (lf 34088820293674)) (node (lf 14832804045) (lf 1130525563669954602) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 108863999754288) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 7114014731) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 7527172400960118521908) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 1080990362862747750) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282196226605860044872) (lf 6272631650169745866760) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1695919) (lf 131948912394247) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 1080980466318344250) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 1130488178797658132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 891789699013197836) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 981868290106933272) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 7822338331533634011208) (lf 1466531) (lf 1466531)) (node (lf 1826967) (lf 1130507970812559392) (lf 1826967) (lf 1826967)) (node (lf 3260685) (lf 738678306798600224) (lf 3260685) (lf 3260685))) (node (node (lf 17594132365324) (lf 1116978477548781596) (lf 17594132365324) (lf 17594132365324)) (node (lf 105565935485086) (lf 1008922871877861460) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 16845176880) (lf 1843297) (lf 1843297)) (node (lf 3244383) (lf 1071965575314260038) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79791760533807327459983364) (lf 105561572507659) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 954862085505450036) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1103472077786349576) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574827) (lf 909828288926007304) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 87970662154376) (lf 6641602569237720039448) (lf 87970662154376) (lf 87970662154376)) (node (lf 26391299309604) (lf 1117018059967332410) (lf 26391299309604) (lf 26391299309604)) (node (lf 14966972615) (lf 134700107366420) (lf 14966972615) (lf 14966972615)) (node (lf 17249018041) (lf 828753600833699860) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143619768329) (lf 1116976278928293912) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416606359) (lf 8855419050058031251528) (lf 12416606359) (lf 12416606359)) (node (lf 15101239497) (lf 137999715532836) (lf 15101239497) (lf 15101239497)) (node (lf 3326231) (lf 882793494874718240) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 8043645201829859950636) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1080980467258097748) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1130525565012131902) (lf 15504007363) (lf 15504007363)) (node (lf 116557292929035) (lf 1071967769371410506) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 1106053) (lf 85770362912779) (lf 1106053) (lf 1106053)) (node (lf 53328528793625) (lf 9150566939844758159404) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042054213) (lf 8486529217773582450784) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1130534361910591562) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95117487743109) (lf 116555346771979) (lf 95117487743109) (lf 95117487743109)) (node (lf 125905692565637) (lf 9150666023434607001652) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 134699302060040) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 666609713886167052) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801122323) (lf 1116976278525132824) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 8265096213702441074752) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 134700241584150) (lf 1728595) (lf 1728595)) (node (lf 69826371108926) (lf 101165136936982) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 12416458905) (lf 864776898818342940) (lf 12416458905) (lf 12416458905)) (node (lf 2039993) (lf 1080973870188331080) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675210) (lf 1130525563401519142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244331) (lf 7305793449980110340134) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 1035926879402246196) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893785) (lf 900818886352912436) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907571875973) (lf 8855473108646722584676) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243941) (lf 828744803935240200) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385055) (lf 1080987063388209163) (lf 385055) (lf 385055)) (node (lf 12416508069) (lf 109958276907066) (lf 12416508069) (lf 12416508069)) (node (lf 42336164282380) (lf 137998104920076) (lf 42336164282380) (lf 42336164282380)) (node (lf 974899) (lf 6051252709085342334988) (lf 974899) (lf 974899))) (node (node (lf 117108257235077) (lf 8265060162915189489688) (lf 117108257235077) (lf 117108257235077)) (node (lf 91882494649641645491191824) (lf 9150611986836148224064) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704925204) (lf 134700510019610) (lf 5704925204) (lf 5704925204)) (node (lf 3293443) (lf 8781415875692177211418) (lf 3293443) (lf 3293443))) (node (node (lf 981871590655615122) (lf 8412724189696705167388) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564735) (lf 1035940072937799756) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 16443179056) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 891817184522125360) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 136347495383051) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3422871587) (lf 8855337974269622157364) (lf 3422871587) (lf 3422871587)) (node (lf 13490512067) (lf 136347898544234) (lf 13490512067) (lf 13490512067)) (node (lf 60480320978986) (lf 8781388844198808289288) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 2214731789) (lf 1117024658043895920) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267570048622602) (lf 119853881704506) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 647239) (lf 1103473178103300116) (lf 647239) (lf 647239)) (node (lf 2040053) (lf 828744804740546580) (lf 2040053) (lf 2040053))) (node (node (lf 1252017190694215686) (lf 9150593950447406153752) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 3557179412) (lf 8486421118188385828936) (lf 3557179412) (lf 3557179412)) (node (lf 14966907031) (lf 1130512368859136032) (lf 14966907031) (lf 14966907031)) (node (lf 3211535) (lf 747685506053357600) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 1116978477951549468) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362584096) (lf 8486529211176512684116) (lf 4362584096) (lf 4362584096)) (node (lf 17248821471) (lf 134703329247300) (lf 17248821471) (lf 17248821471)) (node (lf 3342687) (lf 130854232637544) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10268778629) (lf 109960223342664) (lf 10268778629) (lf 10268778629)) (node (lf 10773348923200854310916) (lf 981883683269722164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028805) (lf 1103475376321282056) (lf 7047028805) (lf 7047028805)) (node (lf 62129856897071) (lf 7305766411889671651336) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 7084360455804573614104) (lf 1812127763) (lf 1812127763)) (node (lf 130303739125901) (lf 1117019159478976570) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231113) (lf 1130488178931875862) (lf 5302231113) (lf 5302231113)) (node (lf 2056429) (lf 909808493555744788) (lf 2056429) (lf 2056429))) (node (node (lf 88520954929301) (lf 8264952078723155656732) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819259559) (lf 8486511190180933402696) (lf 12819259559) (lf 12819259559)) (node (lf 15101141145) (lf 1130525563267301412) (lf 15101141145) (lf 15101141145)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 8412616112101741101100) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 9150593986731289870426) (lf 5570650179) (lf 5570650179)) (node (lf 57731139264549) (lf 1103490773510832196) (lf 57731139264549) (lf 57731139264549)) (lf 918817895927611416))))) (node (node (node (node (node (lf 155653) (lf 1080947482513244184) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 8265060173910305767468) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1026940570264436826) (lf 15235326147) (lf 15235326147)) (node (lf 55531914428452) (lf 1130534361507938372) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 7379382255801213173892) (lf 109960223506504) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413499043) (lf 9150593965840568942644) (lf 99517413499043) (lf 99517413499043)) (node (lf 110514274869385) (lf 138001058430984) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291535) (lf 8191246156226359771144) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013707411) (lf 8264952076524132401176) (lf 12013707411) (lf 12013707411)) (node (lf 1062944631225090188) (lf 1117024657037197370) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510190665) (lf 1130494776001740822) (lf 6510190665) (lf 6510190665)) (node (lf 2007277) (lf 1071957876316946452) (lf 2007277) (lf 2007277))) (node (node (lf 101715094462601) (lf 810733703289798684) (lf 101715094462601) (lf 101715094462601)) (node (lf 104465954128022) (lf 8855464086054305038408) (lf 104465954128022) (lf 104465954128022)) (node (lf 52232909905995) (lf 134701314867238) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326241) (lf 7305793448880598712356) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335431) (lf 1008900880973791243) (lf 1335431) (lf 1335431)) (node (lf 35736342700049) (lf 1026915281496997932) (lf 35736342700049) (lf 35736342700049)) (node (lf 97926681115943860034904068) (lf 1035951066711900256) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 138004682096744) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552835717) (lf 1026940568519524363) (lf 112711552835717) (lf 112711552835717)) (node (lf 10847144907794593103878) (lf 1008911876090232890) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300482) (lf 1130484879725854732) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584210993) (lf 7453151215494289850380) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801187861) (lf 9150449835259330035736) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 981890278997311552) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 1130493676758532122) (lf 1745107) (lf 1745107)) (node (lf 17248952513) (lf 6051252716781923729434) (lf 17248952513) (lf 17248952513))) (node (node (lf 50029859659795) (lf 9150503880653881835548) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711622837) (lf 8855419052257054507084) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 134701583302698) (lf 15101305051) (lf 15101305051)) (node (lf 3260721) (lf 909828291207708714) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630814725) (lf 98964502642699) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454609) (lf 7379562419573154644020) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167502018) (lf 9150666049822886068324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755017) (lf 693629116385280008) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 1080989262411497483) (lf 1433745) (lf 1433745)) (node (lf 12349391012) (lf 1008918473160097850) (lf 12349391012) (lf 12349391012)) (node (lf 130305886871693) (lf 1130512367516958732) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056437) (lf 8191120057635816423436) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283269) (lf 8855392002071987912728) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187619) (lf 1035933475868033088) (lf 3557187619) (lf 3557187619)) (node (lf 14832804037) (lf 1103473178908606496) (lf 14832804037) (lf 14832804037)) (node (lf 3227913) (lf 7305793443383040573466) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 8855464061865049227292) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705567) (lf 1117004866230616140) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424664121374) (lf 134703462531120) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195211) (lf 1071961177267748926) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 981890277923356683) (lf 581639) (lf 581639)) (node (lf 12013838499) (lf 8855355988668131672116) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 1130484879457419272) (lf 13893165251) (lf 13893165251)) (node (lf 16175177901) (lf 828755799051681800) (lf 16175177901) (lf 16175177901))) (node (node (lf 139273) (lf 8043483061248158040088) (lf 139273) (lf 139273)) (node (lf 11544125602) (lf 1035951066443415610) (lf 11544125602) (lf 11544125602)) (node (lf 7449731147) (lf 134702523645972) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 6125039689778361270292) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671562903) (lf 1026904286380720152) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 8265096218100487585864) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1745049) (lf 1103512761327796256) (lf 1745049) (lf 1745049)) (node (lf 3178773) (lf 882806692772347936) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084564) (lf 900814488306401324) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 141300197695649) (lf 8855473099850629562452) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859683) (lf 16443179112) (lf 1859683) (lf 1859683)) (node (lf 3285391) (lf 891820485338775620) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 774704900767711243) (lf 155659) (lf 155659)) (node (lf 12819095707) (lf 8043735273822407524396) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1035947769519194202) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260004) (lf 134703462809670) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 614411) (lf 1080976068271767563) (lf 614411) (lf 614411)) (node (lf 11611185285) (lf 9150611980239078457396) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1130511267736879112) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332299202606) (lf 1071931485487693832) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161207443) (lf 8855247886883911794712) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 8412616123096857378880) (lf 3288719399) (lf 3288719399)) (node (lf 7584096329) (lf 138001058545686) (lf 7584096329) (lf 7584096329)) (node (lf 69826975227999) (lf 7231844335302459260950) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 101715631349909) (lf 1116978477548388380) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 8855473093253559795784) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083914) (lf 1103486373450989606) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211559) (lf 855785095410728998) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 94566456066059) (lf 1597603) (lf 1597603)) (node (lf 87046200935750735069642768) (lf 1035922480751755308) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 1080987063388291168) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 7305541231908302716936) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918828891648401540) (lf 119855223881735) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1368227) (lf 1116998268757737530) (lf 1368227) (lf 1368227)) (node (lf 119860459299010) (lf 1103472078054785036) (lf 119860459299010) (lf 119860459299010)) (node (lf 140753663541484) (lf 5903633720499123699724) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516071190675) (lf 8265042148516679974936) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 8412724209487914467392) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794259) (lf 137999044444186) (lf 1794259) (lf 1794259)) (node (lf 3187075) (lf 828753601236353050) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 8486457122796149047324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115739) (lf 1008918475173527628) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305045) (lf 1130511270018580522) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 891806191687614506) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 119852807700491) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624773776) (lf 864790091615698996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670172895966150788) (lf 1117019159479009382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 7231844327605877866504) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695879) (lf 1117019160485757030) (lf 1695879) (lf 1695879)) (node (lf 12349374600) (lf 112158642372666) (lf 12349374600) (lf 12349374600)) (node (lf 990904631520952460) (lf 137998105378828) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056419) (lf 101164465848332) (lf 2056419) (lf 2056419))) (node (node (lf 7822230218758660702340) (lf 8412697165899917639704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482931) (lf 9150666030031676768320) (lf 1482931) (lf 1482931)) (node (lf 1728711) (lf 137999447097376) (lf 1728711) (lf 1728711)) (node (lf 3178765) (lf 828752502127362080) (lf 3178765) (lf 3178765))) (node (node (lf 17594132414484) (lf 8855473069064303984668) (lf 17594132414484) (lf 17594132414484)) (node (lf 11732696719070832476190) (lf 981901275455766612) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14967070927) (lf 134705073340464) (lf 14967070927) (lf 14967070927)) (node (lf 3260753) (lf 1071964475802632260) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 1080969471201902603) (lf 1630343) (lf 1630343)) (node (lf 12013887651) (lf 8486457135990288580660) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 1130488177992351752) (lf 1646665) (lf 1646665)) (node (lf 1080994217999302828) (lf 855785093397463048) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731940489) (lf 8855139800492854706200) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131661) (lf 123153758814266) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1103490770289606676) (lf 13893198023) (lf 13893198023)) (node (lf 8121139304) (lf 7453205263087864905748) (lf 8121139304) (lf 8121139304))) (node (node (lf 1253401) (lf 1080947480969691160) (lf 1253401) (lf 1253401)) (node (lf 1098979476296204436) (lf 954873080621727816) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2040009) (lf 1103475378200330276) (lf 2040009) (lf 2040009)) (node (lf 3227927) (lf 1071957877122252832) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 94565114003500) (lf 1302559) (lf 1302559)) (node (lf 140750441922720) (lf 1117009263874359380) (lf 140750441922720) (lf 140750441922720)) (node (lf 15504023779) (lf 1130511271360757822) (lf 15504023779) (lf 15504023779)) (node (lf 3187075) (lf 999907975907491910) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 981870486713761803) (lf 548883) (lf 548883)) (node (lf 14966841503) (lf 8265123224305089069100) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 9150666044325327929434) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 1026937269984591883) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15369281669) (lf 1035926878798266420) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 1130514566271811592) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235950) (lf 6051198665889813790732) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 29138736029715) (lf 1008889885857628184) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 900825487046672448) (lf 4228243499) (lf 4228243499)) (node (lf 12396716473472877428752) (lf 1130512368188047382) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 69826908110942) (lf 828753600967917590) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 12416393365) (lf 864776897476165660) (lf 12416393365) (lf 12416393365)) (node (lf 1581241) (lf 1117002666804592712) (lf 1581241) (lf 1581241)) (node (lf 122610379350219) (lf 1103490771497566246) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326247) (lf 999900283486847014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 981883680853491723) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910169) (lf 9150666019036560490540) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840344261) (lf 1080987064327864416) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008761233574) (lf 7305577260705321746440) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 253963) (lf 1035951066443415563) (lf 253963) (lf 253963)) (node (lf 1892519) (lf 1008916274136809530) (lf 1892519) (lf 1892519)) (node (lf 5167996941) (lf 1103475376589717516) (lf 5167996941) (lf 5167996941)) (node (lf 17181843692) (lf 7010456379322219577356) (lf 17181843692) (lf 17181843692))) (node (node (lf 117110136283283) (lf 8855337958876459368472) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446929) (lf 1008911878103760960) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 1130512368456482842) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 7453250302382673575962) (lf 3252619) (lf 3252619))) (node (node (lf 120407194837147) (lf 8265123215508996046876) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088820293658) (lf 1026932873683042380) (lf 34088820293658) (lf 34088820293658)) (node (lf 14832803997) (lf 134701583761450) (lf 14832803997) (lf 14832803997)) (node (lf 3227973) (lf 111063023042608) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 131948912001031) (lf 11074183301) (lf 11074183301)) (node (lf 2617548835) (lf 8043681235024925491252) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1117019159881777254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 828752500516749320) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 927837191354318982) (lf 131948912394251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 1117009263874179130) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097415308) (lf 1103469879568367636) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859763) (lf 8781559983183671934988) (lf 1859763) (lf 1859763))) (node (node (lf 10256524826167014998022) (lf 8412724187497681911832) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466515) (lf 8043699260418551283784) (lf 1466515) (lf 1466515)) (node (lf 1630359) (lf 1103489671583268896) (lf 1630359) (lf 1630359)) (node (lf 3293453) (lf 828753601639006240) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 85770363551772) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 8855446078252865290324) (lf 1581121) (lf 1581121)) (node (lf 6510338081) (lf 134706147213360) (lf 6510338081) (lf 6510338081)) (node (lf 3277151) (lf 111063023288394) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205138888510980100) (lf 1008916274136809479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 55528357404707) (lf 8265123228703135580212) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047028807) (lf 1130493675550572552) (lf 7047028807) (lf 7047028807)) (node (lf 62129856929871) (lf 999900281473581064) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1204243) (lf 8043555118842196099096) (lf 1204243) (lf 1204243)) (node (lf 26391299309580) (lf 125352782102586) (lf 26391299309580) (lf 26391299309580)) (node (lf 16040714439) (lf 137998642249748) (lf 16040714439) (lf 16040714439)) (node (lf 140754200461496) (lf 7453250299084138692628) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 18143619751945) (lf 8043555121041219354652) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819308711) (lf 9150566955237920948296) (lf 12819308711) (lf 12819308711)) (node (lf 16711950549) (lf 138001058660388) (lf 16711950549) (lf 16711950549)) (node (lf 3162395) (lf 8191246169420499304480) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 864785693569187884) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1117009264277127252) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 134702925938750) (lf 15504007331) (lf 15504007331)) (lf 123154362793995)))) (node (node (node (node (lf 1204357) (lf 810742494416699403) (lf 1204357) (lf 1204357)) (node (lf 53330676293663) (lf 8412724198492798189612) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 1026943867457142880) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365639) (lf 134705073422430) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 95118293082253) (lf 1080980466318344199) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229436549) (lf 1080962875072053300) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 137997836943368) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 828743704692031500) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29139004497941) (lf 7379562404179991855128) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 8855392024062220468288) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 137998776467478) (lf 6107603027) (lf 6107603027)) (node (lf 17249018097) (lf 1071957876451164182) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416393353) (lf 7527172387765978988572) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 1117002667207360584) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 134701315325990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309867) (lf 882796793409601574) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 98963160465419) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938201) (lf 981883680853540916) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377247941) (lf 9150621013826612281444) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 7305586267904576503816) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 1117015861950873696) (lf 647199) (lf 647199)) (node (lf 11208532105) (lf 1080973869248479290) (lf 11208532105) (lf 11208532105)) (node (lf 121509793849541) (lf 134702523580428) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 828750301761896460) (lf 811091) (lf 811091))) (node (node (lf 117110136316053) (lf 8855355973274968883224) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333678096) (lf 1026926276613275712) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 46734747664404) (lf 137999044902938) (lf 46734747664404) (lf 46734747664404)) (node (lf 3318163) (lf 101165404913690) (lf 3318163) (lf 3318163))) (node (node (lf 119857371906203) (lf 8486511165991677591580) (lf 119857371906203) (lf 119857371906203)) (node (lf 35738356244511) (lf 1117004865827848268) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701903) (lf 16845832240) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227975) (lf 108858631045168) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 8456192011) (lf 1105927) (lf 1105927)) (node (lf 3422904355) (lf 9150485879449511854132) (lf 3422904355) (lf 3422904355)) (node (lf 127007083520195) (lf 1117024657439916144) (lf 127007083520195) (lf 127007083520195)) (node (lf 60480320782378) (lf 828753600028393480) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 3288473613) (lf 131949851967495) (lf 3288473613) (lf 3288473613)) (node (lf 90068884532267569981440010) (lf 1080983764853276730) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 778319) (lf 1130494775867523092) (lf 778319) (lf 778319)) (node (lf 2007269) (lf 675621314945531924) (lf 2007269) (lf 2007269))) (node (node (lf 1252017190627065862) (lf 1008889887871205400) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 29140413874196) (lf 8855355999663247949896) (lf 29140413874196) (lf 29140413874196)) (node (lf 122059885166742) (lf 1130514567882424352) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244303) (lf 828755800662294560) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682645) (lf 7379508371979579588652) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362469408) (lf 8855464092651374805076) (lf 4362469408) (lf 4362469408)) (node (lf 15101321377) (lf 134703463465030) (lf 15101321377) (lf 15101321377)) (node (lf 3309929) (lf 7305793463174249873470) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13490004101) (lf 109958276907019) (lf 13490004101) (lf 13490004101)) (node (lf 10773348927598900822020) (lf 8412724202890844700724) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899512329) (lf 1130496974085505032) (lf 4899512329) (lf 4899512329)) (node (lf 69826572574799) (lf 855758702970912776) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422773267) (lf 7379508360984463310872) (lf 3422773267) (lf 3422773267)) (node (lf 130303739076749) (lf 126452293746746) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583948877) (lf 1130491477466808342) (lf 7583948877) (lf 7583948877)) (node (lf 2056413) (lf 855785094202769428) (lf 2056413) (lf 2056413))) (node (node (lf 84122774184073) (lf 8412526031313100505116) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819259543) (lf 9150593976835685220424) (lf 12819259543) (lf 12819259543)) (node (lf 16711950489) (lf 134701181108260) (lf 16711950489) (lf 16711950489)) (node (lf 3293467) (lf 828755800930730020) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 8486403088396713525292) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 1008926171754922074) (lf 6644392003) (lf 6644392003)) (node (lf 55531981545509) (lf 1130512371275055172) (lf 55531981545509) (lf 55531981545509)) (lf 1008889888475185176))))) (node (node (node (node (node (lf 286725) (lf 1116976279532273688) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 8855355984270085161004) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1035947768177016922) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 1130514570432561222) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 106507) (lf 1026932871938015243) (lf 106507) (lf 106507)) (node (lf 125905692565667) (lf 1008905281033994292) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 1103486371437723656) (lf 13490512009) (lf 13490512009)) (node (lf 110621361578709332567834670) (lf 891787499989942280) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161191059) (lf 8412526029114077249560) (lf 14161191059) (lf 14161191059)) (node (lf 129753983254668) (lf 131949851967546) (lf 129753983254668) (lf 129753983254668)) (node (lf 7583932489) (lf 1130496975025029142) (lf 7583932489) (lf 7583932489)) (node (lf 2007261) (lf 891794097059708948) (lf 2007261) (lf 2007261))) (node (node (lf 10268893321) (lf 918820090991296540) (lf 10268893321) (lf 10268893321)) (node (lf 101167016493206) (lf 9150611991234194735176) (lf 101167016493206) (lf 101167016493206)) (node (lf 52232909905947) (lf 137999849750566) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178789) (lf 8191246171619522560036) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 94565113888779) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 1035922479409578028) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713432342723) (lf 8855473106447699329120) (lf 112713432342723) (lf 112713432342723)) (node (lf 4353927054535982596166) (lf 5460866824533992112136) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 112711552966797) (lf 1035947767908483083) (lf 112711552966797) (lf 112711552966797)) (node (lf 1324114368157466630) (lf 1026926274868150330) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 981897982156300482) (lf 1130485979237498892) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584161841) (lf 8191020978444014092300) (lf 7584161841) (lf 7584161841))) (node (node (lf 83417800140907063963435012) (lf 864774699795087384) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 8855419045659984740416) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1130494776270176282) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 6272613645666841002010) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738740763) (lf 918820094346887196) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526425) (lf 9150566957436944203852) (lf 12953526425) (lf 12953526425)) (node (lf 14832853205) (lf 138000118186026) (lf 14832853205) (lf 14832853205)) (node (lf 3309873) (lf 999900283755282474) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 105557411708939) (lf 9463472261) (lf 9463472261)) (node (lf 7084274890716363292816) (lf 8043645206227906461748) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7822338331541218279556) (lf 1080989263351119972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642341) (lf 6125039683181291503624) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695889) (lf 125352782102539) (lf 1695889) (lf 1695889)) (node (lf 11141415048) (lf 112157300195386) (lf 11141415048) (lf 11141415048)) (node (lf 121509793800333) (lf 1130514566540247052) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 101164465389580) (lf 2007267) (lf 2007267))) (node (node (lf 6641530511650192507012) (lf 9150539907251877609496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 1080969471202246720) (lf 3557187603) (lf 3557187603)) (node (lf 14832803989) (lf 1130494776672829472) (lf 14832803989) (lf 14832803989)) (node (lf 3260681) (lf 891797395594592282) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 9150611967044938924060) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893935505438) (lf 8412697198885266473044) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913288357382577569822) (lf 138001997414448) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178833) (lf 891820490707484740) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 1008911876090232843) (lf 1122439) (lf 1122439)) (node (lf 15235063971) (lf 9150503893848021368884) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1103464381204840456) (lf 15503777987) (lf 15503777987)) (node (lf 15906676941) (lf 101164196954120) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 8264843990133075312664) (lf 3288604689) (lf 3288604689)) (node (lf 11678343330) (lf 123152416636986) (lf 11678343330) (lf 11678343330)) (node (lf 6375989319) (lf 138001058529300) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 828750302298767380) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253527) (lf 8855473066865280729112) (lf 1253527) (lf 1253527)) (node (lf 1098979476296319124) (lf 8486457146985404858440) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843401) (lf 1130534359092019232) (lf 1843401) (lf 1843401)) (node (lf 3195157) (lf 891813892027105312) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084556) (lf 918828887084318764) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624272032) (lf 9150621005030519259220) (lf 106115624272032) (lf 106115624272032)) (node (lf 6913040483) (lf 16845832296) (lf 6913040483) (lf 6913040483)) (node (lf 3309935) (lf 909834883848290372) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 85765799510027) (lf 286731) (lf 286731)) (node (lf 14966579355) (lf 8265096202707324796972) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1080983764853407834) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 138001997692998) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1155085) (lf 112158642372619) (lf 1155085) (lf 1155085)) (node (lf 15369347237) (lf 1026919679543509044) (lf 15369347237) (lf 15369347237)) (node (lf 50032947060803) (lf 1103490769484300296) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192058063) (lf 5534689831825006821388) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 9150395792063801491480) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 8486403099391829803072) (lf 4228259887) (lf 4228259887)) (node (lf 6510157841) (lf 1130507970141470742) (lf 6510157841) (lf 6510157841)) (node (lf 69826975227967) (lf 7305631311597431685142) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10805780629) (lf 8043645193033766928412) (lf 10805780629) (lf 10805780629)) (node (lf 1515701) (lf 9150620998433449492552) (lf 1515701) (lf 1515701)) (node (lf 51683154083866) (lf 1130507971215212582) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227943) (lf 882806693175001126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 873787397950718084) (lf 98959939239947) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87046201075363972919820304) (lf 1080958476085968940) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311491) (lf 1117015860944126048) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 630578721601978376) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828892453732493) (lf 119855223881739) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15503515811) (lf 105561572507706) (lf 15503515811) (lf 15503515811)) (node (lf 119860593516738) (lf 1130493675819008012) (lf 119860593516738) (lf 119860593516738)) (node (lf 16175186156) (lf 6051225687487578062860) (lf 16175186156) (lf 16175186156))) (node (node (lf 117108257235091) (lf 8412616101106624823320) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605713) (lf 8486511185782886891584) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728707) (lf 138001058578458) (lf 1728707) (lf 1728707)) (node (lf 3195139) (lf 765696602269892634) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 8855392004271011168284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 8486529206778466173004) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1130512369530224682) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1071950177185366058) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 125351036928011) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624741008) (lf 9150449850652492824628) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670172896167501956) (lf 126452293779558) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282160193960349040712) (lf 7305631303900850290696) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1433759) (lf 1117019159478976523) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 981901273039798330) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 1130534357749841932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056403) (lf 1071957875780075532) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957683957892) (lf 8855419023669752184856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 1080969472141819968) (lf 12148170915) (lf 12148170915)) (node (lf 1728663) (lf 134702523744288) (lf 1728663) (lf 1728663)) (node (lf 3195149) (lf 7231862355198526914592) (lf 3195149) (lf 3195149))) (node (node (lf 17594132414476) (lf 9150620974244193681436) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953575599) (lf 8412724220483030745172) (lf 12953575599) (lf 12953575599)) (node (lf 14967070879) (lf 138003608223792) (lf 14967070879) (lf 14967070879)) (node (lf 3342673) (lf 999907981276201030) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 1116998269764829248) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 8855392017465150701620) (lf 15235113123) (lf 15235113123)) (node (lf 4899528773) (lf 1103469878763061256) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 882806691161735176) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 9150287705672744402968) (lf 10805715085) (lf 10805715085)) (node (lf 24741897609229) (lf 1035953265466703930) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1130512368053829652) (lf 14966972619) (lf 14966972619)) (node (lf 991350) (lf 720657311219318804) (lf 991350) (lf 991350))) (node (node (lf 18143619768341) (lf 1116976278525526040) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819308723) (lf 8265123239698251857992) (lf 12819308723) (lf 12819308723)) (node (lf 1646745) (lf 1130496975964553252) (lf 1646745) (lf 1646745)) (node (lf 3277079) (lf 7453340377673756033056) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 1116987273641410604) (lf 2214846491) (lf 2214846491)) (node (lf 140750441873568) (lf 116556689129556) (lf 140750441873568) (lf 140750441873568)) (node (lf 15369789635) (lf 1130512370872401982) (lf 15369789635) (lf 15369789635)) (node (lf 3219847) (lf 8781650087062056714310) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 1035913683047514123) (lf 548899) (lf 548899)) (node (lf 8191210140627843104918) (lf 981879283881033772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 1080983765792981082) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 134703731245130) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000834017446539126980612) (lf 1035944471588290644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517413499013) (lf 1116991671688314932) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 1103503963624030216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 6124985642184786214924) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46730922074131) (lf 83569997725720) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 8265060184905422045248) (lf 7449468971) (lf 7449468971)) (node (lf 12396716473472877395984) (lf 1130514567211335702) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 69826908110910) (lf 855785094336987158) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 101715631349897) (lf 8855301932278463594524) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 109959619362888) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 1130512369261789222) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 101166210678822) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 1008905281637974068) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454623) (lf 1080958477025542188) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377215173) (lf 1117015861346893920) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857387475110) (lf 666607518621007880) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 385035) (lf 123152416636939) (lf 385035) (lf 385035)) (node (lf 15503515811) (lf 1026930672914726970) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 1130496974353940492) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 99516339658901) (lf 9150485864056349065240) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 1026926275271098432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 8191120065332397817882) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 8855419025868775440412) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088820228122) (lf 8855473095452583051340) (lf 34088820228122) (lf 34088820228122)) (node (lf 14832738461) (lf 138000118644778) (lf 14832738461) (lf 14832738461)) (node (lf 3342661) (lf 12348882992) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 131948912001035) (lf 13221666949) (lf 13221666949)) (node (lf 2885984291) (lf 8265042163909842763828) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 1117024657037197418) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 58830516477995) (lf 7453223270889304653832) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 8456585227) (lf 1187857) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 1008926169741606970) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1130491477332590612) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1071933684510949388) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 8486511163792654336024) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 8265060189303468556360) (lf 1482805) (lf 1482805)) (node (lf 14967005383) (lf 1130511269347491872) (lf 14967005383) (lf 14967005383)) (node (lf 3326221) (lf 7231871362397781671968) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 9150666010240467468316) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 9150593983432754987092) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510329888) (lf 138004682096688) (lf 6510329888) (lf 6510329888)) (node (lf 3293535) (lf 1071967774337515594) (lf 3293535) (lf 3293535)))) (node (node (node (lf 9740205143287027277830) (lf 1008916276754251848) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 55528894275619) (lf 8855419039062914973748) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899528713) (lf 1103473177297993736) (lf 4899528713) (lf 4899528713)) (node (lf 62129856929839) (lf 101164197412872) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1543675923) (lf 9150359763266782461976) (lf 1543675923) (lf 1543675923)) (node (lf 24741830492172) (lf 126450951569466) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040845519) (lf 1103512760522489876) (lf 16040845519) (lf 16040845519)) (node (lf 2056411) (lf 8191120062033862934548) (lf 2056411) (lf 2056411))) (node (node (lf 17593863946260) (lf 9150359765465805717532) (lf 17593863946260) (lf 17593863946260)) (node (lf 12819308695) (lf 981894678385999944) (lf 12819308695) (lf 12819308695)) (node (lf 15101239449) (lf 1130507971080994852) (lf 15101239449) (lf 15101239449)) (node (lf 3195163) (lf 891800694129475616) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 9150449846254446313516) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 8412724223781565628506) (lf 5570601027) (lf 5570601027)) (node (lf 1035953273856082082) (lf 138001460822078) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 83566776221707)))) (node (node (node (node (lf 1335429) (lf 94561892663307) (lf 1335429) (lf 1335429)) (node (lf 35736342732825) (lf 9150593961442522431532) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042021381) (lf 8855464099248444571744) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808365607) (lf 138003608305758) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112710479126669) (lf 1080980466318344203) (lf 112710479126669) (lf 112710479126669)) (node (lf 8412526040113556504708) (lf 1116991672091082804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 1103512759717183496) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 7010429357724455305228) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 8412580072309605793816) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 9150539929242110165056) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 1103512760656707606) (lf 5704933443) (lf 5704933443)) (node (lf 17249018081) (lf 7305793441184017317910) (lf 17249018081) (lf 17249018081))) (node (node (lf 6789122479188201341064) (lf 9150485866255372320796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526453) (lf 8855392030659290234956) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029609626) (lf 137999850209318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178801) (lf 891803992664358950) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 1080962874132037643) (lf 4630618117) (lf 4630618117)) (node (lf 106113677893777) (lf 1008905279020417076) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289221) (lf 1035953267077333092) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498697) (lf 675614717875765256) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590002182) (lf 123153758814219) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416508041) (lf 1117002666804314170) (lf 12416508041) (lf 12416508041)) (node (lf 130305886871749) (lf 138001058463756) (lf 130305886871749) (lf 130305886871749)) (node (lf 811059) (lf 828752500785184780) (lf 811059) (lf 811059))) (node (node (lf 99516339626117) (lf 9150503878454858579992) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124835161333661712) (lf 1035933474525855808) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704810516) (lf 1130534358689366042) (lf 5704810516) (lf 5704810516)) (node (lf 3350935) (lf 909828290133966874) (lf 3350935) (lf 3350935))) (node (node (lf 119857237680274) (lf 8855446047466539712540) (lf 119857237680274) (lf 119857237680274)) (node (lf 69823350956091) (lf 112158642618444) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 134702925594672) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260743) (lf 130849266532400) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 900825487650652224) (lf 73735) (lf 73735)) (node (lf 6644129827) (lf 900818889976905780) (lf 6644129827) (lf 6644129827)) (node (lf 13893181639) (lf 1103458883646619656) (lf 13893181639) (lf 13893181639)) (node (lf 58830449360938) (lf 7305658325498614562824) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 139277) (lf 131949851967499) (lf 139277) (lf 139277)) (node (lf 95669055742114) (lf 1117012562409111610) (lf 95669055742114) (lf 95669055742114)) (node (lf 909391) (lf 1130496974890811412) (lf 909391) (lf 909391)) (node (lf 2007253) (lf 6051225691885624573972) (lf 2007253) (lf 2007253))) (node (node (lf 10268893331) (lf 8486529178191163850776) (lf 10268893331) (lf 10268893331)) (node (lf 3557064724) (lf 9150503904843137646664) (lf 3557064724) (lf 3557064724)) (node (lf 1843413) (lf 1130525562998865952) (lf 1843413) (lf 1843413)) (node (lf 3260687) (lf 8191120068630932701216) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682637) (lf 8264952087519248678956) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 9150611997831264501844) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101304993) (lf 138001998348358) (lf 15101304993) (lf 15101304993)) (node (lf 3342697) (lf 891817186803892286) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10268844169) (lf 1117002666804314119) (lf 10268844169) (lf 10268844169)) (node (lf 11611185315) (lf 8486511179185817124916) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 134699301601288) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 7305793433487435923464) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5570256915) (lf 7527082313574408159256) (lf 5570256915) (lf 5570256915)) (node (lf 95119165653132) (lf 131948912394298) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510207049) (lf 1103472078725873686) (lf 6510207049) (lf 6510207049)) (node (lf 2105589) (lf 882806691967041556) (lf 2105589) (lf 2105589))) (node (node (lf 10268893333) (lf 8486313007608072929308) (lf 10268893333) (lf 10268893333)) (node (lf 12013854871) (lf 1008916276150272072) (lf 12013854871) (lf 12013854871)) (node (lf 16711753881) (lf 137999715991588) (lf 16711753881) (lf 16711753881)) (node (lf 3178785) (lf 101166076002340) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 9150485875051465343020) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 8486529214475047567450) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1130514570298343492) (lf 57731139018789) (lf 57731139018789)) (lf 1026904286984699928))))))
set_option maxRecDepth 524288 in
private def p39376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0419083d321df0f5487250eda05e0cda84ad0951bad43ae05f90e78eba437639a878f213942560bd8d811b46095405a86fb06020c841738029216e34fc04490952162039c6b390af1bd5425619082e7004a425426b908301aa085471050b1861a42ae0319099a15602fa83bc78f054505ee86e80b505f236e46eb808b061605ec0f682150422081c7108d211ace420c03080e7017e1d7439a878f20de42746d14a17942e1e2a0bdd0b102da437484c8d67216634fc8738ca100be02d46eb82f91b720c2c0bd872d0ed21e2c84e8da30702348483b90e983ee05520bdd0b102da437405a8dd721ce3284071805f2132359c17c8db906160ba436887410f3e01c40bd8337006a0f5467c83d3031a43861928386a163437405a8dd721ce3284071805f2132359c17c8db90616425485883d3048e0c940ed8da319f2427401a878b0e5a1d040388deb02e20ddc69050b1a13242c2859c1d7218105ee02f816d02f601c401a8cf8a13342648738ca0a13343841928da321ba02d46eb82f91b72096418590b32131439e1608deaa1cb0cdc81782a2a1c71fb43c550e184321be41e990df872a0fba86ed0d90169436e3f78776a1b31bec86bc303060e0c848695095816a1bec06290950606435618390d384c60b9a84ac0b5018603141e98dd707aa031c17486f90dee028407780ed0956359c1f78ca11c3642541ba805f011a368c1869088a02712c437b903b0982384c702806509b60fcc23790cf1c4213bc2e885d3202543463f687b8a19f136c03281fb017e1d7439a87bd08a543360d690cb817e43263bb90c78fde1d6a05ac0b51bd543163bf822ca15742ac3b0507f8df241fa861c0bf21161dfa860c6f703794296368806900d60e1a05ad0a5215e02d46eb50b58e5a1d0403850af840e0f7c1e940b5a12e36e405a82eb1b020bb466780510616429437b8d67212a0b0465090b5038602a406181bd06ee0dd469f8d211b4603ec12c90aea16b017c07390950616022c85a8215042208347108d211a7e420c0b990bf81f642f605f90bb8eba1cd485cc76d02ad42d6185808b07a60ddc1ba83d51a42368c0b990b4a16f083483950b581ce4254031822b0efe1e043c1872d0e6a1ce43ac87450f4a02fc03b85010679429606290971b7202d46eb82eb1b020bb4667805101520c946d1825906120ddc69082c1194242cc6b381d703b64292859c06305461e2c396874101c642548578173000a01c2857c06302e6055415190ad8ede1f943c850a59a7e03ec0fb806319f20b046508171006a038c851c15500e241b63b48a178fda1d02411c7ef0ecd02d683690a5104642bc05a9097215a36e2411c6f7104602d484b8db90d9e030c10a8211041a081c7108d211a7e03ec50b90a2a163359c1ef8deaa15b42b469050a5a0da429405a8d21215e0f4c1908db9215b42b483bc0f501f641da857c3951bd542b603083d306120c940ae8da30ee20964855c2a321531cf43c950a78bd21962852c6f70d9e0854108820d1c4234fc2c490a39c36428681d855ca13f1e4c05f873d0ec1426e37b9092a12f0c8417140b5816a426c69f40b5a12a359c0f680b501661bdc0de81d50386075c67c8ccf0076024c3a787310f4207b405d80b3212e0f4c1ea83371bad42560f686f703de07c484a40b9817602e484ec2590545425e0f686f701a6425c71085d1213634fc0e081091a4207c42ee8d66a13707dc84cd06d1a41425e37b81ff03f642566908d3f212704240e05091866e423e05f908d8f3e422e3f68758a1131bdc07583370f3e1cb43ac80bf09b2136c8404a179a7e359c843908301121bdc2c48a1713d20b540d687770e621d6c07480bea10f070c0e281c719f2333c842c04f0151420e37b84e709c64206709903b1c3541fe062907d87de0f4a83dc6e30e2d41e615a8632a0ef41cc69f50758dce1c5a839c6f7038141c637186eca0df0dd46f5506d86ee37aa835c3290d3a41a606883d2a0cf1bec832c6f90d69148e2db8522a0c708842eb506182ce0e1a04fc09f09a9417e37286450dd541760d181cca0b71b8c38c50598dc20d341b3505786a600ba82ac6db0e3a1bd2829c265005d414611383daa09f043c36c504d805200ac2fb504b86460b82291c23f013e079a1fbc58d0c02180c35c83f7008a18a412a8522a0930c7c17050478b66199c21e84ca8a4714742919045884200643d887ed0e55410e00e802b088d410619082e08aaf156c2ab8110a07f1c0c2d7824b0492081c1f4503d86c204140a3500b880e402a81dc4ed080e12ba81cc6e1073e0d9281bc17b0202051a81ad035206e18ec3238bb8a06f2f0431e8bb6a06b2ecc5d88641175d40ce0038001061a0a94818c339205f1e2c3f6879ea05b031c0688248a057019c078818b010940a63df90278fca1dba812c0cd005d099613282670db1408e27784aea04313dc06a501f8b5e134280ec4d90a29406e07882050302092280cc0f100ce06642448084a02f063c2c047d18fda1f4280ac17b02020522128c5af09a9092e12880c30495404e22990118a22403e3dc900d8fda1f1a805c4ed094d402664a858919310a2614e8289005d401e36786c9200b16dc385500389221632800c4910cb93ffe2d7870a9ffb0ad41c34ffb8922164a295c5290a5600ba7fcc6ef0d760d627fbc33105e53fd6283850d1755) (ReplayFast.packedGroup 6 0x2bda4e6c6f718122be40d189cca27f01a437e9135010a06040be81e4a26b1bf4895c047009207a2894ca3722661b3431c8211213605ec24c83110df61be437b912921b2425c87f9135196e36bc06e84e90d621a946048af922560ddc89f514f80661cf403a82a50e82005c39687b908a944d6108909b146e05ec24c80eb2269453627284e91c0d452e3e1873f817e1cfc3b1473d8f161e4c396873d0e821f048815149855236cc3c781fb228f1cd48a2c75d017d450e07583110dee43fc6948daf18fa13a43528c0915f2069c89ec0bf0eb21d7439687350e821ef4881d10300e944a651b8211213605ec24c9129226a44f28a0c7eb0f7944fe1908da8a257084484d83d307aa0cf43cf872d0eb21e2c05f82a9225544f61bb82c51b5244ee19082f905c544e61bb82c4a26f1e4c3ec87c0a26b44cc36686390df61be43589130a267018c0328d96a263022c18886f709be1a946258c0915f20b4c19c879f0e5a1d643c580bf0e7244ae0d38d26a25303ac24c50fd854a43c612982e694530ddc6f1473984b20a9224cca3702f6361c031831b221e126487e80d70e7201a4108909b225234b46d382591452011c0748d4d0302021423690f11b9e444c15287930e7a1f0489584571b8d44ae6c391130dee1b3481d8dcb0c6619542c48c06a1e3084418d90f10f821cf43c9911ca1e3443c03190f109e613bc6e38dcb0c4a0fe422a51178ab6371c671c625222d28a61bb82ca8e7343f406b80b3093205ec51b8d870636018c685912b2252369c12c8a29190203846a690b31a5a0a8c07d87910e721dbc0aa816d02e236f467183df225f076c1234a29946e05ec24c912b225236f46c38da704b2443c18d80630df61be436682c10d5a18cc6e983010c320a943c787350fc61a845148689225b0b4c57c512ba1fa081c891c0e91a99447e3688386a22f0fe422c50fd82f6443c51b8d870636018c87e80cf03da08346968089017e1d7439a878f1ba61864152825304b244561738da6a1fb126451b8d8702f6448c8948da72256034c88a90fd223d445612c831b00c6445484d8d2d221e0c6c031878f0e6a1d7405f911703f635348788dcea25728dc6c3817b093244a46d382592246443c18d80630dee1b4436683d3072a429483e83870546035484d878f1a5a1cd43ae80bf03f6373c27984ef0c72371c6e586250caa2bdc0d38c06a2530c8417182f907a6449e1ca82c4a24b189422a51238112022c6968da720e60c84890c02905cd447e887831b00c602fc3ae87350f1e447603182a3213a094c6d3911b86420b9a87ed11721fa44668598d4ca22f07bc0f88d2d2136342a88ac2a5222718646e94499946e12640bd510f8dee13942748cbf9b9640ec6e344999b0e436484b8da704b20c6c03182a30f1e1cd43ae8cbb010e037c26f80bf03da32fc84d8d2d03f607bc6e78d4d00c6021c26f831b0f1e1cd43ae80df017e07b43c687310f8a43c427784f31b96371c32a84b507f21262878c6f71a0317742e84cbf83da1b441c38d0b07320e540f881ff07a635346e780c50bba093a51bc17b064a340486c90f1221e07b41e98395056a36f465f82ed0df61be435886a5145f28a451b8a2ea21f05ec8788d0121b2425c1929113040e42bc1e983811b7a32fc1ea84df221d28de33f8a36a2270c9437c837507de0f4c1c082151b7a0c5c0458cbf05da03746f18d0d09d60184888c0bf0eb21cb43cf90f2a21f022c17680dd0015443681d8e0aa1e3340486c909721e1442e07a80fb216e34a2884c071000a0552880c0eb09be442219dc33b017d43d63a78d518fde1e82680cd0105763404192906f02f643d40f682150422083410382bd1a1a35446de50bba17602fa6a8d0ff1aa143de3f5876c96832d3c5a3867f168142ee3b687eb0eb9354664280610622038c6a88d2f21ee05cc07d90baa1eb0c9483e8d0120de01ac0bd86f907a603541ea83ef070242cc87a82e92201442605f86a506771d8419d87a78e7a1e9a880c4d70df61be437b9101016602ec87d90fd066e1e7c39687e1220e13cc27786b1221207dc68b86a50caa2bfc0d38c0ea21334dc69a86a50caa1a2430b8d3ca20f441469c81ff19f544160fb81fb1a3144068808dbca207002422a5101a1fe135c075800b86221bdc19b90910f3e002c03080650e5a341c68a879720760b6432a8d16a1ff02240458d28a1eb098402886fb0da21b3c36686c5015a43e41b38111053e4094217860a9a030c94837806b02f61be468083d307aa0dd41c0907d07de035485990f51b5234346de8d2f062e07dc04484d700c203ac84850fd9a5a07dc68550fb9a5207dc68350f59b7a43d46ba50f983b6421287ac2eb1b51350e3f687689a030c94837817b03da0854108820d040e43c4045831721ea35cc6808d251a8635ec07384eb217e05cc6ba82bf18e943d60bd832520de43c418b808b040e084410a81ed21ea35346858dcf09d643e487d8c80a17f018485f50fb857e36f287cc061006e03840b9908b80e202fc8458740a1eb05ec192906f21e2084410a81ed05d60dd40758317011643d43cf872d0eb243de6868de300c213ac05f50f5862e43ce3528338a1e30dd46d450958d4636da3bdc7e50ef541f637c80c301de41f2837c26905cd05ee83780b582f636046d1825500c602d417486fb212a02cc05d81ed1bae)) (q (ReplayFast.packedGroup 6 0x1f8c513828b0d4a2be454889cd86860d623f1c6f7207645244b680eb06221f8c3518af705a636da3f1c39900c6314c4658967225a1a0463e8daf1a0e36dc8be817108f2352466f914f040e42bc1ef8cb7018a44ba396c731065e187424c8a3702f61bec37c86cd0d5a18cc3968d791afe25b43518619060235bc8968a268e5b1b3436286fb0c1a0b1c1cc87e30e5a25b418089cd0d4619c46db82eb144d273651782eb05e236bc65b8db70c4a03b40238c3b015a17fc2608dac92db1bdc19082e7005a12bc0688735872a0f4a396c25500c60c4437d88d31c321cd41528a270d461e2c180872d06421e7c89c833901ce35723f1c0670dee40ec70c87350d4618645178c3b21b217fc07680471bfe1214042473585d20bac84b8db08e6318740bd8499146e1cc48b98d048e6328dc24c832f02f61bdc36687e3207618e439886fb0df21ab44b64731946e1b3437b817b09320cbc4e6861d0e6a01843f1903b0c72022c1888259213a1e34398879905b21bec37c86ad230e45c41988e0f0c4a312a3f1c6fb0df21b346cc86ad0c6645c470c473582f6333439a8db11b320c84173913907a6094c6ae81ed042a08340738e151a6e13ac04490b08e6b01840bd83110dee1b3481d8639176e034c19084af1b0636bc01584e90c4a42dc59f88c9055243ec3c787350eba1f8c05f83350d112ede37b903b0d9e2edc1e94ccd8dee345c683832105ce0f4c01680d1095d273630e8a3713992ede10a855c939b0e5488f496d8dee36646cf903b0d46365c30b8c4a8667039c0718c70865f126451b817b12da45ac4e68655176e039c19783df22fd0cbe5db896d139a09640bd865500c6023424c83110df61be484e878d0e621e6416c832f06661ab45a34bb782f6273432a917922d625b4272808d09320c4451b8bb703da07c40fb918505da45fc1ef86fb0df21b343568633230e0cc46258619199a42cc69e5187967e2d0433c8b4aa30b0964031918385b246063cc87310f1a42728bfc6fb0df21b34356863322e2358a5dbc259216127368bc916b12da018c0bd84e5011a126418889cd212e03ac5db8d4903e202fc3ae87350f1e45f463e82c11b6e35bc30c8255054945f603181f1017e1d7439a878f0eb21cb43a0817300e2001c6db861905492ede0bd84990c3a0234272896d22d645e44e680eb176e425c8858063062228dc37d86f90d9a081c85783df018a0e64123917d2166075465b8cdf05e235bc16086ad0c6636dc63e86a30c3205c44b3517d811a43ec8bdc0bf0eba1cd43b6815c976f425c8bd81f121f62edc6a4517b80c60c4484a908e976f425c10690730206337c86081c300c60c448598cb70076024c3a6874f0e5a1cc43c587a105520ce43388679146527368bc916b12da018c0bd84e5011a187424c83110df60ba486c89cd06020b046db8c7d0d46038c84781ed03e243ec8598d48939b43648bc896d02f61394046861d093228dc37d86f90dee1b3419082e7227200a412990b722f642c40738d230d5a18cc6b186a30c3230244e68c4b0922029c5db517b83e207dc691517992da05ec272808d0c3a126451b91791a0e0c8417391390052094c67e90b701ce33ec0f790b0a2f319548b951778f3245d66a88338a2e71bec37c86cd0d5a18cc68e91718d461864625516b946e187488f4caf85d632ba815c049205525b651b896d1b1545a601a807092db05ec51b8499077625b46a383df0df61be436686ad0c66367c35183db168125b60bd8a37093218748b48d830caa341403084e5011a0c4437d86f901ce07c43568d9f0d46423c1758d6b05820e6463c817312d945a6682806109ca0234188832105c60b9c1748029216e349c0fb91391a8e039c84786a31b3d44e636890af070d187651b91390c39234e6cc86251c0d18764698a370c3a45a48b58d98a2df1fbc3a7508fa11e0ce28b5ca3702f61bdc81d8d970c2e367a8b4c17b11a6187437b861922d240ec70c516982f6452631286191c1d44a637b8d271a6e189481d8d348c3b084484d88d3146e05ec30e8d270c3234f230ec17b2252234c51b83bb22d619548b48d9b0ab6365c310861d0caa45228b5c17b2252195446983bb0c46187c8b59149a292162c38c86c307622c0a8a4c6fb0df21bdc8a4516d998a156c664516b91a605ec894865522d31bec37c86f70b12452660986790d5a303a894c211213643fc469817b09320c4451b86f71b0634a403186251b5e40ec2ad80eb1b6236cc27281fb0b1202fc3ad875d0e621cd43e2878f05461bdc3128daf207636c427286fb0df2005c24e86710cfe1ac460b48d38422426c0bd8499062228dc37b91292076156c46991391b0636cc6948db109d6023407580630ab645228b3c0bf0eba1cd43c782a8a2730c8417182e704fe44e2469c211225205ec24c8a3711a54596045806304b21ce416c878d22c71fbc3cc48d38d4a234a8afc24107dd234e2ad909b0622457c27286550d121f8c39a878f11a6366c8b0c0630e71234e37d86f90d5a1bdc4698c0f0e721624693515f8116156c37b903b21360c4469b8d991c2a018c39c84eb03f61e3c39a875d22bb03ac05f512da25a312a8adc673181945666cc8c950e72038c8184a27944e28b43398a2ea2af07bc0e380bf012a1d643f6874ca2ab014c056515381ba0bc419c5151808e02a257bcafd0ce6) (q (ReplayFast.packedGroup 6 0xa84090848f872a0fa2090cd2700c634b439a8d31061e0b4437b86fb10a217046918b2515b627b442986851a5e1e4c3c7838f07321f643f58a41122e1cec3cd82db1a520b9c016825304c60c1c077824703b6029c66984ad158e048408a8d37091e0062592c7351a4e34b469882d101d6018c1878b25077e0ef434287930f161f643f687610f3e0ce434f8ca911ae02fa654c4d70d32137c69f468580c61a12592c063066e1e8c3f5878f0d0b427415190f11a51170639a8af11a4e018c6968d31061e0b4437b81f307ae039c4358b2516960cdc84887a309ae17043f58d390f1e156c154917d0d0a34fa428c73515e221441028d2295e31b441c5485183da349c0318d2d0e6a34c418782d10dee1b441eb80e710d62c945a59091071617041098d388e6b0b448c7832f20ce34b48b58d2700c60c3439a83d320d6034410386150d32348c154869f01ce40c239ac2d120ce34b48b58d27061a018c85890d9065e463c37c83d50e6a429483e83ef040e03542788d37011a03ac8c283371a521e8c17387eb04a641da39acd27061a018c8c786f70e6a42bc06881ed042a348c8be8d3901ce40ec69b808d09c64242168c2d10d8a1b4436686fb2332214484d919f19520e2c1c782bb148235cc306827915e132a68cf8ca9072a2aa2654c6f90df60cc435a8afe90a334bc69682d1233234c458182e90dee1be48d280c5019e034c4288d2505d60bc46948ca905ca0c8c00f8d3f01521c4c69c85d123022bfc1988aa904820fb28c0c6f90df61ac2428c2d123320ba415d87671a4e34c4696830f10a621448c08d28a34b0c3c168885310a20ba41718d2905d6349415d8d27230309648c082dca3471a7c34a519985d2425c8c790671a5234bc1cc90af06ee466448b8d2319f605cc636519d9bb20aec6bb82eb1b812cde6f884e51bf11d9e13182e486970b941718029019e41ca1a4c25305c90b46368834b07760b441dc834906861d9c84d919d077e468c3688b37072a0e1259bc6c50da229341c783648ecf0ba437b86f90df634a417282e3005a09a40698309064612bc6938d2d1a7e34dc03182a3011a13943c987d90ec21ac407586a5017e0f1462c42d185a21d9c8d283bf166e34bc8cc82bb18da349c69e8d2d00be038c84e878b0fda1e7c353833c966f349469786c50d9a1bec3068395071e293413c8b36a34b34bc37c86fb072a34b45a583310d6a31623b3d09b07761b448ce83bf0ece468e8cf91a185760e2a8cfd09b0da20e123b3d09b0da20e1484d876723392cfe10190b28ecf1b1436886cd0df60e2c1ca839b056a2d243068b3f0dc61d9c59b519d8d8a1b4436686fb070a0e2c1cd82bb056a316c3068c4f0dca310c3b3c63d0dd90d2e1da83b706960d0c1688766a337456451b5191a1f20fba3b3c7672322419c6368d2f23330b0469682eb1a4946461748d311912426c687919b198203b48a8919503ae33a46a9816f2136343c076915103ae354c0f8919519d201840aa87690ede1fb43f287650f22466484e80411b1e0af46bb47678dee4644698909b1a1e46746a98203038242cc0818cc119d203640b88766a33b426c68780e102e61d9a84dc20b21351d9e8cb805f05d201c43a187ef0ece4664660919b85da37028ccc6f7232a33a409381c3037a06fc061801d0151465637b9194a32f1bdc0198035198233a48cac10303b206fa8c8c05f0116463c833919107a607b41088215040e33ec69c8d2301c205cc0aa876f0fca1d7c8c9c4dd017d46461ca8d2ea31f0ca41975067841a426c368832f06521cd48338386a1f303bc87c518d82e605c466b90b31949462e69486551a6d41fe06180f120fd40268048c6ca3131be437d84f722fd45ce07d8498a163425c858916b065e0ca436886f90df60e1c10883d307aa45cc27a917f8d6a1a628b9d17901d645ca8bec6cd22f718d434e517986160c346c15173a2660cdc3d187eb0f1e45cc84e8d8aa2e744cc6c18daf0552186c6db517189ee17428b5c32f0652419e15a90670d29442e0308db3221607fc0ae516987f200628acc2b520d542c684b90b1065e0ca485783770e6a03440f6820d042a1a7434c90ff0d3e0ad437b86cd1a0a360c6a38d9b0c6a018418580e72076423c2718d98a29f139c271861ca25f03b48a8512d820642da842c0c3210942c6896832f212e03ac194830d0542018c366873501a2085434e86990d3e083431a90ff08a242c4847911f09c636ca858c329061a018c12c90b109ae1a7434c86150d3e40c439c512d865e0ca40f68734995f1fb43cb4bb7976e32bc65b511f8dee36c481d8daea1f70c8417382532161383e1ea833c8557096431282aa9aff1fac3c74ccd82e20552625c0e301ba31825dbc2f105da35ba517c781144f1fac3a2496d8dee325481d8c908fc7018c8b4473182e608aa396c6f709ca13a430ecd992076365a24cc06122f50cbe51b817b0dee1b3424c83110c3a0cbc3968d991a0a03ac81d80610c72365c274911f12da360c04587311a8e42bc06984af005642dc69381f701f645ea398c08b09d2018418886fb0df207c43568d9f0d46185c896908e8e5b187451b86d1070e018c398832f0c3a05ec24c8311146e1bec37c86cd07321cb416086ad0c661f8c68b8c951c321a8c30c896702e6357485783211b6244b48ac47e3858209cc37b903b2292) (ReplayFast.packedGroup 6 0x8546a9476fa1e2474c3b791d4a3bb11ac2368074a3b718646fb51d590a203ec0f6805f23b2475415151d9861a37023b7d1d3167e054c06791390ede0c346a651d58f261f643b8815ca1e3054c36883bb07151dbe07d81ed00be05743b787e50f2243c28e9cb3f02a6033c3688d4722720e2a8e8c05f23a1473618c90a2878f0ebc1e351a9944e1e8a861c1c321852146067825304b221428c6c5511bdd4296070807780be01da59fc17301c2054c1e581ed00be42948d48d27011246343b4876f0fda1f943a0875f167e02fc8e68d6b23a300dc03851cd81c2030c02f8071006200cc65980a91b0e0be48bc4b3f8da2453c59f51cb82e6038418690a2a377185434e51b38d3a375a852d0a52353017c0b981ed235246343b487ed0e8205cc07081ed019e017c8518071061a0c4c01b90d2a35305cc07083cb03da428c85cc30d1a59429637e82190796079c0e1817301c2054c0f680d100be1bdc693808901f646343b4876d0fda1fac3a08779035a42946cc903b095613046cb8d9308ee00e403950a58da2162459fcd9b042a0e2a1e5c1ed01a2033c37b820d041e080c8dd83cb214a363c6cd8d47239a360c1a582e705d200a401681bf095e070c6cc808d167e0f5c6c34b3f82e6472c59f822b22021e0c8d487e519ba1d4c8ca809319654296107909b20de46cc85c84dd214942e637b86cf01160234850d0a11b61429683783cb0406083c106909b03da017c8528dab1a9203840b991d3017e1d748e887eb000a42e28e9d06f01a2033c367831d23a636e28e8c3cb040641bc6a4817301c242d2852c3cb0406083484d81ed00be1bdc07291d5214a05cc6a991d119ae0c540198103017e06fc3ac81c30fda1d3404982ed1a99475607283cb041a07b402f91d5000a465c0aa83152175422e02f908aa3af0c541858dc0a3ab083c106909b03da0344067805f0d9e039485a80bf062a0c5c6fc91d38d3a18bc2ae50b580be42d28e8ccab232a335a8d9d06f0796080c107820d03da017c6f98d5f1b660384045831523a202fc3ac875d0fda1fac3bf876d23660f5c6e751d1841e1bdc8e88e152076136c70551d181a2033c27084e51c1638848e7c62f0d3947368dd91cb229e0f2c1018d4702e608346c78b3f03da017c04583152115472e01980351966465466e51c980be00e423f8072a29f1bdc8a751c7863a36e28e2c3d7067935be8378da9057635ba8e1cd81057637aa881c47308a90f2e84d820f1a3246d41068d0f237634148378d07062a080c67e80e103da017c04580bf0ebe1f943d5875d0fd61ef43ac87ed0e82440c690871307960f5c685510381a2033c02f869d0c5e185468a8d1d08f2440a8e0c5d50a2d43c6067909d054643c46a450a380be44243ec87930546004c00390a2a37f43c46d9510980be1d243b89108a37b13ac84151bba136083436882a1071546e66ae903b1ab546de02f817302b546ce0f6805f0dee05cc0aa822b01ea46ca85ad0b50eb146d637b84e309ce345c81d8d14a367070c0df51b1a1ee1de2863c019017e431c397479d8fb21e72869cd7321a6369a8d7cd3f075e36e28d6c4af1b951eb60fc80890f591ed63f587b4a357098c18147c38f5e1f0a3d6c3c703561eb43ec877ca1930ebc05f90c90355403605f8517201a1d6259fc0e101b2351c59f8cb2a35303e407b8d27213634128d3cda7075e3702852c171214946960b88ce6a333289c3a8518d81f605528c2c3af05ad2ebe5ff8491175d460e04582d6a2eb2b1c05f516b8d1e46028b2c3bf07b1440602f80e103e2430e115815521ee1e02668c6f7037a1bf4839810303d6023c84d918d19a242960ba8cfca0ef1f3c3d787568eab1e743ec87548e7f1cfc3e7506f84d20c7c1734d0d88e634ca669d0c3045d2b1e3f2875e9467147429d49ed8ec202fa39acd312136343a2e0cd0d213634ba168c34306b5048637b82d10e6a048484d85c11b82343c03089ed1aa6039c0f88a33019e03441078df3158e36ac173906f005a363c257830d1be20234271908f0d3e1a644fa4ac781ce022c1858ac71bf21a6434e869f0c2a423c8b284e71b1e18bc6f74ac789d641da519d09b0b82343c4f68d5303e201846e086fd0dee07040de80290056040c0f58ac71b5628cc6698df920ee135c27284af1be141de185808b01ce4442669c6cf164a13dc654c4f50ab92c9637c86fb22fd28ce6e08dab0616022c07386f701a612bc6f88a33064e363c8b282590c2a0b6434987990d3e45d2519cdc11b560c2c04580e7146637e2563d09b1a1e07c407380610dee0d2c17380a701a60c2419184ab1bf237c40468a3389ca44424f6c5c11b821bdc10181c1037a42cc014810303863304674808701ba00ec049874f0e9a1fbc3f687a10f2e27b4173830906460ce44fac6a51bf127b666080871b8236ac18582d904b2095c6c78d7705763762428c2e71b55170684d86d10df60e2c1c282b120de0aec1ca83010d0904860908d2d0e6a34c418782d10da20ac4693838300c60e541c785c1059e0c8c69f8d2d061e27b44288b4b078a21ac88049ed9a7e34b437c86fb0d62245e3528afe90a30efc54c879b86860ee2342c9ed14660efc4fa45c180c634a487f82592305048639a82d10b82048469345c19a621be483785c113da28cc1df848f13e9170637d8301057634ba090c7350df2)))) (q (q (ReplayFast.packedGroup 6 0x420c05f87590fda1e7c8e1870d85d60cda12fc15320de28dc1d8867d079643fc0f680d100be1bdc5a3825f1a7e359c8d782050412348471080fb210602fc3ad875d0fde1fac3bb87bd0362162470d903b095e384c1f8840108a611cc702425f80be0f2c0a9867d146e41bc1d88b4721fe07b406886f704be1c3432a8b4f017e1d743f587bd10a2367c69b903b095e34d4686c3f1080234342294851969e034402f86f70e2619fc42882091aba40ec2578d5b07e2100422a84731aad2146068805f0dee385481d84af1c160fc42008850969f1bdc87884eb169d367e1d783cb02a641bc87f81ed00be02fc3af87e50f560f32386d0ff03da1bdc3678d491a52137c1028209017e36cc3af87e50faa1c34850425fa1fe07b4090825f1a92137c1028b4ba2e6341a12fc1ed0dee0ebc581870f0e26097c5a587990fde1d6c05f90f1169f13a4104910296971be437d82db06621ab457f425f8dee2b6c272858b017e1d6c3f7879905ba097612f825d0d852d1e83790ff13eb474c6a98d311be6081468780fb03da421c24c467d82a603440678d9f0d3228dc5a3867d07ae27d233ecd9f02a603440678699146e1be410c83ed168e2d3c83783b1079643fc0f6805f21120f2c0a9906f21fe07b402f90910cea19f45a54b4f81a2033c34c89f506620344067869902a641bc1e58b4f155246bc15a9186969f0cc406880cf0d32054c8378b4f155e19cc6dc82eb23852d3e06880cf0d320f2c0a9906f235e0b4c84a4b478df208640a980d1019e367c34c8a3707da41bc1e586f7236a46745a78b2715562d1c1698db91a5236ac38981a9034636cc1098d07220305cc880519da0de0f5c8ce8daaa36b054c83780d1019e367c34c8a3707621be410c83ed079607b402f91b521fe0cec5a78aab168e1a048d78df8a36b0f5c6fc84df0796054c83790ff03da017c8474d9f8df21bec6cf86aca29b453470984e11c35453e3ac80bea21b001c03a4d9f82a6034406782b50d392cfe1eb83af13c50ec68eb830f1b55054e0a98205221a351c07083cb1a4e022459f81ed00be477c6cd914f017e1d643f687c701a2033c1d886990d3e367c2ea84810a2d443659f80d1019e0ec434e861502a608148ef83cb00be443469c8d5f011203848da80d1019e1a7437b86cd0c6a40ec26c8e14a36b07b405f875d0fd61e3c06783fd0e7246fa886cb3f01a2033c1d8869d0c2a054c10283cb03da017c37b910d1a46038426e91b505ce00b412984af07fa023469b51b5a1fe34a4892c25907f9443659f80d1019e0ec434e861502a608140f6805f0dee0224886876f01ca0ff427184e723711dbe067825304b21dba886c089167e034406783b10d3a18540f6805f0d9a038431a8451221a094c12c82e7223e138c8b3510d89ba0ff2846c0bf07ae423419e50878dee138c2738df1207637ba59fc15304222cfc18c91d8967f054c1088d8f061e361a1d8c15304220ec41fdc3fb06360c746c743fb9b460c646fc43b181ca054c102821123be0f2c0f680cf00be0ec46d18d3f1ace37e47109083011202fc3ac87ed0e821e1c1fd8db905ce0b8c129826305d2360401b83fd00ea09ec31f8e2487f70f2c69f808903da017c84180bf0eb61fbc3cc877701a2030c37b83af04b20b5c1749087035606bc00a85891c3640ec2578e130802381423990ce876303940a9821123be0f2c37b83b11b3637cc69c83fb1b660ebc59f84e509d2440e8868e14967f0fec6d98259079634e404481ed01a2017c37b80bf0eb61d743f787eb0f321ef416e86551c2a40ec2578e0b07e210043128851a20638021fdc3cb1a7202240f680d1019e032402f86f705ce00b41298263095e35ec70a803709ca0ff405f86150c4a1d6470587ed15d90ec60728153040a08440f6805f0dee1be427583ed07622cfc04480bf0eba1fac3de83fb10a2351c6c78d991b0e1c4c8da4851a24a1be4108820507da033c37b825304aa214417390d30e2635246d891b587ae1624595512589d607b402f808921312cfe37c8153042208141f684eb079607b40678d271a62348c6968d290e260f5c173887304a62cfa1d8c6f902a6084410283ed09d60f2c0f6808b0762349c6988d231a5a09641eb8b3e95db1d048ee470d8e2616242e343fb81a2033c02f86f7091a12bc01683f108020b9c6d68d8307f6447a1d8c0e507610fee31291028763034437b81530422081427581ed00be022405f875b0fde1f143af87e50f560ec425783f120761d743f587bd07f6351c6ad847722490fee8ef8153040a1be437e85e30dee034410884eb03da017c04480bf0eb61fbc3e2875f0fca1eac1d884ab096240ec3ac87ed0f8e0fec38983af0baa2bb21fdcdef0baa11dc28843b1811213ac0f686f7213e37c42c4865515b6304c24e83b10e1a0fea84fc713075e0f3268ec65515b5054e8ef8153079607b402f8cfb1a0a346404491d5236a427c690831b1a3a0ff40718d0aa13f054c1e58cfb23be346406880cf1a0a46d48ea808903da017c34e861501ca0ff41868d0a87fb427c15243fb87f60ff436151df842608545784d1d8c3234728eac0cf04a609641738d06a1e31bdc27284e923712cfe18d805f01c602fc3ac875d0fda1fac3cf878f067a0a9434f86710c2a461a3b7c2e71a91054e59f81530796033c878876f1a6244e469151d38412) (q (ReplayFast.packedGroup 6 0x2bb44694e018b1203940d28e1b237a07ec044805f09f211447008db1062e02fc3ae87eb0f1e427c84390eb1b320dd46f050eb80be427284fc5892133386c37c86fb075e1c4c3558b070d42386283ec1fb062e427a700c1a50b12386c8de81fb0112017c83782e71b32094c18d9098834b1bdc83e81a5207613c425584af1c1612c41f884011c0200e4239808900be039426d90eb06120ca46f981f91b3d43ae26d80e50d321a7434f86150a26403c6bd41a5a0fa3854044805f01ca13640d28309064e0ca41918d9b1be636cc0fc90ea834b0694592502f867a40bc84e41a989b2017c1fc81a89af7017c0d4c47708a9069683e8e15018e13d470583f908ee46d46f981a51b6606a4514ca2922091cae84e878b0e7a0b6e3f686150f3e46b434a41a988ee41f470a83f909b203940d4808900be35ec22a86150d2a1a7c39584d9017e1d643ad87ed0fde1f1c3cc82da9af7385426c80e50112017c3de87eb0eba02fc395c30b1b9d0696072808900be41bc1738d9b04a6098c6bd803700ea1d043f6872b003206948e151b5a0fa13d4705847707f2031c26c80e50352022402f81f9236a36cc18a80bf0eb21d6c3ae87ed0fde1fac3e387990f7a115430a86950d3e0b6e28984b1092212cc25a82db1c0233248eac2e922a946d602f906f05ce366c13183191ade35ea892c0e301b232ea867c0e309ce186c1e4507da0fa0ca418480d30b121bdc86790871be212bc1f8918aa19f41f4193830901a616240fd80890dee433c8da903b095612bc25883f10802449430a86930d3e07ec044805f01ca13748c580bf1bfa1d6423e87ed23a71f1c28951bf88e6097a892c1fb0112017c07284dd231644946cb51b580be3664072916989ba43aa867d07d064616240fd90cea0fb2c9483e85890d9e13d427891bf0ab944366638303167f0bb459f507d835241f418a91d50b1207ec044805f01ca137405f875d0fd61ef43c7910d0d3a18548b48e07239e1ce46cc516989ba445602f847708ad4436044858901ca07ec02f84dd017e1d743f587bd0eb61fbc3cc87770eb21fb43e38741018e13d47038477221a0b5c88a81ab002a114a886c05f221944560e186fd0df60ba488a80a9015e014c265511589ba1bf437d84d1198e024456685bb0a2141f62c481fb011241f48dc90cfa22a447a83ecdb109ba41bc173918704a646d20d4c1a7034606a483e90cf23a60ca48b48df2a3a7346400591691be60f4c1ea91011abe42bc6f151ad8d3e0cf2867d1ad01121bdc8e984f1095e0fc48ec83090652433c84351d9a3a647562788b24a3a746b42c4907d0352068c00590951be20ca41e983d5220235748578de0a0fb06a40d3907d22d228a46f951c3811213648e18db3062643aa8e1c4d9011243ec6e7516981120ebc6d9906f064646e41738d9b1c2a094c13183191af600dc02f80e509b20ff405f86150eb61a743f784f50e5e45a4705507d80d246b48e190870652002c1bb85890dfa1bdc37d91bf09e212ac25780d5080241f426a51c7870218d28e1c589235a1bdc8df84f1095e0fc48e183092315470e37d8589237e13c437c917ea37f37c41bb8de0a35b16240d38089075e46b4841906f06460b9c12991b523730c8c173802d0dee13c425751b580be381c6cc84f501ca137418c869d236718541fe51ad875e069c88ac4e70b12022437b9115230f017c6d8906f064603948c3511589e212bc01683f1222a462a8cec32305cd462e04490cf81ca11dc867511586120c3c88a518785ce11dc6cc8263063235e46b7c0bf006e35ba005c0e5001544f63b180bea1430ebc12ec65504b9425668c85891a2d4036428900ca1031bdc84050878dee37bc6f9903b0b1237c2841d11f0b1236ca806cdab062e37e26cfc0bf1adf1d643f6874100e9355e25884aa969f017c0b98156968f1004257425d84ba2c0a4fac121231634fa24ec6550939214618a91c68e1b00e423980748cfb175480643cb86ea378a0a9ca270f95002e0a983cb03da0344067805f001634b433e8dc1040e084410a8a371a9a342c6e7869d239e05cc07d86151ba6371c23c84e702ae40a422b467d8016034406786f90df619f4887917f1bad19f60a9906f0016369c18a83cb1a5a0ebc87f81ed01a2033c02f86f7017e1d6c3f787990cfa371c81d8dcb239e375c32a8b0315b6097616e870f0b16097224ac315075e005400b81b1092a0b7233ec3cb02a641bc87f800b1b4e0c540f6805f017e1d743f587bd01a21bdc6e984790cfa11541f883f9235919f606880cf0c2a185c8d9400b81a2033c37c86fb22fe002a1e4c47904bf017c89e400b8cfa0f2c0a9906f21fe28dc1d889f504be054c8378a37076219f41e590ff03da017c37c8b47079202fc005875d1a4635241f687eb075e2abc55487bd0caa21421e4c4e5169d002e104867d02a628dc83783b104be2d1c1e590ff03da017c05f87590fda1e7c00587131b66378c15d870d1af5002e1e5815320de43fc51b83b103da017c05f875f0fca1eac102825f0792002c68383af19f5002e1e5815320de43fc51b83b103da017c05f875f0fca1eac12f83c90eb21fb43cf8741040a19f45a386fb001636a46b782bb006e0c0419b8071176e05c487c8cde80170f2c0a9906f21fe07b41d7812105a6002a5a3c3cb02a641bc87f81ed00be359c6dc82091c42) (ReplayFast.packedGroup 6 0xfec05f87590eba1fb43f587410f7a1c346c983cd1b2d364e02f845308b211cc3128d9296971bdc00584ef0ba2174c257840107e212ac258848d223e36b4662847320210f2e0d283cb169615448a64b4ba10e0c740fc81a50112017c05f875d0fd61ef45a5906f1b62420c879c5511b5d2d2e84381a5169643f40d281f9011243cc885c5511b2d43ce18e805f017e0eec3689099079b1d743f5878f0eb21fb43cf831d00be371c1e6831d21e543f618e808903f2017c05f875d0fd61e3c3de84512142366446982a5002e1162850c08900be0aae05f875d0fd61ef4155509f80be38025a5c31d011207e402f80bf0eba1fac3de8db11b06427c6d7855b1695427e02f8ce2a10f06941e583bb0da236e470d906f210e453484cc55b0715421e6dc906f07760fec0fc808900be02fc3ae87eb0f7a420c709855b22e63482841c3f9198b11dc02f8452879707e4044800b0dee13dc2e885d3198a41bc19391cf0d3236bc841869f079636dc3dc84790fda1f1c28b4cc5a0fa33142a8908389b61364703507d861e0c646c34cc589ee07e4044805f017e1d743f587bd0f1e0f2c6628daf13b20c8c8dd4cc589ee07e4044855b169628a637c86fb064645fa4ecc05f1b2e36bc19190fc8797017c8c382ab87f211dc229425f8aa218d20d2c6f7034a0aac4ec903b1c16097c0728cc51be628a471083cb062e13a4044805f04b2380631283fc998b039404481f9075e3312583c6f90df61a943588b070cfe2bfa662c6f7207641f47108e0b09d20c5c02f80bf0eb21fb43ae87eb0f7a1d6c3f787990f8e33146bd86171c3d331618b86f707e2005c25682dd09623804339851284bf06941558e210dee276481d8e0b09d202246d9906f1b360c6c31280e5198a37cc0fc907d0dee40ec12f8e0aa0fb1bdc81d84771c15276607282ab1c2a276483e8df287970f2c6cd507d834a0cba662c00b00be41bc19090971b360b9c1e982e90636094c1ea82a30f161fb43cf83371b9d27660d282ab1c421394044805f03f20c7405f875b0fde1e644ec906f214236ca4ecc1a505563884272808903f2017c18e80bf0eb61fbc3cc8d9b13b236cc32a83af04b20b724ecc2ab1b36069471084e5011207e402f8dcf0b0f161c3518e1e93971fac3de8ce28b0f0c7405f875d0fd61e3c84783cd85d20b9412982a2855703944e581a50b0e0aac1e68df9062e46f40fd808900be02fc3ac875d0ec21fb43f587d90f8e1ef43f38a371b82421c30fc9d90d4a1a2c02f86f708ee445433885130962114c1f884ac879b07ec04483af01ca0c548de805f017e1d843ec87e70dee40ec37c86fb079a1c4c581907d0d1a1a7c30f43cda37a017c05f875f0fca1eac3ae87eb0f7a1d643f687c70dee40ec70989d907990aae07289cb034a331437b8587207638148de808903f637e418b805f017e1d743f5878f05560cbc6c74e05865e37ba662c1a50b0e272c0fd8089075e33143898b030dee40ec366863915fa19c48c08b06998b03946d183150dee40ec3668639237a017c05f87590eba1fb43f587c70f7a1bdc81d8e13237a33144ecc05f08ee2762662cafd0c3638924ecc6f70b76114c28883f1096212b24e5c6f70b0e40ec36789d9139641bc6d58aed870215724e5c1a513b237e42c391bd03f6022437b8aed1396034c1848321095e421c6c78dc10802189407191bf1bd9272e57681a513b237e42c380e513962746188831b1b0d272e37b82e7005a12b425882e305d240ec3668639237a07ec044805f017e1d643f6874d0f8e404c66284c1014e27442dd85150ce619e457b81a3139537e60bd8df895db27640d291bd03f6022402f8db91b0636ac18d80e5228e1db48858d0706ee36a24ecc587034a46f40fd808900be1bdc4ec80d3061212bc2008aed20de420c6d68da7007211cc0718d9e95db161c37b89d901a612bc016830915da0b9407281a50dee161c81d86cd0c7212bc20084ab237a07ec044805f017e1d643f687410e1a1c4c4e8c6fd0df21bec26a86b1014e27440d18b0315fa19c4583470d80be384c3868e0495db161c37b89d901a612bc1f883092316420a4ecc1a501ca27648378aed2105380637b903b0df21bec355861e95db41bc8de808903f6017c42880bf0eba1fac3de8db9222a185c6db49d9834a0eec1fd86f70b0e40ec3668639237a07ec044805f0df21bec05f87590fda1d3457687131c020b8c173802d095a27640d18b0315fa41f633886b1160d404e019809693b312c4174805f017e1d643f6874d0d9a18e437c86fb0132331405386b113a327644ea867113a133166598cc508ee189412f4e01834a46f404481fb07760fec02f80bf0eba1fac3de90831b06189488a4aed8112002c37b8db905c60b9c174802d04c612b46c084b1202600dc04b8cce8c47185c70c461f96061b3458386710c622bf22c3c1a50b12161c8de81fb0112017c0728aed061202fc3af87e50f56187c6d88623231e37c2311c58920fa386a30fd1bd011207ec072805f061202fc3b087d90fce386c37c86fb064241bc6f88d990d62372c38986a5160e1a341d686230c3e1b0a576c58901ca069470d91bd03f6022402f8e0115da36c418b80bf0eba1fac3c7909f213228dc6f8509f862e35e68758d9895db017c83782e71b320094016825304c60c6c6bc80bf006e1d641fe87ed0c2a))) (q (ReplayFast.packedGroup 6 0x1c4c33f8db3035213bc6d842dd85b613dc16e8d7b0702441216ec4f705b611443678aed09e2022402f82dd23ae02fc3ae87eb0f7a11dc02f91311b2637c216ec4f105b641bc23b918c85b711dc22881a50d9a1be437d82db0d6218e41e582dd03f237e439586a50e1a3702395c6f7182e303c33f8c088e1b017c6c38ded0c4a1cf216ec2db065e0b6c1e582dd059e022402f80bf08a21b3431c86f90df61ac423b872b0e1a366c6c78da309de0ebc6fe88d307991cae16783cb034a1c346c791891b451c36044805f017e1d6c3f787770eb21fb43a081a5034245ec03a8625000a37e48d781b087970fec4e880b485bb1bec06981a108ee0b6c16e82e305ce098c18382e9005a022402f80bf0eb21d743f687eb0e821f1c3de872b0e1a0f2c8418e1a8e1b11dc22886f7095a12c426085130d4a1c3216ec4510d9a18e437c86fb0d620b746dc472b9b0e434c6eb8255213d0b6e06984770016017c27b82db017607ec6bd8d9b1b9e0f4c1ea87450e5636ca3a2c0d305ce0b8c12982e921c90b6e16d82cf0e8a1ee68bc83131b0d1d1616d84f10112017c05f875d0fd61e3c8508d7885b7034c0058d6f07a60f5427884770112017c16d82e705c6098c174911d235a0c346cc8d6b006e01d43a087450fda1fac3dc87a303520cfc30a91a2a35b034c02f8dcb21a60fe401b80750e821fb43dc8452a23b034c23b800b07a60f5416d82e305d2017c05f875d0fd61e3c8488deda23a361a16dc05f1b4e360c18680bf22f60b6c3ac4d6f89e2034c23b808900be37b48d682e704c6462c6c78dc11aee0c346b7518b88ee022402f907d231537b627880c701a611dc044805f23ae02fc3ac86210fda18543e386950d3e144c89884b11be2370425a84b3211e33048ea8deca35b13c48c6c08900be369c6d5830f231744c405f51898dee0ebc3898ae081fb0ebc07e4d1d8dee382c6d98e2120760ebc68e8e14a30f109c2454ddf89ea377a24ec3f9093946060d8800500e903f656d8ae1017e195c388875b0fde1ddc07e81b09af707e40fd8df28c431d743f587bd0eb61fbc3bb81a91af618846f840ff8626427207ec0ff01fa1b0a8bec7ef0f89450e02f8477228543f687e8496a2071bdc26e84d9220545ee02f80bf0eb21fb43a08075000e0ff28a3c0530155450e228845308ae0fc41fc8b0311a6386a898c05f0eb61d743f787eb0eee1ef4229862183f20694044801507f206c41d79186834b0394310832f0349421e2a983868c4318840d284a58df21bec12ec32922fd069625281a504ba46326d6c6f90df636b262cc45122f92bde194917a8f2f02fc3ac875d0fda1fac3a087bd210e114a252c6f7034a002c31085d10ba60974044805f09b611dc252906f0f2e37e451b8dab1b820c5c35285170f961f3c3f587af0f7a1d8c22b80bf034e2c1a3cbc32718b1129623b84db0dee069400586210ba2174c12e808900be38146fc89d10f2e069c05f8dfd09491e5e22886cd0c721e5c57b4e0588ee136c02f8c5906120ca41918dab1b1e0964702845307e20fe45818df09c0b1ee43e087ed0fb21f1c3c98517054a1a7c30a869298b3136c34c869d0d3e2be630a8af896071bdc2574af789d22bdc57cc457201e145a252c4e908a21bdc3ac875d0fda1fac3e387bd0a22114c22b84b107e21294469462184ba069427984f71c0a09740d284f71bf213bc26b85b90112017c37c86fb15f20c5c3588b03146e37c46e086550d4a2bfc62c81a7017e1d743f587bd0352188438c4b03834a13dc37c86fb0d6209746fc8af9062e13bc27984d70112068402f86cd0c7244c432a8dfd017e069c1e68b030cf22bfa898c05f1b96234c8984dfd8eba1fac3de90829b270fe42294af9834a13dc12e8af920de28dc6d54af9834a13dc37c86fb0d6211dc12e8df909de13cc26b80d303421b3431c82dd05c60ba41e581a7079a1e5e3128b071b0d0f3657b8af887972744044805f214244446e542dd80be01bc6d38d830c4a450a12ec0e5034a0f2c18a83af04ba123427783cd228e0b741fbc6f90df6137c6d6908085bb1bdc0d284ef095e100481d8dfd001617442e983f1095612c424685b90112365c6c9866f04b200e402f847d00ea1d043a187450fda1fbc3f5878b0f2e1ecc3e582a505ba108c28c85eb0c760fda6c9c48d1b25451e26d83cc998b11f428843cd84ba1bdc0d284ef095e40ec1f883cb062a02240fc805f017e1d743f587bd198a188c2a98d1484bb069412e84db079a451a885c327239d0f3626c825d87960c540fc81a50112017c05f875b0fde1e641e6910b04ba451e2a88e06a2170f340d29147221645ce1939188a28f1544709510b834a0f2c18a808903f2017c05f875d0fd61e3c84e910aa23f017c8d9462383f202248b943cd87960c5404481f900be02fc3ad87ef0f320f3412e8477011207e402f80bf0eba1fac3de87590fda1d0487e86231af543f602f9087801201d212ec3af062a022412e4b4b80a202c21e6c1a50df21bec5a583cd1c3613dc6d6c32722fd2d2e1e58315011207e402f80bf0eba1fac3c783cd1b321ce430d8e18879b0f2c18a808903f2017c05f875d0fd61ef43ad87ef0f321ddc24a8cc4879707e40d28089079612341e68b4b2372136c6c9c4df21012d2e24684db223d0f3637b84ef095e10041f8903b0776017c5a5906f2372) (q (ReplayFast.packedGroup 6 0x97607180b50242017c05f875d0fd61e3c8b382a30ce2094c12e43c9855602d409083c920de27d484d8cdd15c221444fa86f70016070408180f5213611448a680b50242017c57c808d017e1d743f5876d15b6305c32a8af0982f017c6668cde95b72b6c6904af980be36c468b8af919e128a66e58da70caa375a1e4c2ab07f62bb422886cd0c72453405a86f90df634fc6968d371a4e18941e486b1079a1a941e28c528793189404680b51a5a038c1e48d3c85570aac6d682ab182e2bb45144c599a2a34746774a29a0fa02d469b8d351a4e154405a8a291a52023469680e300be1c348b48d388b0b16143614c17855636b41558ca92136341c66e86f700160704081907d18b20c8c60b8d991a2e33c468ec1712145341e05a800b0dee07f40f9870d1a0233f266ec00b01c2038c88c9124982f1384046907d0dee002c0e0810301ea426c02f80bf0eb21d743f687eb0e821db43c78c1721d634146668cdc982f1bdc00581c10206426c66f8d07182e360a654c2ab016a34dc6d680b51a5a1b446548cbf8aa60e2a654c0b51a4e0234187870d1a72433c69e43b1a3ae0ec46d34c1782e21f8a155c4f70556426c3678ca8855702d427b870d01ca13d426b805f1a5a34dc69a830f011a0aaa4fac0b513e9301e68391011a912be6045817121792bc66668cf895db426c5784ae183fa348468b8adb8caa341a18ec4ef016a34fc693862508a21b3431c831d01ca135c02f870d1a721c4c46880bf0eba1fac3de911493b3186c69e49d1806a05c403848d3a1a21d023a2c0b500161bdc69887451b551f1605a800b0dee34dc6d88745a2420702386c1fd0402346484d8d38816b039405a462180be40ba24ec3d7154512561cc838287ef443c6eb434989ae28a216dc6a3182d097617282e9211d06963198c0c816b1be437d80b509ae136c26f84d921020fdc25286b509b6440c368909909b2136c26f908109ae1a4c366863481fb1bdc65f40b581fa0cbc37c86fb01fa1ac405a81a50dee097416d906f0c420d24352861d15ba34741d790f2869303f416d906f201a022402f81a5016a1be437d86b104ba18840fc80bf0eb61fbc3e287990eee1d643f6874103421bdc24a42db84ba1be437d80fd0d6202d40d282db069207e40fb849d1af50d2607e83fb04ba1be437d86b1016a0694044805f0e1a37e46c786210d4a0b7430a908f07fa0ba41a4470d81fa0fec044805f017e1d643f6879f04ba1be437d86b1034a1bdc38686a5182e2b741df833c8e1b03f41fd81a5016a1be437d86b104ba0b6c2aa86231a41188637b8df91bde36ac352903b13a112568408db9235e12544698add0a0e125a30ec6f70d4a1c4c60b42db8d9a384c31c82dc84bb1be437d80fd0d6202d40d286f71b82371c6eb903b1b9615446e7871304ba07e4044805f063a02fc3b087d90fce1d7c3f287d50eb61fbc3e287590fda1d040d287130b8a1a34286850921f909766098671182d03f605a80fd04ba36b41ba8dde84bb0974252808900be13dc27a8d971c160c340fd90fb017e439c6d7425d9b8e13d425240fd816a0694044805f0dee097416d906f1b5a0ec427b84f109ea35ec7038e0b1bde03f46d742db816a0b6c0fc81f71af637bc24ec55b1a1d0b6e05a825d05b60694044805f0dee12746f78d8f207628a41868df11b5602fc12c875b223e1fbc34e86930eee1f14062869f211e0ba417682eb198235dc02880ad015212c40e1849b05a606ba24ec6f90df61ad4044805f016a097418780bf0eb61fbc3e287770eb21fb43a082db034a1bdc349849d075e234c0d88add002a004c283911f092e187224ec0b504ba0b6c34c83230e1a12046db42db8112017c06984f709ea35ec6cb8def063202fc3ae87eb0f1e0b6c30a86950d3e423c17482e3213a36ba16dcd9700be1ce44ec425d81121be437d8dc11b8e07e427a8a292216369c6c3907d04b2447c35a8692816b069437b86cd0df21bec228825d0d620b6c51b80b50c720b743958d870c4a456c60342db8df21bec12e86b105b611dc0d2800b00be1bdc310906f0e8a12740fc8d7b1bf2174435282dd0ba62be224ec25d0c4241bc80681a50df21bec358874505b611dc044805f0dee02fc3ac875b0fda1fbc3e387c515b637e46d586a5093a144c6ab8df095b70974310906f201a022402f80bf0eb61fbc3bb87590fda1f1c3a081a50df21bec358874505b611dc0058adb075e234a56dc6f71b721a9460b85170e26174c2e88db28c431be437d825d0d620b6c22881a50112017c36683fb0c72188405f81f91bf20b746e046218eba1fac3de914285bb1a94395425d85b61be437d825d05b636b400586f705ba07e46bd85d10ba6381216ec4770112017c16e91d70f2d0b7616e862120fa0c346c7462185b611dc044805f017e1c348dc832323761882386c08900be02fc3ae87eb0f1e1d643f687411b0601d400382a285bb37046d391b923150b6e0d286f70df21bec16d906f05ba28dc35887450e1a07e46bd8df91b5613bc35289d19be21954607470d834a0b6c83782dd146e1be437d86b10e8a403423b808900be1bdc05f87590eb61d743f687ef0fd61d043bb87bd0e1a234c1d78df90d4a305c607867f08ad234e0d2808900be46023a2c6f7234e375c56d8ae10ce62b72386c6f90df61ac437b8dab1b4e36e43528c17181e) (ReplayFast.packedGroup 6 0x127637e86fb0606079c24e83af0b0a17042c48d5f167e33222e0c6f7154627a41eb82ed1955161637b8d4d1976373c0e385891311127637b8da7196e35246d981c707ae16244c743b180161bdc63e8c8118e240241d7849c863b1bdc37d83b10b82360c1d7831d0c3e13dc2e885850e220c041608d8a8b0b361c6c186fd0df60c0c2688cb3096a0bb44f3431d8b82360c1d78d870762019c37b86f907da0c746a380ed008e0f5c55185890b0a366a2e0c3b10dee170430f873989ee340239ac4d922b91c4602380f100ce1bf436686f90df64544056823d0996021424286b50c6a1a4a30fc61f008e03c437e86fb0d9e0b0418080ad2032132a310c0f90355187e37e86fb0606134430f83af0c421bec18186f7197633242c489e9176e0b04367c6d10705188637b84b513ce2b0c17685891b9d187e37d83030dee1b446d38cb71b66162425a8a03176e0b041c145c18762019c83e86f70df20fb418e80ed008e06bc2c2c4f70ba20fee2b58567010906be076806303f202241e583af04b212943ad87ef0eee1e6416b82e922a20fec0e181af035603ec84a44a589b202fc075912287f7011c07686fd0df64544056913f0912132a1e5c6f90dfa178c37b8da71a9236cc1e3c3d70b121754591431d8df20fb437e86d10df613440f38cbf0df60c0c37e86f70df2178c1e383af063a16244c48ac315ae2a8c4f48091044632aa1e3c6f90dfa178c6d38cb71a9236cc25a83d70baa2c5a1d8d07d03f202240058c7918fa320403180eb09b20ebc12c80bf0eb61d7c3f787e50eee1e643d582d705d20bb41758c6118ea01441d890f901de319405480f9038606aa1d8c1f9001631c41eb83c6835316240d443ab80c6459a18eccc91abe071c25a898685571c441d5858484bb13d406a41a98dfa1be42f186f7075e462456b85d51acd055e31a869481fb011c80c40b985ae004c12c81b11b3216246cd40b58b1217542e1400b816a002c18e80fc816b03f483380fd00160e048378157220e45cc4fa400b81fa002c37b80b50352426c0e0802b095e034c27783d322720f5405c41a9855602d605a80fd065e03f4005909b06520f4c89c83d5017213dc25240b98dee002c0e080f52182070c84d8157017244040ff8d5e817333f40fa8d18816b055c05980bb01fa02d4005805f1a4e34b405c909706420b9c17483d304a643ba05cc0b51a6e055c05980bb01fa002c4fa8d2906520f4c1ea862101721a7c3c986990d2a1f6427a86150f8206a469a415781fa055c072825d063b1e2c51b425d82ae002c37b831d038200ac25780d309ae13c41e5825c863b055c155c0fd016a349c696830d05560cba0abc0e501fa055c837831d20ce02d4694830b1a590c7607e815700160c941ba83d300d6017c37b86f9063a43040e0912d01ea0fbc11f80d509ae0ec405f808b011a1f121d8c0fd06ea017c3ae87eb0eda0ec48d28154876303f41ba80b50b810c7607e815706ea02d4697415782ae337407180b51a59055e07e800b0dee055c18483d307aa0c7484d90c1038244e40e1802901ea0b9c3dc8c06863b02d485c8d2682af03f4197815709ae129407e415781fa055c8c7825d8dee002c0e080f5005243040e1909b01fa017c1e9913905ce0f546688c07011602fc3ac875d0fda1fac3bf876d0456055467e4157816a34b469b8d2709b202d469b808d01fa017c05f90fb0eba437469440fd816a002c02f86f701fa34c46e0873503823374014802b02ae37c481d84af095a37bc06984d709e213bc258874505ce40346fc8df3011607fc4e880be82af02d407e87351a621bdc00581c1020633a40b88cdd232e048404681571b1e41bc6d583b10caa37e412e908b03fe45cc6f9425d89ae13848858dee82af023405a80fd0e6a34c437b800b0382040c67481712182070c66e91970fc61d0c3f7874f02ae07c46a990b3198212d404a415781fa02d439a8d310dee002c0e0810319d205c466e87e30e821fb43b480f500be055a07ec0b504ba03f483783b10f160c7437b903b016a002c36783fb0e7234d21fdc6f72076002c367876107f6187a4e8c7590fda1f1c23b88518d4a144a30fc0b500be187a3b0c0b500be426c30fcd2d21fe34fc07184e9017e1d643ae87610fda1fac3ec87c70f7a1f9c30f8d0d1605187e05a8d3f09d234b407186f90df613bc3588d390c3e18723c5c4f11b5903f612e80b501fa0c7638684ef0aa6341a07ed07d0dee097481d848d016a002c18e80fd1a6a365c071909b0382040c62c431d84ba1bdc81d800b0d9e0c7439cd09b07f7070401583c9895e13bc2ae431da0fa0aac24680b500be34fc6968d27225213a4071831d16061004699847322f61cf400782a485571bdc81d80b50016017c27891b9160600ac20090731a6634b469a8d271a5200e423980e300ea1d043f6878b13b21ce212ec0b502420aac12e906f13ea426c57082ab04ba41bc4fa86f7001607040818cdd213621441e4805f07f6381c68b8cf11b6200d40b8808b216a02fc8de85511c290fee155825d20de27d437b800b0382040c66e909b10a2017c04683fb017e453427184e50aa238821fdc0b5024241bc56d805f0eb21fb43a083fb0caa274466f43fb8eb21fb43a0805f13a233e212ec2ab07f60f2457680b51a7e27d46968d371a6a349c04684e504ba07f4386855b19f5))))) (q (q (q (ReplayFast.packedGroup 6 0x459a0d2cdf30b1237e46e086cd0df21bec35686331bee1a8c39540b59b1e069405a421786461a720d2c4f71b82354c07381ef0df2363c186806301121bec26c84a50eb21fb43e38185034a033c8bf41a58dee17442e985170aa237bc23a8df6830b1a9c6fb40b59aa607bc0448dc101ce018c1868df309c602fc3af87e50faa02d205cc089001607e483e80b9030a06941048217192a36646e58e1b00c6137c07586a5017e1d643f6879f0f8e097c30f82d781e2019c123824f226a174c16d425f9c1e372a10bc6d1070602e40c281a50412097c1d682d709ca1be437d86b120fa07e4044800b042e0d2463c80eb00ce03c40cb86a5048e093c89a85d3010a11b428b87cf0f5e1d8c39a8855077e23721a4c0b9030a069437c86fb0d62097c10483ad05ae085c36886cd0c661a941c5855b22920d2210bc6cd0c66085a16bc2d71b790eb683e81f90112375c6d1806309b203ac05f87590fda1f1c6f580eb001632840788067032e091c1278e25226a174c35382db810a11b428b42d78df21bec358800b0d8a1b346408d87058235cc319860d1ba6186435083cd18a630ec39583ad0e1e17ec2c586c2835f002c63e83af0caa245a0d2c0b9034a386c70a87131c36372c6cc86cd0df21bec16b41a584be061405c82db034a06bc6cd86cd0df21bec35686331c3e1a8c30c8b4106930f341df8c52835f1b3437c86fb035d0b6e83e81f900161b446508da31c4203c403191bd0b121b3c0cb82c1071636041028255049e0a8c2e987930fb21f5c2e142d78d5a18cc70c86a30c32314a12fc6f9091d06be35686330dee1624389872b182619c460641a59bae373c2c487131bae361c37b86cd222606920d4c2eb13d1061605c907d0da21be41f681af030a36646e58d5d00c60f5c07382db063a38520c2c1af0da20c7437c83ed0172002c0d482d71902361c6a683f71bae373c0318184835f1be41f680b920fa07e4044800b0dee06bc64a8d991b96386c6ae806307ae039c12f82db1c2a0d2402380ed0e8a135c1e343499b96357407380890dfa1bdc66381e7044a071c069899b132a174434085d319a50b6e6ae8e1b03f2022437b91bd0e2602fc5958aaf0eb2068c3f6877f045f1754117425f9b9635741eb8e1b0df20fb437d8db1075e2aa455786730d622aaa0d7c6f907da02e483e81f901121bdc0d7825f05ae0b6c1a48d471ace0ec42e8800b18e203b402383fa879717fc61d43b180c643c406982e305d203ac8884349a0fa002c37b83d7069231e402380ed0e8a368c36686f90df613cc3588639042d0d2607383d703f2022437b834909ca0ec402380ed0e8a0f1e03180d305c60ba484843b183f20224073806309ca02fc3ae87eb0f7a002c3118c690ab6338c648434987ae07e4044800b0dee328402380ed0e8a018c06982e305d2422216dc5b920fa07e404486fd0dee079c11280d30ba2174c16d8d471ace43c4655806301ba02fc311875d19fa1fac2ad87bd19c6356a16dc1f901120f5c07383491966071c40882da869307e4044806305b6071c66784e50c4602fc653875d139645b216dc6f709250b5e37c83ed01721bdc16b82db07ae0d246d1872d1b361624431818485b71be437b86fb1ace357c2c487130d5a0b6c6b143498692039c03184e50df20fb40c284e500c607e404485868693039c031907d03f2022471091bd017e1b3c3ae87eb0f1e0b0415182551b010b5e00586f7194231c48048c9907ae1c4c595425f8df20fb483e81f90112002c37b8c811b0e35341fb8dd700c606146e7825f008e03b416b8744854b018c15242d780c6353406984f305ce371c12980e91c01097e03181f9011232ec06d80bf0eba1fac3de8623222e342a112c6fb21aa0b8a0c2d07d03f2022437b86d10b121c4c3678b2b071606144a98227044a171405f8ac70fa9085e3528b40835f06a43688cbe835302e437c83ed05ae12741d8907d035e06a46cd40b98df602e419182e305ce00941318307042e03bc12f86fb01720c8c37c80d122fd097e06a815789ea1b3437c86fb0d6a055a10bc0b906460b8c174907d03f2022410b8d991b96357403183d701ce0d24848421781720c8c36683c701a21a7412f816b042d0f1e37d832305c60b9c131830704a60094174907d03f202240058349078e13dc06a80ed0b8232021e3c6f907da41f40fc80890dfa1bdc1e585c101da035427a85e322661c446a383c71b351c4604481f920fa12943ae87eb0f1e1be437d82a50c2a188635a86948b83002c63c8c710666018c1eb909087971bf437b86f91a9a373c2c485e30baa2c8c56b83bf17f902e605c80d1019e2c9218ec21307150b5e37c83ed079502e683e81f90112002c37b86fb063a32546cc8db100c609641d785c105ae02e427b85d10e220c041608de081730ebc6cc80631b9641f40fc80891c2a02e43f7875b09f5187e0cb8de089f703ac8c940b98016325407880890eee1e6405c82e922a243e40e1862119e10b5e6d88dcb0016325437e86fb0606331c17680dd05ae1e643f7875b017e134426d89e71c0e13ec25c89e5090a37fa2e0cdb1075e002c64a8dcb0dee1be41f68d5d07ae170407680470c3e13dc3a2c5d107f7019c1fd461f8dee2a8c557800b192a019c70a85bb07f62a922e0cdb11b961bec8864493845e26544c78783092645d22c2c75f017d) (ReplayFast.packedGroup 6 0x2cde1898259011642aa090c06902412c962d9870a962f0ebc0fc81aa960f085456b4aff87e6114a57cc059088d2bc63f3844a95db0a9400b845495c313dc4f44adb86fa1b6256bc32920412b1e89b8456958728bc1164aaf86860eca555c4b901292aa60aa90270e6d28de17e870a87c30f843854a2987fe111a501c02d089127e618686190d4640c415249f58f1243124f9c78923a527a6194869a93cf00a414f49e382620a0401749d982aa46c40d6418d83b6063412349d184ca0a7a4e5ca2700e9265627a898787fe11aa4b6d0e30545245e30d87c522c1237630d886387e6115212ec32904b92156185917705b1204651380768fdf289c03847ed87fe112a3f5c0710e82350c3c947e9a1ee05523f3c40508061b623f2c05105fa132405647e383f61e223f0c07120da1d3a3efcd4302a91f7614f87db8bde00ba3ecc51d082e14e23ebc791204e05723eac1730e9d1f3e6bf82a28f8b44dc22a47bd81f605720d7c063035d0ff603183fc8f73036c8ab473d80ca1cf23dbc08b23091ece0728cc48f5f13748e047ab861e4712311c3190c451e662db903e835307c40d4415781a6055a3c9c1f1169d1e3e0f891ca8f17021c809407580be01d2038c05f00e101ce02f8072835702240d542a380c60a8a04bc087012d0b6604582d8835b02240d641b1811206c222ac06508a9024e043809288a70194229445980ca116222bc06508ad0a9e03182a68553018c154415d80c205720acc06102b1056e030815a82ab01840aa4497811a125a24dc08d0935025604380948133021c04c47338fd61cca3c4c7ed229d1e0e3f687e08eef1ebc3f447758f5e1f7a3b6c7af0fb51da63d787ce8ec71ebc3db47618fb21f9a3afc7d90fb91d763f287d48eb71f943c1472f8fde1cba3acc7ef0f651cee3f7878880331cec00c47378e6e0062399c73300311cbe397801881ff018c07f474f81f60184874474580aa40f2306c6dd0c190da6370836886d71b841b5459d8dee16722cfc6f70b3d168637b85a08b371bdc2cd446b80da11aa042c0670109182e36e860a8c271b74309460f8dba183a308c6dd0c21152e36f854a86cf1b841b3436d8dc20db21b2c6e106c91bd636d86f48b471bdc2d1470d83f21c3239cc00b12d91cd602690188e5b002c650472b80163262388c00b19291b3e0058c908d0b002c646465780163202310c00b18f9187e0058c788c3b002c63845fb801631a22e0c00b18c9162e0058c608b0f002c63644fb80163222252c00b19391276333870a89271ca438543f781c61f8a1e6c3e50e16199c1cf829e878f19ac18043b19aa21e621d6c66b09950d262ef85e10e150b7610485dd04910b6e2e8852d0b410b5e3f68774835f427416990ec816b02d40d7919e8557021c06e82f1007a024a0d7c0b5035e002c64a82bf15d906be84d86d1035e097e15f838a835f426c00586d10df23224640825f061e0fb40d7906f0715097e0468203218207540e190b32136002c6408c6918963184632830f00c207f401d825f01261d3c3f7875b0e69097e00582e905da0d2c63e41af811a426c0058c81066631a4638806103fa0f5c0d78c6501ee05bc12f820f1932138c85e425f8016426c6348061218643020d7c00b18fa320437b86fb232a040c630830320e60bb434289f3041e27e44f18657055632620d4c0f702de05520d3c02b089906960058c84817f01840318d04816b002c05a80bf18da0afc69740bf816a002c05f80b520de1b4437c86fb034a0ebc0d382bf057a0c046f081a90d6a45cc0d783850df21bec35a86cd0ab618c46f58b07079906be6e98a291bae1a8457f41a9875e1bdc6de8de30b1227a41758d74834f06941d780b520de002c0d381af03520aec64241a98016320437b86fb18ea0c040d441af801645cc80441a78016320464a86f90df6328435881ae834b02d4837800b18fa0afc6d44121840a035207ec02d089902fe64482bf1bb102e60af8110816b1be437d80b51a6234dc696907d011a02fc05c84d901d603f469f86b10d4a34bc69f8d2700c6002c63686cd058234943198d3d04aa186462983fd078a0f3207ec6f704bd02e605f80b51a6e02346988d39017234fc3898d371a5a002c63681210dfa1be437d86b10c3a1a942488bc309a203f426540b99a721374698870d1a4e018c83e8d2d001631b437c86fb01d613ec3ac87ed0f8e02e469781970582349435a8d3d04aa1a9c1fe82d7030b18540678694817334c43868d2d00c634e427d87590fda1e7c07583d501720cf205fc0b51a6e34c483e8d2d1a4602fc6988d270da2061427090991a69061604680b901ce07cc031908c817f02d469886f907da349c83e8d2d1a46039c69b808d03e6018c69c84dd017e1d643f687c707ae34e469180e71a6e048437e86f70df2178c2ea8b230922407405cc6a71a7902d637c86fb011202e46f88d8f1b8202d40c28df9166e069435880eb034e0b6c6ec41a79bf2363c36681f71a1e156c31c8def05ba18940d383cc85b7002c64482c11aee0954186806323b60ff20d2c1a5030b1bdc0c2825f84121ce20c2cd8f011235ec6f984e31bb237040058c89058235dc12a830d00c61be437d80eb07fa18540c283230c4106166e080eb1aee36ac1758185211d02d605c8df11aa602d459b8df91b82039c0f78d8f061a018c0448df70c32)) (q (ReplayFast.packedGroup 6 0x66c127513f819a009c89f514f87f2125a85fc1f7217d453628e8538a2931b5c2ae5143819a032403386f70ba21caa89fc663095144d603680671ce211d473b513380da019c71b84751c69331600b8007198944c6036806900ce38fc23a8e3ca25301b40338e5108ea393a892c6610c1520163fe88050a0a198c3fd51238e8243442294cc7998e025288fc06d00ce447c7f684811d09447e23b84751d154476334870aa233048c29f48058ffa14344025117a3520ce288ac6e70cf21c52785c16f1c753b6e785817302ea3b6a785cee702e23c2a3ebc7d70549444e1cd80cb019201ac03483891dc20f4a888c0f71b0d443e2d5870aa21b01ac034834d070d442e036806b220b17b431a51038e8e1efc23b8453001201ca880c30d07f91cf639e82a4a1fb16ac0f550fb84aa43ce18d82a4939714444e587caa1e3011c07680848f6f4094235477d89ea11aa3aac4c10ea7100425341ab81f207240d64093875e0bb404981ab000a004c3aa40938efa1dec3ce87530f6e001c04950ef8b1206c23aac30b0ea91ef60fb87bca1db01840ff89eca1d703bc0eb80a8a1d314bc20786d8a1cf015c2a4844c8d5f1abc38086b2a1cb07640a850dd83fa057286ac5a9093e32824ecc1f701f607140b789d8a1a708641ed4a6b823e14ea4d5c4f1081e12a24bec97d128223a409189aa92830474092894092fb241c4be811f14d5433e04881d2a1931b9437550c58a4a1b62861c7270e15430620d90bd8bd2180285dc6b90a7542e62d885e2a16b0e4482c50b38a5a166c460855ca15710643258600a143180c35b86eca13f081c6cc509da106426635e865882f705ec1948694a12b0ea4770508d8e12079c0f2804f0159422e2f6860aa11319cc85350838b761632840c6710bd6196283ec66b014e0c0a833c42b087600ba0d3c01d034d40fe02980b0a07b3f3473c84731fa540c672e8f8f08e63e42817cf891f2619547cc502188c618d262ccc5900e9406604182cca0273ea476682ed1f6d40361788ec2a0131b4c2ae4ee18e421bd2710c24307dd387e20e86009c3716dc2684e199dce3b840e38e9c9c2b1c241814e139dc6071c74a4e0f8bd2180a705c4910cb1381e28e81230a7538162f686d89c0317ac6ffc2d30cb537f6370870a9bef16ec2c74df38a5a16826f8c70303cd37be33f90749bdb0b4c1d94deb81160c2c4f64de389ca0fe431284589bc312a425785a91a09377e04684e30f11376618c82012289375e10681b89ba716bc25f870a9b9f082406a4dcb809602126e3c64b0c8e2e326e0c6410c8a18f45c24dbd8cf22e626dcc5e90c0936de25a84b31d4136ce19883d8995732ac2294db189b611dc66084569b5f1a9463ec65518f936b601984b501291d5617687549b5701540a6475581261d548c14da78ef61d4c04a4da38a3a400a3f7c7ef0ea1366e8cc80928d1719543454d99864203526cbc10f0381364e39787429b1f081c06a4d8780c242f26c1c2ed04b2460a3f4c0f7039207dc3f48779035534be02c802e9a43095c177918291a303c40cc8084919f17cc36c43b186160cdc1d8918285b30c2c12b82eb05b1232e274861708a92326352833c918313b46c1415b83e242ec0ad48b58d6e1c52453c55f0ace111a44cc5b7014e07aa40bc5e70c05054608181b88297054400e814a900719cc38b457d810e229c40b8089039e074469088cf0afa22d411088c88afb229c40b8d21119e15d42be8899023e200a453c8c1114e34844678d2f0ad222d2464c571100523062d586f711a2023404588c9118234f446548c19a42233c36d871d11821c2a6c1c40708d5360638e870a9af7021c0458d7984f20bda6bbc6bf0c09113e33086b4888b1114010844e9ae7014c2608401088d35be2dd85d69ad7149c2a54d67877e0eda6b1c087011634026afc0a709a9357621e854a9ab7059c2ae4d578e4a1ab26a9c7230e153546369860d0c16016420184469a9b10f43084d4982ce0e1269ec6730cb934e6393824107d534ce136826f0db134c62f8802e9a5f2344044808d0b2316ec2c84d2d811202346694d258d820ee2690c8d11a3b1b8c3774d198e4a0fba68bc32107a53456392870a9a1f14ec35c86ee9a1b1adc3004d0b8282152a3edc5f10fb5341e293859a9a0b14b42ce4d0186620bd267dc12503a133e6149836499e30eec1ed4cef832a0792674c26305c1338e046808b19b9337e04480870446073a460c08d0116198446088c919bb17a432f4cd38a3a164a668c0630f8245048549145001e0a92667c08d09ca1e22666c0ef01a933262d485a0998f45bc3dd4cc588aa33064698074996f00ec03080db196e06a465dcd430e9932de0e58092996700e4071847f00e932ae4698072995316942d781bb003a02aa653c047015532862e6852d0b35327610581090371326633584d2992b031c06286988d131a8430b86889923153c2cd47dd8db209943ee4c8d83fa0552644c52d0b4a17242cd4c858206080c0ea81b89903037c01f84b9012d31f6175825710a931e601b807498eb18ac36c4c718bee1b62636c5b50e1531a620584090db131963e1845298c3022c18a90c898b3285c1524c4b8fce111a0c6c2070319305e28e858c958f2b1c1534c13869a0d92603c48701092ede3a08b4f89ba1e225a0c03308fa12e40398b3fa33202520c1c183048d) (q (ReplayFast.packedGroup 6 0x1b40358f9f0bb2070c28084810fea1dca561c5a909a11fd628085d903e205d407090a300da008c18683191bae3eea3b9c1c500da3d1a2edc1f1158516560f880e11585140603680670bb239c42ca8e4f0a02174c033806d00d238f40f880f702de055487b87810ee61db464786cf01920304011801b01d208b40e181cb038a38b472180ab015206ec654866b0b061c2c2ed8e8509ba170a280c06700da01a471e85d91ce2165472781f101ee05bc0aa90f70f0203a4287822d0386072c2808e2c8a1f1754287450181d2019c03680691c7a07c407b816f02aa1dc43d3902700d6397c02e8e830a1a140473487f5061a1612741c0c1003602a4174806b00da019c72f8e69061a039c19c48b98396036c04a459580da019c0348e3d01ee3f94445806700da01a471e83df1cf607f40358e5f1cd20c3485780eb0b2a126431180871c86075c716459580ce01b464786cf019a032426e84ff09b214047428e83117217442ca913f1f353f962f090af0b6211b42af8e8100ce01b464786cf1fc942be0cd806b00da019c72f80691c7a0324060802305ba091c74283df1cd239ec07584dd0c4606e47214fe59ee21c2a790c6d30a95176679085d91d0301b40338e811cfe11ec7434e8180ce11bc23a8e809f9f01b403586349cc70c341898e62958705cc56180709f37354c7cd4f2188fa3c827e3c2f1012d3c8623b85d900da38d62408fe49167198484545d988da1fec45981950a92008c00d814d06c6009c2258f210bb216e47e348b3916638d239fc73f0a2938d603680671f9e38d2804d13d0eda170a7f1c25505453f3e3fd85d90b7211b40138023003615247908195089605341b18fc78c1a3e1e036806920111fee3fd847722691fee033806d0ff53e16071830d0f12361c3a0800500e13dd606680cb004e2c0c7b3d0af01693c7e12c83fc9e0f09e41af4e8b8626458246dc1fd214522c60338656900b009c00d86df0dba112a2ecc80500ce236c23a8e8b1e0e22c440288db08ea11b42ec85db08de019c78f8e811e4315247b84f1f80ce129478f4e458046006c3708e449e3f019c64d870a9c8b1b7c0a648db900a22c4783846d00da019c013801b0d9e39c474281950bb6236c23d8fc71cfd236e402806700da3a1a402c47d1e0e20140ca806d08ee1faa402c8b1223e3c1c79085db001611b403680270036236c7e3880491b73c1c458911f1e4217742ed8f670bb2236c2af80e1001611b403680690046006c0a681490dc20d8c0e1870b1ee211dc78f8f8503e239127b8c0270036112c33384469ecf002c236806d004e006c7b88f670a92112c22381951f0d3d9e23b8f669ee311dc7b84f21801611b479084771ee93f1e2a4844b1f0e111a7bac06d004e006c7f18fcf1eea15242258447032a17847c3c6671f8d3c8646d806d00d2008c00d80e108ee3f8c7e78f210a9206540f8814d02920d8c0e18f871c8b2b0c8e848db801611b40368069004e008c00d816d11b61524225844702921b7433390050bc2176c722817308ee3c82722c4771ee9236e036806908ee3f8c78f85dd11b522c68a8911f1e0e11dc88988bd00ce3914458915788de3a02722c8bd08da019c72288b11ced45468ab848122ae4544036847d1fc9455e88f9113117a01b403388b11d0d4546783911308da01b40338e450ff544ce35d835a9e0f01b403388b31c6b38d42408f06a21716cc292854a9163191445848b388ee44ca458c64b1166442c45851438f7e45048139145001a055288fc5d30a1d3f762f6860c9f8f008c00d814d02921b8480247b981121ee27cdcd1511153d166878896911703240609150900b3f1c23c8fca8a1f01b403388050a1e1fee73887eb89023f42287c7fb08fa120440284ff0a0a143c286846d222601b403487eb02da447c4458e451e3e236e0b98f709117450c88980c9018201b40358069004e006c124824f03aa07741f283df1116160436f870b11b6112478f8f9b1fba188c7a2488b8dba1c2c33386611115447e3f587fb090220140368069223e05c4791511f900a1fec240806d1e0d236e33188da8fd71fec402850f22ae447c240806d00d23c8c783819b006a03dc3f58f76a23f1204889911e9abb14942d98d5ca2b71b8c38a51578ff612048898195223f1bc44034d5f8632056a3fdc80500ce01b47428d5f09fe143c3fd816d032a066c71a8e4f00ce01b40348e3d03e203dc0358e5f1b0e0c347344d5f80ce01b406680c9011a02247418e430fff165c2e847fb80da2014033806b1cbe01a471e84ff0a1e032406087fb1c9e092412783df1cf607f418c86231c86075c0ea8e2d1c6a021c07b84988ff711b4889806d100a019c2c080691c7a1414743847b1cfe391471a816f100e1fec325843d0ffd27663358d5e900b143440284752226236e37888da900b11dc23a84ff0a0a11b488980cd0192019c88f8e7713b216040b688050ba1276623a847700ce444c236846f1d02391471b911f2262033406480c10aca2764392824f0ba244a40b7880493b3019c23a847708de3a042a2846d13b2326c8a1870a93b3009c00d86630cc21122402c47508ee019c889846d08de3a047228e372262326c88f9143019203044ec9129033609242c0824f100a16d41f2870a9c8b06542a4858093b307c42c180f713b20554722876b0b2e45f48a78e88a2a3) (ReplayFast.packedGroup 6 0xad431b51af882614e28d6c4131119469e09282d0a327103c8c9426f84de098c30651a585ce00b425751a387761c5a8cfc43521152a7668e8a9ca333347454c5197841604240dd51958d8214ea8c9c4010c15463689986eca31743a42575189886a428a8c2c22303a546062f3863b0c012fae28e853c97c72f8c5f5517f8d4a3c125f1c67917c52e36339867f171945de339867f184d45d6339867f17c945ce092812311e145b629886d8a107147484151698a6205a42ae5167985e16ec608516181d627ca6c0c6db1b01457638186b4a2a31c8c2f1513f819e093a89cc67117d144d61df8af29c5f38bc5c95131824a14ea780cefd1e0a1c4c7805129886a122a88fc6bf06b5440e35e8538a1ff275c0928bf0a1e719e483a50ef84060352862c12506b5056e030815a91cf048c09288e6a18304941af50b5844642be1df83daa1470a3c309491f8442247a84ec2e720e70c8c357506d824a14fa824c6492181238611388e0a03f040c0a74fed840609327f2c53b1f8f1b041ad4dd9861e03ac8474dc786461a6268ac0251a29272e07289ca81270c3c04949e38522278a630c1f918c136c62788de09af718f48644d3f81ca440a464c0eb119134de0318dd89a6b03946d8468989d21a22694c03d1f8d349e339909c968307ec8774aab8dbe43124ecc63d1b8d235606f8aaa918b1c8c35a48c38cc61ad20c6c0ef031922e606f8b408f5f03a43d747ab81ce1eaa24bc4d9092d1a561078694916300ec45c488d8b6e2762444c63b102d06a603081a88f1703643c5463981121bdc0468d37207634d40458d2920de349c8dc8d3f0d9a18e2066c6f7037e00ac0de80d1095e083405a4025804a032c1738023019241cc87f806900ce17ec2c380fb00da1b3c01386f7019a12bc38884e1116201ac30f830d03ee02d489c88878666126209bc137216921f6028829e907b12ac2548527107310042a548278c4a1cf2359c08901161e6a336c87d1072021c045866d11aa209c3308d79118519b641c887d0cda022c04687010d6619bc32e482989ee0c8c06a46398c4a18e42be466d907a221c25888290cda0234043808b05ee12ec32f82730826179430748878cd2199467188c4904f2354332882690fb20e4443883d10fa142445b487d9072221c41e85070ace21f2443c887011a022c6718d3d105a19a44634887811a022c32e808701161a9417a483d811a022c41e86610cce20fe444888d1a7a223a41ec83d110e198c46288c3011a022c69e88c6907b35ec41f866b107920fe6718826907b338c44448399fca20fc330883d19c620e27f2c08d011620f469e88449f771c047cdc39b0de93dd636a86349ee30d6436085389e8f05cc8e64f2381c61cf2744c6d7070d3a1683680729d0713c4740c3230d2d1cf6662873c9cd713dc734c2150ba1398602a814e95df191c3208aee9cbf10746dc4e5992c224f420e89449c871924321864d187938f623b87f49c6b38bc5c88671172d38be33c86731715374e5f3841d1771370631d86490c8e2e3a5c0cb871b822e023f8c0330fe12b5e03380ed15ad329e12a83190545236e0768ca69117149c2ce4805841e05423ffc5f5005d125e1fa84b3092d1fee13490488fe303646cd80708fd734cc17347cf808a11ec2ff84228d2b13bc3ff46938d26034c34a4609811203ec0fb90c68bb30924861824687ef1894879434986921fac898434987ee11dc1a4450f8b66152a1a4c3491d010f360eb80aa869317641a4816f0a1e1fc41fb847508ee01ac0338e611cd605bc26d8e3486930fdc23a847708da143c3fd83cd069244a440280c90182019c013801b1eea09247218609088e11242a2870b0cd202b471746099eea201403385b70e1613247174349879a0fdc23a847708da201428787fb00ce38f47ba86091c5e236c2648241069118263fd846d07ee11d423b88050a1e019c013801b089238bc7ba80c10036236c05682410cd20d2225ec78d05450f361fb850f0bb21fec01d84bd1ba6157c2a2846d100a009c00d80251c7a3dd44458e430e16182422484b10cd60f3406f847508ee01ac0338e611cd61f3c72c460981be11d423b806b00ce18247308e891cd6396425a87ce9c7b11dc8944dd388da38f46e98027019a2c0c1fb87fb0a1e12f42a28477100a1c2c8948e4387ca222a71ec0cd004e12fc2544dd387ee1fec287855f09791f3e12a830d0f9e3f1a25ec46d100a11dc7b88027019a023c71e8b030036111c25e8e43225217846e94e4388da1604379870a9c7b11b47b880270036111c06480c11c7a407c2db8249225138f6013801b088e3dc4268450f8ad60fdc3fd87eb08ea066c2b891290a1e1bc445e4e3581ee0c342ed4e2d8b2e06ea5dbc6c90ab9176e0f885da8fd711dc1fb45db81ce361a280c0f702a90fde280806d0fd6176428083f70bb51f3e3e7875091b70324060801b048e092405585df0992430a3b9c1ff02a90fde0cd877302e21fc446d83df11161774240817100da01ac02e8f9f1f7a3fb418680e507ee07fc5db48db8ee601b403584811f3e3ef47ef830d01ca236a3b9c06d00d21dca654c33107b91fd623e8e3486930d2444545db8a02176c03684811eed1dce2408f228bb7143c28084810ee6176407080350bb61fd2287c5d30a1d1fd603680691e451dce280806d00d2120479185010902)))) (q (q (ReplayFast.packedGroup 6 0xed29b6d33325154c3e0db930ea45748ac254536b80b2182a858d09721620bb431048d5807e23529b4c2d305e542de10681c0804b00940f381eb216e040c8968057016a4d9e200802e8f7312d43dc5365952e278285bc02d00521bdc0e090b701a22c0e58180b4881b103425347ad862a0ebc3d6536386521a729b0c4f308d54d169a28a38a6bf0d3436c535d8efa1aba9acc5ab26b14d6e2988110a6b314d40db9359251216829acc5ab2632167425481b720494d5e0da859ca3cb47942555355806e34d29a8c28906a24d429a9d3330db14d460988366a69f00d4039534d963e0efc56a534b870e043436c5349818a030c1e95347877e37ba54bca4305a62a5a9a2cc5b05a62c229a1c475090239c29a0c60d0daa0d9299fc131005d0d461a78351005d4cce1a99332a62301ac0659310a0af45a482b8aaaa67b0dcc36c533b8a9e1b6299cc0c5018e1a7299bc52d26314cd622383ff1ab54cce1aa802ea0d71ab483580b4a6631c5438d86e715f60efc5a14f8580c63e1298fd31f24c14cbe1df8718975b2eb42488bfc84df1984191826f05cd4cb629883550db1354e2d88d52863b39ac18e85d0a6571c6c83a8c0b0b7630a270dc0a71c354ca60b383889ab7356c2c05327877e0eca5e1cb9b0a0a2f0a992c105020e1b62991c0c701a2093a990c20707a54c7e10481e4a63b16dc64c531b8e06079298cc5ab0b354c5e08181e6a62b0efc87953138dca2d12988c06901920f4c1c4530f8a6a1672986c16b0ab9499e376907124cd2996532850514b54c2e2868b7316a942ae2f490aa952318f43238a90a6130b2c6e582c4a60f18fc6285305873e3462505cd1d14154c0e9728364a5f7107497d5301946a09e454d52ff8c924b4a97ec5b922a14bee20d8b5ea5f318ec33892d2a5ef17ac32d47ad81f21eb296ec23b25b918c62338630a5eb1b643ffc5f30ffd0abe2fa82aea5e7020c16452f18c962dfa977c42d0a954bb61ca92eb8e4a0fa2974c27925714b9e2dc85d6a5730d7c1ac81130d7e4ae42a552e585020a4401752e3856a17cc22e8634a5c309cc81c52df86520c9431b52dd874e346296dc66309a94b662dd8950a5af41dc28852d5859e4ad2969ce0f0d520bac95a52d181d61a94188908ea59f107420d8b5c96af107420d8b56a52315b452b5177a2ee4a4461a52cd8b721c62965c1a103c9279e02a89e6a59312cc30048b5916a196a963c49109754a8638e92a0a363118c8d852c598d243a429787e70be61042506ca0d2587048c7f252c1877636ca95fc27306c94af6091835ea5770cc493d52b98826181295bc673256946d68da81e4a26744cc38c52b58bd2196a959c01f00520532958c27906b14abe1138cf0a55b106c8a652ab883a42f2954c04f02994a9e27784aaa54b14bc36c47d98fb22ef2951c2270bad4a861d286f4a53f49d494ec05303d14a6e833860aa5330aec31a529786621aa2677c19b19dd4a5638481e4a52712448fb52918ce230aa947c12306b50ade15b8632a51b1c041f7528b8a5a1b62944c4ef09514a1e53c8d1d14f54a16209914c855f0abc31a528387324182940c3971a9149fe3308fdca4fb1984309527b844e0f7293cca6314ae1f6453a5277824624da93ac1e503d203bc05652738a3a3fea938c01f005a111a937c04d058d381636e8e04a4db0a54309526b975a105c5bf5269885e1842933c6e5152949965fa8bed1bde2f9a529c5090a1a294a931c5eb0ce2196a930c1e503d203bc127525f882200ba92ec4010951496e2488d2696e714242828b72a4b30ad42f68632a33f199c8cf52578d7e0d6292ac6730cb21adc38b52538d421c52928c0912309493e19892068c1f17b430744ad880212b2926c43d2497199c30552498b761c62923c6631b01491634e86aea48717c4305524184f248ba91fc5f50db148be1ae922f0c0948f62f882830c1948ee89986eea4731b8c3728bbaa46f17c4143860ca46b104c6dc4271855e17d413852339a3a2cf2918cd1d150d48be20981130a9526ae4d58636a45b016402a854aa45719848c952298e4a1ad2913c6651aad489659092239a3a2c7a910cd1d17b1487e20c8600813f16dc04f4d779aee0d6290ec51d083a14e290dc0590895486613c8ff8a42f048c687521581de02a2909c11f122148463638630a41f1b54318520d8cde1aba905c75f0f8134c6309860d088234c2904c7251185481e11183dca40b033c123520384f24302900c71d1f3546568ca835ca3ff088c10f8904a3fb1ba48fe4a5194a2347452751fd951e34745465103a20618128fdc6e50ddd12ee20e8cdd09760bbc72f51f9824a3f928fbc5eb0cfe19628fad0a70cde1aaa8f9cd1d139147c627880d4a3df014405551ed97de34745f651eb936634744d851e9856a18d28f3c40f0bed46668cc8a96a3cb13c435851e3811e0c1a7e3cfc70a7947860928d0ea3bf101c27684a8a3bb0a3c1804877869221da8edc223043e255241cc02f028e20e248fc91f1321476632586f09a1716cc21f8d0aa3af0e541c451d58692220242fc34910bd21ee1a4887aa3a710fc26a51cf805200ac17380d3095d469606780d12349473619091cb841a0f4a8e2c11305a1470e0d0879aa38300ac010814ca37f06840f351bd886a22328ddc6db0e3e1c2a8dcc52f005d46d6089835aa367090439390b8a363) (q (ReplayFast.packedGroup 6 0xf24017440d8a5a10321a2c34506b538e60fb81ef1c7150c636f86f70b4e1c2a915c0472455509e581840101694e9e33493a69e5313dca0d4eb3a84e3ca4759542f8cce184aa16c103020e1672a15c5b50a9550a61c78c12a84f072c759542589421042a11c30d27f3186c9fc4f398116022479c5421855e4f84017482789d2209aa0fc0d900e93af60f980e922793ace75e81c51d653ca60e48f28a83b0d8c1f7541b86521a623d2c75b0f4950660148146a82f34cc16f541589de165c3a954138b0613bc3a9541185da0c2c19b51a9a3520cdaa07c3f909c21152a06c03300e5502e04888f6a81306e4a02c01d2809501e04580891d610ec612b82eb076150160158448a80705bc74e540181160c2c17590908ec71d8c3ab49bd8cd2182a4c9c9bd11d6089c4c953ff81e2081412753fd809205329fdc0f1049d43ee30c90fb0f2a1dd432753f999a211544cdc011124f005c1fe48f191e22cd44938221133523c647889c3043e2572478c227044623c29fbc4012511355e3308d56a7eb199418053f3872a0b2a9f8c0e3222e01d29f7c05901fa0a7a505d3e126664182504ca0b14114fb62f691e8a7d7136428951e988c647a29f4c059053d4f9e3478632a7cb0e94149836527c71b5437a87010c1904b61a8802f025a0d9a9f0c5f308ce18d29efc14320b14f76369859d0b42103c94453db8dee16ac6c044a789de129a9ecc39527af0ad41624ed39fbe3ef4769904105da3eb29eac2cf155d08d611a83d107cd4f4e14993cea7a30e5c11d83e6871b0e3482c53cf871a304a9e6c0eb09ba4242987c5e9261e180a9e5c72507d94f2602c9366a78f189430c8fd09e470c3479153c583be1c2a9e1c0eb10a11cde1fa80450e6d367e02f8d9ea78303ac19c85130ed21ea29dfc1ff0a014ef618f80d4a77713841fc8452a77303e40f781aca76f0f8c38553b583fe05729d9ccbb0351222e2d3888a945f038c03a48bd87320e22449c0eb07b90fde274825507ed21de1a183b4845703841158a2f00e520de21b91248ffb44343fe856110ed1ff64498837222622f443b856f242e1ff2886c38f22194ec60b8816f1ca14ebe0358069263b1b541c34d939b2601d2987d2b504e60b3c18052378826122a69fc4db1a7d232618888c8a287029c98e51378cd2428a6a6c6671a992b5e10a8ad69a530374694418d87be0632785c5a51e15378e2d5930e9abf19a491b42d580c6357a0d7c2d5035d133e0309142899b133c38484cc8f8b18946f1913705510fde31287c507ed4eb623e803900e532ae0b98d3f08ee409c3c98015000a32aa85fc089217d4eae0259052a753015c8218148a74f0a3c7ee53a5809202129d1c60b247a419a9d0c057088d4e7e08e835aa73b1474535539b819e034434c40b98cc202e4149838f26811f761df87168197198446240b98cc223143ee93510b6e198491e9243017210f489f86130c161b4c36a854b026600bc03480c901960f4c8d040b9817216029ccc8c109954e5e0b48386a34346841c243c9a66645b205cc0b902c347541a48d1d110902e63ee93510cc248f40b0860b0da61b542f793970cc2058430585ef0daa1b4c91e87dd26a200bc09580b90cc2182c2db81090bde1b4c33083c909954e5e017812b036e02e29cac15f070d058633087dd02c2181c2178d3102561b5436980b90cc21f740b08607085e34c436a924302120e641c39391870a0ac48e543c9a0760f229c7c6d707094e0634886ae82c31f749a88661247a10bc017812b24861b74298816107324ccc1c2916d0222463c8e553518cc2110493652438cc248a23eec6610fba09be8ee826f0d5d48ae07680aca27f17bc218860aa09f090468c409381ba024a51dc5ab272121ee309860d0bde111a424c3bf14751f7689f87dd116610c42f693470cc248f442493591f9e00ba424c7dd0d5e1a3c9158691116644fc2a485410cc248a42189347247a17b42da86dd24ea472c05a904f26a11f7643d8661247a1b74330913f0b6a48a442486b50df24d1c29592430c26182c2a586d502661f72424c3491091490e89f86610b6a48a49a385490aca4e3c0f59381018a490a9a3c661088649b243dc55f227d212642f887b110a21249a38878a66b1b541c25243815a49d40f58203049d44fe33088c50cc24cd493688b3271e184c91486b50e06490c89f9383018a4e029c7d3710159490e33093350d6a1b746a8924324da184c30585ef0d9a48a436a839926224e3c095802ea71f0e64988870324ea1f740af81b3070e0e1415883d2a66b1984462939526e219849ca938f245235448aa9397052a44fc1cc8447004e4cd43578b0709ee4ca4158869ca27f4e0c89f9380a72f19849ca86b50df21b74914860d0daa312c0268057059a0b1c0f5839905624e029cac6611fba17b415a8635052a28a29c9c21507a54e4698c85a11942083c06a538f8cc245729c6c7032717198435553899a2e081c10681e6a70f031489f5385840607029c1c1eb03ce040c6d55381a64649129bfc05702994df69ac802ea6f714bc208535183820324017429d853a4d429bcc2d30f3542c616990009e1717246824edb9db6392c7858e328b17195c858858aa6ef10f426a5375886214a42a5537385d62aba806c2072692093a7d1c6610c193df67d1900d1ef94dc699c86aea6db1bdc9b6536f877e) (ReplayFast.packedGroup 6 0xcf47498455040608241038e271d223a9c74f80891d3a0aec7548e9b1d2a038c187803721f7120487d433d922e0cf40f6817301c23a3c74e82110416084c15d8e9f1d223a9c7548e951d360c3c04480370aaa3a8c23c84e71b3d1f8607380e30fab3a4c22a8e268d0f0c44343433da95a3a5474d827b1c4e00dc07180710e82350c3ea8e9d06f23aa474787e1067a484c74847d5840e08441068e930faa3a3a880cf1f1d3d43ee26e8d9ea13f409c9da4e8b8aaa3a8a48bc27b1c4d1f563ea8e90867b245c7558e2701c23a7c0f680d1019e3a6c18783d722121e9c19e869f0d31245e71380e11d3e3a6c35187ab0f4652b451391d11d291dc60458e988d0f1a8c19e425d80da03546cc83251d323a5c74d808b04b20974071910109021a1a3b0c0e51b3d1156009827b857e3a72009cea901e23a5c3b881990e6a004c75184870ec223446e58e99004200c474a948304b209ea009c9171d4e1cd475087711d2e3aa4078861b08e20fcc27384550f82450485487cb1d163a6419180131d1e04842788ea51d3603ac6f5c6a727d5004e74b8ea90c361cd4750847107e6245c75384e708aa1f0485487bf204e0a9c00993b484f71df430a8e8b0f1a1ceca42827a8ee31cd47558deb1d423aa474b909f08f61dc284fc1991d5203c46e58487296e3a8a6f5cea90d463a6a3b8ce95290643ea3b0c4f501e2019c84f83231d3e0354090831904063a3c74887bd0ee242a47f1935484bb186c30c8ea304ba3aaa346ceab0d4a137c075861506121554747806103fa530c74b831f1d3237ac3b0868d0e265322a61c1fd00c21f5c8a284991afe530a3ebc00d001e1f5a8b0c6a522c153262a88ea6a98f3a3c1c08e9e8cfb137433e54c58c323aa29aad3551d29530e00982a4942f07cc18787888553285c1544d2f8fce34baa60ce9d06f23a3a48bc06701e21cd41048ea10aa23a8c1f984db08de3aa4a5b84f701aa0c2419183271d32245c74b54bf88ea3aa2a5ec61b1d5152ee01b94b981ca01d2327c64f08a952de75586891d3552d607586a70a2d52ce3448ea8a96311dc2378e270e6a3a82a57c2eb0671482e1bc8e9c8c9f482c327521384063a4a78fc3751d3931660458f1e93f3067474e47778b2e40ea343c6191d161e543bb86870caa316475246878d461864186868705521e543ba8d1d0ca5094e351861904a6022c0078e9913f20c8417482e284a70c3403183fd211e094c12c82e920823a623afc6190ebe484a9aac2c11d3931663448ea320764d5462c8e9ea6ab08040fc8ea70b2e3a4262cc6891d46316474881f703f6416e747855b1d4d31662cb8ea703fe3a3c464c3771d391d7e001800f18b11a269aa88c90c2e11d418886a501d6136c03294af08aa1f048a0875f0ec21f2c32786530d121a3428b8ce320b64512a57c6a5062203ac30b847509b6019400884570f8245043af87610f964514329868d0a2e416e1e185bf20b54d5630b847509b61e8c8a08456904f3a6c18880eb08ee209c74b9355295b0aec74e53559d52185c9aa8e9490ab1a9442a508d8cc64232a55c5d51eb94cae1b2905900aa0522759c7170dc64caa70cceb31c3144d689a8b3a963f153436c485581d62152398c0e10e61293e58f8999024a293a4a4d173129152a69998384a6af16ac9ab54a78b6e132aa52c4b909663a92317c62f064e13d434e48cb87e6232aa51cdd3187952867118e0d0c4a3672a4fc05908995276027814ea8a7014c36e86df28a5517602b814ea8a71004a2e53eb89664faa07ec6dd0dbe007c07e5213863645ea6cacd950c32186c7084d959b42185c6ca5077a0ee144a345c05328a50c5e18b868a935b361c267897f802a114a475c8eb135a048c4bf5173a2e6484c4c2549b821e06e2a4cc227215d455e23b91569c1717ac705549784464172a4ac2b50595524e2db81e6a92309cca14548f9a1e044ca44548d81220b4c680548b8b5637caa44c38f20b1401608e923a9e4b0b4c95a4edf8cd6401267cc38f069a33e23fac4790fe9384e7098ede9d773aec79281c91dc5521e15f8634a90b0bac74d54839d2a17fc7505481838e08b2a3fc549089551f615a863528f71b541c154798a5a168a698c6671a6151de46084d0a8eb0ad433282c5058e0e648788306a8e719946c04f218b6610f47908d4c868f17c41438d4c82330d1c08c835aa8d751ac64d547192b6142449f5467a8ce29c2a21c6db0dbe1b8454d944317e151be0788dcaa8c711dc23e9462a8db1bfc38286b4a8c7518c706546b88ee3832a34ca91151219045455467883a299a663c1c3198d519607b815884b7095412d835891a7234c9dd54639c060164a29546184ee2222a2fd0d10f61404626d901127755176260844c998f037c9dd84b5198d4a7638386dd0dbe10043a9844d0b2e4a72a2dc1fd0a014eb607293aca8b312d44e55457938204945eb5455809a1fb2a29c6dd0dbe1fb2a28c6dd0db61b7ca25544f8c822582a26c90f04f2258a4d8c9b10246260aa25cbdf17e218ec5f354498d8e47a2a23c6dd0dbe511c320864717b5511e36e86df17ba18f45f2544585620b2aa21c12312e151064b4812315250ea61d483e8a87f154431b4c6d8dbe31b2a1ec2d31fed50ee992802e900b20142cd50a184f24282501c01f140550e602780b0a86f0a3ca1ac6690c1950ce07882488793))) (q (ReplayFast.packedGroup 6 0x7c41868487118218543eb454f88aa3a4c2ea84ce8763136c237886284d33a6c35387e109ea13b47558ea5076209841348e9518fa3a621d8c4ed1d4a13cc75384f51d561f8408584e5122e12041d844e583fe0804a6343b180be023418884d722c2367c6db803107fe409218bc30d144e35fc1514313811a3a9213dc54f2679084e009806b277a3a643a487a70e821e0c02f80d5064e0c9474d8eab1d3e1f8435184e5199e1a1c1e1831683073c7c74b410b8056060c751827b1d22042c26b84e709c23a9c7528597095d042e10983b11d2e060c751810b1d1e0c4c2ab8e9303e20a922abc1831d460ec474b94b11d36115471394bd1e450ec61d8831f1d32022c1898e9b0fc2042c7478061064a3a7c0fe914521ee03d42ab8e931b0e1e4ca0182bf1c4d155e22a8e2707620c9c755818309d7209c75143b182163a3c18980f504260ec424c81fd22010ff62e98510876300a404585a2854b52f4668899b08b109ee0d0810b06aa4d6a0d8c27b1d2d060e0858e8f062603d40c184d709e613b47538ea503fe0234109849883075324109802b030611ac30a853102163a3c18980f5194a328c0ff84dd093202243eb8e911d2e043c1fe41838362409c3a384871c4e3a6c24181831d410a8e5178007054506c60858e8f036207fca6441b182163a3c07a815c830732cc754410b862603d401581091d220224085858503063aac1948323064e3a6c74f8e991d2e1f841d7806303623a8c2ad8ea71b623a945a084e3219506c608581831d560c9c74b83231d32096418981b1297a0a920d8c10b03063aac1938e9700c6042474883291d3e0c8c74c83af1d361f842c280d301120c4c07a802b0f1a35fc86d81b12289060e74d8e8b09d63a5c1d88e2700be0424748810b064a3a7c18f8e990fc216140628089062603d400984e913da31843d381c30aae0f541eb8e9303063a722abc7e10d0e3aa21d8c1091d22042c2758e97064a3a7c18f8e99075e3a7c22a8e9307ae1f841d882bd1d2913ae3f085531d4e13ac2c2806302123a4404483130aad16160848e9103f6133e2a98ea6821b16143ae85c68217042c4648e9e8217042474880f50052133c312877b021613dc2788ea71d4a2d041d785a2821718943bd84cf04260424748920b1d2e04340858029194a328c316861518ea3a8c2d181f9062603d401583af18b206c60d884e10b0612bc752462d8d3a133a312c21302123a440fc920b1d2e018c04483130b0a137475384db0ab63a8a267c213099d168e1738e98899f3aac0848e9103f2482c74b806301120c4c2678557a28a45042aa8ea30c4a249c22c44cf8216042427584e91d4e155c75143fd8c5a1b62189c3131d360c3c88043ab82ba40a49dd43139d2e0c4c74c830922410cf610083771d3d06160fa867c82cb0c3422a8e9301ce13d40f88063090e059430a846b118215441f883ff1d4a3a9c7508ddf1b6e1ec43e78ea882cb0c3407381f104aa0a943c890a90eba154475384dd21da17540468ea52076160c2e1415b899e114a009c16507fa389c009846d0186056c0b68085009a3a8423d8ea882b70ff471384551d26175426e8213067a3a5c03181ed02b63a3c108820b1d3e3a4418c80890b0a1d6c3ea823082b713741fe8e2708aa3a4c009846d04260614751833d1d2e168c1068e9f06320eac30a88c11d4a02340ad45a3867a3a5c9da8e9109ba084c85f43fd80260b562408ea88027004c26e81659d4e061405bc5511d45004e3af8e2713f21d7c71381851d46121c0098e9311ba3a7c10a8ea70baa084c0b280b7067a3a5c0f680c31b96021474a804d04aa3a841fe831b1d56168c16a48dd842605941d547d587ae3a6a1d5c33d1d2e084c05b81ed06320eaa05bc213067a3a5c04480b71d22082c1068e8f29863a7a3afc0131d26084c3af808900060034748820b041a3a3c74f81731d0a32323afc0131d26084c0b2833d1d2e07b47a3917b1d4e0c6418685d51d3e442403b87470eb60f6411840138426059419e8e9703da004c10182071c4e3a4474f8089063245ea109c0e501d21f520b2c615030a3a8c1098e27090e05922d1c1851d46101c19e8e9706323a7c10682151b610b5619e8e9700c607b4a5285110f8e4ed43c4416588aa3a4c0c28ea3067a3a5c06880c308d6230401083ff08123a942668085011a36dc0b681651d1e0b5474f820d042a3a442d18ea70b122d52109c615067a3a5c0f680d1019e3aa43af869d1d55061619e8e9723a23a3c1088e9f0632081474980e911ba389c23b84db0e7a189475591d11d1e081474980e904163a4404481ed067a3a5c03182111d3e0c641098ea711ba389c23b867d0d3e061246ec33d1d2e018c8e88e8f040a3a4c07484db04163a4404481ed04223a7c18c91452282030c46e8187010a0134750921388de2bfa46ec4db23a23a3c1058e91011207b419e8e9700c6081474980e904223a7c18c9145228211b42448ea911ba3a828e8d1d11d2603a426d833d1d2e018c0f692131d3e0834748808926aa520c8a29141290b52fc22b5483867a3a5c9dac30d1d354d5619e94bd1d2d484e8e88e9309b603a419e8e97063252f4a6151d189b60cf474b80130406081c7138e911d3e03943115109840e084474981731d1d1d7e18d875e9e8f0cf474b81ed042608541048e8f1d3e3d1c749433d83da) (q (ReplayFast.packedGroup 6 0x232619b85f7209a007c0a348638e3a1ac2413c435285d20162778b46837306e40df820f0b351f8602b91c108951f5e04782ed1ef91f5600f802902911f3e06292048f2b00a401692711a62112a3c9c05715e11e461b18daa8f0723ac3c1811f024a24223c1c943023a29b23b8c0ef015d1d7e26a85a9095e13323aec4730e611d5612984db22451cf602a805103d11cc666093ba8d1b0ab4830468985a6498a33ec107237118c633294308c5b20146f94625820606ea311c103040606ea2e3c0ef0b47013c055457d8b6615f42d185ad0ac630dc2b085051739168e2b18bc48b0b0e4c82c457d8b6616b42be8c31177e14142b08b968afb15142d987090afa16142b08b610de2192c2d18bb48b0b12442d685a70b662eb428285c68afb15f42c286230ac2159449c46238ac240142a3948914bd171e2b08b768b0b16142d985450b8e47645da45c78b66169c5d487090b461bac35c859303462b322d1c6450c1617b45dd45858a8a14142d6858523b2308a2c2c5ad0a0e30d4459905f185515f64ea857d0ac226822bec57d0ac6276a2bec5b3134e15f485589c88afb1514384861304e60a4c4c285631ff2276a2add30b16e62e922abc4f10ea9004e0098e430aae192c3228c3a8aaf390c62285f91c864c1a274c8cb09d2452a2a7c03f01b6071c6d381ac8a1f199484644f38cc61c8c7ff44eb8cca0a3418344e5a74648f43ed906724d910fe39286650d690e4621f850e86d34f3c02a838c82730d341c8813906d1133e1a683911a9111e61a6838f257e180a22ac5f30c610ef61a6839120c10eae33288c486bb0a2ca14433d8cd60c1a19bc02b0042051a18fc11f024625ea189c313023e048c4c04313935e047453742d980d60c9c8f842d589de373a159c70107d10a969c7855c8547080ca1942a1841e0702134c203049109861a1827926f20b4c6bc81c906b909768c783d28427104c1398db883a31c0c38084ca836319ac70d418389ba08043c441658652363a085c049180d02de38181ea80b703a45a74013970227646e08b98801b014c9b340059d3600141878e9f061a060a002c00509b6156c7514005800a3a5c78f800c800b00340b28e2704263a3c0028e9d02e63a4c1ef8012800b00341098e8f000a035c0b28e2700be042c1ea805b0e821d1c0d8875b1d2607c439887890112074202dc00501ae05947138071016e000c02d41b187be3a72085c00d00270014062801307a502de00282131d1e07c474981ff1d4e035c0b28e2700ee52c405b405b9d36084c74781651f0a389a006ce9f00b63a5c085800d0006084c74781b10e82350c86e41b182ca389c00280d705aa01d2085c2131d1e07f400280d702ca389c02f87890e82042c1928ea08217084c74781fd02ca389c00280d70182042c6528ca31d3a0dc40d88e95006e0b546cf41b184c234ba02dc1651c4e00141098e8f05423a7c0fe80d7018a03040858013194a328c31194c307163a4430a86d7037207042d581b10aa24c64859840708da120c999803100b60a346cf94170ee106c60b28e27000a084c06b8ea30aba11dc0d885970625084e745825d0e82482c74b94bd0aa6084c753425d9d36482c74b84cf061a059471384e704ba07d474994b104a60a8c0048c650f29097600280d70549084e27390d12909003e30a8456800b084c7518005001e13cc1348ea6801f003c74f800505b2084c751806d02ca389c00982b31d1e07fc7538b0704ba3aaa007c00504260c7c751400585b23a6c0028e97061a059471387e1066e3a8401c847d064a367c3a0800f12d90cde19e8e9905b2084c751806d1d36001474b830d02ca389c3f0805f00260ffc19b9145011a3a942768d9901aa3a7c1918eab0d1a001474b94c50af90cde19e8e9904263a8c0368e9b00260cdc1d5846b1b32035474f83230d190eae74d80051d2e0c343f081651c4e017c16c82131d4613b4752808d09ea3aac352908f05d2034c19e8e99194a328c2a69416867b0b6474d80051d2e1f8459b433782ca389c74d80051d2e11b418b4325807211f4a5c431f83fa080482d425d84ba3aa216cc2d909ba3a9a16cc213016d0ace74582139d36001474b830d02ca389c3f0847709b652f439e41b180be1e5a002c1651c4e00141938eab09d606c400283271d563a6c1928e9f063e3a6418487e102ca389c754848105b20acc74a88c1042506c600283271d563a6c35284df063e3a6404583251d3e0c2403587e102ca389c23682d91d2a0984a598ea31d5253240b28e2700be042c10090fb0f1200c43e381b085b3022c02f803705d6095c03a87410e9232bc3d382d92306115419b83bd0cea1e22109c2611d3605947138005063e3a641938eab0612034c035810b1d4a19541098cb31d42016401783ff1d4611e430b82b3171509a619e8e9c800b01ac74d81651c4e004c754848101aa09a475186891d5613dc2788ea71d4a1394a6083ab277600143e1874b04a5115618594ae867b0cf40ff8e8e84a711dca5c41b1805e0ffc2038ea11d4a11ec9f541659d3606c475481651d1e153c745830d09b611d430d94b50f9645046bf8aec82cb0c343f08ea908aa3a4c0f881651d46136c23a93f882cb115474981f1061a018c75486a70fc2155c2ad89ed0f4e1eac74f8e9d04a60b0475581651d29156e26e94c88aaf023475284551d26) (ReplayFast.packedGroup 6 0x9f46bd8d349c8f201c4048e3d262201b40118eeb0f223ddc7a88255006e09f431e8f44919b21e40368067246d22060348e3d0692217c06480c100da01ac0338f0f0ffa093c1138f591c8e05c477288811eae00e482d4881819238f4060824f00d6019c723806d1eb2201c9888349004615249bf8f5b0f220d5c7a580371d2634d43aa87430c7a005c39d827c80d3217c43c8f091102202443c8e3d019203040348023003615842b3910d112e093c0a6883b02463b62440d1fb100f21e42b08e3d101221e44668e9b100e217c06480c100da01ac0338e871e123c3c127888102e2393c723861b27613c3e2b38878919b15b44664e8790f215b474388791c7a217c4038f09844e3c22743c8791d0e3c262b387fc9d0f032471e80c10ba6093c988806b0046006c7848e871dc93c2671e80c90182174c127931100da008c00d8f091d0e3baa784c0c91c7a03042e9824f2622008c00d861b1dde3a1e1c7814c910b186c777488180da01ac0348f091e1e186c788487990120d2443c9113069247ec440480990123a1c4048e3d10be15b47e78567100e3e1c3fe85b92545202642f8e3d069201b403586370cde3f3c7c385b922b62214404856725461ff2644c48d19113a6e1cd93109d0f444c8ea4e3d87324c4219ec0a7067937f6059807290e307d4116486f8e4619946fe485f90e2217c2b68d1d10dd0c861908ea0959338f474d8e8695632b24558850915792b26282850d159145861d0813d827a41628abc4b50f153aee83782fe983b30741698ae29c273aec709515391b644bc2d783aca29f41bc180514b960a192455f4ebb9d76072c0e28eaea2471bfc1f75121812200124d6c2eb1d7d056e3338fdc802326b4008815a9d6f021c0468eb68a5714ac2a543c9a54a0f2288ec6f70db2442629a9108a22f08f42d881e4a21314cc0174f638da63d8a128c66b04a1398626f86a50a2d2156730945d0c21096612c8854985b45dc61650978ff6425c1c1510189e212a26f5c0eb08f637aa3f1c0890fc5433604490cca1fb0834a4d4cb381c6445c65950fb89661962592c6df164943d60338049287543b613c89cca1c33f6c9e38f96a1bb28d451c90f3145523b618988ed024a2432865c4df22c142fe62a8c5d0c763122833ca2b146a18ec51141e3a0ce078a85cd0290e9d419e87e8dce95ef022c185914495db2bdc57649b38cd226cc6af9066a1570cdc41e509d87363b9a849c5711209423610781bca0bf34a487a9152a0b70fcc3aa505388d64c327ffc6a307b129ce19483d293673ffc3054949a2e625244d9811d14e5408e0b481109fff1f6c14d86129f0b357c94d49b1a66626c27b6c27f051a00ba4d8d0e12951243e4878d1d1221047e7b689b1023e04745384f6d928e23bc092890e9ec704443ff4f478daa18ca791c343251d3c7e77793b11e213c5e36a835525353bf677e8f6302de3c5a491c9591246088c4764f0b84e62732755c1c5215d3aa6147927c9d4f154c64e8d049d4b477c2ae4ea3877e21da750c6cb0da21b5c3f54e9f8372168209dc50d0a0e2e8a097c12f027600ba06dc1ef01b515f62da857c9b070c346c14e9d83e246da74dc47522ad3a6606e94109d2f137c9e14d79805235e2049c1f901253a56270914e9d271204a5d4e918cd64622318c7250c613a3e26d92128217064c0854e8b8b664bba2c5d0d90b153a16a2394509c8b0364a064e438066507a713c18127fd371e2788dc69c3f07149dc4235872e08d2683c5a71a0d171e0ed85c68c4707543114ddf810e501a6e7c20b2125370636686930c6a13d437b903b283602d26dbc067275536c6131909c9b4f456c9984a3b8a5a28ea6ccc3552695363e3328306863b13dc18e47c589be4b42304c0610c110c6e18d87c49af300749ac4d398dc24d7a68ac6f7251533a61a9923e88130ffc204854a99a303bc8a343cd81de0f32667c05520a5036e06d9480995f43c42b28d729957014c20084c1089132962cb9022991b0c8c6744ba9828204cc3ff4a998a3a4534259858c9217242c8cc4a81865a19ec3544a4d8cde4962520c66518d9242e5208ba91502323452685711216089c8578a98994708fc1f74c8da12a466263ec26323393196392943085730ae4632458f8346163a632c4f70d31318628e8a330b1e316608992ca98270e5469c4c07856a475a5dfc23d21712eb636e911c975315a48cc4b9f83423c2a5c0c5af0bc52dce21e88b2969f19a48ee4b47824a073259bc279102d2bde57b8c510cfe315a57bc6730cf23132576cc5518ba19c462d4acd9eda3c740b98e7894db173c9ab42178cca0a3c93f821723b927e621a91248fc315243f049d980ae51fa4eac399071e052a4e4d14115fd269e7aa8f1502e639721c9c3931825266e2f38e1e930b136c2894763807e10843b180949303495c301496d8cfe4bda274c06509d1250e2448444804f009c37f90df1285245e3248647173923769678b6908322e7a013c8dd03ce250c0f58103216e009c583912d09ee32541948d1906de1a7448b928a82c305042a4925e804f23744a181eb222601b4033802711ba0ca427b869912da391468a86610cc6439c245816092db01b403584f7072e4ebc57b494386524e4a493c4f726c5245e3ff804901e5242626d8caa91d707c411648dd8b5616c473548cb8daa0d541a990672249)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164245407b856a059c1cc928314164ca403f8f4700f61a44164932100aa067a11ac2b510c5058e34784610c6d01fe1ca949527b2012c15a880702c608d403f87ff079e4f9c06a4863869a0e3c4314a6f94be192c5474211856a0d341c7838704220e0a50ed2f1184526be5b6864b17c125964b2864b127125062468d06913b2c543258b3c90c70e0c9a493088423084424ad38107a5058e1cc82b5092a51f41c48f4709ea058c34880d500fe5252404cd1d18a5057e404815f0dd2004c31e864710c615845f248638c8e18f42b78967242e523c54848098dd2057c32588090ace457a404c80902be192c374915f072a2502404c6e902be192c8af880902be191c2b7856110c628745ea889d113e26bc58e8a6f128a08845444a1d8c8e23b46874863871e2502404c80902be192c50e480990c6057c3238a9d02be191c15a84631eea4a0c2b08809128a2f5444e889f163a089c544480982be1bbc35c88091ff12a2e12e8b02951348642eb83dd07b6080426e8dd882bf057c8554a4b912e4e5c0a3415f82be193450ec6e922bd27162b3801282bf159c0af4955826a00ba403c3552729057e0af8807183e44743208c1b056a218c53e91e90ac21b545e79283242e2552431d48928520ad49f08862900f42ac0af8807069a1b8432094892852044c4318143138a2f6c61f86e30a5e14ec28e925317fe16e437b85ab21d2166a4e2c2b527c1201e32090ef100e0e5432686e922be250615a93e1289247a423191b10d9a1b542fa947b1e52506c8b4902500fa0b24697848a900f1904374880700262bbc544894112be0b4409189c492831ba42b78012922f04cc00348078c9a245c1cc88071a3a2a3c4b292c30ac22f8248bc64d143a201c4a08a4a900f1ba44038917161a52644974a4b88c651f250ec64d0dd245cc8af49c58ac22f6a4a0c3bb246641448c4415fa3e6057c884905682bf0ad48c7815f183e2ce41118941138a2a2c802856512c125061a6838f19e20e0a0afd18f0dd219340af911d100e245c85a8b0c82bf463c15a92e312822b8c5968a4b14fa0d341c7835d070e287484b815f183a092c4aa821f1eb9292e1a1835b149604741cc895494970d0c4e6835b04e604748894941a31e25041c791989283463c5539199073225047a58a4a92830b442b08940954f3d2c5535199856a47a48d8947b273629ca8c7d0ab0dd219348af8395056a4b8c8bd918f1a3a2bd28c7d18323fa0b4408e91899a3a25928c1c39522e5057e041813902bd45ee1a6838d221a04041c35173810652520afd17302be00ba8b9c2ad05020b2209cc2910271457e68e8916a23b2de43268c1ea2274bcc4aa510d910a4f3a884c64121df347461f50ab9a3a311a82dc33122c927164e28bdd23c22a2a82bd1fb18753f3e2978d6a9f9309141f74f879d1a3e168788ed69edb43145b54df78a3a068c6fb4f63877608649e54f5b814e524a7acc2d3256d38863938e209eaf19cc98749179712245c5cd4f53a1564a22699cd3305c93d462928d6a9e971a9c9034327818a0c9c04282c69e8b15941254f17818e03441234f119e2212d42598ec89e233f2425c8eca9e1f0c2c7c443eb87d607a2784ccf10715201e4038abe9dcb050ca44452ba1e20b1a003c0070a5520a600388289db3001c8774e9b800e4472743c0072211392e0038f628793001c1e44ccf800e333a723c0071ed904be003812e9367001c4d949b1800e26c271ec0071f0935ee0038f169753001c5d44161800e0582465c00711950b5600382d48f2b001c3ca467d800e19f23ffc0070ffd35ae00392f49417001c505400d800e0032697c0071a5d34d600393c882cb001c0b24d31800e52a2686c00726a51f6e00387da999b001ca10412d800e04b2272c00709c92c1e003937c9477001c51d4ac7800e4d9a4f1c00726d90a76003829c919b001c82b4351800e0d4244bc0072665221600392e49103001c6984839800e20e243cc0071999218e00389e290bf001c5834289800e0a2206ac00701a900be003802e90770684167879a901317fc29c4807956e191c55e43058cd6029c18248019a1a1bb23fec66510c51fce1dd83b48f2f10748c0478796d64bec5c3473b844624b21fbc00726050fae9c281ea8693001c09f933e84fb0fcc21040c987e60fda035c2990cd24d02033c24307d5001e0358067000e0b2a060c6631649001e1ca800680db1c9c8af40699c96175473a405da04e34fa011c5a71ad5001e0038e3d100e20248fd8800800f21e42b38006802f438c3a08a2e800f233442f87fd044e032471e80c1049e220443c880900da019c2b080071c9e394430d88970a7e048c886883a800f217c3fe8227019238f4060824f00d205c400b80070f0e1cec868874310f2158471e9311069201b401194b9001200dc00d8eeb0f223d4200dc4db08a5005e034817110f2158442f87fd044e032471e80c1049e2204403834900da0174011801b06ae05341ed83dd1a1e3bac0fe831901d61fcc26d8796800f01a40b888790ac2217c3fe8227019238f4060824f11020d24723827d002e001c3aa427d91021ff40648e3d0182093c42f822710f2158403481711c8e4c44011827d1a6a1e4426d8885158d34d626d8ac70c363d4a563c349158d09f644087fd019238f4060824f10be089c43c856100d205c47238807006e) (ReplayFast.packedGroup 6 0x265c11389be91d323a48ed891f1659364e0758e60937711b44dd422f81d208ba484c0e112110ade2fa82b69af308340de43a98e420ea26adc02b1af1009637e80248c8b17bc322454381123ada294c5291d1505862a181609aaf0ba47694d4780be364a691c34d2655343e18890ca8eab11dc3aa475d80721d723cac01f0f2918b6296862c942f039c50b405b83ea016a4ddc48128c508be0fa822e932313bc94e4737811a1cda14ec29d06a123a64c888e9044e26ea470c8e112f51dbe7e5846f1fa105462ac84a901a205443b74cfd80ae11322bec0d10af922161a6838f056a0e1c3708169258a2212402c0b5207620142ae4cf182d20fda65fc5e50daa4b84301448ba90e122a629c0790de114ce2da81e488bb17cc22e84270a665092623cc470c7a314a63ac437226d31962318ccc983f453c16349af8cca26bc9fa4c1d89061572536c05114d92f961a8829105022f821a8c36506da04fc1a8436b86920daa5f0c34906a20d9a5edc055005d2eee1d3901880f710f403d4bb18cc63192537c66521460a3c5378306975f199421e90a2968b26bc1804b3d8cde355a59cc0ef060525062dc8940962b068c1dc4aef8cd62c92553c5ed24992a7636f8f508feb1fd423a847b1cfd118629285a70b36168423085cf29352a560a580049523169474f4a8985a614e435e865a92d7105c5d848818d1e11a431b46ef857a0b041c345418dba181c2a04645885e492a193c2cd06ea0b1a14ac667110101e603c8561064d085e0d0937880f716d43338d5d285e04cc10b407980f201ec14a86450dde190467c8d1d152920261ca806c900f19a4861464580f201ec14a86ef0c82191468e896b242e2fa2377c07b00f20a548fd88088c8b15bc193c07900f60a5419386410c9a201a193cd1d1736191462942958dba17b415a925923d244149f08dc108d24cb43778283064e1a62141c295050600ba193c60f02c60c9a465cfdd247a0a5401746ef856a441423492590732506c99446e98bde17c40a2431d8cd238f210bd13f0dba182c36986cd063901ee03d80cb00f104462c580b480f701ec2b0807b00f2198427282170221117e04183990599085e357821709ea13dc8b441b386925222088c07900f61ba433084e51512490c5538a9d1522232c1c7853102d200ac00e8d7908be120c8b486ef022604440d985d122e2031c991938b015a02da377c6ef1a3a1aec372835b1529117e0b4927d23420b0424586af08be4d8a553c8cb0cc213940b48387070a00ac00e89b10a624c8455383d326924e4c986862f015a37c49c54a8980f601e433084e502d22a749218a9111962a2430984131a3a1bbc35c86e50a722fa2544d1a11a3a0eec4788a88954f0e144d891ca953b15bc03d4a9180f64fb403c4a8fa0e60b82544c6ef07b64c4a537d371228d27e627a848a8ebf121415e91048dd310d4330919f104e4d4485189f90bde1d7c53694a709ca482446586e9151244a48b482c114dd2a2681d85511bc51d7e33084cd0ebe1354278938c94db4dc405446e993f217bc36686d30dba05a42aa8db7225101ee03d86e91a3a29b48fd8b9092af264c10f822312ad29b63228c2b0a0a2eea2a0c5410db128761068a72935f47bc18148818c2610bc44046e9943a01ec3748079017219842c0843d0b663574a17860b273201543a287db02d245a453691a10776347447883db135d29be8d089b1272529b60b491a1124e355a50ec56500f201ec374866114da10bc2208897247a0e640178d490a622872536c16700f601e433086e9285e182c36986d50bde468450ed35d1ab6249c3574a0b918213324d7cb450c8a2c5203dc6e900f222cc93f80590bda198436e807b0b0244fc29290651a1925968269324918b198c4624955975e30e244ec34d2656218e826932c80f347ec03c464b82d24caa03cc64b00f243ba325c64b0ac2218c31e80791a3a25ac5f49217291e2a52431c56f0c9701e431e864b100f34745c847ff8b4a1c2a3dec5250ab91dbe44584ef0ab1172e2968a6c8afb008ca04888a8ab3149c2d3862c88c31b7c37b85270db108d60d18ffa82bf1b5c1bf855c828b05144aa407f869207aa03cc15f056a4f8403d8079072a45ec21f82c5292a012c44b829f07060e1c2fa82af07a20f3c10891e908d20354a37907f2246274203cc15f00fe08d403c8d1d14dd08d603d823480f301e403f8d1d113901e60af807900f601fc68e89650abe485c4d740799a3a01fc50e815f00f6259411382b500f218dc7a385551e1101e668e807884231b4c2ac863480f3057c03f807b056a01e41088cbf143a4abc4b24211856a15447ba40798c2a0ad49f0815f0d1e1a4403f8a1d00f625941138461242e26bc108807888c32a2c581816b040e472c67e8d471a461dbc3de90ad054d01e629286df0d221a3c15a93e118ea45a49868ccd0afa035403c8163058e0c76667854a842301fc0af807b12ca485c4d78525056a4f8436886d506aa0d4c44b857d0dbe058c2a58ccf21ea0b1a0b1c05924dd01fe0af82b508c651248f491b102c60abc7ba86cd0cde1a44108807f0b720c748ad80d50102122c2b082c71a5e069c9f480a101e608642b385b908c2175c59a431d8b96173c18e446181aa0204163848b0ac2154c69793e90716069c05083bb21a603ca03fc2b508c645a4666807d058e)) (q (ReplayFast.packedGroup 6 0x17ce20b841b1765148e20c841b174113e67fa8e3e82f705ec85f44a38442087c599445b8c7625c21cfc95b044624921a4c6f70ffd0c6e39d891c835f03140d7428b92ae248212cce0f111231320c5cc571c1e3112098c1310ade04b20bdcc470c82191c61f41318262159c0964131871a04c4096839f1a324bac1e8817b049248a437d8143079e0eec9049095279e0a4c1408273110a062c03c834906d21abc3378eb303bb316c5e28bf51cbe31220c5d3cf06c204b484a813124120e7c97583d11a3205ec12481430dc248a437d888505260f3c1dd829105020d241b483c90d5e19bc0c58eb318322f14624921d17e9062e1cf813125d648249e783bb20f60a4c1458cbf180a289457a8bb52162310a0bdc081292a4dc2098c96b073e04c438181dd07dd04c609693cf05020a444b5813104b20f3c18d83bb212a0d8414986e1031601e485f910d0cfa05ec8748aed1d66166c2dc871a82f72bb40bd418b825a4f3c140829112d604c412c83cf06360a2c1e883bb028642541b08293073e17cc2518387057a13e42fb845b230e062a27cc6e10791128e1dd86e10aa6155499d91e70d264cdc85b818b0a4613e20c5c6cf09462bb486e87b703151b3e37586bb0dc61b945168afd1bda313a2f9c693065d0c6e23191e9056a18dc2f990250d3109661cf93cf06c20e0c1f486f912d60f9c0ee8c85051643e410c82b50ff60e1414982810dc2154c99d8d050bee1f9c3989095279e0a4c4b5814303860a2c4f48079206a42fc18d82590d9d27a634989e915da3f847a48faf1dae024c7df49e98dd61b8c91c86e5145a30346278c3f258e2fa23dbd2d30f6d25ae37093cf05260e7c1b0896b0c960e1c15a8d23070a0af414589e921f2162c43149e99a461b841f7899b8df2218a4b5c56102591cc61f487310f2f1be487447318b6e0acc1f381db09a5062e0c58bbc8d9f1b3c2848bc5174e420c5d046cf97ae2eac610879718510e8e1d18a3889472f046228c5113362fc21d1c9db1736433c5e2436d883a2fc21b4c5cb094628ea18dcc151ade30ca17fc0e100721cc214bcf6b02e63c6a12cc18b0922286c60192f91815062e5f68c4d0f2e3102096c18b0da21be4096839f20720d9c815941c83170e7c0c541af8fd60bfa0c5c12d07aa1b840c593cf071a0da41a682bd20560f9c1d183bd070e0eec878808502d233e41ae8281018e035c1fb8d2f208222144f48c6921d2004c0d786cf1f5a3e7c7f88fbd1aae09620d7c31b1d1e11bc3dd8347052e458c7d78fa11f7e3b5c0d78d8286373e747f3831b1fd1062e982812d03160db23aec193010904b61cf812d00da04b41cf93df026e42542c044d5868e3ee47e98e791f9a3f5c071c0e30eb90a5e5c58b9321e62e5a142c351050a0a5c5f0436596ae2d92122c96b17b904b61cf82450da20d94145839f025a1c9c12286d106ce46447694245a7a60e7c1a6812d048a0e1c71086e1056a157c44e42458e4e0fa41f782451c420e0498441d19446192451a412d873e069409641458dfa1bdc37d80b5284e1352096c39f1dc23fac1a68369071a4f3c096839f0dc233e4140814515e20f248f381d1202e0fba0a2cfeb19f24f3c140834d071a04b41cf85b31556479c2fb842d02891ede61e8def189113e627c80d4828b132c26687010cd64642096d095073e05141a686e118d20da41c693cf05023fac3db813502592d663498fc8828b0d341b481450dc233e47f58b5922c2312c3fa80131cae432478f4b5999f205147f580130b020e3409a834d19f205141ae8fcf279e2d2c1408273073e1b845ac8d2f16b93fae44293ce825b1b842c08b1f081604b27e7cf4b0fe93f261a38fda828b4254392839f07de05140c7838c828b1c941cf83ef1cb640b42c0834d155605149224fb380721d527d8c1ef03e2161c84d85fa9ebb15448ef8d069ea3106c6004f4b8a924ea278fd07117213b7678f817502e63b72790cb1f0c693c268b68fcf005d112e015844a86db51bc1b64e3f97322d7c2848b7c92b34ec471f493d926a24a4284892c927724f44ac85071275128e25180d48e431c8472e4ac98bda381437d860a868f2b241a3493d8a0a143449e46199e12186430d8fd29e133e4430b8f9896bb3f2c25c8ecc96b32d745ad888916b11c8623b8f9087470e8c39083ee86db40ac1b643a180ae112a0c5c3a10e4a062c82c4e679f663ec42398e6689ab13542554e5b818a033c1244e5797322dac5c78b870f2e2d7a729c0c50fd538d672b8e5b0caa394a5c6c03500660012564ce3517191fd63fa8ac89da7162c1f446cf9fe23fac32a8fac8d0b1a1423786ce9d6f1c9c7e44eaba6863aaa592c66716493aae73b84771fa1104636a8410828b1b542f985f5028a0d9a74fc66b0bb12e6e4b98c370442276a5c6cb8d17353a2e1698a129cff14145e0418b83160fba717c41b095f14e435e8600868f38bc5cb40a98dee16ac5d640518fb6225c55540079e4210f42d9866726ea13540288007068e02a406384af208d398685d86ea9c7b3a8c75582d09be33c8421e83470536001a4d9c9b301713766072807294df4e9c5374db7887a008a437c6f70b4a21ba596d1bd017126fe10f891e932f050409987da92cb223456381b0928b0c3c9e648ed92ca0522189c8ed062625123e7c7cf10f123868ff88e08dd335343748f20923f) (q (ReplayFast.packedGroup 6 0x284c0928976940709e495e49fb814203ca0b5c3d102d60e224e8c977023a23da4e2d27714b9266e15a8107122e36ac9fe82c8932f0d549cb42a582d60824152496b866e14a24abca1f11ee08844bb493b870e0e2474483291e8d245e1aa81011ff923b654d863b152513e627c8c331cfe2e6246ec5b30995227602a829e8823119c208468d86a61a323ffd45f04f91f9e4a4831321e61e0a3eac53120451e5e15a93e1058a225c9cb8e468f2726c41e9939301a2414a3c3d11b20de0e0a374c0cf01a21a72371c30120de0b0a367c27f051a245c723409f813e021233ec2d118b221da325ca03280a00321aec35d060d190615a92f28c5f1b6c952452b89de3d4a0b0c13302c10bf617e852a8c5b041c4e844e988e213a20c2c0e9030915f61ea89568a9f0d4c6bd43a383de153a0a8c1eb020642da09ec5ad0a4e15cc0a8813d0745156633990fa8a47034c83444d5872e08ec1f744cf8da6265ca1544798e4e123a1dec67f1c01019e393839700cd0e96221843100a10e8e0a88022871f41bca1a8d5f223651ea1b5c05310f5054619b815086cf0494730435d8602168c06282e686931b542f785f106d50a4e391834885231c9c1a442818fce096212ec951092224fa12cc26518e1077639e927483671b54725418b8226001e6db8006826330844e382231675041e083834d0dc204c41c782b507060e1c0b5825d258a33c209fc41b220504e63248e2e826b014c1834107826a0e9482a8139020e04c49f28393291216dc5f28137069a14bc01085630dc215b41b2813f1f361c0437c90e918d2134c0ec8cc90d2613543498113207a1b8c3b78e670a7614fc351851d1ea104fe3c986f90de904e609a8571285204e409f813527ca1b84148814913363e6a09fc563026904e62c28135820e1b8409a813f069a04dca1482810272062c0d987970b01062e4628106827304d4a14828104e633e41ae810718a604c40ee81b30272128499b85b915da25ac0c58da702f504e6576896b031605ec5b2813883bb04c4629942904e60d7467c896b0526062e0c5825903b90a4e67c89c483bb2bcc511943d188104fe772813582620d741c7834d027e04d467c942906ce07741de84cf0cfa0ac484283d283bb0d341c783670522041c33181310dc223b432585230df20e148ac86ac826b04fc083838f06ba04d209fc13106ba314c370869315da04fca44942904e60a4c148896b027219045da801302f615bc1df8df911d904fe1ae838f069a425c6298aed0d26041c2b0813f002638947d78aab107a179423c413f85261ba209ccafb15e6222458241078dc204c41c78107069a04dca449429027e0a0409c856d06ca077437b85ab160e14b468a90e90b364f742a9939105950776098838f069a041c09b9429291204fc09c86e106ba33e477282810ada0d942b49201088a09cc7cd86f907922f942f2840b0fea07721b2c2bd170a02120eec1dd0c0a0d9446e88890a122d6a0eec6cf0ffe2ffa09cc38f020e50a41408273291204fc0898cf91dca0d3462981310dc22e4c9b881dd02720e8c37b8b0721d20da499b82b1210d0e8e5128a2c86530ca45ae4139a69a4992083c1070dee0e3c1a686e10746416467c88630ab2418415682b1027115661a686e10faa227431643a3820e1bdc1a686e10ab2522209ec57d280a2a42083c3a30ade15b4629838f19f25224089813d0262148c158942904e60a445c98149020e18ba1d1c38f06ba33e4a44943917060e8c1c7835d291250e467c813d069a1b8429183931a46192c15e88630b160e12291c34d0c960e1a1d1cc5319f204f42919491171504f62b08563071e04f4098835d18a641640898cf9145a157c49d89fb074628ec5cd85e70f0e18fc5d54b9b95f6273c82e8c0a8f0f2e545af929316e9148e291878697172e2c5164b938c822e4c5cd4be1a26a31225d5d21f175626945659497174d2ed612c818a86db0db45e04b9b8c0a1af42f3853d17cd2e4ea51888918ae2f0472f8bf0907b20f4620455982a243a42ac46a18d4219625c5c6051b72179c62649fb93f62492536c0051c5205c475649fb91ee24fc477925112b525ae5a68b3b12d62d0a49eca31217a288a49dc9f713322c644fd90ce87ef24ec49e4253806e094a09ad059026a16cc9ef83f7085a4b6c5369428970b4d241c143f7869a0fda3cbc663084e529c3cb86b4913b1b8437e889c970750a433ec28102621b8426783bd02ce0ac415e93210b16067c4318139869a04c43708139099e059c9c983c90cfa00bc205855c8c5b34548f3862c8c5f0d3432583852726157431786ae96cb0efc7594b5da3964e4c2ce4b578c0623a257ec5e70c512bd633c929695e30fcc7d94a3b844e087c4e044a3894627ec11389c0945b31045d98c3d18924a4c6014a25946614fc20e8ba693f72494251899893d32e545af849116e925ae5a492f913ed25664b789710ce625ca1cfc39f11dd255676e89591c6d24860268084907b2bcc1698a228afb12b49fb857d1079091646e8244910b2fb47458ad48dc71b8c8ba8be28fff255461c8c3f1876349c60d44118dae10423dbc63b261d1cee37b910e8e630314063869a8dd70af475546e5804200b474d84aa8dc72fcc89c8bee8be739f423b8fde8a47148c2f98bde8d9f2e0c55b89fb0d122e12320caf3188a2cec62493151879) (ReplayFast.packedGroup 6 0xa63ecf2d282a3e4a628c0d7018622c404a8e95199130f62a98bdb92123c52131d0d11d1d000e00181099f2a17547aa80f10595000e7ca80031f22098c76081091eaa03c4242c40d1aae3e4a206c0f11cba00cc26e873f1396031c25884b924ba3e3a084c08700ca1cfc08481851f161a9c7cb41098212137439f8f8b06163e246cc87cb0f9245048b7840d27763e4a206c40d1a5231f47bd440d896212e488084011f1d04267cc8f8b010e019426e873f01ae031c6c48d8b06221a946c981850f961f243e38f55144e45bc3c481830fc603c412981ff1f1a3cb472e8d571e2a00cc7c9810918a212c425c8f8f081a099469a426381da0b2a129ce5d04a63dea001cf9509ba000c2428f93080e098c76080ed1cba3e2c1888d991f321f2c8808a27098235ea131cf9509ba098c3ab87691a45098e7ca8003090a3e4c2038c3d1cba03c47c58f5506220c2c7cc8f89220212c481d8d29116216a47bd8ef3285a098c5ed4c3d89ba3e2c39f8d990f9618ae5138e42890b137469187cb0f92289c8be916f1f161cfc6c48d8b061e0c441858f8d1f323e246db8ec1096a34a47bd82630c563e3c02c8e431cba03c42428c3d1ea918ae24b88d50b0616240e18d791e59121606383ff090a00bc235862b264936de7c480ed1cba3e5c749913b1ef535ee1928f8e9a471cfc6bd8f8a80073e5426e873f1a463b0407680ef1f1635ec72e8f550e7e035c0018555134d000e02f87cb0f8e289c02d800300e5366639f8d7a9a473e5426e873f01ae021c2aa8f1500c207fc6914d838ed235eea5a8f969aaf397401984dd0e7e5162691c78920121f1c2c18511096212d46914cc99de633247c9473f88da031c6c48d8b19f23e5c240847b1cba3e3c07680f1009a0ffc2a88f8b1d823d5423585550a9a3e5435385d503ea3c54030873f06223e643158d0c8e7f137404380d70e7e402425884b50b06348e8058f9299f33e4467ac4751f2d33ce7c7847f88fe3e5a664c1c3038e3cb40818e2c98ab154c4d34c51812a070c6eb4c4d8aa63c5261ec8b11de50d261a48fa2987333d4679870a985318ec94b4b07872a2c1a220c6dd0881302e86b83e897cf1a4c7ed4bb9907607a2491d19f017118de15a90d50aaa18dca0d947c84e309fc138491f867a31f483e42958c8a0a0c14a457d923e248a145c57d05152ec61df8c38971f225c1c14b439f621872596c5b728e62cb257dc0a70cd20a3c1834a93a3c64612060c0c115f528b62489254945716c44e7c9cf07b518064e68273155e0b3c9fa44cfa38a434c44c40c198aa33244e680c116860efc557827315260b3c1758a2b099e0c149fa830118a231343348c3d145a374c2f486a70c012a4e0609165168528b60608b43077e133c2da90af139f086433e49699e160cf23f9c6b92491133e4e780c11c7a2d0a219c4cf017107ae2099136818307ac3818afb145a030409b8a93068608ec8da93d103421fca0f5c0c109aa28b2060ccc901820b4457d40c198aa044c1c6944117ce28b42da8561171e33e46148433181625a42dd85d7043205bc282850d03d607945dc8c5121e2373c39285fb018110ce67c84331772044c1c6944117ce30a42b08505171d10ce089838d28822f9c0118413176210f42198c3d002642f46264cf982260e34a20855f17cd28b60838a9315f60d0c4e7835b145a047467c4d15872a4cd267cc56512d133c688f865a9993041c5494cbf820e242a638c597094d30fe0c98b998a924dfa476c8ed15192da600f9418804f2b5c0134a25944a278255ecc3f1f45296e96c8972926b24d46298b98926b296c2b8893494b7296c5b48abc98b3092c7734b698686158c9478b6894b7041c52d4c4f9b7a2e3a625c22520f921265ce8b13077e2afa14dc84914890a1e14d8287005d2e365c6807280e32e340384c4781de47ba5bccb8f173a19fc5ca4b3180ca02342709144965f0c347f14a8b8c76108a4dfcb79044e2c324c9c1eb03ce040c9fe457d82da264c2be8221165d247e48f8221137e2cc209ac0590269058e15a863507fe2a2c0b18d0c988739cc73a85891c8130fe1318a8e9877098c083829e987319cc92a871b0b123a8a60dce5f04e6489c9fa866f25a9303636694368f6f19c43db4c05a38637ca317c8f705a6246a144d3251b560a241b0862e97ff136425987b2930b11bc4c24bf381d6423c4f982e9096248aa4bfcd4321a2139c4bf877297df120423a8e7a889700742254be981aa0484103938e97cb017c0328e7097c745fc77c4a4ba1e24ff48159316866f0cdc5254bb583fa367a05bc703016e07a410193fa97571d9c1624b9ba89a23da3d6cfc31f523c0c3d68f40972700a400e829e97173e442738f94970b0c4c4a486790f05174668b83028a5f14bc9bd855d09de17425c1d47112e1133e21b84cf0c152d1644b802f079203343ea4b3996722d123c9c28f104e19a49d38793060e02943ed9269005d2d9616792628fab0d543ea4b5b96b623da5aec2430e4e1c542dc85e296b724fc0a5811f015e448447742d98dd20b62583c2b50bda1b7492c8dc11b3218d427a93d705060ffc305941b05651e4e00e802b02d214c43c98d3095231bd4380908b1fba1be42f686db056a44146cc849d87fe0a0a220c5b7093910be2178441112d134656384d09477274c0928bec945b2f9c09289ce944b)))) (q (q (ReplayFast.packedGroup 6 0x3a3a136c16d00d63e44000809300b63d540ed8ef304da0d7478a80ed1f1e075c79680f903be4c7c7ca8e8f213e1efa136c16d012643c4236805b00d607e67cb8f5507aa3e4426d80651f1603ac35381f91f32186434387a90eea01e432941f99f16075c79680890d4e09b41f18f8d03f20c3c5f9426d9e5a0fa456b8f9503f609b21aec05b1eaa024c023800107f6389a1a7cf912776115c7c985570c3101ae049816d00d6121c878406b8126016c7aa816d000236246c58e5d00d60d3c77985c703b643e433582dd06ba101c26184ed0bb2080c6f0435da1f2171c3cc83ac869f0d3c72e406b8126016c7aa806b1de60d3e0b883238aaa3c52035c3ff02da076c87c84830a920e84035814a85ab397401980571b16100c202840107fe34e47c98f910e42331c81b4263820e07ce0808b988127024c7c7805b1eaa1cd416541c781be41dc04a40938126053e23d8f968127024c72e8f8b1d8218ac25c87510f961e2c6948e9705d20bb47bd8f99191a3e22049cec10126012c7bd8f970bfe07cc0e3814e83e705b40009308838f12e401f83f304c6108a0a7c4871f21024e0b68001010a3e5c0838ec1097200fc06f805b1eaa05b40008f8b058a1a9c0498f2d0406053c28987c922de235404b81c305d20bb412482471f1215cc3938c3b203e113c1898ef2829f136c26c84dd1f223e4c3bb8f9481271a9c25c80df00b63d540b68001029e37ac74b85190a263e4c7cc85d309ae13740b28f951f1a0b5472d83230386024c7c4414f897200fc06f87cb0f921ed48b788d5012e070c0e482e905da3bcc7c4814b187614dc2fc842480b705b4000805b1cba053c78a816f1de6042c07680491f223e3c1f9846f09b6041c0748f97045e3cb407d834f1d82071c25c87d111aa07cc1d185d50eae305c7c587691bd50d3e0a78f1502da05bc779805b1cba012400080ed1f1e042c7c883f308de041c074822f1e5a136c0f8806104d9098e13187b08643000425880ad1f2e3e2c16286a717e60be4787426d81123e5c7c582c50d4e2fcc187830b1f1a44ec7c4422f8206051c0a681c303b214dc76081f389721d8a0a7cf9702da016c72e80010aaa03b42a98f911f1e3e545c584711d1e1754084d1410f9652d47c540ed89124c2202dc21900de269c2aa805a81af041c0a5405b80de086462a8b8b1f2205d477989a7020203840b6810717323e3c818803919822bfa001c1070299000600181091eaa000476080ed1cba016c0e180d702da05d4779834d009e0cda06bc0011d8203b472e805f1f1607cc7ca81091eaa07d42ea814f09ba000c39f80d7018642943a087470e961d6c3b48d9704621ebc796832d0fc5016e7c581f31f2a04247aa85d509ba1cfc02d8d830f09016e0008ec115e23e2c0f98f9502123d54001822f07ae0df47c6400183e63e540848f550baa137439f80d7010e09b428887c90f8e1f348b7875b064208bc04a800100b63e2c195809886430c8477981091eaa053c06181c3038e1892136c4b904da3e3a190c1f31f2a04247aa85d509ba1cfc06b803b03961f447c7826d25ae0252136c14f018e12c425a87531f25042600180c70186031443c8ec11f16042417482ed1f1209b416f410982121d4406180c5018e21e476080f11cba00cc0a780d71902455c04b8f8f1f2612c43a9410986423bcc06180c5018e21e476080f11cba07cc7ca873f2282289c72281711e2a15547c8810927761032190c14f03e63e543118f2d03f6000c06180c5018e21e4760808701e239740198f8b03e63e5426e873f0ec20c3c1858f8d06423e220a7c583090a170c796834f1d82071c0e48f551de603c40a780550585053e0018583090a170c796834f1d820724779810503e6222c0a7434f83e6000c36b85830b8616742d4870911163cb424281c301de3d540e28ef3020a50e4a4e8361069e0d722e1c4850386000c061949a890b12140f98108890b170c7aa80f1176a3b040f984851f2910362068f928b872ed476081f31f2a1374001873f01ae08642ea81f50b8a3e341be8f150fa23e3c2e187d30eda43dc3c281a9045a3bcc6bd89a68fa312e496b88d48b8b07cc7ca85c5045e0f5c7c545c583e63e540fa85d509ba1cfc3bf87850fa21da42e287af0e261a7c64a8f98976b07cc7ca84dd000603bc7c58f550baa07d4578837d1f1a0f5c117877f0fa2170a578c1f31f2a03bc7aa85d501da035c78a89a711d61e045138bb483e72bc411c81f31f1e03b4760803f09723a3c3dd917d22de3142578c1f31f1e39742a88af11f212ed672e873f214907ce0f984db047315447c841f3800607cc2a885531f223c545da8d791cba30f469f8f55204e17743a78f2d21fa08e411f900c9af32ed47c880030e7e035c06380c3018a03c47c58f5503e20044188830b1f323e2413682df1a2e10fc34c4bb580062ed40788d931ea92ed60b680031cba05c4779810500ae15241a6814c829f070c083814e83e73e340f98f551f160c3c6bc8ec101e2397401980870e7e035c2a98bb51e2907ce7c680030e7e035c0f98c3d1cba3e2c18785510aa63e4478a80111b2705bc7798d7b820e041461f4d7981da03bc72e8f55187b154461e8f909aaf13647c94c5181da3b040788f5511623bcc06b80c3012a31440e181c70b0618963128f2c9a4745047474cc98a22403c7474003a10e) (q (ReplayFast.packedGroup 6 0x13046ab851082ab12047cb41438012070c2e981431f1e055472e817d1eaa07547968103009211b439083ff13b20a742b58b98809303640078e4500921d1c7ca875b10e107560be808f001216c48df417d82aa397401981431f1e015c0e18009001e0754796817d1e2a0b5411580db0962229a115c5550e4105f607d81f7001e1f7c72e803301b21d346d680951f2612c420088a682ab050c7c780010211050e06f81c30012174c0008143021607847c8846d09b61f420a1c1c3001e22e472e40e183c215cc00140db9c8a036459f405ba1a2350c229801502a90126074800f006639143a1874722de1d6c04a8dad01b612c463e4003820201240be8002801300242b7805a80bb3974007881080b70024236805b001e000402e8f5501d2050c7c780e11cba042c0248f91020e0fcc9fe822f02023cb478a81f3a1723a3a0a4c0e9001e23ac3e887851d821da4190851081c3038400781431f1e4eb43a3875b1eaa03a40e188b91d82076479681ef045a175461e8f9482873d540a182631e29050e00484831f2212244848e5c81c3016c06b405d801211b402d800f000203847c780570912120c72e8f9102860b740a490151f2a03d478a805d0ee5050e72e80e51f22003c0e181db03aa3b0479680331c8a1d043a182d722de02546d684b11f261004873829d173207cc07a8f1503ee25fc0d694131f290386004846d00b600040708e5d02163e447cb810707e6136c0a581c303b63b0401f84b911aa071c059875107621ed454540e1801e00040a14009801e00040048f8f03c239740708f55031e050e9d6874121a2350c7478f910aaa3c543a78f2d03aa09a2070c00103c239740048f8f08fe003c0a1822b025a08dc2b880e0846f0c6c471422b8286038402d85710295050e00081e11cba03840048f8f001e070c0a188b91d8107860c993a4828701ac0e182190002362c02781d903c23cb40a1808903de24d43ae80e9001e397402f8039275a08ac3a087470eb608b4281878902ff0cb47c541438a1e3602095d1c91f2d03860048f8f00b6003c2c09017032605fc7aa8e5d1e2a038401c812b00b616040c98e5d001233ca095c0730e82350c74e400982563e4400081091cba00240c7817f17b63d52004c05b0002042400493a1080a11144cb800f1b12362c7a5937f0b020a241a483f68213064c07640099cba04ac7c8800f08ee00247aa8c3d12123e5478a85d502fe24b2004c00f02563e4469f902701ca11dc26d899700ae016c0c7800902921f0c0ed874b1c8a3b02004c4b1132e04ac7c8805700b6003c00093bb08a63e4c1f880091ae612fc56383a100e63b042f88743021245bc79680950e9e070c80a8f148257015c02d8d891b161fb41ff84470962050c796812b046e00a408281011e2a091c2f6916c848f0ffc00788c108d64d844ca8f9301a6135c7ca874f0b121dac8be849b05ce40ba11bc10728b904ae02d80570fda36246c582370256181c992412b800204ac9d282c8846f016c02b87ed07fe00bc24e87948287016c02b87ed02061f6c1ff84470cce050c2db81d9119651da0a1c0570fda0ffc2238667020e2152084c10303aa3fb4096885481773a3c01f84b90ffd016e2b0805a816745043e58f8b01d61a9c4c240938126513c4b140938c7a116a02dc0930962158c2b2805a812715942a48f8f00d614dc0078001125a4e9472e8039275a1d043a18d430eb209f42108f91002a154449c85551f2a16fc0aa8f1480d70004237847d1f22042c72e405b8a923e3c089800f000212e476090f10b4639740a1847d11fa48ec49b400f801e042402d8f5502da00041ae85df0491003e084806b1f22136c049805b1eaa05b40008d891b16003c2e9835d048e07b411b872101660bec0b680010212016c7aa800f06ba091c11b80b301761c9c1ea8d8b1b12024c0f6806b1f220ba451b8f8b2352094a1aec05b1eaa081c102838884db157c0a54237801e174c084806b1f22136c049805b1eaa05b40008d891b1608dc0f68e5d0e42039413682fb8ee2485425880530a223e3c4e487ca84db362c6c4800102da016c7aa80930212003c11b81ed1cba039439383d500d63e4426d8065146e176417d8f7a83db236c74f912e801f04240358f9100ca024c02d8f5502da0004124824b03da080c104820707aa3cb47ca8f8d0112003c89782e9128a3e2a007c06b1f22016c7aa800102da042412482051e2a080c7968089040e3e340f6902d0496396c26d80650126397439080e502e23bcc2e384b125d63e2c687830f1f32451434d9141001d04260358f9109b60194049805b1eaa05b400081db03ae077c7798f2d021239743908171006a3c54102826d049e0d841ae8f8f07e600d43aa436183f6154c7ca435d87aa397407280891b12362c1ae93b71f1a3e2c187876086bb00043f284c91ef6455417dc2fb1f1650047c4426d8126016c7aa81091cba03940eb8f2d03be01ac7c884db00ca00046c48d8b0bba17847ca870b03f609b47c780530fca132405682531f160bec5138af71f1109b6049805b1eaa075c79681db1de6042472e85dd1f2a07ec2e981711e2a081401a806b0e4203e40448f9107e6039426d80751b3e272c6a3874b061212cc662876910f23e4c28b84f10cf63e62084c09300d63e4426d816d000243c423680ed1f1e3e5c13685d30212) (ReplayFast.packedGroup 6 0x3c280401180123bcc0078001002a07d400880e90baa3b040598f8f017a12c48a381c3045a1e0487b805d0036042202ec01503ea175400780e900223b040598f8f000202f42589147038608b43c090f700ba16e410c800d1f26002477983ff01c216d468381e51b9e042a05ec0111d82017405e806100be3c5407c8e5c817b00542ea80e9001a3e4c27181f5011a0024779800f017a27d40e181c51e5a03a40068f93002a138c0fa808d00123bcc0078c9d22223c5205ec0bd1e2a03642aa801b80ba00447608f9100361c8407cc18721e1006e0068f9307f2006a06cc0150baa03a40fa800d1f26003c3c087cb046205fc80e40bd9f16002477980150baa03a40068f9309c602f428a81530f9502f60048ef301ee00542ea80e903ea003c19682310f0243dc3b940b380ba004476080150baa00347c984e303ea0024779800f07ea12cc0358e5d029e041c021841301d214443e587cd0f6a1d6c210822d024a070c8a98a5680bb00542ea800d1f26003c0598f9100ba3e3c03584871cb902ce23680b300ba3e3a059c00d1f260fe400a85d501d2138c25985110f96006e8a0801a80bb11b40088ec1002a175407481f5001e0004244805d0f021f2c11681c302fa451a00acf950aa23e4467a801480931eac50b879e802b3e542a88f91001a3e4c0048ef30aa64eec06c8f14801b00547aa800d1d8200460048ef30396016a006c0151eaa00447ca81f5017a00547aa80111f2a175426e80b301d2131426184b1001a3e3c00780011b12362c11883d500921d043e393ad0a22145472e846d0d3e011c87883fb0ae2124a008c239002a3d5405e84b100123bcc0068f8f001e0044796808901f207bc0e28127025604a4000830901aa08547c6830f1f15049e23784db07e6019407480430f1245144f990c70eca1ec48a08127084651841d84011825604a40068f8f08de136c00a8f5501d2003c000820f01aa0c242a98f1503e20042095c0bd001a3e3c23784db002a3d5407484b11f2a17546644129817a00347c7846f09b600547aa80e909620024779800f09de127c7ca80b303ea17541168511038607143e38f2d12fe465c78a40bd802a3d540068f8f00123bcc05e85510aa63e4478a84db08de2bfc06cd029035102f600a8f5501d200347c7800f1f2a07d42ea80b3045a070c46d8e5d275a01243a040b380921dfa00ac00d1f1e003c0248741275a39740cc8014809300347c790d11a863a3c7c8855100923e5200ac0151d8200347c7800f008e43c423684871f223e5c0328e8f09b602cc25883cd1e5a02240f9832106c23c5200ac00d1f1e00247798015033202f47c8805b01be12e474784db08de070c0e491411e5a1f2c1fe82a2817b037c2aa8f150aa23e54276800d1f1e0024779805b03923cb425c8128802b023c0068f8f001e397406c80150aa23e5402490270e8e04aa00ace5d001a3e3c0048ef3001e3e448188b8d0e8243446a18aff017a2e2c2808c4c801b003400a8ec0825313740a440ed91a601ca02dc0df00123bcc01d800f00b639740768f930fde36b2076c0150251016e09480091de6000439a80ed1eaa061c78a805b01be00ec0a141299f1e003c45c8e5d02aa04a47c8415591aa348c3a84143896a06a465d80948243136c090412981be0024779803b001e121c2a885551f2a3c5402480f70ed645bc41188d5012a04a47c784b10a6e01345144121897211bc0e3405b802a3e4a024c0091de6003c2aa8108801b13048ef80010982014c8a38401001e229c0068d730c9615942b180b907ed00367c88053098200048a3915508020024779800f08da12242b08e5d1f2e113401a80e509b6357c039805d001a1d043e580f521a207541a78f150aa6378a00ac401001e0004043805b08da120c2448f911cba2f947cb80e51c8a136c02e87410f9643442298457002a18640ea84f11e2a154c7ca80491eaa08dc090405b828600040aa8e5d00b61594076415581be05547c884db00123bcc01d8401001e34fc039877b0e821d0c3a590d122de1da4229801503aa3c542a98f9500923d541058f2d03f607240d580950b0612c4256404980123bcc0e585d50091082e2008f9102aa037c00780091de600ec039874b0ed2136c3a090d108a600540ea8f150416154c7ca8065010e000411784f101aa08de0b2830903063e32117cf9109b6003c0048ef30076037c039874121a2115c115c6191f2d07560078d3f204e136c0048ef300021d3ca2d87731e5a3e347ca8c7110be12c47cc88511f15016e6b98ec102aa10047c884db00020134042844709620024779800f0e6a061c7aa8f15116207c402d874c82ab10040048ef3000211b4390804d195e1cd40768565088e3b047aa8187096222c49d98f1482a743dc0d441438aa23e540a191df09da12c42608ec101be13741918149810e0024779800f000203dc0ff8d870a020c243b58ed922de22c47aa4143880213b46f0410b83523c52084d3bf1e29038625884b5088e014c760406ba75a054c5ff4009801201ac2b5855f01ad01ae00485d3001e00040e181431d82013c0ed81d91eaa3cb404481ef02123e3c074822d0f02289c9d68e5d021601ac0708f911e2a019426d8148821300040aa81091cb905560a18ec103b63d540ec8f2d03de00242e9800f038603a41168781144e0554852417d8962))) (q (ReplayFast.packedGroup 6 0x34744df8b870ae224ba0f6c1d50ad22e1a0eacd1d171107266af87fd233a2d3a0d6d231150a06ae84a890b035a2a0c0fc8a7d0392298c2838a570356191c2b68a84839307240d68a8303e629fc0ea93a714fa191c542864925210726543890b035a2a0c33981d50cd607cc53f93a7261e29f20d6c1ad0392295c0ea866503da07ec57d93db14fa29d42b192ad001107ee2b181ed001229244bd81d50cca15c400d88e10496052c18f8cd71b0216a49ce8a7483db072452b8a6303da158c00484170a7e0c7c84941ed83aa19949ed81ed24f20726543856d039107e60f98a7f274e07520f9c1f300f22a149008a830c864a420f9c61503e6499c54241f3a4022a0c5438a49262a06020eacc53150a15b448581d5150607cc53e8a870ce6277c97f8a5683e7314c54281f303ef0e6c54841f398a62a140ea8a83121629fc338839b0ada1a4c52b86431fb507b62b1800883ab314c9008a848397198421941c99a3a2a120e2d2c9214d06b66298a848357141c52b8561255600220c0cc5315d615b40c081ab15d6041c7fc8a3e8357041c51f8181035a00242b892bd122906060d58ab504e6071457481810c9a190c5758ae51f763f720e2c273035649fc572920123f62baa0c0c27315d2060457281ab18a63f747dd8aea8303060413981c50de22baa0e2cab515ce19c484a8aa524c64a5c16789eb0a0e0c1456241818302072c4c58273038a2bac0e481ab156a3f747cd8ae50e3a190c57441cb83562ad43338661158a141c57441c9835a00244c58125038a2bac0e48f030de63e6a0e4c1ad06ae052c4c581c50ae22baa0e2c1ad0012041c03c8367147d06ee2d98df0835b158c6298aea83572b8c0d58aeb23b22ad20d5cab515c6480457486490ac638bc0044181820e28fa0bec079001a05540be80c082ff23dc4f08123142505f6091809282ab01e4a25415383ae1f3a0a7c11d1381006e48785630035052636983c88037243c84a85690035050e339890a82571954485412993c2284c5128fc6824f184c30585ef0505042e12e896e8213041c52e40f9a6d61832076c90b0cfe2a7a074c055028d00f65338a9f007a29e2070c93f281623ba06ec9ef14720efc4fb40d98c32438205ec553192102ce2b2896a80e7047c54a406ba1e2264a02ecbef0be5016e1148892808f1b74403403da526242a01dc04f020607640a3401b91f623e4482801b11fe141401d88fc8037243c01e89050036011c4818d6f1221011e37b85a9248d00f6486803d1209006e00d8904807b15b428688fc8037089c00d803b8ada243a00dc2271202238410c858111fa141447f801b08f6143429f890d02261c7433188990d56242c479866f1511006e47e850511fe38bc483850d121a1c7433386b4802b16dc0538bb90609003e0168021053d0036a3488ec8013003c004800d141e48045ea80151f364e9c5ec8701179e3d5c5e94015801248045ea839b001e2f445ec867917cd003e5ec80151636003c1df8ad0802b4254004400f820e29a4004801507361c5c35d86e7001e0d6200ac009001a283c33787fd1ffe2f52006c00d001100461039432801b003484a8b1a801b2f4c004920115a20b4c4488bd5001a2f5c083839b14d22734931800f84e64f5c5e8400d86620b4c03c86a905e61bb433a86770d6e1aec654865f05ea0ee401e87b8801348845eb4001859600040088f55001a003c24381990e6a43c47c78f11099a053c49440019f2200347c980091de6003c67c93bb0f861d2c0008e5d006a3762000c01b0386016c76080111eaa33e400a81d703be44ac00083fa802b00540758f8a802b00347c98f9127761f0c3a5801b00223d540e1805b1d8200540048ef3001e4d3c72e81f91c4d006e00a8f9100223d540068f9300123bcc007801b20363974390803501ca03b200dc0111eaa00541028f91001a3e4c0008d891b16174c00d818100763b0406f84b519ea404201dc8db03da131c8a9401b801a3e4c7c884e11cba1c840088f55001a3e4c0048ef3001e00d4072806b00e63e3c3a587690a2212c425a8cd11d81005600d801500123bcc78a800d1f263e440088f5500ba4eec059876b22fa45bc74a8583008e3e542c48f2d017a070c01d40bd80223d54101846d0376007446840479f2200347c983f909c23c5400a805d08b202cc3b5917d1d2a160c8b790db0c2a006c0088f550002082406c88291f12037405e89271f1a011c8468f2c808f18540088f5500123bcc00783af0fd23b040239215087e1a4a06ec0111eaa082400088291f12002477980f7038603747968b1701c23e341208e6a81bb070c0088f5500123bcc01dc1d71d823e2c01d80dd012903860088f55041200044148f8900123bcc07b8b1714e63e3206ccf91001a3e4c1fc84e11e2a01741158458817b00447aa82090002177412640b3801a3e4c7c88f1500ba0fe4270845900123bcc07b800f00021dcca2d8f951f1a217c115405d80123bcc00787bf204e519200dcf151f2200347c980091de6003c72e80350e42006c9dd4015802a3c5200dc7bf0f86409c3a58dfd0a010056258800d1f2600447aa84b509663b047c7805319a20f340e18f2d002a039439a8e5c802b07dc0048ef301ee3e440088f55001a3e4c00a876b21ee436c59881ad061216247ca820910f213dc7cc83111f1500560fb80091de6) (q (ReplayFast.packedGroup 6 0x57e0af81528167157c0518549016614a444b40b38ac2158c05981e9041e08be6d88302841f15840dc41e98cd6199418f40b3860e363c335831e8147157c05280590872014c6c781b8813707a405980a50aca157c275809b0146396c75089ae83d302cc052856103d10296292866b014a0e4402a830682bf3dd490782b902bd07a62af81b98ac60c7a059c55f0165054e0098b588167054c2b29387016505866298aec816702cc2b1815302c219942b285610da22bbc99186690d32083c1a9835508aa00ba0b0c1530da202cc6368f4482a71b440598aef02a631b42b2816082a70e541a98355005e02cc1a686d10a4a1c242b28153107206e40a3902d0692102411782db2291054e1a987090aca08fc2b086d1016608cc1ca8355005e1b5429286df07d22b6c1bd83cf06d203549c284650a5e152417e81e88167157c44b8701069a15940a980b302c3396c7508b3882a71b4438187010dbe0c6c9db87250ac60f542b281530386158411f81610a524dd41a7838920de0c0c1e68c0700261eb21a7c37f261105860a986df0e061c04368831b06a64edc1aa86d50a4a076c64283030fd641bc069838912ca15542a98d050956058218dc5650e02092c1a781db06ca033c18d434f8e06159412581530e0214942948409069e08bc1e68365849e031418d41538e061c041aa83530a4a0f94017856506ca092c183833d0b8e054c204834e86cb0f941b987030e021b4429286df0aca092c1b28529081215741a78209079a0c0c729824e86cb0f942b2824b03b61c042b183031b621ca21b0c2730fea314c1aec35914b90d3e98f930d24c10a861aa82a1261a07021a4c37d06e60fa2107c0130de213e2050c34f0ac2069c06b853102d2307405090d506910286015816901ae1f542988c1d06ba02842b3856f069e15842b6848309120d54083820f01aa092c06682b107160b1c1dd885f25be1abc0c782590fce33521aec0a10ace15bc125834f0ac2069c24489fb069e05a406b87d50a6230740158029020e4fa465280a10ace15842b7824b02d212241a780d708260d7403c895500364634400897c869f122406b834f005615bc083853102d210d46298c1d251210dc050835d8906159c2b6824b025e047c7758eed1c623b8c1fc80370ea902862988169183a158424480a1072a0b321a4d08d0fa9028606b838d0faa083c1a781bd041e17342cb80a1069203521a7c0d70056007401486dd069d028601481a727d219ac0508ac2869f181c5a2434985624fca191c9cd0035063e4788d1d025f128c1cf40d7825e152406b4159872a245a097c029005604bc2b7904308960d24191816d02d203d41cc8f13031e064c0ac8f4d1caa409c7c08747090242921a4c355003a00a4190839925060af40d2432387320d540b4838504e6064c19343218dba10bc30383c8863f314c27c431b9d420c0a184c9cd15a90abe21d842b112e1b7423185ed055e3c2217dcce519ce1c2a179c9d113c10b9e1678b1485bb006c168824c85af18ec31f893485ab041c10542c985a20602152c527004632ac2d0405d8c7e2f8402e42a393fe18fc51141558126041c006812302aa158400940938126259c4af829d8c8e030214ccf0d1c9a05c47744289939a060213ec107148909a68bb8c2481bf2ecc6018c412526312205dc013068e1a4c7f88fe909b62bfc1f987bb22821d643e580df0ba6160429b8421017600e47c340df8f66144474680df1f09098e083899282a7054c0eb8f1684bb0d6400d424d849215a40c0824d123215b4129c50d046d0936900824998a6246a11bc2371265091e4e6827327aa0c0211ec299072508e62dd871a846f08dc84a8939020e006c11b823904e60e6c11e86b90dce24c42b48f9b056a158c164892b133643c489880b711c508f649c891d047a24d43398717077e244a11ed201046d08e6083801b139a244a11bcc53126d080e6068b2481d30d8c07441538406054a05dc46f0175036e01980da8463037c6d6422f840e0a92115c3990c81085e1cc868c8417314c54d420580960d920fdc7092451048601f812083e709cc54941ed8316075200bc037002e2cba0c5c1ed126a062c2b48f9b212a1c040fd81f3226e422c3098273139a082a0f9c1ed0ad2158c0fd8f9b0e0248f484a839b082608149f18fdd0f0e0d1c3498f831f5607cc18380530f2621ea0f9c935041607cc16982eb22ca2c42105c1811542279455c8ca90baa4452102c273139a3dc455941fb9f361c041cd856903da24d45bf8ac115222e440fd850916c247146ae41fb95820d0c5b68b9724c643144e682d3134209cc500833d0c260dac183418b8316314c0f68abf03f2267c2af85b1157e0d0c5ce835716d60d6c0fd8113138a19a411e81e513fe085c5ca41fb868624d41ab835b139a27141398fdd0182313c373931516ba2c4a0fcc3430abe3db20c5c1ed18a62afc1a181f9133e43141ad8b6b031613e20fcc1ed126a314c5ca8b9d157e0d0c5be81f900f62d7c92d835b16ea044c37b8d5b074a008a0fcc935172a0d0c5ce887f11060d5c5b589cd06b6271408d812304e601041cc816727ae19cc06086930dce17ac93190f31e3a1b0c12b83c50a3e2aa20f9c9f1262a27f20f6d2010172490c6298b9d157e267c71e8b1283ab07b458681d5212a2e1a0f6c1ed156e2e241df83d507b6) (ReplayFast.packedGroup 6 0x1f4904843f03f6059427a89e30ace23340e0801127fa0772052d05502da028c052946f1a3102960b690f1087e026c82a872507aa113c052807905463df441e863f157e0b4c5ca40a582da3edc7668fa920263a643d0916f1f02314c5118d29055627844ff84b10386047420c8f031e963f2a051cc530181026e3fd8baa807b07b452e4025a3560c1a011c5610aca02ac04d8563007a149436f80a5004600940518259050231a41ca80c30e4a2902051c6f9072a437ca3781a4804b008c05280ab0136158c01e85250dbe02ec05182810df61be40678025002632ac83540a38156158c04d80a50046028c37d86f90dee033c03c801301821ab448f80d88147008c2da803d0ac6026c05580a3020e1b3c16082730a4a1b7c5558c690bca1fd40ea80bd2572297205dc0a50156026c2b1803d0a4a1b7c05d82810df61be406786b5002502ee05180230b6a02942b280ab0136158c01e85250dbe157ca1593872646076c36780df1ece31a405d40dfa1d2103c62586e481770b043fa869d0d5e02ea051c023014a159405582730136158c01e85250dbe0344555826504b20a042f291e7081650ac8a180a30b8e40ac78887f516be075405ec0790c05028e01180ab013614942da86df007a15940688265014a0a0455591e7228650ac12c840b10c6158c05e80a300f2004c060866501b2172c9ee90e5045d036606f863f16be2e745ba9293172902f687886ef057a079c1c180bd216d030e0b18152804702942b280ab0136158c01e85250dbe030c0798aab04ca096414091e70816157c12580e3020e23244b5854b00461c2438180e91b9643c437782bd018a031c8cb86b51e221a5c70c80d9134503a612580fb0145038e06185650dbe149401e809b015602942b180f30502157c5558259081609948f385e510c603a42a582c1049609cc07d8b571ef239447b98f7701c63d8207dc70922ba004a079c55f04960344160861d019e01e409740d1840a0692061c0a50aca04b42af80c30df20e5486f848f00220692061c5650156026c01e85250dbe2aac14088c90185033e6f382c10949030e05585250a96442c384870301e50296055828d056a00f436f80d10ac6030c2d9866b15de033c0b4899707160f8407d80a50abe0444440872882231b7c01e8169071619ac2d9899707c214943358111285a0ca4a1f4111a316132a07dc03d01a22aac36f80c315de033c15a8169071619ac2d9899707c2158c2af81b3041a125439440cf81a200f454e40c38a4a00f436f80d1119e02ac04d84490186152c667803d0abe0ad42b28563026605640b4838b0776314c06740c38a8e149401e86df01a2233c2da87030e12157c15a80ab04ca15942b180f30496030c878802f02d20e2c1dd86b501f601e406740fb92aa0fda061c0ab0a4a00f436f80d1119e0ad41328e15018600ba079d0df072a311c60540d18156159429286fd245a0344079802b01f6069415d80ab0aca03449f080f281f70af466640f38a4a03ec088855f01e5044637b86cd018e372c0d2863506ea0de440240fb8dfa1b34292855f0a9603cc06393a525320692079c6f70d9a2c0c73491c70f79034600586fd0dee02ac01e852508a2119c234903b160603442af854b1cd244b42aa86390dde441c2fd8739034a1cac2c3837509c603ec088861f05f2063473188870cad034608380ab01362c0c37b903b08a2002c2b2803d0abe39a43f085550dde17ec39c85c1034a1cac07b808d06ea07fc27181110c3e0be4731865701d61262055c5650ac2158c2af81e90155033e09783db16662c4c2828b18818705a488d838a8177004c05d83470d263fcc2598fe88167157c18f40a58a4a1b7c5558d6b1752035a051cfd10ede3f2c73b8fd505fe3daa04dc66918ea159414780aa80bb0b240d6403d8daa01744de85630ac21594059811300ba026c1aa8353069a0d0405285b5028200bc0d780c3018a033c158808505964f841b9803d216615441b0403d83823d6c05180790079030e04d80a50b6a02cc0a08355035e0174750907d01a2030c04e81e7060607043328f5d01e60b043cb815f02c7004c3b740d1813602942da80b302820d4c1aa802f035e0174089855f0daa1b4429286df010a0da40b18a3703725254165837b06fe0f9c06841b9814a16d40d786df0da2149404d805d0abe02cc089814106a6058c51b8355005e0da436a837306e20e549f080d18e52491406884650a5d058e1a98355069a00bc1b48ea120fa0d040f38303054219940b141af816602940a085250dbe1b440dc90f1035e02120dcc2c706e20b320b1c4670026028a052c0b3069a157c1aa81470e8a02940278c531b1e13e2059c05d0a4a442c2a587090e06157c35a831e81570c1c8788c1e81471bc401ec0c106b600f202ec09b06aa0d4c05180b3005e10a42b290f100ba0e541f3837b05950176051835306aa00bc21485650da20e941a687e1069a0d5436880b3074a06e40518353005e10a41ff856521e22b1c04d86d50682149436f80ab0b4e11842e58ca1013a02f406a81630562083c1b782c7240209cc12e895500f20d7402e80c0841f3b6c161801b1e160932055c0a306a60d5401783ff0136149415085330372028c1a98355016600bc21686d50a4a1b7c05580c50186031c0b192448373157c051835306aa00bc214842d0371))))) (q (q (q (ReplayFast.packedGroup 6 0x258c34f896f0176042c4ac90a681d3041c00d80e9049a2734139833d0046047a074c10705b9038e08380e301d20b7457d81130376047a074c0e312de02ec08590810185038e4b780bb11ee0cc4126862f26d2038c08592630cba293406040e38cce25bc1398fdd104e030411b86710c864a5a06fc24d020e0c8a05dc0bb12e5036685389410e29033e64490a681874e9c06040bb8176092205ecd5b136502ee083801b017638f447740bb877e02ec2d38107139e006a05dc107003602ec2d589ce8177251c083801b0686431447740ad924a04bc1ed40ab85ea12d432e408d927e25bc0558947011a2e0a055c96312de24fc1ab85e900462e6c30284190ac224da046c96306ae397c1398b9b0cca0c04167920d2569022e1f2807e8113299c4c1809113c1021e577814b014e4e0a040c02d0a72148428f90c6805b314c083802d0112158c040402d810e023401680ab19be2092043c0870116340404080ab01de337c01640ab8ad20202052d20303a900b601680bb1026023440680812402358c40c4089805a02ec0448087102620c467d8860811b0294044808d019e02ac05280ad01c634b445140ad81020294044808d011602f469e80ad019622ac2ba8cd3113d02f6044808d1152334c011889a815b02240468ce3114a334c2ba8894815702940168089011a030c40d85911029029605280d901be029404080bb10e602ac38f8cdf117d02ae05280bb10e6037c1ab8089015a22fc11180ab168e2282056c357010200b405e866d0159037e01680a5103503660838844815b16948dd40a58176022404580a510a6359c43540a5814a02b404080bb01be03640748cdf254220c2074c089011603a46b3886710de20c2074c82f10de060206fc08d01161acc06f8cdd109d037e05286b310ae02ec42380ad0196337c0c040a5814a02b4061ccdf01760204044808d0116211c4358cdd0f3621a411e8830814b02340458d3d014902b601680bb0112022c4078d67102502960408569116d00b604080bb0ad20e6c052802d011202340438ecb1e7e07642c280ac814b00b4052839b01120234043808b1d963cfc7d291cd1f820efc06140a5805a02340438181014a037c1cd8ecb03ae3da41eb8fb481bf0224046839b1e7d0296044808d0116037c79a8f431e7e345c103839d014a3caa06fc08d0116037c8e6839b1f49037e04680871da23f040eb839d1ede0296113824c805b029408380ad005a207c359881c815b211c3598830805b0524056802d0d2a022490080f310ae0cc493d87f7073a3cf2056c0a510e620b4043808b2402340446f402d8292022c05680df005a021c76281d71ebe03a4439822701f6202a074c08b015a037c01680871d8a075c7af80e9108e089c3fb80fb873a3e9a074c08b01be02b401680871d8a076477b80f30ac621842c285711062048c3fc40df815a00b404580df03ae05241cd94aa81bf02b407440c383b221742c280de815b00b405286db0696030c2cc8d32805b029405682e305ca034c0168de0815b02240458f3701f6022c0448f3b015a22fc45b867301df480445d40ad8112022c6ef80a50c721b6c2ea8f2703be03bc0ed8111278a19b426280ad03ba00841a884a919de4c8a088c08901161bcc79840fb8112022c79b84f101f61c74a0d8f3302223cbc3538f3881f7029436d84f11bbe18e4044808b0292175479380ef278a13140568021095103a6043808b07363b0a067c02301d102960678563020e029206fc6b31089033e08380df15f603ec06f80cf0cd61bdc2d5947315f6054c0da85d1011a021c48f816b02c63b440af8ed482c7037c06784a102c505ae044808b10a61e6c48541638dee16aca398afb02a606dc723833c82a716ac04480870116150c7588dc727123ae475a80fb0e261c3c0a9815f8ce60446088886c82a7214c997886a81f7023404588c719ba235a06fc15301be03ea088c15f11bd03ee044808b01f622fa06fc6f70b5651cc06f40a58112022c0528d2d109a1e6c41a40a58112022c052884a81d322bc66988a0819f033c33293db022203a445f4111819e19949ed80e90221057e1df8856819f033c0a440d990da022404580d882a7022404588470f36041c4184149917e04464338089011603ee6b38180819f029c067850910da215c05380f311be142444740f38112022c6b340e98112022c0748865115e359c42640e98112023404585910b26349442e40e38046002206fc0cf0112022c284886d11be03666b38856819f0234045883e818746948e781c0817b033431c40bba12a0202055c66d286102963cd88328103041c42186b310b501f667086a519ed00460b6801100fa490c21f93d900960204347869100960ad4007829f112e00a42fa816b171e0e1c63280d520fe0844a3791230db1020692c82b7053d01f6a4a80118d5e00440b681a503f60b2ca2292eb06f60e0403e82ad059a10fc82a872526720b6434e8927194213d45db91690f7a3aac35a92431a5e1604331887d1e22413c5a9899d273a2d5203ec1a525d634643929371087e1ad4165837b055a511416687050cc2003c9f4825917d227e435740118e4a029403e8011058a121c35a86af28da1bec159892707020ab41bd81490ab90046052816d00fa10fc3928d190d6a490c357946d0df60acc007829f0dd2249c01482670102) (q (ReplayFast.packedGroup 6 0x544cf8357000e2c4c1df84cf13fe273413c803c802b2afc1a180071626083449a90c516d600545be924f004627fa00ac1f9157d001e0968a5d002a267c13d89ff000e2dac05285f90519001e13d89ff025a297455f8287025a297455f8015041a24d40038b5f0a12157c5be4007a38a001a146c12d007909ee0968a5d002a267c55f91a704f5005655f820d126a04b452e801513fe0a345ca829f86860d6c9bc89cd02260684139868901823f7430787090cce4a7a146c28713fd00560968a5d06860834404835b139a044c139801509f109269d38b4f16ca0302106c20d13fe041c1248a5c841b041c52e8abf041a0a1e87681d4841b041c10642818bf20d5c01e4249972a2afc33289cd04e651d418080c116f2092213dc02316d5099e51d835a84bb06b4557818084b32734580414f829e06b2129caf304f2290a071cf7d01c626b476341e78bda4414514860a83bf03dc0ef415182a2079a09ac5ef1abe19a4143802f026a184a05ec6f7165a02f211ed225047a2c747cd871f001215b42868b0a84930b3c97b424181d613740d9423f8dce19e431d85e711122cbc314423d9642480491142338ad20022117c2af211505169a4814481a31b440688d748427199c9bb421182d24682107c273020e0c24538420d8bf200f2024c1c1097900b60168048840f00b45f94205805a4112101c02d09d1060e016818283f700b48044185805a06120f4c02d1d7907960168d9e83c700b43e241df805a176a0eec02d1a6d076601689f2838300b439741bb805a44f20dcc02d0f1106d60169144836700b44f64019805a00620d7c02d0e65067e016908e831b00b419d4177805a42420b5cab10301058e76d819f0119057e5298a6482a708ec0f141498dea1c047ee413d8ae208da097c023179504463848246821b15845e5410ba18a2f2a02dcc531832016c2b68b7680b7016c629811080b7042c4a9802d020e29ec45690950ad22cac5fe82270ac62f34091817724f6414402d92a303fe0c3c27f810c822315c460c410b98a6306207dc4dd09be3fba079c0f305de0bc46d240f39ada0bb46b840ef8f221b7c66740e39efa1f5c1778f7e81c31e441b189e681bf314c04640c584f615546e240c380f2047a05dc9d713a619cc4ed408d815202340618b82811b030c49f80a912b625bc06289630bd225cc04689510216296c32f90030d72164492483af0491023606289630176023449281070036169c293863125d223da062c0c3127e02ec054895b018a179441b8505046d0316061896f0cc202344928725017650c40858b3d0cb1030e05d896f011a24944b980c30e4a03144b18b73018217ac33f82030c5e196a062c107003602ec0468925018609341a186630e4a16cc4b785e9018a401c920922f11ee033e139833c818b25bc083801b0176023449280c3049a0d0c477826111ee2734318827312a20b9c1e340c392e202a44ad80bb0ac2094a05dc10701de030c4b7862f049a041c00d80bb091a251c3cd81a1018a16dc6f989510b12033c10c8c60819f041c00d80a912de030c126862f12b61e6c05d848d034203142db8df312a216242eb40c5820e006c4b780c3049a18bc3cd81a101761234a45810a818702ec0618afb021616ac5a782cf0189030e06180bb091a06c2061c0a901862e0a062c249017612340838c050035030e4b1808d124a02ec246894712de306c49f85b7014e0cf41098c98817702ec0618971011a10fc49240c3818a0b3c05d896f19ba498c0618962818b02ec05480c504e64fd41e38b82818b02ec5a780bb12c625bc4a381070036397c49f835f20fa047a05dc96f0c5e25bc08389470176037c5cd865f0d7a17ac06091af0c1d02a608380bb01c602a4067810b01e623dc070855f023e052c5ad8073018a031c05884ab003e3bec77882e105d63bd2079c0230152041c077c11f00360b4412440cf820e033c4b880cb01de0eac5cd40ef819e25c40658963020e02a4071893f12de397c09e8946819f25cc2d286f712de023449287270ce603bc5d680cf12c503be5cf80a901c6038449f88ef020e006c67d89470ae6141c11b40a9811a2494393824101de03cc0548107003623dc4b7808d124a09341a18ded07760fb2079c9510abe251c071808d124a24fc4b791b30b72368a077c55f01de044c4b180e3127e251c20e80f317d62542077c96f011a249412085b101c624fc0f281a101de008c4a380f324e62542079c08d124a17248d940ef811a24942d8824103ca06844b78107003623dc9bc824881c702ec083801b01f60cf447b80e301d2258a071c08d124a02ec07d87270dba1104333873b0d9a25446a68611250a251a05dc27301bd02b620e8d76811b041c00d80ef01e602b405d8111011902ee07780ad01c625c4083801b0e4602ec49f811192d2093205dc96f01e6258c071897101de199405d8951092247d2056c0ad01f7041c16e81070abe047a056c0ef00460f54083801b01e623bc056812f07ba0c3c04684b112b6038c4a3811f2182417c8c240f381de038c4b880cb01e624fc5d78e910b0103ce05d895101c625c4065895b01de19944b7849101e610cc4a38a5b182d03ce07780e312e212c453740ef92de23dc083801b049a0d0c6f683bf12e503a6876824c81c725bc08380e301de03a447b8b9b06624da412440ef81c6) (ReplayFast.packedGroup 6 0x25c6458099018a318c36f86e1029600fc2a88c9681b7320c0628c63013201c40068c77061a03ac04a86dd0dbe4f0428982e90f9603846bf8b2f18e500fe0e184dd030a31bc0ed8c5f097200fc0e340c58132036c629944281330264038404984aa018c36f86e1018a298400d81170091031636d80df02460454102409780e2025c04cc6a71935025e038807700b2031462f80f3001a31dc18680eb0dba1b7c19c87a122de026413f8097096212d40d38d351925025e38280c5012a01c4075807718be0164079800d18ee0c3419c87a122de1ea43b4809906064f0404b8e9709b240cc64f8c930c2a3a0a04cc6db0dc2082c36e86df27de284451a84b123c20262079c6dd05d20bb461d8c7a818b326c06294531926136403b8071001a31dc18680eb012a1b7436f86a727820ce425887a3293e45041ff8c8f0c36503a062c0770dba1b841748b93018a036e00683990595031603886df0dc236ac6318c9b0d4e01e4a214095801a0b1c23686dd0dbe02540628c8b24360ffc64784751935031604a847b1935030e0ed814a812b26ec03bc00d058d01c663f807109023742038cc7f01ca00346c2800700ee01c46dd81950db61b743638dd12042024a038cc7f001a361407280770db61b7c3708ce1012a01c406280c280e332e4038874322de289c36e86df03861fc445c80db04620ba46e184b11b92100407e8991293e373407984dd03ba41046df409599c231fc0068d8501ca025463f80e500e21d046a18dbb0312066c68481a91a9503161cc8dba812b338403b86db0dbe1b840618ce100e21d046a18a27012a34243a781a91a56075c6a54095812a36ea03bc0710e8645bc3a0805f1b7601dc67081711a120ddc6df83190306154c6e640c38186374204ac6c70d8a0ddc06285531b7e136c0ee8dcc80ef05b436e86df0dc247040a581c300ee32e401988d5012a370c2588cfc80ef05b436f86e102964aa40ed81011a9605cc68440718dba1b7c37083251b8601c463c8e4300ea01dc6b88cb9006a05b46708dbb01c247040a580a719f901c61928dc30dba1b7c23684771b8a0ffc34583a119c201c42aa81711a11003611c82b50316096c08482e90ff60ba411b815f001a0e6436e86db0dbe1b84049815519b243e4027814d1a8204040b98cfe801b01e437086dd0db6003436f8279188a1a9c1cc837902fa078c049415f9ba235f41758db48213096c0c58239056a1b7436d86e104f60c9c1cc8379021200340af8e8483c71b7c6708d0913aa076c0b98d4a8213039402f8dd11afa37d468d8037061e07f40f18e231d06042470b846d09b2079213dc18b0472039415a8705060209ec6e88d7d1b6a09f4236946b021223047118daf1c2d09f615a870503160c0413d8dd11b6a0c2c11c8d7d006e4fc435286931c4509ee36e86db00f2419a12dc2cd03170ad415d8de50db601e40c5423984720aec6414239856a326c03c86db0dba31fc3538c4511b21b8400680eb0e0a0b346398239260209e4183945319260c9c1bc84d9190e319c18781fd033d06d60fe81b4848318ec14e423f8bfe350211ccc730bfe322a11bc0f3197232b41758cb4841b370c6e28d71019236120fccd95294107b6676861b19b505d66298d6102ea02320eac30d055228ba0ddc0070e0e1b7436f8705193611bc701844508961e5402684d083672c245828673160106ae3e181ba83171a4c5768de882bf05547f2413d8ade0232084cc9b000e51ac4ca847d1c0502962d5866b014e128421384d2800f04240528563000d0296083800702be062c0ea813d036621d40d58b6f00120294003839b056a000412d914d14660a9c20f8415023607043c641b3820e06cc52f81ed16d906ce0af800703f22d8c2dd9095036608f20fcc1ed02be041c52a81f9041904ae1df85bb0b1a492411c86bb02560eca106c107000e425452241f98b7606ce95181b3046d04f600381f9027908061df824683f302945c8815f16e22dec0038d6f044e4254587418b820e02940c58a5916ce07b60d992c3046d06ce2b88006831707dc003415f800e0e6c0039095000e057c05281b303162d9a0d9c00724023e6c15a87030a5a24ec75386370aa6155498c89ab0c69057e003810714be06b484a8107148a001c14d83db044e04f2052c0a50366057c3738615000e10fc1d48347234506ce0af81f9126a06cc5889315157506ce0d9861503f20d1c49a815f0dce17ac32d87150e2e0c5410081ed05ae2bf470786a900c6329c8548240836718540fc8347020e057c373829b0e2d057e0838a5f03da2e5c052815f000e48043db893483174b0c09e40a5800e062c90080a5036618543498347000e480449a85f907aa041c1cd81ed14be4b04083829b1f8906ce0c585f9020e07b44ee418b83aa001c0c581b304f628020d9c1d504fa20840528007240224d416b820d0cf21aa48798a81066a08fc1e190a9036509f60ea818b04f6001a0c5c0a5020e297c4ee81f9126a0b5c57a40a5814a001c4f8818b03aa041c522827b966e480416b418b831609f2106c5e70cf21b9c31384e7222907e69008006838b17a40e2415f9f76001a084c569000d029684a8006807b057c0d64015877e19f2003cc530212083449a803d000e0a045ce81d5172a27a48444007802a267c2d58015133e001c5898abf1092273a01ecabf173a))) (q (ReplayFast.packedGroup 6 0x4b0c126403b8446016c8578c5315bd00de01d8037129500ee08381ad136a047402e40378ae2314c5fd40318ae22392016c00f1b66263a007d09518a6003a00bd20115b9003e007810714f226e456f83430046042a007c00f182a2b7c00b92431805009e02d83bd1821005e50d8013820e43b453c400f94361a7c0838a79001e300c6088b0701821a2456f400f84f200364e68ade8007005c37f87050d5a003c009800d00060b040134003802e00342439211030e1c1c36e86ff0db61b7c3828de502aa000c17d4027801a121c244846d002e00b40138e22805b005c0068487242212240c386dd0db61b7c0aa82bf000607e403e8cd9079633aa013c00d1c1a380c6be82bf01923672009c00f002e003403786dd0db6061c87885552422004c7068de5058206ea007c0270062159c01380172422003400787050dfe1ab4018802d091200ec10c80f10412093c01b8e231a3637447068e031bca018418880eb09b63a3c1ef9141036a37d201bc6db001a01bc36e8036807711b400b92110e0a1bfc356800d0e0e1b7436d86df0dc200ec0aa8043007e33ac6e18d111aaa37ec35284db02960c4403081f1040e264a021c017001a375468f8de91aca384407584db03e20afca118da0807f003401f8dbb057e0b04106403f8db61b74049815506221a8c02180e7007e344c30b82030436309a021c00d1ab2353c26d83f30c2e0b0411f864e807f01843518311001a1c1c36f86e101ce07c41018ced09be081c131814a8077005c7118d1b1ba238347018d610622137c03080eb1d1e07c40d54031802e484438286ff0d5a003438386dd0db61b7c37080070026388c68d8dd11c1a0c4426f846f1c06112c39a8c3f1ac230e40b781de804f1544007c027002e1b1c0188bb720f2003c00380170dfe1c1435887070dba1b6c36f80131182388c6e88e0309961a941224031802e00342368489090e37ec7068dc51c22344c70480fb0d460c4403081ff01d6076425c82071985009e2288bb6802f003400b82c10062003437f87050d6a12242438017033a009c62987070dba1b1c36d86df0dc2122c0aa8dd11afa00ec0bf815f1d060bc4265922b199500ee018800d0dfe1c1435a80270dba1b6c00b819d0d8e1224243848b02aa374415f8d9d061a383470183f30086314c6be86df0dc2047c2368301111a3a0c02484b31c2d009e00b803f009a1b8400686df27fa040c0188003057e121c24480271c0637446be8d9d1a3634ec706804501d60c3412a83f309b61822013c017007e00340188487009a1b8436f814b00062edc01d8026809b003400b82bf0062314c38386c70dfe1b6c3828c39090e122424581ed018100fe0ce800c8063005c1cc803f000e314c00b800d0e0e1b7437f86db0dbe1c1437082c121e201ac183811f006201cc66c8ce105e230e435a81d0807f314c00b800d0db61b7c38286e101e2065c160902b010a43c400f804d060e00fc0bf904b046d00fe38283070e0e1b7437f86db187233646708ceb000a17fc1788a228077003439a800d032e086403786dd0d8e1bfc36d8705090e1ad4245803782aa05e40494027802e0034365802704bd00ce00488e7035900c600686df0dc206440a54017801a1b7436f8dbb002e11b46f28487091251b46ee8ddb01d61a9c26d80831d1e1f048a087a70f96261428b84b10972396465e922b05d20ce419f830f20a100b6041800c802f3794003801708ea377200bc007001e11ec6ed400f801a1b7436f9454801b51b401f8399001e00b40388017001a1b6c3538174801b005c007802d00e2003403b87070dfe1b7c38286e10d4e358461c8d9d1b5604043c78d1a802f0254003800d0d8e4084038800f0d4a1a9c01f802d01ca025400687070dfe1b7c38286e11b3a388c00b87411c8601d46658035018630e200bc30d00be005c70e84dd030606e46fa81ff06ee346a00bd0e309ee03fc7408db4801f0034165839500e2003404a802d001e00c418686db0732005c01b80330073314c5a640378e0e1b7436286ff0dbe1b846a08d6100f2510c66a91c101c20ba40438cb3293e3552019c00718a61b6c04682270ace30ca018c0e51a8a00cc01a8031032a336a019c0750e821d246a187a70f5636341bb8e9d1a0500c636e86df0dc200c401a8039006600dc66d8d91196235a40a6814b007603847ad81a6801f0034163803f001a1b7436f800f1b3a018c174809701c201e4a218cda812f066c01f4063807e00340078d9d005a039404a819b0dbe1b8403c944319b6052c0e181db196200cc6cd8e42801f00b4072809500e20c340078339062e1e8a007c071007e09cc36d86e1041600b404a800f00f20e64a21835e801f1b7437082e91726003c36d820b04e61c1c36286ff0dbe1c14364806321422f741cc80ef12c2048c61c40638db61b8410586dd188a018c0ea80351e0d018e36e86db102e311201fc00d059500b6641802d018a0654631402d818a318c04c8097191601c40068c77061a018c07580950dbe1b848e0814b038600fc64b802d193e137c06d84b1096612e46498c5f094e31c495481db0b0631ac07a81011c724332016c0f3012a003463b806300e20c3404b8c8b0132031463186df0dc2052c01f8c970386320c00386c7191e122c26d812115c2317c64381db005a31ba079c095001a31dc0318071061a) (q (ReplayFast.packedGroup 6 0x473c0698d35111a12aa032c48d0e72019437b82e90cae0c3c07580bf09564a9c26b84f10e1a0634352872c817f1bf437b8561014e41f48e7879107d5027637e86f70df21bec17483d507be054415d83771686027405382f90cae02fc8bc832f0666217c39580e90d3e47940c684e30e2103a605f83d52836135c0bb403f807e03a4079810881d3271c07480ef17be049407840ef8abe00fe0748357007e023461080f3167603d42b08007072a14340088c44807f2bcc0748343007e15bc2b28c49001a001c6108af301e62cec5ef8df70a1a271c96e8c44807f00fc4e3856501dd03ce0748af307aa312407980fb026242ba07dc0f315e60f5462480fb020503ce1ea8be115e628ac6248e3d138d03be8628bde807f16ac01f8b3b020e2a345798be1139d01fe1df89ce807f041c01f406b8cc61c94035403f80fe042c620803f072e08ec5798a8d0686288c6f683bb07cd01fe07e85ab014e19ac077812d014a0434012807e81df03bc11d8899022603ca086caf30dee024c1f2907d059e04340d081110f362a32088c12d014a0a12086d07d059e029c3358025067a16ac62480a9188a1cf474385a1091a34f462040fd9766042c61080a901f903be0468a8d00462f7c09180f081531c94077403f95e6023461080f50a4e288c2d586f7151a0d0c01f85611a1631046f683bb072a005c05480e307ce43e487582a482170f54084c8091675040e59d8a23226a0f640838a8d02034dcc4e6403f807e258c07a8bb301ff14142b0800681fb1424622403f9892288c09b8a8d0686273407e8b3b17c200fc1ec40fd826e2a341cc82d10226174c11d80fd2456059c0b140fda5ba08ec0a984f90106058a07dcaf301fa30841ea80ff0432089c4b18137151a0b4412380fb02264a5207fd0af15e503f61ea8be081f72cec54681a11d462bca07acbdf020e4b0c54640f3951a03c61688af281df199406240e9820e2a32072cc5317e101d633585af00e9000e0018f2081c3000c5a240db80060a4a064c00305210316001873a8187000c8b640a9800634ca04cc00309e5025e0018b1e812b000c686409380063b7a043c003276d01f6001932c80f3000c6a94077800633a203ac003218501c6001826480d7000c3854063953e0d0c584405f92162a349b28cdc80b72c140c08aad257627ba026c5a9001901268b2803f85d64c9a00bc003245a18b2007c00703ce28a4375400d801a425401f8007001e00341cd9055164e15a42868b22802b10c42218896801f041c007800d240229dc7cd871f035a00fc009c50d000d003e00b8013001e003400a8a0304f227342b18ace8077190c003400f802a00ec026800f0046004c0248009024644641af841d04e60cf45d14049801a480400a804d004600342b680070a1a0122026c03b142a00342b680070a1a480450c4015802a23d4074801280870efc300401580b6005410c90af04990056007824d077e044400a4013801a15a40068043002648046004013808600349008013000e15fc2bc894f00934b0c5e44013801e010c009800d2402286457d80490a0a2e92024c00d17f228540e48bf68087004c007804300922bec026805f0276001a02fc00d0afe15e44a5800903d64462026c00f15f61a7c01f855a8093003402480070afe15e450688f48093143450a40178ae20032009c013002e010e0068571001a158c4a692c3178d005e00b8007007f15b400640178662016c00680170c860f641df81f715b1005e198800d07363eda009c0131802016c00681f71812005c1de8c0e807715a40064013a40200366298013180600fc139803b001a30543328301059e1abc33792b51821003601f80131806010c024805b0026300c0068ba70bfa15646084043807e010c0098c03020e29e40038273007617fc120822b011a446409740438086004c6018c150c9200345d38419009342f46084043801a2e9c01d86650a0a1ad43918bfa807f30440098c03007600345d38e5f025d00ee0838a79001a2e9c0098c03143609e41ac86bf0c0a106420e810d000d009e13c8d76802730440098669004e09bc60a40278492004e007810714f2286c56f8013182a0a7c60840138cc2286c0078adf002603042f688b324fe2af405c8c1105a61d7c310822e8027286c0138ade801b003c02d800d182a2b7c0098c0315f6248c6088a1b077a0302009c003001a3054331800f0b6e00ec392870b0026286c05390d9091d00ee56f805b16520efc00780131436133c01d401380262b7a006c00f001a300c57d86671822286c56f8043007e3f72021c689018100fe1398042801b016c0068a1b007e2b7a006c10714f2003c024830504e60032024c05b059e4adc6084043820e273453c403f9eb2304201dc10714f100b62838006801f003c2b5802c806f04fc003400f801e314c0168569015100c620d8006801f016c68e803100b6003c59489b9043e42bc56f40318ad200b60189201005900c6007803b18a62b7c083928718a626e471e805a805b00dc0168add001e2c9c4db8223215e016a016c02d001e00c401dcc53165100c60078107005a2a8c4c78a47068643142b1823c805b016c016810712f228f485a8036805b00dc01d803f1372262402d802d13524b0c018402d877e008c0168974807f347402d403b844600ec02d90af0a1a001c2bc857f159e) (ReplayFast.packedGroup 6 0x5fe236817e800f11d400341f988e6001a0fbc477000d07c623e800683cb120400341dd8c92001a0dec583037906fe2c181be801b167400641d58b3e00320e4c5a1001906c6250800c833f1734006412b8b9e0032090c5350019036e2d5800c81b3169c00640c98b4a003205ec52d0019028684a81c8811748040ea4079a40202e2029c5b3042500460838010808f15bc06f402f805e082c0b180470cca009407680a300a6003406d8109005e082c21f80470d061a0452883bf05d206140d690af07b208a410e819e80a70424017820b087e29441df8053035a1fcc0954053808e19bc017820b087e1994011815f0a3a014c03c809900ca08d40b940538d9a1154319916b23362c0a023c02f041610fc5288047007e0424029800d02c600941df8717214e1aec38d858926dd014e012802f041610fc5288047007e04240b183bf214e1c5c24680a0805f011c01f81090d3e022c01280f3005e028c12086e72302077406c81a6805f042434f80f3008e00fc01290a7091a022c017817302c602f41df805314a21c0406481f6817b200c050c71b0d7616e409083b480a70eec1df848f14a100be023869f007e009407980bd000e022c22e85a90cd6429c24692b5059e06c456184cb00a6225c13880a1005d0776335930e817b1a7c0798047007e0094853848d011619248248507217a057c0b984130b4e0eb2045c0250212011c04581ad001a00fc33990a7092205cc3358f570c92159c003408b801a0794084404781161bdc0b18109017a032c2d2804703ba082a05ec1f102e6058c08481ad017a01940fc81fd8a12082a0fcc43f216a294205ec08b03e205cc0fb80bd041507de28481ac8117008c00681630212057c28e808b087e032c528812b0359022e0f88173001a022c0b141dd94a24c540ee408b8416042401280f3145a022c1d7900083e307c410581c9004907c657d8065021210fc0658a51035a42d40b14157837600940f88163004a04240fb8a5103762c1c0ab41f78fba0efc35d8dec83e303cc97b80a283db0e5496e801101bd07ae1dd92ed01b9079e1a1813f1d460ed40a283bb25d90796012802302be16ec28e925b02e619ac693848d02c6163c70d806483c74ba401f41df820e04220dbc165044605120d5c419000d055e95a803e828705cc13c8a0882430684a3c41018a0a001a07ec359021102360db800c804b009401191ed011a041c48581ab1fc9023607e8025828604840128157011a0efc1ec81070202242a07eccbf011a00940ab8121077e180407e41dda74e028a0edc39901bd07666299456807f314c01f405b98a6016a031cc5300c5017e629805e8367314c0d941d598a6083a0e8cc5304a5072e629829e8393314c124414f98a6053a044cc530111071e62982f28177314c05d40ed98a603b2039cc5300e504a6629812881bb314c06e41bb98a64d920dccc5312ad06d662993008357314c51d41a998a643fa0d3cc5328cd0676629893c8337314c1b6419798a622120cacc532295047e629811e8323314c527418d98a64d320c5cc53152d06266299344830b314c420418398a620aa0bfcc530ca105f66298aac82ef314c599417598a62e820b9cc5314cd05c66298b1882df314c5e0416d98a626920b3cc5313ad0596629897682c7314c521415f98a629c20abcc531691054e6298a1282a3314c51a414d98a6287a0a2cc5313ed050e6298a30827f314c51c413d98a630ca09dcc5316a104e66298c5c826f314c5e2413198a62c22097cc53186d04b66298bf48243314c580411798a62b2a08acc5313dd04466298b04821b314c56a410b98a62162084cc53153d031662989988183314c4c640a998a6276a049cc5313c102366298c5a80cb314c4c1402598a60094617856700c900966298025001a024c4e98b01011a316c0118df717d9024e65f8c53011a2024617809318ae2c044b480c4812710fc046406598a62c04012800d025a242c054806513a60424060406598a600940548725000e003404680651482024c3ec8bec8213314c046812d1216070c0118a3a8183068c82e8f6310ed02a66298b01025a242c1a180a90182099a054cc5318ae001c404850d185d009662980c1004a041c084890a804b314c580808d0152042c012812c821702344b4890a8153314c04680a918ae202461780c58a122ef2060c023011b314c083890b1462023401f827904b1023662980c50196315c62d808d077643cc060408d818a304c04640c1960e0302062cc53011a041c485810b0e4a02e40e5866117da03140068e070279042e6298c2f011a316c62b8b07072a030487991150a1a0eec2dc9167000e378c15984e4811b314c083890b011a042651d82d1160102362b28c5313a62c04083890b06864e7c04641038c7e001a07ecc531602315c6d983db1462086412387090cf903ee09c800681eb314c51a8a310ce628e2079cc53153e050c10540f19182411a077cde3001903ae03e8294814b031c0a2408b8ce6124484c8ffa804b16ac032866b014e024c08880a5004a022a074d479001902fe2d991d2816b166c0064015802a150204ec417000d019603286fb060241bc89340658df2135437c8065057a0b041f783e919460cbc0ab816480cb069437b83d5051e027427d80b52076019400380bf19561a1205fc0b50dee1bec0128303044a)))) (q (q (ReplayFast.packedGroup 6 0x2a9c24680170cce16cc012855f01464e648b485b923ee02a4831812e803f159400b8107028e01ec00b85610aca041c0a380b90226157c011856501be041c036805b03fa06b200bc1070ac6005c2d980d90b6a16b437e80230a4a00fc035807100be02d410b801f01622da4057824b0342068c0bc8e1280bf01ac014801f004a149400b86fd00ee028c01185b30b6a02c4038803f01b206fc05a805f0286085c1ca8e0b01be00440b0406b802e16cc01185b500d609cc5a5889d0ac2159406f85b5004616cc2d680050123086c080814e80d7005c2d980230b6a00fc06c85ad00d6068405a80910aca02be06f818f039e073408e808881231bf404881bf193a345403e409187a206f2035c0170b66008c01f85b501221dc481f8561004616cc2d6806b029a0404504406b816a16d42b280df0b6616b407f80af00d503fe0b9821b1e0d01ae2d6806b035606b41108f4e816b16d401185b300ca03fc0b24091802e16cc2da803f012202d403280ff82da09e403540b5802e16b42da85b30046024401f805f028602be13c80ff035902460118093027a008c2b281c680bf005c2d980230b6a03642d6805e80d706ac6bb405f80be058c0c080911d7e076c110811d015d017e0d18eaf139a022200bc5630abe00fc05a81130046005c2b280df00be06740d6405f9e0e05340a28115293204fa02dc2d100b5005e2b280df0abe158400b839500220c7a00bc39500be06e42b080b5028215940f181a500d6005a0f1c1e1013e1c0465140178ac2008c29281a5002e078c047816117cd078e15a82c280db01b40b941b98a9202d20bcc1d10229017e2b280b50abe037c011852500be044c049813d85a2045205ac0230a4a157c2b1856501be05e409e805f8372078c03281090442418c6b785b9016a123402f413d82f2158c2af813d037300fc0d690ed030104f62b1813d007e05e4292856501be07b4974819d8212058ca4c8a50811b02343ea41798ac6008c0bc813d0abe05342b280df03d641440f6814482f3158c011855f0a4a152c20985610aca037c0e381b9033a07940bc41ab8ac206aa09ec13d0abe008c2b08239047f004c0a64239820e008c102852503c504f6011803f0a4a054411c855f027a16cc07f816e8473041c11c4207a1da00fa0c5c23f014501ce01780930212032c103803f00e616c40b1802503164b1c25d83b7091a074a106c02f041a024a123c0930e32083635d820d0049081e1dd820708f22942122c0c1024a043206dc0db048e091454c8248848b09242da824701b6043411e812d077e0912126d11901bd092608385b702e6045c0b88137139a0d0c384932722ca08041758a08848b1c6435c8244848f041c2d880db049216ec384818102ee0efc0d6825d07b2091c4e682eb0299092606d85b50b6e04dc09681070212381c06f856f025a02748a64245a0060092121c0a31bde009211fc02502c24bda11cd2e90415067e96e80de82ab041c528412b8ade00c206ac0bd001a04ac0cf80d4813742540b083950d263f6c083809b005e05545a7828f071d055601f81550482026204dc0df02c21a4c083809b1f5615840cbc1bb2586065a114c3950146041c3498fdb063e00ec11441d383420752057d05d0122074a036c2d1022d019e2b4880900da041c0578066846f0e5400840678e4e01cc1dd83ed0432019a057c5691012041c03a80df044a0e5400880af02c21a4c1368f04815f041c112835f05a2045458381d080eb15a4393848f0776041c017843f044a0b441ad813103661aec38b406d872a1c9c1f4856901be004403680af00ea3ca419740af8ad2037c00885b9015d01b675b806c815f0eec083822504720812036c06d0ad2037c0088237047e217c083802f015e02240798ece847f15a411b83bb0b72089411cc2d1226604c211bc72707d102460488114846b09cc0838fc70826183c01f841d028508c6018803e843f03cc07a8279043d02460488116845f054c0498f23022908a61058225013107e60fc8fd2844b15a411242278212049405442259012157c083856b023d087e01280f526d206ca10dc173023a05b2109c21303ee001c72842139c9e07947bb420f821204740544005800a0d7c044420d807e17a43028ded03a108266dc8024820716e405a409985a20442047c0a3020600fa033c0730776006c528802f00ca023c04481d30abe019c08f408f8b5e15ac2af806502be047c29d8a33039a146c0d0800c80e7006c528802f041a01cc104808f0132006c5288727005e083403985af0bc6090c06f8065021203cc38b86b914d6157c0af40998b5e1c9c2f1866325b61cd404c858b010d02662d787270bc64b6c39a84fb0131082600d8a510e4e00bc10680730b5e178c121806503a6157c08f40738abe02240b9815f04261c9c03982430412178a039c073023e052c81f87711dd1083610c820d041e032c01f9151019216b40af81a72299083e10681730036294410c820f0415084e2b3809c841f1c9c01685e30ae615ec064815f023e28ca106c01b14a208643938b80803700bc049801b041636cc10381088037042400d83db040f0efc0b1401b8406032c01f820702e6019410c821f003615ec2bb81ab02be4544104d14d0191081e1018207118a082a103c02f0d3e0816049815781e6055a101c16300ca06b411190af0211) (q (ReplayFast.packedGroup 6 0x6248b281448073041c086817d001a009c06d8163007204540d98041008600fc0e8929700c606542b381808087199c2f68fdd0c8a03e41418897056a49646e080c2808306cc0be8131014630a483a803f07764a5c33380a30076153c2728211104d00e657d803f014e058c08680db019e018c0c08025246a094201bc03702bd009e0068139001a0b54006803901b601fc0884023820e058a006c107008e021c0068023005e024c0848163035a0efc101815f030a42bc8b2949901ce087419580df0ade02e401f82470a7e440c2de804104ea0202011c00d010e011c08380270086012402e82d10252008c85a809e8093021c0218027008e0d0c4e6805f025a01240a9405fa232037c2b789cd017200fc13b82d1023601041a1914d0a724ac428f813f0306079c0d790af0ef2387a021c027008e010c08681151f8e044c8a68539011a1b04958803f0cc2139405c4043808e022c0864027801a011c08380270086022c06d91190302037c03980628087041c0438047004e446406f834300be010c07e807384e6117ca3a80b9011e12bc01f405f80f6021a013c05f010d00360438107001a057c013815300bf01e40864027801a041c0af80cb007e011c013400d810e011c083800d0212058c1df805f02e616bc0848163077e00bc39180cb048e16e4106801b177e024406f405f805e042406580730b72091a006c0cb007e011c02f800d20da0b444e680a90226048c139827901be04fc88b883b27e90036043805f0ba6011c34f83bf0136446475181a1001a049404f8094801b14f45f5851b0d720324966800c8137032c01f85d30d3e070c16889cd024609e404ac343215e4594751932701ce07bc18583390f4a08b202fc04707560454065805e811741b4060408782fa041c528823d008e446406f8087007e27341398279028a117ca3a808f095d021e0838a51008e08f488c80df20da03142b780b880cb16e4077405f804e00fa023c107008e29440be805f008e01940a2823d235a021c0b84065808e041c528841302fa01944e6407794a208f406291a702f9011e2098107008e04340af807900ee054a03cc043025901de08682070cc2022c3094047808e041c209807702c604241df8079012a107404d4095820e04240b183bf012a026e01f88b304850256083802f012604240b1856f01be526404a81ac81230efc85794990e32086497e81ac80f300c405c803e80ef011c03b8665235a01e4043c413083a3aa401f4079826e080408b4077820e011c03b8079010e02440658288812300fc14480911406037a04ac7230d5e230c012866f1e4a045a043c9cd022901e6083804700ee104c139927d007e00c413c8567029901de20992c301be01dc08a89cd04e649f4095803e80ef036c209806300cb09cc13c927d007d018e96180df06b20d0435d80630732352483083bb26920ac492491cb01a9011e03c80870136104c04a810700ca01dc0238031007e49f41399195024a027a023c107012a01949618046813f02a4060806d06860122032c0650036088c973409b810e032c01f841d020e024408f8fe50e46230c0b94095820e06b40ec82c88123032c2bd8230810f041c09691eb02be38f40864079820e00bc332807900f6091406081f306bd01ee083802f05a2041c017866500f501e6083802f0cca01e4168807b8402008a03cc3ab030101de08a8145029a04fc0db90ae809702f42f6804b012a10bc0d8841080db2734122835e80bb076402e406ba34e059a02fc19105a1016e24886a080a72d9405140518cd21b4c090831d1aa1001e00381f71ced013e0e492890019012e05e8e048057041c017402984e609e40ad803e8047089c096401f8b72075200bc23f02a10056167818a800b158c2b28017002a10f421b80df000a08dc58381610451005600a80df000a005c083852500460e5411b802b0096152c0a38745066e05a40ac82bd2342069400f8161159a00a4043404b800a037c11b855f002e012c9f6809a809716cc18f402b800a037c11b80170c2600a62af80170cce158418f4023800a0e542b0801700f2157c00a801f24b205847e6831f0cce027c07881f91cf1007e5838692802b158400a8017003e013c0598667017d007e00a855f002e357418f4015a68e005a002c017000a157c00a804f0ac2014c00f4015800a005c22185250a961c2400a804b0c25007e9a3831e802b005c00284430a4a15942af942b1aba15840838022800b005c2b0801f0abe357400280b9063d001600b85610aca007c2af8d5d0496063c00a831f0cc21874002913f00a1008e0c7824b01be024471881e51ddd00560028023002e007c6ae80b10aca157c2b080850fb602941d29125063d00160118017003e357405885650abe063c1258561020e00a401581690faa038406685ed000a00542a2805f00b602149b8831e80b7009406f8a6d12aa0c7c10981e5151e1df47188e351c920bbc0e340058aca005c0838029003e00ac07085ed0146357401180250faa043c0b480b10abe063c12585250a961c2430980df04e61bbc002829914da086c10784b723ed007e00b8525003e04cc08280d71592007c099805b0aca035c2af8017020a00ac2b0806b0efa1abc18f406b831e092c0b4831f24fa1bbc109405f8a4a14ac752405b803e04cc06b80170aca037c2b0866711ba) (ReplayFast.packedGroup 6 0x11c00d4011820e001401c801080bb28140098a0680b7005c13486791859014e04e81010011005600a828a80a30054068400d82920032027c0150a45013600a8a1c8097005405b4049a0aa0032023c01511d1010e7cd800c808300549a4403f802a4c8a01cc571001900de00a823c806300541e9402f802a092a016c6f5001900ae2b4800c8053003409387010de9009e2358005238100962b6800c803f004c5e14017801a48040838005002e30d40048025003e104c9358afb0cce28848458c2b0076005461a8b35252e19c4618401f801a00240d69119003d00960048c35184600c40ee90bd1861005e0d689c3000a47e400b402380623f1a00fc57112b9006e00680150ad2316200bc00d002e08ca00cc39b0019005e00a800d002e08f411185d30ae2005400681070496052c4a4909c802f005c00a823d0446006400d4011802a004200dc015047a42bc56940118626004200cc00d0ada004a00bd2010019005684a800c800f001c738800703ca3f42008c107049615f40a58ee6801b0014083800d00221a7c102802b001b003400d8017022a00640088025014200fc0988015256e09cc16783c7003d006e00d8015802e043400a90c10181006e00b80190022007c00b8019030200441ab81d104e6209c0094019801a01d41ab800d044a005c008869f06b60d7c1a08131022a07440338b0725020eec00c40178686005c1ad8015001a08940ec4017802a0d5c00b811f05a1005e2b780130021005600b800d1012004400f8015002e0434006833d04e6006c95e80de803719ac05383a70476435c1f34017802a25a47858017002a0034404801b074e08ec041928d0dc5006e00880df1e4600242848174802f004434f800d10120c7a00ac00d10120094011801b00221a7c00a81cb002d008e00d80110026060200dc35700221a7c00a801b04e6209c012802301be08bc0cb81cb0316043409182348047006c1398bbb0019007e0c08509022d006e2b78022802b005400d801f0047037c95e89cd0219007e008803f1112028c8c1800c8037004401f81dd1301005601f8279022a00440a98f2301be15bc07d4011801a0e5400d8011003e09cc0364011801a0054008819e803f041c0068015087e06ec00d87670046007c0af809304e600dc01f82f70cc222cc2f680b9011236a407c8413229a012a00fc01f0047028c00a8107001a10fc01281bb01da4bda00fc107002a003400d827327da00fc90481a70411006e00a800d0022037c921801b002a003421f92dd020e00fc0af815323d60434130802480370054006801101be2eec921803f006212bc9ec808e802b0b5408880e500d6044400a801b12d20b5200dc01b007e0444083820b036a273200dc0150272044457d81070416199c4e682731fba028c00f8024802b05bc0728025002a00fc72f801b020e06d200dc10702de00940728015007e397c139819b001a082c88c807501be2eec18f4015804a006c5a793a70029006e09c801f0036028a00fc15112da0b4c088401b960e003200cc0a302c241d2006c00d004e006416a81a9013100660138019020e01da00cc00d004e00a401680190036041c079401b83be008c01383bf0e3616e4083801a8033009400f802f0ce60062017d1a702610066092835f005e0efc1e0810b218a41b408c834519e21afc022865907ea1cdc00c877b0f3a348435d8cfb16821c52017c7170d76431200fc0250152030405d816d077e3a8c5d892550e360684026848d003d00a6014802d825a0434083823d004e47ac71e815e8053009401380290ce600b4060810702c6431412286c10a7a0d6c35f90fa805b009c014802d018a469c0aa402d804a19cc1df880324aa28b438d86bb091a16e49b781a101d100a6012813b015204c4a46813f234e00aa013c00d004e00a4016812d026e04c409d802f027e009419880410156041c084821f039600fa017c131020e042479189cd01be09cc012802f007e19a49d38053060100be2fc92ab02f608ac0ee402d820e0094021802901b600b40b9807f022d00b6023802d007e009c3398039083a397c0e2827303ba090411580df223200bc11740478086036c023402d8086036c016804782be04340c689ce805b009c02180390052036c0168173022e28245d88ea3034219a4028804f23260722016c67301b600b402383bf24aa1c5c516871b091a1aec2dc81d326dd011e08a828f008d00b633986a90a1213f4285802d065a01240b18115226e0a3c209845f0499012633983bf215e4c54516871b03ea028c2dc81fb0bda03bc18e8182808700a4013823d02e205f40838a511e46037c28480430059011e3348673286a3f742f281351b4e016c03240438af605da01cc039005205c401380db02fa009433982d32002196c32e88b50d7e12342dc81d3077100e60138039001a00a4654833107b20f041df818d022e010c2fc8047013a042c01281b3252e13f425981e921021dd40bf4047a232037c2b7802c80870d5c01f81d1015900e6013905b004500a60838039005225a40174029804a041c01c8027001a010c1698157008e012409d80291fed012615a800d009217942f4803f24b2370407540498072009c3398dfe808f009434480a28087009400680f5004e00e409f8145020e024c5d880dd01b602f492a848d02061c6a020c02505a6))) (q (ReplayFast.packedGroup 4 0x1440028107238236ac02a807d02d214c469889b1002e157410a8030800300940008015000d007600880130065005601c802521e20014083802d0e060054525804a802b012401c8025000a041c0a58015002200ec7818b8517cd000600e80010df200b200ec55500720094205931d04d611ac0638017010a248400e80290bed005e012840b08d600e401f877d0aa20124005802e8003002c03e809706a6005c00f80011ca9005e02485510aaa00e4012800501a6031c27a803f009e0e2400b90f103c23aec16f80e31242282c0148046802f002c0128e7500d239e47368713002d000601285510aaa002c01c8107130e009c23583f1003e39bc71d8e751c66011403081ff01ee05743b581c104aa095c000906f1cc9007e012846b0042041c01c8027130e23042a8855500920014878808511a21334398804107ee007c01e816b1dfa3c0409183bf006d002e01281e503e23f2c01281e500b615442aa8005007226544c3803f052e01241fb800b020e3f647ed8f6b1e363c0c5c285d5006a070c2ca400b801601bc01c8025000a041c95987e100ae0c84166405b80de014e0128006808f250c023805300b9011e78c8eff1d9232dc7b2402f80d2016c73c4015805e041c3c18014801f00b4380908b000a003a00ac0151dcd007e00f80168037) (q (ReplayFast.packedGroup 3 0x2001c001000600140c381930332010c15a8ffd263622f40268f46800b001401290f1005a266c0254003804a000401c80030092041c00280110296004c0d680090066008c00d4003805a17b400687010df203e430582bd000610bc0074001820e001401280390092000400390f11b9651bc15e802d0e62265c38193fd13260044009803317c5001e024800b007200940028107000e38cc00e800b004a000401c827300a2001c029854d00e200547378e330aaa38ec07b85511cea07fc0ae876b22de45f44608e730386012424b88d5188638ac34981d7005d005600283ff00b22be4190921a800f00e4012800104e6) (ReplayFast.packedGroup 0 0x640158003292a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39376 : (runProg 6 (evenMask 217) (s39376,get4 s39376 0) p39376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h64 h69 h84 h88 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s39376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z725 7),(R Z5257 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5825,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6620,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u84 Z186 84),Z4506,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z892 84),(R Z5399 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u40 Z1837 40),(R Z5988 u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2839,(R Z6861 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z415 65),Z4789,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5582 u93 93) u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u40 Z2036 40),Z6180,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 Z3201 126),(R Z7134 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z577,Z4949,Z577,Z577⟩,⟨(R u91 Z1384 91),Z5693,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2294 108),Z6400,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3471,(R (R Z7529 u28 28) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4205,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z771,(R Z5297 u127 127),Z771,Z771⟩,⟨Z1734,Z5841,Z1734,Z1734⟩,⟨Z2630,Z6708,Z2630,Z2630⟩⟩,⟨⟨Z289,(R Z4587 u127 127),Z289,Z289⟩,⟨Z917,(R Z5509 u93 93),Z917,Z917⟩,⟨Z1902,Z6028,Z1902,Z1902⟩,⟨(R u40 Z2884 40),Z6893,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z454,Z4833,Z454,Z454⟩,⟨(R u71 Z1169 71),(R Z5616 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),Z6232,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3303 126),Z7275,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R Z5001 u127 127),Z599,Z599⟩,⟨Z1432,Z5715,Z1432,Z1432⟩,⟨Z2346,Z6446,Z2346,Z2346⟩,⟨Z3546,(R Z7632 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4305,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z800,(R (R Z5336 u93 93) u117 117),Z800,Z800⟩,⟨Z1757,(R Z5858 u117 117),Z1757,Z1757⟩,⟨Z2671,(R Z6769 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z319 71),Z4675,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1010 84),(R (R Z5531 u93 93) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,Z6068,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z6961 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,Z4862,Z484,Z484⟩,⟨Z1235,Z5644,Z1235,Z1235⟩,⟨(R u108 Z2164 108),Z6294,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3351,(R (R Z7360 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5040,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1562,Z5750,Z1562,Z1562⟩,⟨Z2415,(R Z6500 u88 88),Z2415,Z2415⟩,⟨Z3649,(R Z7735 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4431,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z840 65),Z5363,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,Z5956,Z1797,Z1797⟩,⟨(R u126 Z2809 126),(R Z6816 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4735,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5565 u93 93) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1990 7),(R Z6126 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4891,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1322,(R Z5662 u127 127),Z1322,Z1322⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6342 u116 116),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3388,(R (R Z7442 u88 88) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z696,Z5206,Z696,Z696⟩,⟨Z1639,(R Z5778 u127 127),Z1639,Z1639⟩,⟨(R u108 Z2499 108),(R Z6548 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3818,(R Z7796 u116 116),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4046 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z5266,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5829,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z6642,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z899,Z5403,Z899,Z899⟩,⟨(R u108 Z1859 108),Z5996,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2848,(R Z6872 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),Z4794,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,(R (R Z5586 u93 93) u127 127),Z1129,Z1129⟩,⟨(R u40 Z2044 40),(R Z6190 u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z3207 126),Z7189,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4971 u93 93),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5697 u127 127),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2310,(R Z6410 u28 28),Z2310,Z2310⟩,⟨Z3489,(R Z7568 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4243,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z778,Z5304,Z778,Z778⟩,⟨Z1740,Z5845,Z1740,Z1740⟩,⟨(R Z2635 u179 179),Z6716,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4635 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5517 u93 93) u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6040,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6899 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z462,Z4838,Z462,Z462⟩,⟨(R u71 Z1175 71),Z5630,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6248,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3315 u127 127),(R Z7297 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z618,Z5013,Z618,Z618⟩,⟨(R u84 Z1438 84),(R Z5731 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2382 126),(R Z6456 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3551,(R (R Z7650 u28 28) u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4374 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,Z5345,Z806,Z806⟩,⟨Z1761,(R Z5862 u127 127),Z1761,Z1761⟩,⟨Z2678,Z6781,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z327 71),(R Z4695 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5539 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1969,Z6092,Z1969,Z1969⟩,⟨(R u121 Z2952 121),(R Z6993 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z488,(R Z4867 u127 127),Z488,Z488⟩,⟨(R u57 Z1253 57),(R Z5648 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2177 108),Z6304,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3357,(R Z7397 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z657,(R Z5046 u127 127),Z657,Z657⟩,⟨Z1577,Z5765,Z1577,Z1577⟩,⟨(R u107 Z2428 107),(R Z6510 u88 88),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3690,(R Z7742 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4447,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),Z5375,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z5964,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2816 126),(R Z6832 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4745,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1076,(R Z5569 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6136,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7074,Z3071,Z3071⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4896,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1338,Z5669,Z1338,Z1338⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6350,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3422,(R Z7447 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z703 u94 94),(R Z5227 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5782 u127 127),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u57 Z2512 57),(R Z6566 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3825,(R Z7817 u116 116),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4069,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),Z5274,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5833 u117 117),Z1706,Z1706⟩,⟨Z2611,Z6650,Z2611,Z2611⟩⟩,⟨⟨Z267,Z4561,Z267,Z267⟩,⟨(R u84 Z904 84),Z5409,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,Z6004,Z1879,Z1879⟩,⟨Z2858,Z6885,Z2858,Z2858⟩⟩,⟨⟨Z436,(R Z4798 u127 127),Z436,Z436⟩,⟨(R u7 Z1139 7),(R Z5594 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2052 40),Z6202,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3230,(R Z7200 u116 116),Z3230,Z3230⟩⟩,⟨⟨Z586,Z4985,Z586,Z586⟩,⟨(R u91 Z1423 91),(R Z5701 u127 127),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6418,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3503,(R Z7590 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z4263,Z35,Z35⟩,⟨Z783,(R Z5308 u117 117),Z783,Z783⟩,⟨Z1746,(R (R Z5849 u117 117) u127 127),Z1746,Z1746⟩,⟨(R (R Z2660 u116 116) u123 123),Z6733,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R Z298 u69 69),Z4650,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5521 u93 93),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨(R (R Z2928 u88 88) u104 104),Z6920,(R (R Z2928 u88 88) u104 104),(R (R Z2928 u88 88) u104 104)⟩⟩,⟨⟨Z472,Z4844,Z472,Z472⟩,⟨Z1197,Z5635,Z1197,Z1197⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6260,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3320,(R Z7333 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z625,Z5019,Z625,Z625⟩,⟨Z1464,Z5740,Z1464,Z1464⟩,⟨(R u126 Z2390 126),Z6472,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3632,(R (R Z7689 u28 28) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4405 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z810,(R Z5351 u127 127),Z810,Z810⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨(R Z2690 u20 20),(R Z6791 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4707 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1025,(R Z5544 u93 93),Z1025,Z1025⟩,⟨(R Z1974 u104 104),Z6104,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2960 121),Z7003,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z492,Z4881,Z492,Z492⟩,⟨(R u121 Z1271 121),(R Z5652 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6312 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3375,Z7404,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5050 u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1585 91),Z5769,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2451 u127 127),(R (R Z6526 u88 88) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3750,(R (R Z7752 u28 28) u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4466 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z859,Z5380,Z859,Z859⟩,⟨Z1821,Z5972,Z1821,Z1821⟩,⟨Z2826,(R Z6841 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z365 71),(R Z4750 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1088,(R (R Z5573 u93 93) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6148,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z7089,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z548,Z4901,Z548,Z548⟩,⟨(R u91 Z1369 91),Z5682,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6358 u88 88),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3428,Z7461,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z5235,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z5786,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6580,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3895,(R Z7832 u116 116),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4111,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,Z5289,Z758,Z758⟩,⟨Z1724,(R Z5837 u127 127),Z1724,Z1724⟩,⟨Z2620,(R Z6668 u116 116),Z2620,Z2620⟩⟩,⟨⟨Z271,Z4571,Z271,Z271⟩,⟨Z908,(R (R Z5414 u117 117) u127 127),Z908,Z908⟩,⟨Z1894,Z6020,Z1894,Z1894⟩,⟨(R (R Z2875 u117 117) u127 127),Z6889,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z446,(R Z4823 u93 93),Z446,Z446⟩,⟨(R u7 Z1146 7),Z5606,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2056 40),Z6224,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7249 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 Z590 108),Z4989,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5705,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2339,Z6428,Z2339,Z2339⟩,⟨Z3519,(R Z7596 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4291,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z795,(R Z5312 u127 127),Z795,Z795⟩,⟨Z1753,(R Z5853 u117 117),Z1753,Z1753⟩,⟨(R Z2665 u123 123),Z6749,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z311 7),Z4662,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u91 Z961 91),(R Z5527 u93 93),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u40 Z1937 40),(R Z6058 u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2940 57),Z6931,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z480,(R Z4848 u127 127),Z480,Z480⟩,⟨(R Z1205 u20 20),Z5640,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6284,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3324,(R Z7341 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5034,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5745,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3642,(R (R Z7696 u28 28) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4413 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z823 1),Z5358,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R (R Z5870 u117 117) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6804 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),Z4721,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1046,(R Z5561 u93 93),Z1046,Z1046⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6114,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R u121 Z2964 121) u123 123),Z7038,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4886,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5657,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2230 107),Z6322,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3382,Z7416,Z3382,Z3382⟩⟩,⟨⟨Z683,(R Z5055 u127 127),Z683,Z683⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5773 u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u108 Z2481 108),(R Z6536 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3756,(R (R Z7766 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4494,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z882,Z5395,Z882,Z882⟩,⟨Z1828,Z5980,Z1828,Z1828⟩,⟨Z2830,(R Z6847 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z392 1),(R Z4785 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1108,(R Z5578 u93 93),Z1108,Z1108⟩,⟨(R Z2024 u104 104),Z6168,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3195 126),(R (R Z7118 u28 28) u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4944,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1375 91),Z5687,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u108 Z2282 108),Z6380,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3445,(R Z7477 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R Z5246 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5820,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6600,Z2560,Z2560⟩,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4031,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z5260,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5826,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6622 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u84 Z187 84),Z4507,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z894 84),Z5400,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 Z1846 108),(R Z5990 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2840,Z6863,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z418 65),Z4791,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u40 Z2038 40),Z6182,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 Z3202 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z578,Z4950,Z578,Z578⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5694 u117 117),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2295,Z6404,Z2295,Z2295⟩,⟨Z3472,(R Z7530 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4221,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,Z5301,Z774,Z774⟩,⟨Z1735,(R Z5842 u127 127),Z1735,Z1735⟩,⟨Z2631,(R Z6710 u116 116),Z2631,Z2631⟩⟩,⟨⟨Z290,Z4623,Z290,Z290⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5513 u93 93),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1908,Z6030,Z1908,Z1908⟩,⟨Z2885,Z6894,Z2885,Z2885⟩⟩,⟨⟨Z456,Z4835,Z456,Z456⟩,⟨(R u71 Z1171 71),Z5625,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2102 57),Z6236,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3304 126),(R Z7276 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z609,Z5007,Z609,Z609⟩,⟨Z1433,Z5725,Z1433,Z1433⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨Z3547,(R (R Z7633 u28 28) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4307,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z803,(R Z5338 u93 93),Z803,Z803⟩,⟨Z1758,(R (R Z5859 u117 117) u127 127),Z1758,Z1758⟩,⟨Z2672,Z6772,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z320 71),(R Z4679 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5534 u93 93),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1959,Z6074,Z1959,Z1959⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6972 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z485,Z4863,Z485,Z485⟩,⟨(R u57 Z1242 57),Z5645,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2166 108),Z6296,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3352,Z7364,Z3352,Z3352⟩⟩,⟨⟨Z652,(R Z5041 u127 127),Z652,Z652⟩,⟨Z1563,(R Z5751 u127 127),Z1563,Z1563⟩,⟨(R Z2423 u43 43),(R Z6502 u88 88),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3651,(R (R Z7739 u28 28) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4437,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),Z5366,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1799 107),Z5958,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2812 126),(R Z6818 u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4739,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z5566 u93 93),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z6128 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z7068,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u91 Z525 91),Z4892,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1328,Z5664,Z1328,Z1328⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6344 u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3390,(R Z7444 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z699 u94 94),(R Z5222 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1642,(R Z5779 u117 117),Z1642,Z1642⟩,⟨(R Z2504 u104 104),(R Z6560 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3821,Z7800,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4047 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z742 71),(R Z5267 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5830,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u116 116),Z6644,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4542,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z901 84),Z5405,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5998,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2849,(R Z6881 u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z427 65),(R Z4795 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),Z5588,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2046 40),(R Z6192 u88 88),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7192 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z583,(R Z4972 u93 93),Z583,Z583⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5698 u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2313,(R Z6412 u28 28),Z2313,Z2313⟩,⟨Z3498,(R (R Z7578 u28 28) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4245,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z779,Z5305,Z779,Z779⟩,⟨Z1741,(R Z5846 u127 127),Z1741,Z1741⟩,⟨Z2651,(R Z6721 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R Z295 u69 69),Z4639,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z943 u27 27),(R Z5518 u93 93),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6044,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2925 u104 104) u116 116),Z6900,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z467,Z4839,Z467,Z467⟩,⟨Z1184,(R Z5631 u127 127),Z1184,Z1184⟩,⟨(R u121 Z2119 121),(R Z6250 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z7301,Z3317,Z3317⟩⟩,⟨⟨Z620,Z5015,Z620,Z620⟩,⟨Z1458,Z5736,Z1458,Z1458⟩,⟨(R u126 Z2384 126),Z6460,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3610,(R Z7651 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4383 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z807,Z5346,Z807,Z807⟩,⟨Z1762,(R Z5863 u117 117),Z1762,Z1762⟩,⟨Z2680,(R Z6783 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z328 71),Z4699,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5540 u93 93),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R Z1971 u104 104),(R Z6094 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2953 121),(R Z6995 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z489,Z4876,Z489,Z489⟩,⟨(R u57 Z1254 57),(R (R Z5649 u117 117) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2187,(R Z6306 u88 88),Z2187,Z2187⟩,⟨Z3359,Z7398,Z3359,Z3359⟩⟩,⟨⟨Z663,(R Z5047 u117 117),Z663,Z663⟩,⟨(R Z1578 u27 27),Z5766,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u107 Z2434 107),(R Z6512 u88 88),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3691,(R (R Z7746 u28 28) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4455 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z853 65),Z5376,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z5966,Z1814,Z1814⟩,⟨(R u126 Z2818 126),(R (R Z6837 u88 88) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4746,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1077,(R Z5570 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6138,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7075,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z4897 u127 127),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R Z1339 u94 94),Z5670,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6352,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3424,(R (R Z7451 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z704 u94 94),(R Z5228 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1655 u94 94),(R Z5783 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3854,(R Z7821 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4071,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),Z5275,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R (R Z5834 u117 117) u127 127),Z1712,Z1712⟩,⟨(R Z2612 u116 116),Z6652,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z268,Z4562,Z268,Z268⟩,⟨(R u84 Z905 84),Z5410,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨(R (R Z2872 u117 117) u127 127),Z6886,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z440,(R Z4814 u93 93),Z440,Z440⟩,⟨(R u7 Z1141 7),Z5596,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2053 40),Z6206,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3231,(R Z7205 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z587 108),Z4986,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u91 Z1424 91),(R Z5702 u117 117),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6420,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3505,(R Z7591 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4275,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z787,(R (R Z5309 u117 117) u127 127),Z787,Z787⟩,⟨Z1749,Z5850,Z1749,Z1749⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6738 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z304 7),Z4654,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z950 84),(R Z5522 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1925 40),Z6052,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R Z2929 u88 88) u104 104) u116 116),(R Z6922 u28 28),(R (R (R Z2929 u88 88) u104 104) u116 116),(R (R (R Z2929 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z473,(R Z4845 u117 117),Z473,Z473⟩,⟨Z1198,Z5636,Z1198,Z1198⟩,⟨(R u121 Z2126 121),Z6264,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7334,Z3321,Z3321⟩⟩,⟨⟨Z626,(R Z5020 u127 127),Z626,Z626⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5741,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2391 126),Z6484,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,(R (R Z7690 u28 28) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4407 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,Z5352,Z811,Z811⟩,⟨(R Z1787 u43 43),(R Z5867 u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2691 u20 20),Z6794,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4709 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,(R Z5548 u93 93),Z1032,Z1032⟩,⟨Z1975,Z6108,Z1975,Z1975⟩,⟨(R u121 Z2961 121),(R Z7020 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4882 u127 127),Z493,Z493⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5653,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6316,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3376,(R Z7409 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5052 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5770 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2454,(R (R Z6528 u88 88) u116 116),Z2454,Z2454⟩,⟨Z3753,(R Z7753 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z163,(R Z4467 u127 127),Z163,Z163⟩,⟨Z864,(R Z5381 u127 127),Z864,Z864⟩,⟨Z1822,Z5974,Z1822,Z1822⟩,⟨Z2827,(R Z6842 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R (R Z386 u88 88) u104 104),Z4768,(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5575 u93 93),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),(R Z6162 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u108 Z3116 108),(R Z7097 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z551,(R Z4903 u127 127),Z551,Z551⟩,⟨(R u91 Z1370 91),Z5684,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u108 Z2279 108),(R Z6360 u88 88),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3430,(R Z7466 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),Z5239,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5787 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6592,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3935,(R Z7842 u116 116),Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4119 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z765,Z5290,Z765,Z765⟩,⟨Z1726,Z5838,Z1726,Z1726⟩,⟨Z2623,Z6672,Z2623,Z2623⟩⟩,⟨⟨Z285,(R Z4575 u117 117),Z285,Z285⟩,⟨Z909,Z5415,Z909,Z909⟩,⟨Z1895,(R Z6022 u116 116),Z1895,Z1895⟩,⟨(R Z2876 u127 127),(R Z6890 u88 88),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z450,(R Z4824 u93 93),Z450,Z450⟩,⟨(R u7 Z1148 7),Z5610,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6226 u116 116),Z2083,Z2083⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z7255 u28 28) u116 116),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4990 u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5706 u127 127),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2342,Z6440,Z2342,Z2342⟩,⟨Z3521,Z7605,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z796,(R Z5328 u93 93),Z796,Z796⟩,⟨Z1754,Z5854,Z1754,Z1754⟩,⟨Z2667,(R Z6754 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z314 7),Z4663,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z998 84),(R (R Z5528 u93 93) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6060 u88 88),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z6932,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z481,Z4852,Z481,Z481⟩,⟨Z1206,Z5641,Z1206,Z1206⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z6286 u116 116),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3325,Z7342,Z3325,Z3325⟩⟩,⟨⟨(R Z647 u69 69),Z5036,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1553,(R Z5746 u127 127),Z1553,Z1553⟩,⟨Z2404,(R (R Z6494 u28 28) u88 88),Z2404,Z2404⟩,⟨Z3644,(R Z7698 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,(R Z4415 u93 93),Z87,Z87⟩,⟨(R u1 Z825 1),Z5360,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z1793 107),(R (R Z5871 u117 117) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6805,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z336 7),Z4722,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1047,(R (R Z5562 u93 93) u117 117),Z1047,Z1047⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6118,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4887,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5658,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2233 107),Z6324,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3384,(R Z7421 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z689,(R Z5056 u127 127),Z689,Z689⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5774,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u108 Z2486 108),(R Z6538 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3757,(R (R Z7768 u28 28) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4498 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z887 u20 20),(R Z5396 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1830 40),Z5982,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2832,Z6849,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),Z4786,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1112,(R Z5579 u93 93),Z1112,Z1112⟩,⟨(R u40 Z2031 40),Z6172,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 Z3197 126),(R Z7122 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z573,Z4945,Z573,Z573⟩,⟨(R u91 Z1378 91),Z5688,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2286 108),Z6392,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),Z5252,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),Z5821,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2564,Z6602,Z2564,Z2564⟩,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4038,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z5261,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z5827 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6628,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z189,(R Z4510 u127 127),Z189,Z189⟩,⟨Z895,Z5401,Z895,Z895⟩,⟨Z1848,(R Z5992 u28 28),Z1848,Z1848⟩,⟨Z2842,Z6866,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z421 65),Z4792,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1127 u94 94),(R Z5584 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u40 Z2041 40),Z6184,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3204 126),(R Z7136 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z580,(R Z4951 u127 127),Z580,Z580⟩,⟨(R (R u91 Z1390 91) u123 123),Z5695,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2306,(R Z6406 u88 88),Z2306,Z2306⟩,⟨Z3475,Z7539,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4227,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z775,(R Z5302 u127 127),Z775,Z775⟩,⟨Z1738,(R Z5843 u117 117),Z1738,Z1738⟩,⟨Z2632,(R Z6712 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z292,Z4627,Z292,Z292⟩,⟨(R Z940 u20 20),(R Z5514 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1918 u117 117),Z6032,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u40 Z2888 40),Z6895,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z459,Z4836,Z459,Z459⟩,⟨(R u71 Z1172 71),(R Z5628 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6240,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3305 126),Z7293,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z612,Z5010,Z612,Z612⟩,⟨(R u84 Z1435 84),Z5729,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2377 126),(R Z6450 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3548,(R Z7646 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4311 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z804,Z5340,Z804,Z804⟩,⟨Z1759,Z5860,Z1759,Z1759⟩,⟨Z2674,(R Z6777 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),Z4683,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5535 u93 93),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1960,Z6076,Z1960,Z1960⟩,⟨(R u121 Z2950 121),Z6979,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z486,Z4865,Z486,Z486⟩,⟨(R u57 Z1244 57),(R Z5646 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2173 108),Z6298,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3353,Z7370,Z3353,Z3353⟩⟩,⟨⟨Z653,Z5044,Z653,Z653⟩,⟨Z1569,(R Z5752 u127 127),Z1569,Z1569⟩,⟨Z2425,(R Z6506 u88 88),Z2425,Z2425⟩,⟨Z3663,(R Z7740 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4439,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),Z5370,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1802 107),Z5960,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2813 126),(R Z6819 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4743,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5567 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z6130 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z7069,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4893 u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1336 u94 94),Z5665,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6346,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3412,(R Z7445 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z701 u94 94),(R Z5223 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1651,Z5780,Z1651,Z1651⟩,⟨Z2507,(R (R Z6562 u28 28) u116 116),Z2507,Z2507⟩,⟨Z3823,(R Z7801 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4055,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),Z5269,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5831 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u116 116),(R Z6646 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4543,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z902 84),Z5406,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,⟨Z2850,(R Z6883 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z428 65),Z4796,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),Z5592,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2047 40),(R Z6196 u28 28),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3228,Z7194,Z3228,Z3228⟩⟩,⟨⟨Z584,(R Z4977 u93 93),Z584,Z584⟩,⟨(R u91 Z1421 91),Z5699,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6414,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7588 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4251 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z780,(R Z5306 u127 127),Z780,Z780⟩,⟨Z1743,(R Z5847 u117 117),Z1743,Z1743⟩,⟨Z2655,Z6724,Z2655,Z2655⟩⟩,⟨⟨(R Z296 u69 69),(R Z4645 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5519 u93 93),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6046,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2926 u88 88) u116 116),Z6902,(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨Z469,Z4842,Z469,Z469⟩,⟨Z1191,Z5632,Z1191,Z1191⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6252 u88 88),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3318,(R Z7322 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z621,Z5016,Z621,Z621⟩,⟨Z1459,(R Z5737 u127 127),Z1459,Z1459⟩,⟨(R u126 Z2386 126),Z6464,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,(R Z7671 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4391 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z808,(R Z5348 u117 117),Z808,Z808⟩,⟨Z1763,(R Z5864 u117 117),Z1763,Z1763⟩,⟨Z2683,Z6785,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z329 71),Z4702,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R Z5541 u93 93) u127 127),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R Z1972 u104 104),(R Z6096 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2958 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z490,Z4877,Z490,Z490⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5650,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6308 u88 88),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3372,(R Z7401 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5048,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1579 u27 27),(R Z5767 u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u107 Z2438 107),(R Z6522 u88 88),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3692,(R Z7747 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4459,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z854 65),Z5377,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z5968,Z1818,Z1818⟩,⟨(R Z2821 u117 117),(R Z6839 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4748,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1079,(R (R Z5571 u93 93) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6142,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7076,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z546,(R Z4898 u117 117),Z546,Z546⟩,⟨(R Z1340 u94 94),(R Z5671 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6354,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3425,(R Z7452 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z705,(R (R Z5231 u93 93) u117 117),Z705,Z705⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5784 u117 117),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u121 Z2535 121),Z6572,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3866,(R Z7830 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4091,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),Z5285,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,Z5835,Z1720,Z1720⟩,⟨Z2613,Z6664,Z2613,Z2613⟩⟩,⟨⟨Z269,Z4567,Z269,Z269⟩,⟨(R u84 Z906 84),(R Z5411 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,Z6008,Z1888,Z1888⟩,⟨(R (R Z2873 u117 117) u127 127),Z6887,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z443,(R Z4819 u93 93),Z443,Z443⟩,⟨(R u7 Z1143 7),(R Z5597 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2054 40),Z6208,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7217 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4987 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5703 u117 117),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2323,Z6422,Z2323,Z2323⟩,⟨Z3506,(R Z7594 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4283,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z790,Z5310,Z790,Z790⟩,⟨Z1750,(R Z5851 u127 127),Z1750,Z1750⟩,⟨(R (R Z2663 u116 116) u123 123),Z6741,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z308 7),Z4655,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5525 u93 93),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u40 Z1928 40),Z6054,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R Z2930 u88 88) u104 104) u116 116),Z6923,(R (R (R Z2930 u88 88) u104 104) u116 116),(R (R (R Z2930 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z476,Z4846,Z476,Z476⟩,⟨Z1202,(R Z5637 u127 127),Z1202,Z1202⟩,⟨(R u121 Z2128 121),Z6268,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z7337,Z3322,Z3322⟩⟩,⟨⟨Z629,Z5029,Z629,Z629⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5742 u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2393 126),(R Z6486 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3635,(R (R Z7691 u28 28) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4409 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z814 1),Z5355,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5868 u127 127),Z1788,Z1788⟩,⟨Z2735,(R Z6796 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4711 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1038,(R Z5549 u93 93),Z1038,Z1038⟩,⟨(R Z1976 u104 104),Z6110,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2962 121),Z7026,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4883,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5655,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6318,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3378,(R Z7413 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z679,(R (R Z5053 u117 117) u127 127),Z679,Z679⟩,⟨Z1606,Z5771,Z1606,Z1606⟩,⟨(R u40 Z2463 40),(R Z6530 u88 88),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3754,(R (R Z7757 u28 28) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4485,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z871,Z5390,Z871,Z871⟩,⟨(R u40 Z1824 40),Z5976,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2828,(R Z6845 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z387,Z4776,Z387,Z387⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5576 u93 93) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),(R Z6164 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3119 u116 116) u123 123),Z7112,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨Z557,Z4929,Z557,Z557⟩,⟨(R u91 Z1372 91),Z5685,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 Z2280 108),(R Z6364 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3441,Z7471,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),(R Z5243 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5788 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z6594 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4191,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z768,Z5292,Z768,Z768⟩,⟨Z1729,(R Z5839 u117 117),Z1729,Z1729⟩,⟨Z2625,(R Z6702 u116 116),Z2625,Z2625⟩⟩,⟨⟨Z287,Z4577,Z287,Z287⟩,⟨Z910,(R Z5416 u127 127),Z910,Z910⟩,⟨Z1897,(R Z6024 u116 116),Z1897,Z1897⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6891 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z452,Z4826,Z452,Z452⟩,⟨(R u7 Z1149 7),Z5614,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z6228 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3301 126),(R Z7256 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4991,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u91 Z1430 91),(R Z5707 u127 127),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2344,(R Z6442 u116 116),Z2344,Z2344⟩,⟨Z3524,(R Z7610 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4299 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z797,(R Z5332 u93 93),Z797,Z797⟩,⟨Z1755,Z5855,Z1755,Z1755⟩,⟨Z2668,Z6757,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),Z4666,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z999 84),(R Z5529 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1955,(R Z6062 u28 28),Z1955,Z1955⟩,⟨(R u57 Z2945 57),(R Z6936 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z482,Z4856,Z482,Z482⟩,⟨(R Z1207 u20 20),(R Z5642 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6288 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3326,(R (R Z7343 u28 28) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5037,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1556,(R Z5748 u117 117),Z1556,Z1556⟩,⟨Z2409,(R (R Z6496 u28 28) u88 88),Z2409,Z2409⟩,⟨Z3645,(R (R Z7716 u88 88) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4419 u93 93) u127 127),Z88,Z88⟩,⟨(R u1 Z828 1),Z5361,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1794,(R Z5872 u127 127),Z1794,Z1794⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6808 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4725 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1049,(R Z5563 u93 93),Z1049,Z1049⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6120,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7051 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4888 u127 127),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5660,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6328,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3385,(R Z7424 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z691,Z5196,Z691,Z691⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5776,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u108 Z2487 108),(R Z6542 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3799,Z7769,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4499 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z888 u20 20),Z5397,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z1831 40),Z5984,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2833,(R Z6854 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z404 1),Z4787,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1121,(R (R Z5580 u93 93) u127 127),Z1121,Z1121⟩,⟨(R u40 Z2033 40),Z6176,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u126 Z3198 126),(R Z7128 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z574,Z4946,Z574,Z574⟩,⟨(R u91 Z1379 91),Z5691,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2287 108),(R Z6394 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3447,(R Z7502 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),Z5253,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),(R Z5822 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2570,Z6604,Z2570,Z2570⟩,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4042,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),Z5265,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5828 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z6632,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4531,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,(R Z5402 u127 127),Z897,Z897⟩,⟨(R u108 Z1853 108),Z5994,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2847,(R Z6867 u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z422 65),Z4793,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5585 u93 93) u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u40 Z2042 40),Z6188,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 Z3205 126),(R Z7156 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4968 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5696,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2308,(R Z6408 u88 88),Z2308,Z2308⟩,⟨Z3488,Z7549,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4239 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,(R Z5303 u117 117),Z777,Z777⟩,⟨Z1739,Z5844,Z1739,Z1739⟩,⟨(R Z2634 u179 179),Z6713,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z293,Z4631,Z293,Z293⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5515 u93 93),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1919 u69 69),Z6036,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u40 Z2897 40),Z6898,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z461,(R Z4837 u127 127),Z461,Z461⟩,⟨(R u71 Z1174 71),Z5629,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z6244,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),Z7295,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z615,(R Z5011 u127 127),Z615,Z615⟩,⟨(R u84 Z1437 84),Z5730,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2380 126),(R Z6452 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3550,(R Z7649 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4371 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z805,Z5344,Z805,Z805⟩,⟨Z1760,(R Z5861 u127 127),Z1760,Z1760⟩,⟨Z2677,Z6780,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z322 71),(R Z4691 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5538 u93 93) u117 117),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R (R Z6982 u28 28) u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z487,Z4866,Z487,Z487⟩,⟨(R u57 Z1245 57),(R Z5647 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2175 108),Z6300,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3355,(R Z7381 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z654,Z5045,Z654,Z654⟩,⟨(R Z1574 u27 27),Z5762,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2427 u43 43),(R Z6508 u88 88),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3689,(R Z7741 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4443,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),Z5371,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),Z5962,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2815 126),(R (R Z6829 u28 28) u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4744,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z5568 u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z6132 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),(R Z7072 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4895,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1337 u94 94),Z5667,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6348,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3413,(R Z7446 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z702 u94 94),(R Z5224 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5781,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u57 Z2509 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3824,(R Z7806 u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4067 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z5270,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5832 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u116 116),(R Z6648 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z247,(R Z4551 u127 127),Z247,Z247⟩,⟨(R u84 Z903 84),(R Z5407 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1876,Z6002,Z1876,Z1876⟩,⟨Z2857,Z6884,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z430 65),Z4797,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),Z5593,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2048 40),Z6200,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3229,Z7195,Z3229,Z3229⟩⟩,⟨⟨(R u108 Z585 108),Z4983,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5700,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6416,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3501,(R Z7589 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4259 u93 93),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z782,(R Z5307 u117 117),Z782,Z782⟩,⟨Z1744,(R Z5848 u117 117),Z1744,Z1744⟩,⟨Z2658,(R Z6729 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R Z297 u69 69),(R Z4647 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z947 84),(R (R Z5520 u93 93) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6048,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2927 u88 88) u104 104) u116 116),Z6918,(R (R (R Z2927 u88 88) u104 104) u116 116),(R (R (R Z2927 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z470,Z4843,Z470,Z470⟩,⟨Z1196,Z5633,Z1196,Z1196⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6256 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3319,(R Z7332 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z623,Z5018,Z623,Z623⟩,⟨Z1461,Z5738,Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6468,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,(R Z7687 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4399 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z809,Z5350,Z809,Z809⟩,⟨Z1764,(R (R Z5865 u117 117) u127 127),Z1764,Z1764⟩,⟨(R Z2689 u20 20),Z6786,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z330 71),Z4703,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1023,(R Z5543 u93 93),Z1023,Z1023⟩,⟨(R Z1973 u104 104),Z6100,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2959 121),(R Z7000 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z491,Z4880,Z491,Z491⟩,⟨(R u121 Z1270 121),(R Z5651 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6310 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3373,Z7403,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5049,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1584 91),Z5768,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u107 Z2440 107),(R Z6524 u88 88),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3696,(R Z7751 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,Z4462,Z141,Z141⟩,⟨(R u65 Z856 65),Z5379,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1819 40),Z5970,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2825,(R Z6840 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),Z4749,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1082,(R Z5572 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6144,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7080 u116 116),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z547,(R Z4899 u117 117),Z547,Z547⟩,⟨(R u91 Z1368 91),Z5680,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6356,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3427,Z7455,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R Z5233 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1658 u88 88) u94 94),(R (R Z5785 u117 117) u127 127),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R u121 Z2541 121),Z6576,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3868,Z7831,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4103,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z754,(R Z5288 u117 117),Z754,Z754⟩,⟨Z1723,(R Z5836 u127 127),Z1723,Z1723⟩,⟨Z2619,(R Z6666 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z270,Z4570,Z270,Z270⟩,⟨Z907,(R Z5413 u117 117),Z907,Z907⟩,⟨Z1893,Z6018,Z1893,Z1893⟩,⟨(R Z2874 u117 117),Z6888,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z444,(R (R Z4822 u93 93) u117 117),Z444,Z444⟩,⟨(R u7 Z1145 7),Z5601,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2055 40),Z6212,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7248 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z589,Z4988,Z589,Z589⟩,⟨(R u91 Z1426 91),(R (R Z5704 u117 117) u127 127),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,Z6424,Z2336,Z2336⟩,⟨Z3517,(R (R Z7595 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4286,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z794,(R Z5311 u127 127),Z794,Z794⟩,⟨Z1752,(R Z5852 u127 127),Z1752,Z1752⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6746 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4659 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z958 91),(R Z5526 u93 93),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1931,Z6056,Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z478,Z4847,Z478,Z478⟩,⟨(R Z1203 u20 20),(R Z5639 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨Z3323,Z7340,Z3323,Z3323⟩⟩,⟨⟨Z632,Z5033,Z632,Z632⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5744,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2394 126),(R Z6488 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3641,(R (R (R Z7695 u28 28) u88 88) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4411 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z817 1),Z5356,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),(R Z5869 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2738,Z6800,Z2738,Z2738⟩⟩,⟨⟨Z334,(R (R Z4719 u117 117) u127 127),Z334,Z334⟩,⟨Z1044,(R Z5559 u93 93),Z1044,Z1044⟩,⟨Z1977,Z6112,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7036 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4884,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1288,Z5656,Z1288,Z1288⟩,⟨(R u107 Z2226 107),Z6320,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3380,Z7415,Z3380,Z3380⟩⟩,⟨⟨Z680,Z5054,Z680,Z680⟩,⟨Z1614,Z5772,Z1614,Z1614⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z6532 u88 88),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3755,(R Z7758 u28 28),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4486,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z873,Z5394,Z873,Z873⟩,⟨(R u40 Z1825 40),Z5978,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2829,(R (R Z6846 u28 28) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z389 1),Z4782,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5577 u93 93) u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),Z6166,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7115,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4935,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1373 91),(R Z5686 u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u108 Z2281 108),Z6368,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3443,(R Z7472 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),Z5245,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),Z5817,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2556 u117 117),(R Z6596 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4199 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z770,Z5296,Z770,Z770⟩,⟨Z1732,Z5840,Z1732,Z1732⟩,⟨Z2626,(R Z6704 u116 116),Z2626,Z2626⟩⟩,⟨⟨Z288,Z4579,Z288,Z288⟩,⟨Z915,(R Z5417 u127 127),Z915,Z915⟩,⟨Z1899,Z6026,Z1899,Z1899⟩,⟨Z2878,Z6892,Z2878,Z2878⟩⟩,⟨⟨Z453,Z4832,Z453,Z453⟩,⟨(R u71 Z1167 71),Z5615,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z6230,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3302 126),Z7265,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z593,Z5000,Z593,Z593⟩,⟨(R u84 Z1431 84),Z5714,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2345,(R Z6444 u116 116),Z2345,Z2345⟩,⟨Z3545,(R Z7616 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4303,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z798,(R Z5333 u93 93),Z798,Z798⟩,⟨Z1756,(R Z5856 u127 127),Z1756,Z1756⟩,⟨Z2669,(R Z6762 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z317 7),(R Z4671 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1004 84),(R Z5530 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1956,(R Z6064 u28 28),Z1956,Z1956⟩,⟨(R u57 Z2946 57),(R Z6949 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z483,Z4857,Z483,Z483⟩,⟨(R Z1208 u20 20),(R Z5643 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6292,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3328,(R Z7356 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5039,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1557,(R (R Z5749 u117 117) u127 127),Z1557,Z1557⟩,⟨Z2411,(R Z6498 u88 88),Z2411,Z2411⟩,⟨Z3647,(R (R Z7732 u88 88) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4422,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z830 1),(R Z5362 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1796 107),Z5954,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6811,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4727 u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z5564 u93 93),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6124,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7054,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u91 Z522 91),Z4889,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5661,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6340,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3386,Z7431,Z3386,Z3386⟩⟩,⟨⟨Z693,Z5201,Z693,Z693⟩,⟨Z1638,Z5777,Z1638,Z1638⟩,⟨(R u108 Z2493 108),(R Z6544 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3800,(R Z7780 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4505,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z891 84),Z5398,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,(R Z5986 u88 88),Z1834,Z1834⟩,⟨Z2836,Z6856,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z405 1),Z4788,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5581 u93 93) u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u40 Z2035 40),Z6178,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z3200 126),(R Z7129 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4947,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u91 Z1381 91),(R Z5692 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2288 108),(R Z6396 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3469,(R (R Z7512 u28 28) u88 88),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),Z5256,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z5823,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6608,Z2576,Z2576⟩,Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39376 ok39376)
