import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s17826 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1414164371881738266) (lf 2056419) (lf 131952938975276)) (node (lf 14295408773) (lf 121510062301387) (lf 3375413) (lf 131954281152576)) (node (lf 99517145063587) (lf 16711885013) (lf 3506557) (lf 1130496975293464602)) (node (lf 62126769446957) (lf 7584161895) (lf 9150548916650155622428) (lf 1044949472826425424))) (node (node (lf 13221798021) (lf 106115691372703) (lf 974935) (lf 7822284277342989189172)) (node (lf 14563860617) (lf 1728595) (lf 3473749) (lf 9150666030031676768320)) (node (lf 126455112851618) (lf 794719) (lf 1736788) (lf 138004682555502)) (node (lf 1466419) (lf 136355080093864) (lf 7822230227550390878248) (lf 8781505953182282924068))) (node (node (lf 774704907479523460) (lf 13356277955) (lf 136905708437736) (lf 8486421107193269551156)) (node (lf 18143888187405) (lf 9003002018649834406084) (lf 3457381) (lf 126458870415456)) (node (lf 128104447385737) (lf 123709958095064) (lf 7084360458003596869660) (lf 82472768438284)) (node (lf 99517816152213) (lf 1966319) (lf 123156577386536) (lf 8781587024572645507120))) (node (node (lf 14161191059) (lf 116561454579844) (lf 3416479) (lf 105565330604086)) (node (lf 11208532131) (lf 9076798002144061571222) (lf 3391859) (lf 16845684872)) (node (lf 24741897609229) (lf 131407277777063) (lf 7896071240443822080028) (lf 747682209934295052)) (node (lf 4362526773) (lf 1085498367919390896) (lf 7822230229749414133804) (lf 8781695128555888640080)))) (node (node (node (lf 1597587) (lf 499757) (lf 1859763) (lf 9150539918246993887276)) (node (lf 117110136348821) (lf 8707854109071898132620) (lf 3211577) (lf 7896161332227578953792)) (node (lf 99517145063557) (lf 5570650139) (lf 3408255) (lf 138001863180320)) (node (lf 106114751766697) (lf 62129454243881) (lf 9150666010240467468316) (lf 765703206453198874))) (node (node (lf 92368641532036) (lf 1581121) (lf 7986667575) (lf 8855301945472603127860)) (node (lf 14496743572) (lf 14430150867) (lf 3490135) (lf 126457528238156)) (node (lf 1384489) (lf 15034212566) (lf 8264898035527627112476) (lf 1130534359763107882)) (node (lf 12282405043) (lf 24294309930) (lf 7084369471799921393704) (lf 8781587017975575740452))) (node (node (lf 918828892453707908) (lf 13624729795) (lf 3113020) (lf 8265096207105371308084)) (node (lf 120956816408716) (lf 9003002018649834291348) (lf 3408231) (lf 136354877866086)) (node (lf 1044928033423917192) (lf 15504007363) (lf 7896017197248293535772) (lf 1071941382837223450)) (node (lf 134152566636692) (lf 62129856913457) (lf 8855355982071061905448) (lf 8781532989073698357310))) (node (node (lf 14161240211) (lf 15436669122) (lf 3244301) (lf 117659958689846)) (node (lf 11476983971) (lf 1777753) (lf 3252619) (lf 138001863737412)) (node (lf 97318390243469) (lf 127008828350631) (lf 116558702215196) (lf 8560081960708442816524)) (node (lf 8120705079) (lf 974899) (lf 100067101294636) (lf 8120705079)))) (node (node (node (lf 10000343173) (lf 4362575901) (lf 2007253) (lf 9150620983040286703660)) (node (lf 12282224791) (lf 62128917192781) (lf 3440955) (lf 9150539929242110165056)) (node (lf 810740302977712260) (lf 15101305045) (lf 94569274638376) (lf 137999850700836)) (node (lf 106114751733905) (lf 66528037642281) (lf 7822194198753371848744) (lf 1044931877552914464))) (node (node (lf 147339658625037) (lf 4362575921) (lf 16577781975) (lf 117659824472116)) (node (lf 1269787) (lf 14430134419) (lf 3490139) (lf 123159530176596)) (node (lf 1333122667527872548) (lf 53332689952801) (lf 7084324429206577840156) (lf 1130514569895690302)) (node (lf 12282388627) (lf 15906480301) (lf 7527136365566029725736) (lf 972881984257458238))) (node (node (lf 11879456909) (lf 15235375299) (lf 2007261) (lf 8265105214304626065460)) (node (lf 12819095707) (lf 122610110881991) (lf 3391851) (lf 9150593983432754987092)) (node (lf 368683) (lf 23891607620) (lf 9150395794262824747036) (lf 111061815590986)) (node (lf 105015642841239) (lf 1657386792259289136) (lf 9150539916047970631720) (lf 8781650082664010203198))) (node (node (lf 10537312403) (lf 13691871426) (lf 3522845) (lf 136351656640566)) (node (lf 15235113123) (lf 66526963769429) (lf 3473785) (lf 138004279656552)) (node (lf 792728653582860428) (lf 135805189808295) (lf 131951865233436) (lf 8560226080294565445652)) (node (lf 8120606761) (lf 2056437) (lf 8265006130714777223212) (lf 8120606761)))) (node (node (node (lf 11074117765) (lf 1564735) (lf 8121147495) (lf 8486322028001467220020)) (node (lf 118209782210711) (lf 131956429430988) (lf 3547567) (lf 9150548936441364922432)) (node (lf 127004935774371) (lf 14832803997) (lf 1474612) (lf 138001461329982)) (node (lf 864788446778294416) (lf 136905372803241) (lf 6715425583125804515368) (lf 1071984262045827104))) (node (node (lf 95118293049477) (lf 12953567408) (lf 8121147481) (lf 136351522422836)) (node (lf 10470252690) (lf 1531272257522515988) (lf 3514795) (lf 123159664394326)) (node (lf 97318121824393) (lf 1585320401054597152) (lf 8264916049926136627228) (lf 1103509466550960216)) (node (lf 4094074917) (lf 925807) (lf 9150449844055423057960) (lf 1071978768245833822))) (node (node (lf 14027202705) (lf 117111747289283) (lf 210014640652382) (lf 8486511179185817124916)) (node (lf 14966841503) (lf 122609976533143) (lf 3441009) (lf 9150666047623862812768)) (node (lf 1400994) (lf 1612353545167503463) (lf 8486322014807327686684) (lf 1071961174046523454)) (node (lf 1107989974220161190) (lf 132507057660081) (lf 8855473075661373751336) (lf 8560262135479863541828))) (node (node (lf 10537312389) (lf 44535388921925) (lf 3457325) (lf 116561118134336)) (node (lf 3557105701) (lf 15101272279) (lf 3391869) (lf 138002266505290)) (node (lf 1062946280693858444) (lf 9076843046387410583718) (lf 8855392004271011168284) (lf 13288915094)) (node (lf 4228358171) (lf 2056439) (lf 116559775957036) (lf 4228358171))))) (node (node (node (node (lf 1335429) (lf 1414163271698956314) (lf 2056403) (lf 136350985551916)) (node (lf 14295670933) (lf 8707854109071898132676) (lf 3424565) (lf 136352327729216)) (node (lf 99517413499043) (lf 16711950553) (lf 3539325) (lf 138001998102554)) (node (lf 1369129474381414440) (lf 8121032807) (lf 8855446047466539712540) (lf 1044953870872936536))) (node (node (lf 7231862348606289805445) (lf 12886466742) (lf 974903) (lf 7896071253637961613364)) (node (lf 14563844233) (lf 5839167571) (lf 3490133) (lf 116561923440716)) (node (lf 1035927981128999074) (lf 6510338135) (lf 7084306414808068325404) (lf 1130507971483648042)) (node (lf 3691421747) (lf 136355549880488) (lf 7896017203845363302440) (lf 8560172045895129923620))) (node (node (lf 918820095555379332) (lf 13624713411) (lf 136905708437720) (lf 8855355988668131672116)) (node (lf 10478020867438799912972) (lf 9003002018649834406036) (lf 3506533) (lf 131956428636256)) (node (lf 128104984289417) (lf 123709958095056) (lf 98966515908636) (lf 10067443744)) (node (lf 134152566751396) (lf 16108085478) (lf 126455112319016) (lf 8560262124484747264048))) (node (node (lf 10403111059) (lf 116561924366468) (lf 3482023) (lf 9150449851752004452406)) (node (lf 11476967587) (lf 9076770979996205891734) (lf 3424627) (lf 138000118906922)) (node (lf 26941055082509) (lf 135805324288199) (lf 8486367050803601473564) (lf 7674584201973245181964)) (node (lf 3691421737) (lf 1085498367650955440) (lf 7896017206044386557996) (lf 8781695136252470034526)))) (node (node (node (lf 1597603) (lf 499741) (lf 1728691) (lf 8265105209906579554348)) (node (lf 7822230220957683957892) (lf 8707854107422429315212) (lf 3227961) (lf 8265096213702441074752)) (node (lf 99517413499013) (lf 190221820510282) (lf 3441023) (lf 138003608223776)) (node (lf 132503030833321) (lf 8121098345) (lf 6641602578033813061672) (lf 7231979445490303877146))) (node (node (lf 1155085) (lf 4362592317) (lf 16712130791) (lf 9150449850652492824628)) (node (lf 118757323341960) (lf 14295916739) (lf 3359067) (lf 131955086458956)) (node (lf 3288670245) (lf 15034212510) (lf 8486258964412544385052) (lf 1130511270421233712)) (node (lf 12148170915) (lf 24294015018) (lf 100066832859176) (lf 8560289139485441769508))) (node (node (lf 1302673) (lf 14161600707) (lf 2056429) (lf 8486457135990288580660)) (node (lf 990878240020267148) (lf 12618104422856315822162) (lf 3424615) (lf 136355548954736)) (node (lf 1044931881915957384) (lf 15504007331) (lf 8264952078723155656732) (lf 1044925282631090212)) (node (lf 1499191) (lf 62129856716849) (lf 9150503887250951602216) (lf 8781587032269226901566))) (node (node (lf 1220629) (lf 126458200121538) (lf 3293453) (lf 123157516910646)) (node (lf 12013854883) (lf 53332287348821) (lf 3375481) (lf 138002266390602)) (node (lf 130304007577765) (lf 135805726941383) (lf 117658213859356) (lf 8560262104693537964044)) (node (lf 8120623145) (lf 679987) (lf 8855256905078282829868) (lf 8120623145)))) (node (node (node (lf 11074084997) (lf 4094074925) (lf 2007221) (lf 9150666019036560490540)) (node (lf 14429708439) (lf 132506252353741) (lf 3506491) (lf 8265105220901695832128)) (node (lf 810742502000967812) (lf 15101305037) (lf 1376296) (lf 1103509463061299236)) (node (lf 132504104607913) (lf 136905372803303) (lf 7895981175048344272936) (lf 1071964470836232224))) (node (node (lf 147339658756109) (lf 4362575905) (lf 16577781943) (lf 123157382692916)) (node (lf 237595) (lf 963886882651390098) (lf 3539291) (lf 126458065109076)) (node (lf 97318121824421) (lf 1585320401457315920) (lf 94568469331996) (lf 1130531062570352702)) (node (lf 1482805) (lf 131957301805228) (lf 7822284270745919422504) (lf 936856485773312068))) (node (node (lf 14026940557) (lf 8338874188302428700867) (lf 1941725) (lf 8486466143189543338036)) (node (lf 14966579355) (lf 122610110881943) (lf 3457387) (lf 9150593984532266614870)) (node (lf 11544125602) (lf 23891607588) (lf 7084369465202851627036) (lf 122056931868766)) (node (lf 105015642742935) (lf 132507192107217) (lf 8265105207707556298792) (lf 8781695118660283990078))) (node (node (lf 12147925139) (lf 1671371) (lf 3244321) (lf 8265105215404137693238)) (node (lf 8338730055520019054755) (lf 123709622509781) (lf 3506553) (lf 16845684886)) (node (lf 1062946280693907620) (lf 9076870068535266394310) (lf 136349911810076) (lf 8560289130689348747284)) (node (lf 8120705065) (lf 2007267) (lf 8855301941074556616748) (lf 8120705065)))) (node (node (node (lf 13221601413) (lf 532543) (lf 8121147479) (lf 9150404814656219037748)) (node (lf 963870386419851410) (lf 123159329734800) (lf 3490125) (lf 8855446067257749012544)) (node (lf 127005875314855) (lf 14832738461) (lf 1490998) (lf 16845947046)) (node (lf 1080961228892078224) (lf 136355549880550) (lf 7084360464600666636328) (lf 999890387747979300))) (node (node (lf 112710479093893) (lf 12953567408) (lf 8121032793) (lf 7822338320538517733428)) (node (lf 10604470418) (lf 1531270608053633044) (lf 3375461) (lf 126458199326806)) (node (lf 128104447402121) (lf 123710025212121) (lf 8486276978811053899804) (lf 1130531064717836382)) (node (lf 4094074901) (lf 7584211047) (lf 112161460944936) (lf 1071984265803972712))) (node (node (lf 10134659219) (lf 117111747289221) (lf 210014640652350) (lf 8855446060660679245876)) (node (lf 53330676293661) (lf 135804116066455) (lf 3457393) (lf 9150666050922397696102)) (node (lf 1417261) (lf 1612353545167503463) (lf 105563585773596) (lf 1044953869933412440)) (node (lf 1107989974220161174) (lf 132506789224625) (lf 9150666016837537234984) (lf 8781650085962545086532))) (node (node (lf 12147990677) (lf 44535388921869) (lf 3522861) (lf 117660629778496)) (node (lf 3557138469) (lf 16711885015) (lf 3416479) (lf 134705744887912)) (node (lf 1450033) (lf 9076870068535266164902) (lf 9150539909450900865052) (lf 1044931880640380976)) (node (lf 4228276251) (lf 2023651) (lf 117659287601196) (lf 4228276251))))) (node (node (node (node (lf 1597573) (lf 532541) (lf 2056371) (lf 9150503889449974857772)) (node (lf 99516339626117) (lf 8117504253868195217548) (lf 3522869) (lf 7896125303430559924288)) (node (lf 99517413531813) (lf 1117015867454570708) (lf 3359103) (lf 1130514567479771162)) (node (lf 1369155862660481064) (lf 7047274537) (lf 9150593952646429409308) (lf 1071984264730230888))) (node (node (lf 11342520453) (lf 12886466718) (lf 7986798679) (lf 8265006135112823734324)) (node (lf 10067542152) (lf 696403) (lf 3359063) (lf 117661435084876)) (node (lf 126456052383911) (lf 778327) (lf 92369446043676) (lf 138001998233642)) (node (lf 434227) (lf 7449698347) (lf 8264952085320225423400) (lf 8191291207615796346916))) (node (node (lf 918828891648401540) (lf 14161584323) (lf 1121531563521933528) (lf 9150503893848021368884)) (node (lf 86321998758028) (lf 9002984002601856041108) (lf 3539301) (lf 136354475212896)) (node (lf 792726454291169416) (lf 123709958062288) (lf 7527082315773431414812) (lf 11141300360)) (node (lf 134152566751380) (lf 1958118) (lf 131952670539816) (lf 8781650074967428808752))) (node (node (lf 12013723795) (lf 127008023044291) (lf 3383707) (lf 112162400469046)) (node (lf 12013838499) (lf 9076798002144061472918) (lf 3473779) (lf 138000521560112)) (node (lf 11068316686594672508964) (lf 128108608413863) (lf 8855301932278463594524) (lf 8560027917512914272268)) (node (lf 8120623157) (lf 1085497268139327664) (lf 8264952087519248678956) (lf 8120623157)))) (node (node (node (lf 106663500726404) (lf 4362575925) (lf 9224480056518695862450) (lf 9150548925446248644652)) (node (lf 12282159251) (lf 8707854109071898083468) (lf 3359035) (lf 8486457142587358347328)) (node (lf 810742502202319010) (lf 190221820510234) (lf 3473791) (lf 134705744511008)) (node (lf 106114751766673) (lf 7584161833) (lf 7084324435803647606824) (lf 1044925280483049504))) (node (node (lf 42334217805837) (lf 4362592305) (lf 16712130775) (lf 112162266251316)) (node (lf 14496743560) (lf 14295916691) (lf 3391835) (lf 136353133035596)) (node (lf 7046766629) (lf 14967029918) (lf 9150341751067296202780) (lf 1103509463866605616)) (node (lf 12148170899) (lf 16175177933) (lf 9150404808059149271080) (lf 8781695104366632828964))) (node (node (lf 1294480) (lf 15235342531) (lf 2056413) (lf 8855392017465150701620)) (node (lf 120956816359564) (lf 12618104422856315822162) (lf 3457383) (lf 8265105231896812109908)) (node (lf 1044931881915941000) (lf 126459072495778) (lf 8486313007608072929308) (lf 93469629546538)) (node (lf 1396180759832092722) (lf 1657386792662138960) (lf 7896161319033439420456) (lf 8191327250706466537534))) (node (node (lf 46732801187861) (lf 1663051) (lf 3195157) (lf 126456051843126)) (node (lf 15235080355) (lf 66526426882133) (lf 3408249) (lf 138003205914712)) (node (lf 130304007577741) (lf 135805726941351) (lf 123155772080156) (lf 1044917586855002132)) (node (lf 4362510377) (lf 203417570656306) (lf 105564659515436) (lf 4362510377)))) (node (node (node (lf 13221568645) (lf 4094074909) (lf 2023543) (lf 7084369478396991160372)) (node (lf 14429905047) (lf 123709085556881) (lf 3522875) (lf 8486466149786613104704)) (node (lf 810742502202318980) (lf 15101304989) (lf 136350717116456) (lf 1130531060825522212)) (node (lf 132503030800529) (lf 132506789404841) (lf 8264916056523206393896) (lf 1044946171204288544))) (node (node (lf 1207006484530167821) (lf 4362477601) (lf 16577650871) (lf 126455917625396)) (node (lf 87421711769747) (lf 46734814781461) (lf 3408225) (lf 131955623329876)) (node (lf 92919941079177) (lf 1585320401457315872) (lf 7822194192156302082076) (lf 1130534361105285182)) (node (lf 3557187621) (lf 1957999) (lf 7896071247040891846696) (lf 999913477626380368))) (node (node (lf 11879456905) (lf 1613893) (lf 137455329968348) (lf 8855401024664405458996)) (node (lf 12819095703) (lf 135804250415303) (lf 3375473) (lf 9150621006130030886998)) (node (lf 1409195) (lf 23891312676) (lf 100066027552796) (lf 127554490007656)) (node (lf 135802505322647) (lf 132507192074417) (lf 9150548923247225389096) (lf 8560226106682844512324))) (node (node (lf 14295408787) (lf 1663170) (lf 3195173) (lf 9150620988537844842550)) (node (lf 1351717) (lf 136903762043093) (lf 3219847) (lf 138000119021610)) (node (lf 1062946280693907596) (lf 9076870068535266394278) (lf 8265096193911231774748) (lf 999889287296827428)) (node (lf 1405189058732671016) (lf 2007251) (lf 9150449846254446313516) (lf 1405189058732671016)))) (node (node (node (lf 11074183301) (lf 4362592311) (lf 8121147447) (lf 105565196386356)) (node (lf 10134659209) (lf 131955422757008) (lf 3391829) (lf 9150593972437638709312)) (node (lf 127005875298467) (lf 1826911) (lf 1572928) (lf 138002266636362)) (node (lf 1080969475564863632) (lf 1117024664621465768) (lf 98967321215016) (lf 8560054952304818077732))) (node (node (lf 112711552835717) (lf 1581246) (lf 1693419988264484952) (lf 7896125296833490157620)) (node (lf 1286173) (lf 1531272257522401300) (lf 3391845) (lf 131955757547606)) (node (lf 97318121808009) (lf 123709890961617) (lf 9150359765465805717532) (lf 1130534363252768862)) (node (lf 3557072917) (lf 909415) (lf 116559507521576) (lf 8560081977201117233194))) (node (node (lf 10403094675) (lf 116561924366530) (lf 210014640521278) (lf 9150593965840568942644)) (node (lf 158333969637404) (lf 9076798002144061571270) (lf 3482023) (lf 137998105640972)) (node (lf 26941055131685) (lf 196820501069927) (lf 7527136358968959959068) (lf 1071984263790706792)) (node (lf 1107986125593821334) (lf 1085498367919587536) (lf 7084360466799689891884) (lf 1071984267951456360))) (node (node (lf 14295474325) (lf 44535388872717) (lf 3211569) (lf 123158187999296)) (node (lf 1315079681447624741) (lf 136904298930389) (lf 3441021) (lf 138004682424430)) (node (lf 35737416605737) (lf 9076870067985174806694) (lf 8486466129995403804700) (lf 1044939577221775422)) (node (lf 4228210715) (lf 2023635) (lf 123156845821996) (lf 4228210715))))) (node (node (node (node (lf 1335443) (lf 499765) (lf 1859795) (lf 8855392013067104190508)) (node (lf 117108525670533) (lf 8707800064226900869260) (lf 3473719) (lf 9150503900445091135552)) (node (lf 95119098552453) (lf 6375956507) (lf 3383707) (lf 1130534358689366042)) (node (lf 1369155863667154984) (lf 66528037642343) (lf 8855473069064303984668) (lf 747687708432039962))) (node (node (lf 11342585993) (lf 12819284126) (lf 7986798647) (lf 8486367063997741006900)) (node (lf 118757323341960) (lf 712787) (lf 3424599) (lf 123158993305676)) (node (lf 126456052375714) (lf 123710025162911) (lf 7895963154052764991516) (lf 1130514568553513002)) (node (lf 450611) (lf 24294309962) (lf 9150395800859894513704) (lf 8560226089090658467876))) (node (node (lf 918828892453732493) (lf 15235326147) (lf 136905574121688) (lf 7896161325630509187124)) (node (lf 120956816408724) (lf 9003002017000365523092) (lf 3359079) (lf 131956831289446)) (node (lf 1044931881915957412) (lf 123709823844560) (lf 7822230220953321111580) (lf 13288784008)) (node (lf 1098977826827436180) (lf 1974385) (lf 136350717116456) (lf 8560172060188781084734))) (node (node (lf 12013756563) (lf 14362927298) (lf 3195149) (lf 116560447045686)) (node (lf 15235063971) (lf 9076798001593970114710) (lf 3539315) (lf 138001461084222)) (node (lf 11068316686594672459788) (lf 131407143526567) (lf 9150449837458353291292) (lf 8560054939110678544396)) (node (lf 4362526761) (lf 974931) (lf 9150395803058917769260) (lf 4362526761)))) (node (node (node (lf 9463472261) (lf 4362575917) (lf 2040053) (lf 9150593961442522431532)) (node (lf 14429642899) (lf 1712209) (lf 3391803) (lf 8855392024062220468288)) (node (lf 774711505958748292) (lf 190221015138330) (lf 3506559) (lf 138004279394336)) (node (lf 132504104607917) (lf 8121032745) (lf 94569274638376) (lf 1071946878649925664))) (node (node (lf 147337511141389) (lf 4362592289) (lf 16712130743) (lf 116560312827956)) (node (lf 14496727176) (lf 14430134467) (lf 3473755) (lf 117661971955796)) (node (lf 7046832169) (lf 1843297) (lf 6641602571436743295004) (lf 138001998397502)) (node (lf 12282388643) (lf 16175177901) (lf 105564391079976) (lf 999895885440335920))) (node (node (lf 9731940489) (lf 14161633475) (lf 2007277) (lf 9150539922645040398388)) (node (lf 10671579287) (lf 119311441748167) (lf 3359083) (lf 9150548947436481200212)) (node (lf 1400875) (lf 7046996005) (lf 8855247889082935050268) (lf 104464745824318)) (node (lf 105015642841255) (lf 1657386792662138928) (lf 8265096200508301541416) (lf 8560262132181328658494))) (node (node (lf 151736094523413) (lf 630859) (lf 3227925) (lf 131953610063926)) (node (lf 12013887651) (lf 66526963769431) (lf 3449251) (lf 138003608567902)) (node (lf 130303739076749) (lf 131407143297191) (lf 126454307012636) (lf 999890386674237460)) (node (lf 8120705077) (lf 2023669) (lf 7896071249239915102252) (lf 8120705077)))) (node (node (node (lf 10000375941) (lf 4094009373) (lf 991351) (lf 100067638165556)) (node (lf 118209782145171) (lf 132506252353681) (lf 3408193) (lf 8855401031261475225664)) (node (lf 100616656707747) (lf 14832804045) (lf 1409068) (lf 138000119152682)) (node (lf 132504104607889) (lf 136904835915945) (lf 9150359772062875484200) (lf 1044949469739221024))) (node (node (lf 95118293082253) (lf 11806208975238779502624) (lf 2039929) (lf 131953475846196)) (node (lf 86871888846994) (lf 1531272257522516036) (lf 3490145) (lf 136353669906516)) (node (lf 128104447402149) (lf 1585320401457250336) (lf 7895981168451274506268) (lf 1130522266879852612)) (node (lf 3557187605) (lf 7584211047) (lf 8265006128515753967656) (lf 1044957170481561694))) (node (node (lf 14026940553) (lf 5704884293) (lf 7986864191) (lf 9150548929844295155764)) (node (lf 14966579351) (lf 118211661586583) (lf 3408241) (lf 9150621011627589025888)) (node (lf 11544125602) (lf 195720049623076) (lf 8264961085922410414108) (lf 130853024890990)) (node (lf 855784546461073558) (lf 132507191877809) (lf 9150593959243499175976) (lf 8781587035567761784900))) (node (node (lf 99516339626131) (lf 1679437) (lf 3408169) (lf 112163071557696)) (node (lf 3020234789) (lf 14564384981) (lf 3375485) (lf 16845947030)) (node (lf 1062944631225090188) (lf 8781695141208057757862) (lf 8486457122796149047324) (lf 1044925283570614308)) (node (lf 1405189058732654632) (lf 2007219) (lf 112161729380396) (lf 1405189058732654632)))) (node (node (node (lf 13221666949) (lf 516151) (lf 974951) (lf 7527136372163099492404)) (node (lf 14563860629) (lf 131956429430928) (lf 3424597) (lf 9150620994035402981440)) (node (lf 100066833784994) (lf 6510338135) (lf 112163071557696) (lf 138003608813662)) (node (lf 1080969475564830864) (lf 131957033582760) (lf 7527082322370501181480) (lf 8560081973902582349860))) (node (node (lf 112711552966797) (lf 1581232) (lf 136905775456473) (lf 8265060178308352278580)) (node (lf 18143888236557) (lf 119311307530437) (lf 3424613) (lf 136353804124246)) (node (lf 128104984289445) (lf 1013431976714764496) (lf 6715425576528734748700) (lf 1130534363923857512)) (node (lf 11363464594523139899412) (lf 16108085478) (lf 117659019165736) (lf 8781505956480817807402))) (node (node (lf 12013707411) (lf 112163408068740) (lf 3318163) (lf 9150666023434607001652)) (node (lf 158336117375009) (lf 8191327264458147414166) (lf 3359091) (lf 16845553800)) (node (lf 26941055131661) (lf 128108608643271) (lf 7822284264148849655836) (lf 1044917586318131212)) (node (lf 1107989974220062870) (lf 1085498367919587504) (lf 98967589650476) (lf 8560289163674697580624))) (node (node (lf 12147925125) (lf 1495239061920104516) (lf 3309873) (lf 126456722931776)) (node (lf 95119098552483) (lf 15101272277) (lf 3473789) (lf 137999850618906)) (node (lf 62125695672361) (lf 1908841) (lf 8855401011470265925660) (lf 1044942875756658756)) (node (lf 1414164371881738282) (lf 2023603) (lf 126455380754476) (lf 1414164371881738282))))))
set_option maxRecDepth 524288 in
private def p17826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x63c11f480d8112072239ec297009913961ad84cd09c91cc613982750486204a017c0c1005d1cbe18a80cc8e53003c021472787620a2a392c067016d0b4e04d82d3015d1c8e086810f0356071238fc31710891c7618c84548e370934125840c8e330c4c14147178352070a1ecc3d908a91c0e06c81fa8dff0364026450780b6026a281c46309c91196009802880df06f403741ff88ca07fa280c317058513d6005825e89df039408744e9881e1152271c0e50225137640d83548997090412f424784820982122c247048a10320b7c16f08a9126e441845883bf126c27f41d783ae0ffc0ef42e580fe0b9213fc29104fd12fe27784e2897313bc26544a789de129a24cc4ef097d122e274848a88df13a4237449589321252242c499090911ee24c847a88e3126423844b7897212da258c4b90961128e25c84a2893712e424d44d389ba134a266c4dd0999130626e84c089bf141c26f44cf8a0e133a263c507098d11d627a84748893140c22444ff8a021122273c4ff08910fb627383ec89cb13941f644df89be0fb237ec3191055110e21684428df3103c40a46f780ae0a7a0e3c413038d0b0e20882c28593104416442c588220b12160c41105810b1e20882c6838b104c0e241c988260722220c40f08811116207844489f709b427d46f58492099a379c057101911e626e847889f7038c27d822701aa1bca27dc0e30dc201541fc840503ba115e06a804c87e3063402640e381c61c0437c80e307e21c0407486f710be1bd21f8c0e30e021bca0fcc013101d038e07180e903f213ec42f8702861301ec1f841f981c603a40fc87310e460c2442f872e83f3038c07481f90df90c1e08d880883fb038408741f9860e038c07481fd03f21ca2184c3a50b190c1e07180e910be07f439240e38dfe1c6438e830701c6035c37943078e3a038c38d88730de5038e07181f9060e1cf2071c30908ae056407180030e3e012c1e283c10dc21c5c0a380288e3f112c0aa815901c605e4370804f00991c5e1ca80288dfb07f439343098dfe1c7418486f288af07f438b43098e3e035c37e41fb80b201320fcc1fb03f20c2422b88028e3f219c37046fd860e1c7a37ac6fd074a1bd239ac05101991c860e982268e0f10041fc8706852b0a54026470787820f141ea83788b1b1c8439a44fb8b1a1c1a270c4fb09c20fb243ec04b033121e6153831f061921de225887182b205da247c4fb091d217e1b783c490a7004402a8028909f01440b4887c87e30fc420281c48e77086411e44ad89f612b2254c4a90972143a24ec4fb09391c4608d81d88e1f112c14983e08e0b1084191845c8e03033c42f4593834e087c1004511892a1264259830c891b0804232c465091914162838505107911fe438847f0a21163638083a50e0911fe0bd847f0e1621c409587110dc2004c429447f82f6213c438817b07f2100c06a80d9078a08fc43a836f06c20b9c2c6847f0e1e0c942c9470f825e08d4387458d8b1a17bc192812f0e7521c60bd887110ee05ec20283f910f2077243bc17b10ee08fc111811b078921ee027887a90bb012c42e446789ea119a401c3ed0892200c26f488791061172442c83d11071124401850491031fc425d486586a60fb443284ba90ff206c1a944fd89fa112243ec019008121ee007804090ef21dc43cc0d5109d21de3858875880a0fe40ee887090e70b64196480d8026203223ec46709ea11f2385c721109e0354074887288ff08d4385445f88be11fa439c6f50dee0d8c1d286f890e308fc111486f82e603a6074815890db0364195486b889605d40bc80e302b11c8639080d50df91c8611386fd03a61c82434c0d1017511b627a846c90cf015402648658a0e137a431c23f0322013207ec1bd01f9218628484d189f6134208ac0d50449043608680030229217e03180ba90bb005c020485b8096089a42cc0e1023d215e070812090ab143426dc3cf08c7118c26d4853805221460258055109f08fc112484d882e116c3f9c7f30879212e20083f902360dd2424c04f0051110e20882f5088503b607580ed0819211e1808824908b104422a4843832608fa420c027015920fe04a81dc907b105c22e483b887a20e623084ec906f01ec41ac4131069119623284f789ee112241ac1a9038920ce06c8224906310bc41244f9866a12d4230c46109f21122417c019021d20b6211845c905701f4063482988220aa417b831900fa0b0a413c42d05f62096207844289c7138c1f6449f89de127a411c40f072610ac2204493896212e424944ab8a0e12aa252c5070949120e27784829043065c026434d800e00241a6481f88b20f34282850709a9054e071815286c7092413a41c38826070a1afc26906be0d8c206481d86ae206e22484bf09de13f2072c0e501ce103240cc3130511205e1fd840705c12056215844490270c4c146481187621152223c40f088d203e02a813d005120360a0802885cb01cc081800c85bf0b941fe82de9017012c1954809848209a2403c0570051201618d84549007141c27b480189da12f627d84bc8fff05943fec44908f2137427f43f588060fd43fdc3b10ff30c4c22a47f788160ff408d81dc8feb102c1fe80cf01a2076a3f9c4eb0fe3141c28247ef85560ab400647ed83020f423f5c20503fd1fa618f82a706151f9e33d82ef0cf91f9633482ef0cd5) (ReplayFast.packedGroup 6 0x19ea49ec2eb0c6124ee0c7823a92730bc417586be926f0bc431c49358c2e07a431c405d862a0172169c0d705a515de1c085769267107c1ac41ff85ee07fa13fc3b904fd15261c1854891f30c6c47c472181aa1c82498c38106a5034e10e882c80d3034c0344849801e2122497c019022524b61488332916f03e445b492b82f608fa494c3971199249e1c28854924b001c00081109247098447e825e92430384091491f88120de248ec40b03b9246e09988588a0f141c0574919803a022a48bc2050416157a48ac25706a9244e18882c2922301641a24391886a10cc135438987120e1c1c885c28713171c1c486c8833f01540cf42d9886a0b640ee490f84ae16ea486c38107161b22394c04f0e51242e1a5800c8fe7105c3f9845892130bc441d406980d202ea27dc31509f5241e00d8040920b0014133490386360332480c317058d23fe15282b68dd70cf422a435987760d620ffc43503fd13ee1d7845486f713ec375437786f60fec1bb48fd862e225247dc41708b123e61d8803f051923de07d835691eb0eb413848f38842221a478c42d088123be15182b691db10bc22048eb8006047a474c06700be031a473c0ed023d2046209881080bb0324397805d0175239617c833e91c7139c26983a691c30aac12f44af862a0d0a13fc32104fe0f9c1d3886108b109fe257827e91bf105c21e48dd856a0d5213fc3210615077e0ef827e91b70edc1d348d9876200fc0ba48d7847623560bd83ce91a70ef41ad48d189321362467c06b05712336215844091970c0c41248c98fe2116a463c25706a1231607a881c9187128c15b48c1876a116a45fc0b30fd31fa422448bd86220bcc44a48b7871a0d4a452c2a50571222e26d84e69107139c260835090ab03dc1a9481f9106116a078c20901e11fa624a85928f730724379c1f9047d1236059848c8cb30c841864619911613f22f1c8a5056d168e12a881c8b07038409981208aff006c02241ff812a0aa4160880905c503c60a881fe81df03bc078840c8afb01fc0e44579883e116a2a4c38b0d8d141628284ea84f700840064187869210cc206418584f6058c019847d0309033e1e5818680c7033c031809a895f12bc26983b9074d140e18d803f01990fbe1ff842f0a060714105820704120fbc2a4857d0a9622dc2f24549840e082c10283ff038a10bc216841507fa188c2a086150c4a0c5410f81a706060d04161831d0c4220b4151852389c214221f7c42f0a060ffc0e282050416081c104842d085610541f783f90af2189c31185410c2a1774191821f0e0a1424287849d095a12dc2a48455075e0ec431485230c3d152618c831b0c42152430f45798412081c105857f0af214ba2bfc20b040e22dc2a1457d860602a411e80d5044d154e2a9823e8af308f4113804b01a2035406380c5014a0c6c00780448aaf08cc32c45238702148a2a4c2a305d60adc3f48279066514fe3f884588a6f0c0c223452786820d14189829c8a470eec2ab45038a46140c217842d082a082c10385270a6e01f418085490a7e087c0d382630a961c1428482a709c1155e148881e84c70c4413145538e060d1a29bc5030a46149c1048207041601ac217842d0a6e14bc2a4853f0a8e087c285854b060608f411f818d0312089c06a80ad002200a229bc5030a46149c035842f047a08fc11380d9117610b41038209043214dc2f285e30a16178229bc17b043210bc216842b082a063c0c483c3024a14dc32a85530b4514de20a85570a1614da2abc65b0b4a154e1dd838910aa116a29bc6490c9a0c8c29b45278412081c105820500d610bc216841507de0fe42ee86150a82188c10f807d0c42142c3128303062a11541a08347075e0c74147862907760e0440f45238a0610bc216841507fe22d404181c301ea149c102820b0412157c2a985610a62069c15181050a460e1443245278416149a29dc73b0a1514e61dd83ce8a530a8c17582b88a4f0ffc0e180f5010622d4281806b085e10b42158415047a08fc11380d901aa14ec10485270af215d42ab85390546069c082818f0a52160c1c488648af3082410c850b0a6a0c8c082818f10b215e41e1853787761ee2293c0f50a6e04140c785270afe0e242bbc3bb06a60d6c2acc4c7097514ee18184470de60d12285c2a30a15140e217842d085610541ff82050416082430c88b50106070c2ac853b0ac615f42bb81a70546140a32cc2eb0646161e38283350a5712dc2874503820a14ac11f817b031e161c1c683b90a060f3a30cc2070416081403586270ca6153430c807d043e08f432582a3044e036445d86590a170bac38282b9093e142a45dc30311730c541a048b7847a08fc0c68189044e034406a80c5014a00e401446f38de602b245ac07b0389205618c881491670ffc45748b1871e10f2457c083038922b61ff81c491570c4416040b780ba02da454c3b908b50926124826884c70d1c1a0823f0e0608f212ec25d000a098a453c4e708c60f42029c0530089229625184fe914710b441248a1897a0d4244fc095113b10d4173489b8352224244cc43503b5225e15482c4912b0aa416148938352071a448c435012a076a447c41308a9223621a809505ee0b82445c49f05712226082871690e7021c163485f85e20ae403580cc908b0fbc22a482b852e0d0a40dc089038d205603e82c2901f)) (q (ReplayFast.packedGroup 6 0x14c42974287885e232a142c28708a60a1253bc105038529d617f891294e7082c2304a7185fe0d02537c0db066929b61e283dc8a0b141446f482d864220b204bc09704d20b8a4a9c66312a529ae04681dc94d310cc08d89ca809f013c0224a678436221a532c61d03ca1982531c1d914c3024411246d5882e1b521b6c36d0819297e051814a94bb10cc1bc4a5b855a02ea52cc22501a2032252bc27101c529560d880ba93d710d44f54a3d94aa07cc51e4a558c3a07c42d7497d92fa19122d8c5b10c3d294e0708a028dcb06a40c3416582a2059236ec67905da19ea23fc6e508fe1b72528c3e908b9293e10d820093b728a44ed46e380960a6a23fc15508fe057c3714a4d84ea038a525c40b03892926025832c8dab108436a4a478242280a05ac0b5018d2916333866b05e219c2521c29b07c9290651c81c4947f10cc331840c8c9f086c3274a3d83de1672169c2d3014925ae2ea81ed0d3116d60f885b492ab25544b586209477012c1124953886a254a03bc077001928e60d581ad0019198e0d7866281af035c056466383620032327c21f0cc516b6190864e8b5316b42d44a37886a0ac40d8840c927b24f43174a35926e07bc3934993812a264c16f82af04d128ce04a81d6946301ec0e44a2f881607624bbc9370e4e1fae0f781e10ce11c9e341867905e219f234ec21b0fd5193e19286cc8c3717440f6864e80bf017c030840c8b6f0c6c39345ad92ee16dc34e45a98cba16940f986248b3316642d6861a8b3316a42cc4a2d8bda07bc2ef481983de18da398c731103128ae1bf8446945310c41ba43ab829e0eaa513c3fd0581289618a84548dab107c36a43ab84da0eaa511c0fb01f2165a510c3ff1049287e120826a943b0e3c1c585c492ff105c276850912fe10f250dc2570d590ece1d9845493c7278c27b4a198842282422c48cf893a233a495c92b079d285e15282a70d9d285619089e693ff27fc46f4a13880e0aac4e54a1188621034485c349121526de4db800c941f09641634a0d8042097c505c00b021d282625482cc87d70bbc2fd430d87d60c32503c885107a143c25b823384660cd2502c10102120032501c435107d2806157818693ff26a42764801887a20041a946ab84ae1aaa4fec2570d4d232646484d493f70c9406949038076240a4fcc3b9071a11644fbc88106a513a618d84e893eb084c2f649f3826e11024f8c01d03f927be12a83548cb3108432c49ed80fa0c0416142bb8576128c1a849158c6203ec2fd48ff922a13f21abc25711fe128c1ab432b86560b824f5c2af081927a613682550505279e20b820f09f22796117888693c712ac18649e1864625624efc2910d69277620f86ba937306041e746598772126a30ac2a50cb1166e4dc862b041e179a2ccc59903d2166a2ccc59903e6185249bc633126e18ba2d6c5ad03c2078c2dc45a983de07c40f285a892ab07bc0f885b29273277449c89550d6d277635886c505da1ae24edc26706ed26fe18c807d060226fc16149d9852218b24ebc2ef0c6127562ef820f0c39274e20e883a8c37186c31545ad8b5a07b4331428b84ea0a2a13fc26f04fd27461808446937b0c644de49cf80fa0332388c4330e21273621783010889272e1338378939305741e749c781620c3a4dec301137927161cb86f8938703ec109881c938324c425d84c7126526fe1fe88468a7f13dc20f83bb064614fa4dec07d059113a61d684e8937700a4056459581f603e42ca49b9841a084c2fa49b788660d2c20649b5802e01440204981864a0c8436948c3863201f4163426385fe098a430c3bd130221842bc45dd831605e22a0c3511186130a297c5dd0a5e083c2a04531841a085410985309367095c2f149b180d606fa4d7c2570c5926b61de841f08b126ae15285e29353095c45048dd8426268a0dbc4fd093206dc46e8802934f00ac0a78176934b07942f449a381f621fa4d0c2e9128d0cfe189833e933f0c8c22c499d8346109c26f499b832608ea4ccc2f10ad9265e21981dc932b08644434993886a0254170499185260d0a4c7c821047d263621789829317085c2ef433f85260cfa4c4c29307b9261e0ca804c930b0ffc2204983873211024c0c3bd074d25fe1bf88c107b9177610b82110bb9245624c89148087006402145b783e216da4bbc1ef12ed08de0bd82368b3707ac2cd497d83da172a2d8c1f10b61167e0f9859e92f70a8c30c48ef84ae23ba4bcc32309f125de0f685d68c37169c0f3861a8a5b07b429649758642221a4b9c3e103160e824b8c20b0a8525be1c5863692db1084192888690e7081c102861c89270c5c12d88728407124c101496b83e616824b4c0050221259e157800c857b0af415b81bd11b9116e211821d08b5217e18d84ed093a217a472c313052623924b2c2bb0947128c2614627886607622a6c54d0422189a4b1c2f10d85258610a820d0acd257e1c583ce92bb1544108862a8187036c061495b8702220a4acc41f077611624abc42b06e5159610a820d0ac91b1e1dc83bd0d8d255617786ae92a70ac42064951804209824a7c0db09f1141e28380ac8b0f0c8c175821b01b6161a4a6c26706f921361dc884c929701b430c454f8a9e08443144949877615e24a3c46109da237a4a2c57312870e2c2b8494189da10f22afc941042a08342af49418a8e0844310493f85d6) (ReplayFast.packedGroup 6 0xcc43e0812b0f510cc61988799069e1e3a3e2c7e3025e1f123c9c7db0f260cc43eb4afd92de18e22d8c3bb15f9167e2d881ef0b3d1b5e4d686d68a570a4c1f240d38a56034a4f6c3ff07ee27b2032c06501352c561ff89ed880a102c4f6454b840e082c2a5406780ce02e257bc20708c12b7603a80810019234e20f88d2890f0e04243483d873220f24cfc421133d0d7620c835c85fb0c4417e4ac588622bda475c05511d5283e0098adc90d70c5c507447f90d611fa0cfc139033d1c661d68718956b0be45624aad85ee2ad2529c43114a5293e1548aac90e30ebc438494d885625321afc205149d0b3e120824b058d092612486f5059e0db41af89da96270c4c1a3491d87fa2472199c25705e22ada185c33306160a3c1368ad890bf0a8c42f4b1182f60a3c1e84a6f875e1c72295c52b14dd06460c8823e8c2b02cc30a4b0b8646087c44340f3823a03ca17ec2fd0585154e18a855304792c1e03e80ae95470bfc40a49e38166278a26dc22d09b52a2e1168948891b069c2464a71885620924c8c31114e12566189899091ab03ec1a946db87720ef436d48c9952a2a2a3fec217005a1ff2243c95914f224ca213c8c907990bd618b82c0839b2c1c2ef82f50bd2073403581e10bda209c4e884470bf617e4181853b0bf90736551858f06fe0e641cb86010bfe073424384cd1265073617a85e91546163c1cb85ff073218041bf8b070bbe068c0f085ed0776109c0e6835b043212e411d84d911a92a8e58385df15460bd65838b0b05ea17b2586c1a5040e06fa17ac8310bbe2c3417a82fd0bfa081c2fd8b0f864610844ca823c961b01ac2fc8287104e17f429d85fa961710bc41282870bfa01ac18082fb0bf217ec584c21b0a152c1e41380830bf217ec151806b14420ba4518853304161862510ca2103852c160d384e0960720d438b807f03f92b8e0b1837492cf086c382490f86320332355c6ab0d6920f60c583de87db10941f6430d907a0806284848f095a0c3410047898e36099a3c3c90f0b791d861cb88ec84eb09d414241618ec21e240b08786802f032400b80c680c301844b349b795c6075a41fc31101060b0c20582ab055a28140e346e583521b944db42e18862046c41f8a33012a102c41982e08fe70df41bc83b506fe1fca580c6830ce2078431c4aff800e00040874afd85220f323fcc3ad0ff117761d781070bb92bee15482ab14d12be612d8900952b2a5438b4af5835201fc0e342e3812a0be43b4811b023a1c5c57a82af04ca0b8a57acaf515e52bde1a4826506e52bd600e801301552bce006807312c11da60d48a028ecf0ec40bc476586220d1a1a2c28f0689057e309860f052218120aec15f0ed21d940ae876695e30bdc44a4aef85da23ba3dec3ff11691e76107846087f700343f782591555058e20483fb03b1057e0af87bd02c21e7a0afc16302be1e72062c0d1018924362a4890d0d952bb6070824495d70bbc178868895d32a5c48d40cf846a033a1b6c36906e210321b3c36706d92b9e17c829e95cb114c1f2490580962414014409b81aa026a571c139047109ee1b28268848b091413d4ae181c204d409048eb827223ac0144adf875a0f7a56ec13503f900de01b80cc85ab0b54167840c95b7026421a82e093eb08344fa4ad986360a0a56bc0950609090e121826093bb10844ee4ad5841e08442994ad386060bec1944ad1801609824d5c43b13550ce6148833891e7086c479480587622012567c11b02952b362118974959710bc222491f87fe247a456c8ad08811d3605181c4874b1d341d2875695930a844f78aaa958f0414518496b80fa140a3fec7fd02cd16d64b581ef0b690e861be83a08b4b169407b85e4958b1144193834095870cb41a04ac183de18c255fc1e5126d091e2088246957b084c3014abb87161ad24fbc849015d257e4fb88a891b7109c1ad43b7876e257c46d414f82f6053a38ec4110e392ae61be88e7039e1032075c859023e03ac0e1424f849e09d202fc05f001905961048164956f22844a044f5800613d2024c0170091254e4a9800c956b0aa4504c435012a0b8a22ec42114121172559c2a308421c1419182eb1411013e2298174801f003c0274ab18032014a557ca4d0486038a446c2a911192ab645e831105e6007e00f82c095570c64163471985261c62517c3fd145d2aa608d8146954f0c5c16445d98732111a1c4c389071e0e0c1c585d887130e2436540ef81de055a552c05905392a8e0f185e89543107420d86688cb319643654a9f834e080254ec73b11092a6e02a823e953303641964a97821a07f454ac1a9003a0712549c059027200a21aec38306b92a4604a80ac951f294c3318a02951b00840894a8b9472003403981c494a70d241328378948f06a45298a4695130e2c43f4a87811220d2542c0f50e2d148e291845c8dcb104c37248d787760d4c26984bd0432135c46b49c1910222a24afc27907992346468895e870f0e1c4e04a83844208e253cc4cd0a19220610c8a7889a725244408930829f1304269814f06a52a061dc841714ff08f410c88a90a1a118c4954a7d81da048a37fc0570dfd21e6059887894f70c7428244df88120fec0ee43a9834a137a0a7c3a901ea053c0b94a7982f608ea4f6c0ef02b1258641a811092bb25844ae4577883e15da2dbc03f0b6d14c618c89ec8a5f))) (q (q (ReplayFast.packedGroup 6 0x3c187c7010149080e13782a70166080c18744b183ca18da0efc4ff0962020c43c867b11fa225c33b825504de077a46bc31f0cd122be04188929133020c41a488f94e6156a3c0c781160121c6438859c90330c6416182c90556206243dcb1111f121c607d858e8f031e04532449389260fea437caa1087921464eb86329033097c3e9c01b01991e7e3cf86388f5b101c57d479f81f6180a3ccc0d1018d01a618c8aa300fa0bfc1a08069018d1e5e1c783830b851e562b982ed0ad51e4610a898a8f1b079c2e3478183de24d23bfc20d0c651dee56a855b042e17b23bbc683041a18e23b6c8190d011d9e102820b0ab51d7e0f486808e1b0e2c4ff43e7871613f424c8a89107603d41f388c70c321c3433247398cee1a0c39384a3066619f2234c4690ced0ce611a83388e5b104c0d487888667095c199854187ce150238cc9a912811c360358892881f103c3fc470b86060d1a37dc2931625032e01f85b7019609b44e345e3854a13dc2f184ab04aa0c3c13687188def082410385de8bd7081c4b84247848e0d4a2e4c5e90c2e03ec54445a583de18ba0bbc3b1007e05da0a7c463029e0f3a2ccca8510fd1656337838b0ce1128e340838b0d0511be0f78634848f091c262446b93be1ac2234c1ef0c59117e0c4823e88a3082410285ec889f01440ce43e394361ada1e6c8c7094623ba1e5c2570cf10f261d688128723096417a4077810a01da1b8c3710d0619840f2807b0c390dc61b8807b12690dc60d981ef16010db61c088d686d3022440d840b05850c1e10589e285b70e141a842d5807e1d9a168c08914962aaa14fc21112f50a0e1d7888e84f70e041a841cf88522c2a0cfcb0b0d890666104820b0a7904662e383850d91033e0108722818307e405240938db61f4a047c083039222bc04781ad047e07e441a82f7014a026c11e408f8106072402fc6f3015d00be18c82c8802b29441e6400386d20dc41b7827b002a099c0178057000600440148a9302320b6c02f844f07bd000e00a836f04ce000c09c802f00ae09ec483809301520be456f829a80070054133802f00ae000c049804c80070054133802f00ae0dbc13d80a905f20a6c1d6800311d60f7a001c01504ce00bc02b80a905f20a6c1d68029109209ec1b78013009a0f7c00182b310e20662017c36f04f60f8c4758055027200a40268011023a2124009802f06d209f404780c1047a0662060c3af07b902d62ce81f30c39023e0e7822105aa21dc0cc40718b2a1692017c44f07b90056133819f004a0464017800d0272009c1b4837106de005404782b105b601341b18071016a0db4060829f05f202a2060c0c1019e114c47440cf80262b640748173001d0306009872910f60ec443740b5889e114455a80b5018101c602f8071089e114455a80c18e521bdc141402f86c603a41b88369033e0094009827b06de04e408d826705ae046400680c1004e013416d8129005e033c0e9cafd071606160f2866e819f09ec13382d7033e009409c811b02320034060823f160100be00680c1011e00bc051805f15ba08fc55a89770e7100be05482f90dee00ba060c073148100be3b6815d0ebe00bc3c887990f1a1e5c3ca83c9030900be060802f08d211ac237845f00de1eb43cf80cf0f4d067e18381d300aa067c168819a86630c8454f42d187e20ace110823c84fb0254054424986220aca0e9c36f05a21c2c183811d06d20dc413d81d30022028c02f80290df21044228823f00ae04d41a387390e1a1cb411a872683a70c1c16881d31092005413d80130152092402b8ae704cd09260e980a906de1c2c0e7836906621ddc3af877b02561bec3c087850efe092413e83cb050a1722198c8ed02690b46168826682e305640b842d1802609ec00a836f06e20da4183823b023a212404a82d71132226c16d83f700be02a417b82f905a21bdc58a813502e205742c782750b5217ac1dc8330860f0c1c475823e860f09ec13382d701d703ac2cc42db8e16293216bc2fb0df1091e23d8164826b2874365838d0b8d047e502860281db1c2c07140158482005408f80ed026a0474046800c826b23ac08f813501db00541238a1f05b60b5c04e8095024e2b44076844d15e1047e1208269023e23ac09ac015048209841b8836f048e099c15482f7124601d409a80ed001904d63858aae823f005408f83070051047e1208391002a198c42881da8027038409a811f15c22c6458b86f3002600a451d8ada9633004c070813502212c5e09a801301c2047c04e896087930f241e5879693d71fbc163495393d6254a56dc43312fb06a40ed468792fa1a1a2e9c2ed05e2174a30fc42f108d157630f820d042a157230fc61f042215122a8c20b040e1542514c29707c117ce08281c88bd717cc0f381f30bd623b4309427b827609ec1b2800b0241205e40b8a288e4b03443924511864a144254fc3250ca1294613c83a6940b0bc42fe4907804e013202fc01100bd21f600987228fb7035411e887c8faf016414f428986260a4c1f2828900a214b23e2c40b05560ab4502881a8f830ffc20483748a5b0a2448382828a1f14b42b343d185220f42259c32106190d3e25984b1092a143c1a747a9864e2b6a3c9c009000a022a288c0b3054a144454f430d81660c323c7c0ff020e00321afc2a911550d3e528835e866309743c987870f8a) (ReplayFast.packedGroup 6 0x2c40f4855b033e19f2058c06700a623f42aa819f0cd5019e029876700ce07a405887e880cf1e0433081f30b56019c05cc2ff107d019e02985550f021d9c47e82230042199c16982e9087602cc186831d067e09743328257103a1e2c07a80b900ce01cc0e342d38cce0a94186832513660c7433488e50cc9077e1d6852a83a70bcc1af419f841612ca062c9990ad102c6059855a80a700840588053018a07940f58843011e1672062c05301620084421808f0b5607c430b4053804202c400b805305d229140ef8abe80a70084058805303ca07ac421859d101e08f403d88b50392089c0cf80c480a700840588417108616ac40788b10bd2074c2764017862a08f4407822701b2034425789590192005c02941df908601ec0e4880f10fa02ba0e9c20908c1067e0d5882e81631e0445a81a111fa02c40f481eb0b5e2b1c07885ec81631e0445a81a111fa19840f985ab158e03c42f440a7862a1cbc27d87f91562003c169834280bf0c8419286b880430084338805f0ae6082c45f405f804219c410f805f0632029c05881d3026a017c01080a70ce2108c3c083710f8a20a453a819f0d7d074e02f8021014e0c64338821f03a602c603e882904c61afc06386c50e0a02c4284848f0b25074e3c0805f0112008405382d10392095446240a7840a081c341808f0c7100860538021061e146c0f288bf0a85029e01081d300be00840538369043e079441482630c6218cc42881de86d31cec41482630cd219ac3f281df86461412053c7810043017c04780a711f2017c04780a700420c3c02f83690ebe020c174841d03d2156c0ef867c883b1044188891305920ff4201840b055a07a40f581c70b5e04041224369814e1074010843d09da07a444740a780420c3c02f808f11fa020c2aa830d0642250445e866a8043017c053802103d2023c2514021814e017c0448319061e00844e940a780be0c3c2ca894701120c6417482c3112a1f1405387e4861f0c3c2f5830f0ece023c02f430f861e017c1b486f7040e18dc57e84b105d201f41f344b1843e21321f3c819007e243a1b4c05f06320c3c044820507ce00861748369005e2064161890f00421f1401f872287cf0f9c047868087cf087c1c5884c861f017c10282070cc2023c30b405f80be0f9c3658639040e0c3c33844ad834e23ba1f3c05f07ce12b4258805f07ce12b420b8732895b19bc30b81f10b561e0422f85c887cf017c43985eb040e18dc30b8afd043e2134174848d126d0c3e10f84230e4d053e1dc814e823f047c2fc405f80be0c3c3388573043e082c386430f87ce0c3c2ca8abb082e1442187c3e700be0c3c4a38553095a22fc2b444ad843e105c17487330ae2258c256830c8e67087c393c4f70fe222a22a9c30f00be0f9c4a382e90cce29142aa82a513c612b611f831d1222149a1a2c17b063a0d1445343e780be0f9c1c5820b0ae10f9e02f830f04162a042b840cb8416155202fc30f019604d42ca821f00be0f9c35b86cb11d60a941048603095a17cc467850887cf108c0d38abb121208241c58ac70c01032e06583e711d514460d3890887cf032c187805f128d032e187805f07ce1b2c338821f0412180c25680cb0a11017e174807b00be28c2246c55311710f9e1f3841d03d610f42768209091a163c2de89a900f6140c2dd43e791be0f9c27644ad884622a2065c6b7054a127425688a1114a09541f1806b0636032a246c209091a117c2fc448d854a2c121f3c4ad093a199c28888a104120a94452831b04aa17a403580ca861f23f418787670e1a24d418788fd0ece1c341f384390e4e07a4246855a8e4f23f433787270a1222a2393ca730aa90f9e47e830f0ece0f9c386c671091a15ca1f3c767128d0c3e3be830f05d20dc40538727148a07a43c6430f91fa088c3be813507461ccc18784130f9e0be438683e70ce21e3434143e788261f3446b88050cce0f9c337470d8e6611443868805040a1ce23bec77d124621ba49ac8f90b2923ae35b8671034e23aa484c2a510051df647e893505d21df41b88701148a25c44844701862a031c38080a892e3235c5224935861e23f41118971126a1f3a4b8c8fd044625c41b881c9026e1ec24b8c30f11fa24d63be83710be60be43e6867112132b3436247cd8f9a235e0f4841d0cf2242433e47cd8cc219ac50a85e88efb2b1c228470d840a19e2288c6670cde1c34332430f91fa1df41d18135061e1d9c3e687950a221b740f989350b55144628886708f9b1df41d181350f9a0c3e47e8223061e1f3c49c807b014d0c3e03d830e8efb1df43b3886f12ee235c3be876711fa088c4b887ce92ef1df43b388fd06fe25c43e645118d6e144435f4971928224d44b686be928325b433447958f2a15a249ac1e90db91f363b388fd0f99235e3be82e90ece23f43e6886f8b2a128c0d381e911dd1f363e684f708c21fc4276886f0d0627ec35f4811862620423e6c6710cd20c94282477d91fa088c03d8ac714621df41948939060a1f3446b80af130205040f484a30f9d1df645a8a31158e01ec18a80c70e0202941e08a0f02821f04486877c9247081425148fd8436087c33040a7862a1cbc06388490e02029a187c305062a1cbc0638849061d23e60f484a291af19c4330866b11ae279c2f448ef8d6e23ae15284231005080e0d38151040523a603e80cd018e)) (q (ReplayFast.packedGroup 6 0x21451c4077947201dc0e2436f8c02085c2b8436987621c7a1b3c2f705520c5c1c88add15e10d3617f86fa856307942d541758f2214cc1098542808705cc0ba83f709f6010a033c413116a01ec518840500cd0a260018053886e014a007c00f0199006e158801a849f1fbc05c419f813a247205ac5d3016902e656e8a748133088404c409795d61a4c176868a803710d404b400380060a24127819f00360e0c05c834388de19fa00dc01b033e0a24001837f070619fc1a186bb069a07bc1b4434d8d660bb4151856f042226cc1a686a88687000c1c1836706860da641b863486cf000c1c186b3051219fc00d819f0ade084417c86fb0d52095c4d5434d878a0e2a1a1c00305120e0c0f7867e867b08544a5433b869a28da165c2a30646117215bc1ef0ca50a5e1178334833f000c1c186c10706000c144867f043607bc31a8837033e15ba144c24f1086006a141c05f110d093e001879683b702a40568011100d000e00d800303b608844c740ed840e03b2122c2ff0ec9076e11e800281db08242c540b58b9a0bbc2e740998122075a001c2cb0006026441b849303e61704292821b033d000e04c81a9082610cc0ed80030622020c17f80ed14ea224c164840306d1000e0ed809900060b2c05a833b0e2e2924196846501ad02d605a80030132076c00d82cb06de0c741da849301da20dc47d850903e606a414b8245038a028c04f86de848b0c741da88fb0a12124c0f9841306fe0a0c1b382a1049e09141d68288848b12743c38244852f127420986fb04ba1e1c39b83670542091623082b7122d03b60d484331066076205ac1db003602640d48413000610cc1bf80b509620dcc37a878901da112c071870307b9076e04c81a9082610cc00d81db0622020c17f8a7511260b2437d8403055a13d412241db8596006c04c81a90006124c219836f052e0dd41a1845306260cf40e28717013e03d40ed821912fe07cc25e878706a90d0e00d82cb12b20d0c0f9825d07a60f5c3c383f30e1208d439543f388261baa1bac09900060a5c00d81a908260b2c249843306fe0e2c05a84a904ba0dd42588373095a0fca258c11d069223221f9c789120a1ba214bc01b013206a4219837f052e013404881dd015a004c38b43e5862e0f9416182c104b22b721f2c31705561fbc56e825b05910e3e1a5840706922b741614375905601321b7c38f055f16fc17685bc816b0ddc3e0837508020fca001c003016a02640d4886d112102d604c80b50ed204741b7889f055e232205ac37f158a026405a811d119102d63b480998596124c0f780b480070be4001809900360dfc193873d068e114c1f288671521026604c801a80070be400144ad83e61e1a254c453067a0f721c5c3ad1311000e00d8003064e0e2a1afca4f06bd007e00f82c281330dfc14b804d01321ea416f836f12390a5e488829715ca0d02249c38f0b5d0e2e1bf873d07ba114c1a3400386fe0254562881705be000c54842cb87160b2a1afc25f06bd0e2e08d843306fe0254547802502920b3e00e80a4859712a400d849307160dc431882cb05d20bb4167862e8597006c249837106fe12a4318811b059512a600d8493071607bc25482e9059e1b72254c01b092607bc33d811b06fe0b2a167c11b086606c41bf82ce87e70fcc3c4449386fe064c5678a83120d0e2e249801b07160dc410c86310c66187419182ef140d128e108894e892706cc00d838b043207bc33e867b064621cc442449180fa124a1c5c11b06fe075c048804d130e009c5674371823610cc1b8401b886e243421b81350036046c1bf8a0307821f021b8c1a9067f076408ac11503b9006e1c5801b0d790b2e153843306e20c9420482ca8037006c183c2a7064a0c1a167c7ad14ea22ac040890b14d2090452e401b871610dc35e8945106e2bf400d841700d22aec10381a50921006e2a4838b082e1b0c21b813502361af41bf84a30d6a006c4a1889915fa085419f401b86fe1b0c35e811b09461ad43d6843303620bbc191831900fa230c066801b121629a416787f2867f0c8c2198a73110e142410c833f133d128e151832305de0b2c0b1821915650b2e20b843306ea0ed416584a911f512461518802891f0f041bb446b876a1f0220ec433023606c4209830d0dc90dc619282a703b2086422e41b1836229aa1b4c2ad15d90cfe1da8ae2861f03d40358b0c861b042457a42e5835220d417281c283d307a433081eb0b5d07a60f481f30b550b4e102855b042a1872100c9f513a9071e2b782170bfd069e23586a2804315bc10a8634802f014c33880b1002e15cc01086c50197082c10f882d064202cc100402184c615cc35b820b034e108c05982a50b2612fc2484017804202c40298671002e1b14065863903c6210c2e340cb81961adc04481a7043e108c416832101e214242918603097a0ebc38e8ac9080a03d440d40cb834e087c2118321054a148a00bc0b1002e0082058c05301621b143418671040a087c56640b18f02014c34182050ce2079c2e380b90959029e078860280cf06b405340538042019c02981a7047a08640f58843101e03c42c7405380ce014c058866b0aaa1cec0cf40b180a61554065802100ce02c44c8831d153902c633380b105d2203c42185e9047e1bec2d5817b0cca03dc3fe40b1854a02cc4d985e30cc9019e02988fd00ce) (q (ReplayFast.packedGroup 6 0x740828593032611fc4cd405987460162072c031104e005c38b80e5020622240188a95148e06a42098a01022103960188017152a1c5c06f801700621c5c3b48133047d037e0fe876881ab005c413803081830b9c04f82dc80b304d4378403180621ee402c403180f600c205fc3230b81023e36586ad05221b12032c3190636097202cc03100f60192018c08f006100ce0a18139123d00c60188059006602fc38b81c307fe110400b40bf8062019442180be80cb019411e40bf806208fc11e80bf015a065c22b40bf81aa0f1401880c10066203c4f88153003a0e2c087800b04e202fa06ac0310066203c11f823d018227c42bf81c1003a104c06a80df0e0e1fe441082210eaa0a2433886bf0ae6180c356820b0405037e37a826706d60dec38d40d586ee043c0058266818300c411f8197101e054c00e803308260c1422088cd07f2160c06083c507ba043c00588f5017d03061ec83d7017e0a0414d4033806200cc02cc6f30392004442180de806700c442180590e2e00cc00b4059847e030441a81c5035a0162060c031031e0eac060809f047a03540ea80e50dea0dec39640e58062063c060809f01aa08f40ea801d01ca054c1d5884f07aa00cc07383c904e602fa073c18f07560f5420989390dda039c20383a081cf007427740c18062063c0a983ab07aa1d1c37a80be806700c4209839300661c5c0e181c91442102c20283ff013e29f43a240338062030411f82e91062063c01940c180620304418880f01a9030611f819b01ce10fc0608aff00b3016411e40e7806210fc0cd80c110b203d41bf806b003a070408780e5047e002c07383db109e05ec209827504e20dec20682a10356091c2fc41ab8572128426083528337203c01840e594160982060c83503522a5c04f81dc816f0a34139405981360302018c03100b2039437981c90e2e2a6c051809d051210dc3c18939047a02dc113405980620164093c71700a50396093803081ab0354019823880b300c407a828900b204141a9846509320dbc27e405980620a2409386f1082606ac05680af00b601ac00e81d9047e08f41e981d503ee043c0cd800b01ca0164124834683ef0a2409386f11022119435a86ab054a0aea0ecc1ab0062049c144843712721d6a0d5c03105d20a240c8c0f502c3105c4004127886e0e6c0ec83a2816f0364293403182c202dc0188413024e08fc11e81f9026601940e081f707a602b40ea83c10322243436d875c832306ac4258349032107de11e8065016e00c404f81f7121a1b6c1df878483ef08fc01880b70356123c37a824b06f6107400b41ab84ce123a0c8c78906f1049e0188135016e1bcc093823f0b06063636d83bf0f75049e11f80b7006204d40c6891b024e08f41e98065003a0644087800b01ce0f044ed419185d21bc407a8190831b04d43788433031a08f40d580ad07821c84396837683571bc40d48a95086620d407a82e9013e07740fe819190221adc1ab86ac831b24e4182875a816f02dc0b0c7170062005a093c30507a502de2ca80b681bf2a6c01440b780620e8a019c0ad0fb6141a018c031006602dc22083ff038623b44668921077e1b1c3ab40338de600ca05bc031073e0f0405b81c3006208f44f681c307fe104c204840b080a2ae437a871711ce02fa05bc0b704790376361856f0ae102de11f80b700620f04032807300fe242c06e818d03fa043c005894c81bb0194039807f121607042158413009a088442c837d0dea0dec3c44065838a019405240b7873e00c6018844107fe070c37980b6817f0e943a840b78062117c22083ff038604240e28593088e24a4094809f047a07140358229036607dc245847304320efc05b87410e86037c28580dd077202fc3a4403182c200c42ca8a2080630dfc4948129045206cc1c1819108be07dc02084890916119c239859503861c5c0e481ab02ae01ac04f823d039a0864093872501be1d04285857d005a00c22cac13f047d037e06f8742847711fc11d4161828200ce51080a3039100c63a08743006600c405f8160884f0ee4213459383220102129c40904a5162e1c0866c8aff08fc1438303144207e41e9457d8aaa15ac2b4842305462c14201456f819619ba285c6bd0a161ad21d3c4bd09a20d444f483a6897f01f425f4563830e242c51f45538832106c34a454d88360bbc41d4549845a0f3a299c2910fd914ae17687188a470bdc15482f48a230ef446d45058c620bb431744fb886e1e521bac3750c8e0bbc32444bf862a033401c850315460bfc259c8e1005d0b4634289a90d11033e4068089019e0b4216ac87b05a9019e41b806689630bfc583433385e20cca08cc79702310eae0c783aa89270c5438543c985260f220e8c3af107901960e8806488630aac43542e388620b8a088caf3022111be21a8a8e875704fc574417782ee0eac2db41d9851211bc2498053086606a408d88890e2e20dc0ec80f50432210c1b7841712bd12b60ac8176895300ec011446f80a61c5c07a846e89270dc4029446f851221fa232c289150111760418a4b14e9100e1dc84d70a1227041e743f3840a081c31443d3847a035628380d501590e0e084857c86eb0bc4176865086e7153410a820d0ac5016e057805b0159034601c85dc816f1c9406880b703890216017857f121d01de0428109020201da042c1c30392) (ReplayFast.packedGroup 6 0x69e00d86a70036055c2b680470bfa03ec3fe817b00a62a0c0fb83070d71055e0a18015008205d4020862d023e006c23084d7018b0ba4020863710a2014c1e8809502f603120a1c80f008205d40a18015034e0bbc0ab8193008e006c4d285fb03832a0c0fb41a7803617f40abc9a30287047c20b899b043225d208fc01b008218ca00ac28903a6081c46f84ed008209c442188df09e2118c27680410029011e14481cd03ca006c0fe804703120ba421b8939148a0254062ca8310820132023c1fd0082006c023815705e2050a023c1cd018a07940fe801b008e1a8c17886a6808f006c27384c1086e09cc17482991272047c522809501f621040238569034e0702139c43704ae23dc08f41cd818a01044b781cc818b006c14481cd04e60a4410a80c48523006c144880f051f10dc4d1811e84e70a240fec1cd040e074e1448946839b006c0208437126e237c27682730399006e131801b00a61c5c0e981f1040e000c3c3888283a717ac09c800303a504e60fe823e8037014c42181390036117c38b81750006105c11e821910760ba40a9823f068a221200dc24513220bfc00d80ad0407024419641d38a0a251a09cc717086a0be40e98a91047e004409c82030362022a146c2f903a62a44004802501150a0e0c983951551006e02b829c8013002400d42818082291a079c34b01e509e615583908223044427142758b3e1a1a0a1c1430ad909ce27682710666152c41c426784ce190a138ca730a8909b612a89ea802b12f41a884d1002a18da133c65b0666193200ac3b900290986524891084a701e43e94217842e08b4454425185a620ea126c7e703de2142125c31103fd09262b2854e8487106c20c82b70aa508ee21b8a348157025417c80aa816b025c0f980b4844f04e405642178772222a043c319010e0332107c319139d082e18c88e884072a9412241fd812a074c17c8853015902960578ad7014903ce0d780f283ef0aa417b8435012a0caa0ecc0a3001d07564048a0883a70be413e41cd94e6151a0e0c02d0ec506ae4ec863283370d0454c823882af055c10a82130a69055e2f082170a8d050e10b82150bc901de36e81ef0a09006606380cd003201da099c1dd013e20d2088c041082613ba084c2f7112d033e02080ce820303dc43f40ef84ae220a032c691042215ea020c04100620dc403240e5932e29843134093840a082c2b34041808201940a188ed0126055c020c1ab0062019444481a9008204440e2889b02022174112404182660734018806511121dec077819b028601ac0888109008224e427e84f7093e12ac07281c080830eb402040e581ca06b20e6c065111200c43bd890d0b3107062bd85810a5216120d6c6cf10f21b420cdc19b035720dc032419b80ca06ac2178143033604420d5c0ef00ca2224018813307c6044407a877b09b9066e4f98157885e06a40ee809f106104ce041814281df055c4448064812704dc38b404186260104049819501dd0106020805101dd0406080841311361da404a8133002611fc052833b0335065e07a8196833710d40d4803108260c3444d80951066254c030800d049a0b9a0c7c1dd013a05220abc03100ca000c41b877b020a04420a9c6b505da1af20a1c83500c9044638b8064821f0a3c1d340ef878a28a2071c10f0bea043c077401f862222ac00f84ca81bb095c4b288c681af159c183869881630b0c44a83fd1425024e1498813048614b2044c3010bb101ee06b850680cf00940a2406581ba0194033807a80ef01dc066407b8112019406e807b06061c02044c18f077e00c402982230c9e024a03bc045009602ea032c0dd00ee00c406e8065033602c2032c14301ba01940c781530062088c0298093130a22d2032c03100ca0374005808906fe1144071810581ea21fa071ca3101b9022608284ac80cb063c032824101ba00c4005814302a62b1c0ab81aa80cb037401882230222038c044841300c9022608880dd035a22d2032c06504ba02242f983b2835b102c12941ab84460a6436381ad0f961f243df827902a217da088c0dd158e050c1288111035609b401881ad88a21b1c47141ab872e255a0cdc7bd1305050e06e811100f622b408880dd116a0ffc4c18397078503be108853c81bb03740828111144200c406e85f314ee0ffc0888983125223f411180a3077e1b1c3ac40938736243404940dd81ba03bc08883030bb103be06e803101de050c1818a21088e03d41bf81978ef621fa0a1c03100a61dec36d864f09ee1fc42bc814281df03bc4e2811081df00c406e830301610376018811101ba0e644c188f1082a1dec47e828281bb04440188197138a0efc3bd822309ce118c47e86c701ba03d4515887e81bb163420981c9038607343d0840b07fe03bc22280dd0f7e0dfc4e44197822200c449483bf05f6088c19488fd00be1b1c3e8418f925204420a9c03111f9050e02986db0d3e116c33a413f81e21832088c0310161043e10b820f0acd039e025819c81cb0a9430c40d593021f8a018c03101aa1bcc38b403181aa20dc01840df93fa1ac202cc2f303a609041af40318062209c06a80e50062016440780e7080a070c0e2801d01bd0166072810f00b102de226844b01c62abc05b410f81aa039420281c503860074444859304761004099837b027e0d8c3788a5d1219039e20281c50386))))) (q (q (q (ReplayFast.packedGroup 6 0x4741f2401b947a006c219811b036202941248a530f1e06aa124c2e7049212fc03b800305bd0926173801b00060a4405c8248806b08940b1401b947a00d400d809505f22104127c993064e013200dca3d014a006c0c583af03a70f141ef401b806a006c1218003097e093a00dca3d0036090c00181d3049f01dc46f84f1099a092e3b68359068507f63b689310685074e0e981dd820e00f20e9c0a5006a0bfc13c8313049e045c07f8147029205ec0c18255033f1db41a186c711a209ea0c1c2f5033e0b2200dc01501fe041c00d801501ea00d400182ff062209c201aca3d030600d40ee803f807e0c6c52c81d31121077601a818310520bca0e9c40507ee20120d5ca0304fe05220c1c1ab006a08ec08f8161862e07fa08fc01501a3223417b886d1466004c5484035806a28f204bc161002900d6052800301a2077408f81d3031600fc18d8277017a025c094815b086e296418287c30ed61f3c116818308fa00d20e9c0d1012e0294001843711be13b4182825d05ba1f6208fc1dd01a2025c1218003087a13b42788463023e00fc0fe88a104aa0b5407a8800823f047c0e941dd81a2025c0d5c00304e50346121800304fa01f418c81ab03160344126843d09da12f414e8351022e09b20d5c2430006093421e84ed09e212f4268846306a60d4407a825502ee0d0c3b683b708d100f6012803c82c303d41a941418ece20ea09bc71701ea20d404188370006058436e887f042213ea072c85703b9029605288370352070c01880f500061d9c43f404b844a012c04889ba81570d8407240a5814a02ac4078a3c8157029421b83a2814b094405282ed072a0ebc17c809500122104055824b011600541fa81aa81570be415b8a910276280a045c3af0082041c09b8141140602ac15b808a85db117c21b839b014a094416cc11b05f2025451987f70f520892052c45f04a20bb4186818b05b210dc1998137014a0cac46c4333876205cc074832b93da280a052c435008204dc0a081b112320292186c251012a010416c823b05da000c21b839b0236265c20283f7100a09ca16cc2ed04a20c5c2918aad111a07fc12c825b06ca198c16c42ed80820bb4179c00308d2010411d84170e3220ec17981b90c5d0bce02082ef90e621fa176c2491052094622f82510082000c17384bf00ee0b7e46f82df09d90b7623489a905b90b7e02082de85cf000c020824d11be13b416fc87308c10b762d283ca85a7046c161807d07ce02844cb8a550df90b4620282250e210b0e18c807d01221e640eb4037863201f401b42b7880a0fdc51242a1812227b40ee429d8082093403e82430006200455b80f504aa0514461802f01422472128c45f0082000c128829180ee09ca128c04104a2092413e80b985fe09e405c822501220a2608d8997015a09fe01286628173046c3888a2f035e02e213ec003049a09ce169894684e31fbc160825505a62072133c1050029094621b839b075e092412883c5038100f601e808104b6008a128c041049a090c001825084930104001801501ea0b4c43f41fd83fa07bc32d865510be19320fec69b0d1e217c34b41d38486000c04b843d09e612dc27587f109e2118c276849d04ce074c0fe87190c7a278432041fd84ce18ec310833903f9047e02082430006025c21e84ed03de0b44124811f0a3d092634682710d1d006e020801501ea000c43f801501ea15742af824906e6047c00d84d2812f025c0f78374803708ac00d410f877222a4213810f0a1109c646f84f1099a105c1ac426987f2211203cc079120508e6005896883fb099c1e8863a83a719443248aef0c7d03160628802839b03ec3ff41c1852625cc1c541a789ea2a3202dc05b1231049e08b8a02802b014c38b8014823f106c295401b8c4608542b04015802a0b4c0938015003611a2062c1b510fd006e02987170036014c0018015018a09344a340c5823e006c029801500060314446831d0436221208fc01b00a6000c00a8947023e09320abc6250a9a188a08fc053002a047c446831d110a08645198a3d08c213241ae811b0cfd047e00a801b00a6000c062c23b128d006e09380530036005402c815703de069a00dc053002a000c27e84990036231c4aa401b802a014c001894705d2047c08d801b0816031403b411f80a60054001894705d201dc04a811f1082102c0d5c7a90099069e2a183070c61016602c8aac82af156c183867a8287187446a8a2c823f0254448827d0f2620cc13482de818b1ea41128a328037046c5018076802b014c00a87170bd5005600a801b00a61c5c062811f000607c431b81f1086e0e8c14c81ab114e04ac3d3411f901e014c0018717018a07c427e849910aa177a062c0150b76005400d8053018a047c001833308c2153426b85bd0b8a0f440bd8a8303ee16fa08fc01b002a1702062c80f00a6000c00a87170b3a23742c7404789720d6a00ac0150876006c00a804702ae062406282ef023e014c0e086a4823f005406282ef02ae06240a180470036014c54181f704fe1af2062c1570312031400d856d042a105c0a184f70fe21b0c11c82191151031600d8143002a010408f862d018a135c2f5846082af01040ba8157034e268c2fb41a7802a069c1778157008e006c0e68053023602644d181f70bf507360a184fd0932118426b81a702ae235430085b10bfd) (ReplayFast.packedGroup 6 0x26040078015075e062c0b9807d07ce03a41618145044a01e200ac39b121a1b6c1df87e2801f20a44c0832900fa0c64208811b05a61bbc0a2845502da0332003c041002a083c105800f125e001c00c400f80fa082c2188015041e00ec33180030252072c11481f5091211b442189bf105202f4194898100320234007839b121a1eac0378772802b0054001804500a201dc1bf89cd0082166c4148981005d01de1bf89cd0d8900be07a807d06fe2734273846109ee130425a84ab159201dc461802f0f5a0ba448683ad061501de07a89ee80a3011400a837f139a000c020859b1052045404389810d8a047403e8829102a2404174825509ce13e4260805101f60d52028c62b0cae08bc4b64045802a0dfc4e680030082166c03e8051008a03d427384f709822b24001804100ee0dfc4e68829024e18e44ee83a880ef01f40d38aaa80a320a403b4045802a0dfc4e680030082166c022837f00961fbc012814902360dfc012814d02f6139c23c807d008224340ca8051004600ac050816680a301f415f8084808b01f418c881515560dfc0ec80cd04a60114028814c80e301c42fa408780060384301401580060054087811f055a010403e8319010e045c5178869018d049e20587f714c21c42043c92f010e1fba08fc041040203d403e85a31201043e08a810f023b012c3f7411580fa009412d84a88097045c025410f81c201042cd807d120203b612a888281c30c0429883e5022e0b0c1128a2e81770ca44c0839b0f56028607d863880f302840eb405b8c1e18140af8613066e08d41e8401590520104001805b002a01dc4de82550402220a03bc5f50b3601c6306821b12d9016e02080f500b6166c43f405b8082069c4de401d88162654388401580fa0c640208003003a0ba41648255002a26342cd8882802b000c4df8829065201042cd898108c2005426b865f0cba18ac2998644803b20a40208003003a26342cd898108c2142402d865d0c56195c27c822f0e09016e020898d0b36268a00ec9bf10520104194859b1302118425a80150cbe19744968644802b270c07d82550f5600741cd400f8236265a001c00f0062000c007801500e204e402d4071848a264403b82ff0406076a02dc0790a0a07c41574015801e01c400180bb00f20ba400d8313047e005409e805a80370d041a3801b012a2a4437f89b680b7016c05740bb932201dc17f83110037066c19680990122089a001c437017601e449b8079003601c405d817500060a3a05dc01b00ee01c403c80e101762142070c3eb0ada0c1c30540bb80062372038c00f000601c411f848d047a0ba410c822103f602ea038c0e10036000c21b807905d2043c49b81f101da21fc03880fb05e21642087c07d13ee083a070c00f047a088443140bb94f612ba03cc01b00061bdc4a3401980fa01e418c80c707f6045c04c80ba801f003c00d801901631da404bc0411605006651e800f012a025c00780770476006c0018018814b06bc093409785f2210416c824e80ef01dc0b08367035e047450140779052016408f400f826e01dc51e80a5001e0d3404b8243000609340584097814a006c04b852f001e000c1ca89a10491029651e801b001e10dc05282ff07ca045c05c839b016a03d4087800f05fe03d40f78637022a0954070411585ea28bc10c84d30c69038600d80e0821f1db41c3867e81c307bc31b8a2d0302067a05ac1470292009c0ce40b1887a13b400d80970a5e1182052c01b012e14bc00180a50162268c0018156816317bc2a685f0814b093400d852f000620ec20d8ac0812f28f4007809700d2006c00180a501620934121843d09da12f40a140b180d20934121843d09da1e7451640a580fa10c4219811b072a1eb453481b10696124204bca3d00d209340018097048610f427884cd0161025e00d800f0006025c05240b18006090c12540a580fa10c4219801d0236096c33181150e21003e00d8003001e20dc0cb8014801f003c03bc003003601dc00cc201128d003e00d801905fe0c440078041115e020c50682c8801f006400d800f002a0c4417f81a711560b241558add01c2012e5178a611239003e188807d001e12c200cc8990032012c121824d0036000c100883a8097006c001804b012f03d4039c20110fd012e00d8015147a0c6403e8395023605240ec80b0803b046c03e88c3005e1fdc050890f089e051200cc01b000600740398019147a046c04b804b0289025e18c807d001d012e18c807d00950066001801b00e60c6403e8433021a046c0d8801880e714bc133401d886e006c00182430736093421e84ed097a025c00e80f5147a0c6403e8073004a0764259881480e70534025c7350339007621e84ed097a07f200dc0b500361c5c20980a5000600740398031009501ce3fc81df03f21bc2025c01b0006029441a8717020601cc20b80b5003a0c4c0c880f510020ec421c86dd02a6053c087850d0456085a00ec01b0062000c052801b106a1c5c0818073106e064400e841702820974020800305d21b740f9821b0f0e012c3e34191816a117400d40b5803600c400d8041106a020c00180a50e2e040c03980b5032101ce039801d0352104c140876900c2284400986f084e30a544a888128037006c11e823f04420fc2124c279062e10cc124426d840e21fa128c11701fe051a124c38f1396)) (q (ReplayFast.packedGroup 6 0xa1c17f8311008212fc486839b12ba0064040801f0fde03b4455401f801603fc27a8a270045006617f831101da0b2200ac2ff062229d416482ab0f1e019c12f400f850e010425f895d06220bfc1c7811b024e139c455801f0982095452e837f06a100360018007001a0a1c020859b00590036006808102360b6421982870082166c17f8411001e005404e87f703ae21d4455811104aa01bc05a400f84c20672006c2ff14ea012c53a82ab05fe0c44164825f004a02ba003c003000e003c00681931506187c0fb803c801b0034007861f0006001c0198189003200bc1df86db121a0e6c12883e501461d72017c1890c3e00bc051809d04f20a22017c0410aa2005200cc61f0032187c08d80350532023c0174033801a000c003803b006e058430f8032806f01d4040861f006a242c0cc811b08660c5c0228037002a028c0c1401582362b3c00a8144806f26d401b404584aa096403b8882806f0f041be86f50fae0a12019c04102ea021200ec145002a052a006c003001e001c006880f008a064c54180410866046c141839503ee06c40a580250226242c0058a68801b003c30f80030252072c11481f5091211d400e8189006610c40ee8037121a0e6c1df86db04a200340468784806f0c5c578843102b604a4219811b03621e3c19489810ede03f43cd40339506187c14c808f0032046c01b401d8006187c003803b062e2bc400e890d07360efc36d8032803b187c18b8af10332260427384c1003a03d41aa825500a10076219811b03620c5c578843102aa03cc0068af9145e007410c83e9084204fa01dc00f0006187c047829900760062022c61f00b600f201dc11b013200de0fb802f93020ca43da400f801e263401b804502c2001c0208003005d008e0408add0cc6045c0c7400f801e008c01b80450102000c01d8301085e09e41f28663022e0cfa022c037001e001c022818b075e013c0fb86e3078a0f82027c003131a00f2022c003006e187c00c40378046003c08d8035008a00dc0c5839514be0922022c00f0046020403a890b006a046c2198007006e062c1ca8251024e29a40ac837914be052c1208729009e0b0201bc007004600d401b8003008225744c086590d7d00be4ae89810d9213dc3f889ac8047003c011802f00b626340038003007b1afc1838572805f062c1d7843302360e540d88147159e1e3c01384311485008e0078003004610c4017807900770efc486839b0db61cfc1b4403386520352017c4110866046c0d8878f007a049c485800d147e03cc15082d08047008c02d80030c3e0a64486839b0075008e00780070082000c219811b005e00dc0d8895d1302139c26080330046049c001898112ba104416282c708a611340388563008a0dfc2354023806e046c0208003020e00940118149028a0dfc0b680af00e3257427382e9029e162435084a30db100ce0018037000e01044ae811b001e104412a84f506aa03d403880250e52097c3f788770482061c019817080e30524037c37f110501164c082c505d2126c21085810da6128c34c401581ea0112007c015000e0104001806f02c2021c4c6807100d614bc27b87f109fa120c0508b0d001d01c60018087131a0054003806f02c226041d680410a5e13dc3f886d70a5e13fc25b84e708f213042188981062e0284038835504aa2a9c14582e900560cd40b382350d05028629784f700e21fc407d800e810f0054001800700de0584020852f0c3e0216486887f09ee03d43f880bb0c1e184c30689e10c2101e618085010097012c1f2406f805e00dc020852f00de01ac27b87f109fa120c038800f01f62c32037c037005e01ba03bc37f14d101be020852f09ee1fc427384c1024e01c4007890101f627ba01bc301138900d60528aad04ca2b72016c90d0091005630f8007000601042978015006e00d4024837f005a22340ff880b0536114c536403580ea0204020802f072a242c534800b022600d201bc0150006001c0208037005a016e15482f703aa0422016c52f09ee1fc427384790d8a1a0c35f86390d5a15cc3018705005a03ec11681668093139c260879f06a500de020852f082210cc08d802f072a1eb401a80f5034e01442268111000a29a426f8a6102c500d64c08329008214bc27b87f102360524013804d00e2003c04880fb0ee900560038003008214bc01a8049002a24341cd84e709fe118c25b805b014a223406881f7063a039c01b815902b9016e14c803b8652260404787de802b01d404080410a5e00bc485801501ea044c005804514d100560208014806b001c020852f007603d40d384e7098200d44868352806b010429784e7098200d2028c2c70f5a01161bf887e806b046c219810901ea104409382c7089a0444002802506a60dfc0a58a6901ce00d201dc00700060104297803b121a139c27f888308c612dc12a8109130202ec01b403b8006001c020802f002900de02d85f4805f0bdc17040158a5e13dc3f8898106520a64038800f01f6023c3d2400f8cba18ac4b38656800f001c22f800712d6001c00780ff020e1fbc40a82e900fa14c407a80371052000c00a8019075e062c521831913d60954001837f06aa12ec26187f1096e260440e86d704661a0a00cc2990736243436d83bf011e1f8200ac07d0632104408d82c305a205bc066400f937e001c41480030652) (q (ReplayFast.packedGroup 6 0x5fc098403d944600ce00e887e805b000c006801d000e288c43f402582a2069410980f111020732006c287085e00340128825106a00c40358899106e10bc17482fb013e25f410c802d0cfa15b414f86b8805b1b343458575042225b2012c42f104a003441a806b085e027c4be821905f60ba40188899106e00940168b090ad6017c251402d8b5a128c2b440258cf20b2c33d40238352039200ac2eb005900360068007002a00944078022804b10bc41282e9104e0094019803d008a00fc016861c807f10bc220837f01f20bba01ec033004a187c01e4033802a203c006402f81f221fa012c42f002a209417488270c3e0034003880f0066001c2d085b30b9a08340074015904e187c0038015004600bc01f8043004a24fa021c043008b18c40f6867a808700b428e403f805e00f631781ed0cf100be003802f00660bac2df40338b7e00b42d7402f800e16f200ac61f001a005436188ed06fe18cc35c842115ee100a00ac02f0066005431b80370d79005641882e911da0dfc01e86310a762c3c2f5806b002a140c4d7403d91da0dfc01dc0f904d900de58781bb0a7500ce31786af040e2c3a017c0070b7a16fc29d8b0f03761672016c00f0456155a015c38d083e0eec02384d9079e04ac2bb401591421504201400d801a10bc41281a9085e025c099400d802a0034217844106fe01ca012c1ed1279008e2e0867d03da18ca00ac8ed06fe005401886f710fd0056018800d800e002643880f701f2177a003c0410006003414380070012117c00e40098006010400682870eee001e00680070012008c01288430029009602082f9091a0a3200ac007001a002401182870006010448680150d6d008e08d809910c5005631c86bf0daa0a8c0624009802a008c0c583af004a00241bf81d28013008c0128015001a0a1c0038003005600241f1888280130be400480a503160ebc0ef8159011605ca015c003000e003400a8025004600ac14383af00821a0c31c86bf13ba086c0d280ef05461ab427081c10a122302011c025001a0a1c01140278776207a012c015001a046c01683af03160e54012803304a20564013804d0122265c0eb8875008500b6001800d050e0b6434186bf0d96086c210872680570a1c35b4025872a046c0ef89870122075c06c8958802b00341438041000618e4001800d050e1a0c301821b034a03c2006c00d002a117c02086f6803b2af410485e6802b00344218003002a209c012801d09ee131c48689330d910076001801c804b005404a811b132e1de43a2826504fd007641386ca802b003422f8003000e0104012802b005a23b4418837f05d200bc00a84f709fa129424c8037003a1aea00ac0150c6d00b636286c90d9614fc35f402b80821adc476837f0056192c324864d0a7e191a015c6b10d6600ac29f86ae8057268c3034025800e000c49489390d6e13dc25286c50d7e0076151832308420b32006c00300820074006898d0eed0076006801d005a26340038041000600ec1d7818b0d0618e4362802507c600fc2b9806d089211c424280c3005605e407a8b0c804b000c006898d003a0094364841f005a0104001863909ce13041aa81b5121100ee006898d003a0094016804100061b2431c8603083e03ec2248485036e2c32012c09502360e542378a53004a0b3c0d54033872a2b3a016c007000600344c686b6803b00344c6801c801b00340208872801b00b4413800c802b268c300400d801a001c02080330a42005400c802f8d821ae431982a3084a031200ac02f09ce13dc1c0853f08c61fc400a867a806700cc00386b4806f24c429f8914805f19fc01786ba806b0c8c24340338d7a1b0c340802f85d6003a016c00d0047000c365890d0d061b2400fc41f0776139c26d881e801b1d8408d800d000e0104001801d1466280c20281a107ee007c170880505d21adc31c8573054a0cf200fc219014d0076003800312721a0c362800f0d7d006e19182970e0900661c086c0802b0eec00d400f88420c8c4f28978801b001c0208019001e1aac3b08873001a0e0406f84e709ee118c3f88539002a095c5458676802b16c4351400f803201040078761002a209c00e838104f612ec25e87f109ae007c3bf867c803f14e411889e10cf5007633f820d0c69005602083f2801f00640038761001e010427384fd12b6130424f8883002a0ba435982bd0c69003e02084e709fa130424f8351002a0ba4007401b8a92252200cc00700060f8c12e8299011e00641cd890d0fa90066001800707c6097414c808f02361eca00ac37f15962432007c6b5057a18da006c6a904ae1aca003c00706220bfc00d800705fe003437d8007001a0a1c020800300d2257417f831100b2003c1d7818b002a046c561834100320c7409d83df076a1b5424d40158316007400f8a75055a005200ec28700d2062c020895d0039003e0018007001e046c02c82ff00d20c44143804112ba0d0418e86d5110e086c06b4019812202b2007c05905fe0104007801f004622ac00c81a70291008e17f8311123a0244561401980d2006200fc05905fe0c4404e83411532075a00cc04106fe0a1c4ae8048801f0a1c020806912ba0bfc1888a7505920aac0d3825f004a05241bf8048801b001c001800d05fe09e41f280a5050e02e41df86db121a0e6c13587dc801b000c003800d001e) (ReplayFast.packedGroup 6 0x5a007c00f0062000c013801906fe005430b801f085629c41748423104e211c46580250c5e18cc15183230056008426c84a7059900ae01880031252167441380250856232c31983230c2e108c09589f880430ee41e7401f801e005400c80270062000c30b863506fe0eec01984d51255005600a8827004900560078015125229c41818301004200dc00f4021800619ac0f185c0802b009c007802b0346008400a803500320dfc013830306021ac4151802c806b0c0c3604015865e00d418080150d6500860138039001e00ac018803b007a1acc4df8021039d00f61978014807700e401a80268073003c00c802b03c60dfc01c86c10b86117c24685ff038e268a01cc027005610a41dd800f00320dfc53f80268057000c28d4019801e11042168025088e0ba44668031004e274429b80190c6a18bc31983bb05460c8c50c401f8006199c0f185bc8033003c4e88537088210b401288cd004e006435986b106da06e458740198a6e11042168025119a00561518003006e19ac00c86c1034600b2007c027002a1474001851903c200e401585370cd60834007866d0b16007a01cc0030fd6000c33081e50d0500ae1bf8519000600ac33081e30b5e0e5c33f80330976011c49840338776108c263835a805b0eec21184e480570dfc001820d03c207b42d58397003e19b200ac003005a01040f486710cc216ac019866b004e00ac00a8a710cd90056001830105f60054333400f8df20b5c174800f004900ce001802d008207a43388303119600ec223402d805a079c0208512802b0054012402d800601040f480270b5e1a0c015867f0856232c33e8027008216bc001802b0cfe00b407a8423071a23f44af402d800601040f486830856108c0e481c314621d9c47e807f081628e40e78887004a0c7413280c0804f000c016866f0c6e009c0188680805b00b43658003030900b601980390d86209c01287050a1200b4340803115ee18da01cc0390ae200b43408031000618dc33781a3042a108c1818827119629c4223802507fa0dfc1cf845f0c0203ec43283530546131435a848513620bf201dc42b073d00e6001866f0072009c340403986061232019c003043e19ba016c0030cde009e01381e10c6d009e02080310b8a1a0400181e70cdd009601380250c61009e001866903c219ec10f802d0b7e081c01989dd0d76210c01386bc8067009431880330b7e000c33481e512521afa019c0250c6200b600181e30cd1009600180410b7e00c433d81e70cd1008e01180138006004a011c1f100060ac200ec0030c2d004e33885c703c618e2006c00300a5001e11188fd0dcd000e00e802500061c5c17182808007007441b8025035200342098003002620d404187170062001c01680f50126008a016c7f9007a213c0ef80ab0e1d001e003800d003a000c01888370e2e03d4049813510fd008e1f184dc8027007441b8025001a001c001802d006603d401d883500d6020c0098a17004604641f1803905760192011c3af02060c4c13481210045004e0068003000e00cc1df86db073a0e240c680130eb900ee01980f5005a007441b800d000e000c01d403d85260eb4398403b81c600e608c887e804706a45318022804b00740168039106a1c5c0858103004a0184172809511360a0413288331139009600e883500d600340168003106e020c50b809309ee13f4255849f004a24e415c4039803a02c400e8837007200b401980f5007e003400180e3000e00ec23084490a1211ec0b2812f007a175a01fc899003900f602185d48073003400e8837007100ee2fa853d0c1e18342c38608807300b400180e3020a00ce38b801c805b00c400e4025835a15ea00ec00d000618e401d801d001a001c0018033101e098c11f823d044200b409a83a3007200940b4805c8073203c07c80450bb500b600e8033047a08840068003000e154411f8263101e04d41d1802d004a08e4427816b04e200e2012c7130e2a1fec0124033801a001c001810d144608fc159898f026a0e8c433874a804b0f8c12e87a2803b00340018639000e003400e80030066171a00ec003001a00740038135101e0094301403b807e00ce006800300790076001800d003a18e2017c21b06421854059834e803b00ec019802f0039011e0dc84f6805f001c0068003040e011c2da8829005e186c44180ef10fe13dc12a827501ea133c0bb4047801a081c00385a908420c8c5338007001a000c103802f805e16e200ec007001a00cc2d480030a1e257400e803b075e21fc22480f501f206f40da8471092a16e406189a70d3900ee003800d0066000c01d85a70bce03dc315817d048d00ee0198007001a000c46e803a8087259c2dc403d83da1a0a01dc59703da17d2019c01d001a001c001803b101e169c2f380f7006500ee00e800d000e000c407803c80730f8c40e401d800600740068638803b007402180390006003400380470076176a023c2070006001c006802f008b17441038af70892220c26b848504aa095c2e582d5061e140a01cc20f0dfa25ac01c804500fa0034003800315560e8c27a808f053225843b881bd0f4d01163fa8a5a8087003400180070aa2010c01785da80870034001855109ce130445b803f801a000c00385c6805b03e428a401d801a000c016865f001a000c2f380070b4e007407b846108ee)))) (q (q (ReplayFast.packedGroup 5 0x4a44118012800f001c00f81f300061984018800c800f000c00680090cce007400780290aaa00c43308413000e1fe4017866a800f00c400183f9080a001c3a68824803b00340018009001e1994333882304ae19b416d83850976131c469400d80020072004c8b3108d00060d9800103da000c0f18660800300340008008801b0034010837f001e000c30b800311ba203c2f4402180120c0c006882706fe003c012882303c618cc18f80210c69002609480090252000c30b81eb00250036094800d0026000c4138303119a2b4c01a81290006049401940358662078c19083250ce500ce3db812d025e1e6c3a981f90f5d00b61dd89b880470c0c0004019870a0402000c447001e0e644518831047a0f4c11f80550001005e1c08026801306cc011400580121704002859d040e00b401280bf11e62c3c2d74009805a002400b828709260c0c00c88bb06060a1c18a80c9109201ea00cc02d00c6076a002c00f006600c40048019150e00d41118004803300c42d78205006616ec00c80f511fe16f201aca6f019d00160028a568067005c01480088033002400b800b004e0064014c30909d100662dd80170016009c01885af0e2e006413788611046170a005c3c7001d002600480030b55002601985250052170400485af0016005c05f80d303c20ba4510859c80670094016c827002d00a600485af002e0a1c2d5802903c21672014c0170606002c5104009802e00241818009002e00a417d80248053170429280310b3a00a42de806d0a7500a60048301002d0026018859d002e20c42d581a30846209c223802506fe003c4078009054e2192005c00f0016000c019400b8006005c2de8443004a002c1c985c3005a043449285250b3a085407a85ab034600d40f081bf0b5e01ac014809b127500d624082a71339002e016810d002e1674220880f085e002a019c5ab005a167429280f5042a01b40d181bf090a005c41188270b86009415183ec805b000c2d58031001e14942d7821101ea00642118033005a0eb447f85ba806700c42d780170a4a08442de844312da0092016c0310b5e084440f846109fa0ed424b8499006600b411b83de80670dfc1a9402d806216bc00b80db0a6e170200bc0170062008c2ce402b870a249c2ac851080530c040544017802e171a010c9ad14f2234a008c223004223f43d84001914600a40008011013602a2010c0eb14e2049200fc0030ce1006610e85aa802f000c0f4400b8b5e07842d54005801e014c1fc800506fe110400986710b8e00c40f38682800b001400c80170de20e4c00280190016048c3704019909200a402b885b016d003e00780158006) (ReplayFast.packedGroup 3 0x112427b88dd01f60014242801709ba263433081a3133a06fc15a80890cf100462f68041000a114400c400b802a002c4118026801b0104004c0010009001e31a81e10cfd000600780010062001c0f581e70d06000400683ff0012111c3a688230252000c092822311fa1d3a004c00d087e00042168009000e079c09480030cf2004c33e893f0021004e00381e7001a10b40128001001219e4151837f07fe0fe40e2806b01ba103c33b400d904a0bec0128007000200240f38679000e20941748001119611041bf81e7079a19f433b80290196156a000c0070002079c30e8001000e003440785df005618d2006c00703d6)) (q (ReplayFast.packedGroup 2 0x21cc40f40098012145c00b80110f3a2374009850906fe0ef400a898d03c2107c22c80190a6e19aa00cc015064623c40124017802201042ef879d096a135c2848019004e005c0164019808200542ec882706060ba4012801b0c6500460008011000a210c0074013802e2372008c0150bda0044100861d0032) (q (ReplayFast.packedGroup 1 0x19b2002c009000d0006001800b00121b0433680150002003c0028983104e0fbc0e780248013003c00a841f001200040028041101e07444c683b511fa) (ReplayFast.packedGroup 0 0x3400a80010046002c00480050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17826 : (runProg 6 (evenMask 217) (s17826,get4 s17826 0) p17826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3926 := (m.poolC true [35] [2, 4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h36 h46 h54 h63 h64 h76 h80 h87 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R (R (R u3 Z3926 3) u36 36) u100 100)
  have u29 := (R (R (R (R u3 Z4373 3) u36 36) u93 93) u100 100)
  have u45 := (R (R (R (R u3 Z4481 3) u36 36) u100 100) u109 109)
  have u50 := (R (R (R (R u3 Z4489 3) u36 36) u100 100) u114 114)
  have u53 := (R (R (R (R u3 Z4497 3) u36 36) u100 100) u117 117)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17826 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R u29 Z1470 29) u61 61),(R u121 Z2958 121),(R (R Z5255 u36 36) u100 100)⟩,⟨(R u76 Z481 76),Z1952,Z3563,(R (R Z5595 u36 36) u100 100)⟩,⟨Z892,(R u76 Z2284 76),Z3878,Z6248⟩,⟨Z1197,(R u50 Z2667 50),Z5027,(R Z7285 u11 11)⟩⟩,⟨⟨(R u65 Z71 65),Z1585,(R u63 (R u57 Z3030 57) 63),Z5342⟩,⟨(R u76 Z581 76),Z2083,Z3712,Z5650⟩,⟨(R (R Z966 u67 67) u87 87),(R u63 (R u45 Z2404 45) 63),(R (R (R u3 Z4473 3) u36 36) u100 100),(R Z6448 u19 19)⟩,⟨Z1235,(R (R Z2716 u100 100) u114 114),Z5078,Z7538⟩⟩,⟨⟨(R Z294 u69 69),(R u65 Z1689 65),(R (R Z3119 u92 92) u128 128),Z5368⟩,⟨Z663,Z2183,Z3780,(R (R Z5688 u36 36) u100 100)⟩,⟨Z1012,(R (R Z2503 u80 80) u128 128),Z4939,(R (R Z6714 u4 4) u11 11)⟩,⟨Z1322,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z5131 u36 36) u100 100),Z7726⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z1762 u100 100) u114 114),Z3331,(R (R Z5431 u36 36) u100 100)⟩,⟨(R u65 Z840 65),Z2238,Z3835,(R (R Z5980 u4 4) u19 19)⟩,⟨Z1082,Z2646,Z4982,(R Z6919 u19 19)⟩,⟨(R u28 Z1395 28),(R Z2928 u128 128),Z5198,Z7848⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 (R u29 Z1509 29) 62),(R u121 Z2962 121),Z5275⟩,⟨Z485,Z1974,Z3582,Z5608⟩,⟨Z904,(R u45 Z2313 45),Z3882,(R Z6320 u80 80)⟩,⟨Z1219,Z2673,Z5054,(R Z7320 u19 19)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1606,(R u57 Z3034 57),Z5349⟩,⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R u121 Z2112 121),Z3722,(R (R Z5658 u36 36) u100 100)⟩,⟨Z970,(R (R (R Z2448 u103 103) u109 109) u127 127),Z4914,Z6492⟩,⟨(R u121 Z1265 121),(R (R (R u53 (R Z2741 u49 49) 53) u54 54) u61 61),Z5089,Z7560⟩⟩,⟨⟨(R Z298 u69 69),(R u65 Z1698 65),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),Z5375⟩,⟨(R (R Z702 u80 80) u94 94),Z2188,Z3786,(R (R Z5700 u36 36) u100 100)⟩,⟨(R Z1020 u92 92),(R u121 Z2547 121),Z4943,(R Z6778 u4 4)⟩,⟨(R (R Z1340 u92 92) u94 94),Z2885,Z5145,Z7775⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z1814 u67 67) u100 100) u103 103),Z3375,(R (R Z5445 u36 36) u100 100)⟩,⟨(R u65 Z849 65),Z2242,Z3854,(R Z6000 u4 4)⟩,⟨Z1114,Z2655,(R (R Z4992 u36 36) u100 100),Z6990⟩,⟨(R u28 Z1401 28),(R u57 Z2941 57),(R (R Z5210 u36 36) u100 100),(R u28 Z1401 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u62 Z1516 62),(R u126 (R u121 Z2997 121) 126),Z5305⟩,⟨(R u76 Z525 76),Z2044,Z3593,Z5615⟩,⟨(R Z914 u114 114),(R u126 Z2386 126),(R u3 Z4121 3),(R Z6352 u19 19)⟩,⟨Z1225,Z2684,Z5063,(R Z7442 u80 80)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R u28 Z1617 28),(R u121 Z3058 121),(R (R Z5354 u36 36) u100 100)⟩,⟨Z599,(R u121 Z2125 121),Z3739,(R (R Z5665 u36 36) u100 100)⟩,⟨(R (R Z993 u4 4) u19 19),Z2463,Z4924,Z6580⟩,⟨(R u121 Z1277 121),(R u126 Z2818 126),Z5116,(R Z7601 u19 19)⟩⟩,⟨⟨(R u71 Z363 71),(R u65 Z1704 65),(R u126 Z3205 126),Z5383⟩,⟨(R u71 Z745 71),Z2220,Z3803,Z5772⟩,⟨(R u53 (R u29 Z1032 29) 53),(R (R (R u50 (R Z2581 u49 49) 50) u54 54) u58 58),Z4950,(R (R Z6812 u4 4) u19 19)⟩,⟨Z1379,(R (R Z2904 u54 54) u64 64),Z5155,Z7795⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z1919 u69 69) u103 103) u109 109),Z3458,(R (R Z5452 u36 36) u100 100)⟩,⟨(R u65 Z856 65),Z2254,Z3862,(R Z6024 u4 4)⟩,⟨(R Z1123 u94 94),Z2659,(R (R Z4999 u36 36) u100 100),Z7165⟩,⟨(R u28 Z1409 28),(R u121 Z2950 121),Z5240,(R u28 Z1409 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1553,(R u57 Z3020 57),Z5322⟩,⟨Z538,(R (R Z2077 u100 100) u103 103),Z3620,Z5623⟩,⟨Z947,(R u126 Z2393 126),(R (R (R u3 Z4265 3) u36 36) u100 100),(R Z6416 u19 19)⟩,⟨(R Z1229 u87 87),Z2710,Z5073,(R Z7488 u80 80)⟩⟩,⟨⟨Z290,(R (R (R Z1653 u80 80) u92 92) u94 94),(R u28 Z3081 28),(R (R Z5361 u36 36) u100 100)⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z2159 u46 46) u58 58),Z3763,(R (R Z5673 u36 36) u100 100)⟩,⟨Z1002,(R (R Z2480 u46 46) u64 64),Z4930,Z6694⟩,⟨(R u28 Z1299 28),(R u63 (R u53 Z2827 53) 63),Z5125,(R Z7631 u19 19)⟩⟩,⟨⟨(R u71 Z370 71),Z1743,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5398⟩,⟨(R u71 Z751 71),Z2233,Z3828,Z5850⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z2634 u35 35) u49 49),Z4961,(R Z6855 u4 4)⟩,⟨(R Z1389 u92 92),Z2920,Z5184,Z7813⟩⟩,⟨⟨(R u76 Z477 76),Z1925,Z3531,(R (R Z5588 u36 36) u100 100)⟩,⟨(R u50 Z879 50),(R u76 Z2275 76),Z3874,(R Z6212 u11 11)⟩,⟨(R Z1128 u94 94),Z2663,Z5018,(R (R (R Z7220 u11 11) u19 19) u35 35)⟩,⟨(R u29 Z1450 29),(R u121 Z2954 121),(R (R Z5248 u36 36) u100 100),(R u29 Z1450 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u29 Z1472 29) u61 61),(R u121 Z2959 121),(R (R Z5256 u36 36) u100 100)⟩,⟨(R u76 Z482 76),Z1971,Z3566,(R (R Z5596 u36 36) u100 100)⟩,⟨Z895,(R u76 Z2287 76),Z3879,(R Z6268 u35 35)⟩,⟨(R (R Z1203 u8 8) u23 23),(R u50 Z2668 50),Z5039,(R Z7288 u11 11)⟩⟩,⟨⟨Z87,(R (R (R Z1601 u87 87) u93 93) u127 127),(R u63 (R u57 Z3031 57) 63),Z5343⟩,⟨(R u76 Z587 76),(R u57 Z2086 57),Z3713,(R (R Z5653 u36 36) u100 100)⟩,⟨(R Z967 u67 67),(R u63 Z2407 63),Z4908,Z6460⟩,⟨(R u57 Z1239 57),(R (R Z2718 u100 100) u114 114),Z5079,Z7544⟩⟩,⟨⟨(R Z295 u69 69),(R u65 Z1692 65),(R (R Z3120 u92 92) u128 128),Z5370⟩,⟨(R Z678 u46 46),Z2185,Z3782,(R (R Z5690 u36 36) u100 100)⟩,⟨Z1015,(R (R Z2504 u80 80) u128 128),(R (R Z4940 u36 36) u100 100),(R (R (R Z6749 u4 4) u11 11) u80 80)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z5133 u36 36) u100 100),Z7728⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1764 u100 100) u114 114),Z3335,Z5441⟩,⟨(R u65 Z843 65),Z2239,Z3837,(R Z5984 u4 4)⟩,⟨Z1088,Z2647,Z4986,Z6954⟩,⟨(R u28 Z1396 28),(R Z2929 u128 128),Z5199,Z7852⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u62 (R u29 Z1510 29) 62),(R u121 Z2963 121),Z5278⟩,⟨Z491,Z1975,Z3583,Z5610⟩,⟨Z907,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3883,(R Z6340 u80 80)⟩,⟨Z1221,(R u50 Z2677 50),Z5057,Z7362⟩⟩,⟨⟨Z247,(R u28 Z1607 28),(R u121 Z3046 121),Z5350⟩,⟨(R (R u76 Z596 76) u92 92),(R u121 Z2117 121),Z3733,(R (R Z5660 u36 36) u100 100)⟩,⟨(R u28 Z981 28),(R (R (R Z2451 u103 103) u109 109) u127 127),Z4916,Z6504⟩,⟨(R u121 Z1270 121),(R (R (R u53 (R Z2744 u49 49) 53) u54 54) u61 61),(R (R Z5090 u36 36) u100 100),Z7564⟩⟩,⟨⟨(R u71 Z320 71),(R u65 Z1700 65),(R u126 Z3197 126),Z5377⟩,⟨(R Z703 u94 94),(R Z2210 u35 35),Z3787,(R (R Z5705 u36 36) u100 100)⟩,⟨(R Z1021 u92 92),(R u121 Z2548 121),Z4945,(R Z6804 u4 4)⟩,⟨Z1341,Z2888,Z5146,Z7790⟩⟩,⟨⟨Z440,(R (R Z1817 u67 67) u103 103),Z3378,(R (R Z5447 u36 36) u100 100)⟩,⟨(R u65 Z851 65),Z2243,Z3858,(R Z6008 u4 4)⟩,⟨Z1115,Z2656,(R (R Z4993 u36 36) u100 100),Z7032⟩,⟨(R u28 Z1403 28),(R u57 Z2947 57),Z5219,(R u28 Z1403 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u62 Z1518 62),(R u126 (R u121 Z2998 121) 126),Z5310⟩,⟨(R u76 Z526 76),Z2070,Z3595,Z5618⟩,⟨(R Z915 u114 114),(R u126 Z2388 126),(R (R (R u3 Z4141 3) u36 36) u100 100),Z6394⟩,⟨Z1226,Z2697,Z5064,(R Z7467 u80 80)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R u28 Z1618 28),(R u121 Z3059 121),(R (R Z5356 u36 36) u100 100)⟩,⟨(R u45 (R u29 Z609 29) 45),(R Z2131 u109 109),Z3741,(R (R Z5667 u36 36) u100 100)⟩,⟨Z997,(R (R Z2475 u46 46) u64 64),(R (R Z4925 u36 36) u100 100),Z6596⟩,⟨Z1288,(R (R Z2821 u114 114) u117 117),Z5117,(R Z7607 u19 19)⟩⟩,⟨⟨(R u71 Z364 71),Z1706,(R u126 Z3207 126),Z5385⟩,⟨(R u71 Z746 71),Z2222,Z3806,Z5800⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R u50 (R Z2582 u49 49) 50) u54 54) u58 58),Z4953,(R (R Z6815 u4 4) u19 19)⟩,⟨Z1384,Z2907,Z5158,Z7796⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z3471,Z5474⟩,⟨Z859,Z2269,Z3863,(R (R Z6184 u11 11) u19 19)⟩,⟨(R Z1124 u94 94),Z2660,(R (R Z5000 u36 36) u100 100),Z7170⟩,⟨(R u28 Z1412 28),(R u121 Z2951 121),Z5244,(R u28 Z1412 28)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 (R u29 Z1557 29) 63),(R u57 Z3021 57),Z5325⟩,⟨(R Z545 u67 67),(R (R Z2078 u100 100) u103 103),Z3677,Z5635⟩,⟨Z952,(R u126 Z2394 126),(R (R (R u3 Z4321 3) u36 36) u100 100),(R (R Z6424 u19 19) u35 35)⟩,⟨(R Z1231 u87 87),(R (R Z2713 u100 100) u114 114),Z5075,(R Z7498 u19 19)⟩⟩,⟨⟨Z291,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u28 Z3091 28),Z5363⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R Z2161 u46 46) u58 58),Z3775,(R (R Z5675 u36 36) u100 100)⟩,⟨Z1006,Z2481,Z4932,Z6704⟩,⟨(R u28 Z1300 28),(R u63 Z2830 63),(R (R Z5127 u36 36) u100 100),(R Z7632 u19 19)⟩⟩,⟨⟨(R u65 Z415 65),Z1756,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5400⟩,⟨Z774,Z2235,Z3829,Z5866⟩,⟨Z1076,(R (R Z2635 u19 19) u49 49),(R (R Z4979 u36 36) u100 100),(R Z6879 u4 4)⟩,⟨(R Z1390 u92 92),Z2923,Z5190,Z7816⟩⟩,⟨⟨(R u76 Z478 76),Z1928,Z3534,(R (R Z5589 u36 36) u100 100)⟩,⟨(R u50 Z882 50),(R u76 Z2278 76),Z3875,(R Z6226 u11 11)⟩,⟨Z1182,Z2664,Z5019,(R Z7246 u11 11)⟩,⟨(R u29 Z1459 29),(R u121 Z2955 121),(R (R Z5249 u36 36) u100 100),(R u29 Z1459 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R u29 Z1504 29) 62),(R u121 Z2960 121),Z5266⟩,⟨Z483,Z1972,Z3570,Z5599⟩,⟨Z901,(R Z2289 u100 100),Z3880,Z6272⟩,⟨(R (R Z1205 u8 8) u23 23),(R u50 Z2670 50),Z5040,(R Z7292 u11 11)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1603 u87 87) u93 93) u127 127),(R u57 Z3032 57),Z5345⟩,⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R u57 (R u45 Z2089 45) 57),Z3716,(R (R Z5654 u36 36) u100 100)⟩,⟨(R (R Z968 u67 67) u87 87),(R u63 (R u45 Z2413 45) 63),(R (R Z4909 u36 36) u100 100),(R Z6468 u35 35)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R u53 Z2735 53),Z5081,Z7558⟩⟩,⟨⟨(R Z296 u69 69),(R u65 Z1694 65),(R Z3121 u92 92),Z5371⟩,⟨(R (R Z699 u80 80) u94 94),Z2186,Z3783,(R (R Z5691 u36 36) u100 100)⟩,⟨(R Z1017 u92 92),(R (R Z2505 u80 80) u128 128),Z4941,(R (R (R Z6751 u4 4) u11 11) u19 19)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z5135 u36 36) u100 100),Z7731⟩⟩,⟨⟨(R u65 Z427 65),Z1805,Z3341,(R (R Z5443 u36 36) u100 100)⟩,⟨(R u65 Z845 65),Z2240,Z3839,(R Z5988 u4 4)⟩,⟨(R Z1098 u54 54),Z2649,Z4988,Z6957⟩,⟨(R u28 Z1398 28),(R Z2930 u128 128),Z5201,(R u28 Z1398 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u62 Z1513 62),(R u121 Z2964 121),Z5283⟩,⟨(R u76 Z522 76),Z1976,Z3589,Z5612⟩,⟨(R Z912 u114 114),(R (R (R u45 Z2318 45) u46 46) u61 61),Z3884,(R Z6342 u80 80)⟩,⟨Z1222,(R u50 Z2679 50),Z5060,(R Z7409 u80 80)⟩⟩,⟨⟨Z267,(R u28 Z1611 28),(R u121 Z3047 121),(R (R Z5352 u36 36) u100 100)⟩,⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R u121 Z2119 121),Z3735,(R (R Z5661 u36 36) u100 100)⟩,⟨(R u28 Z985 28),(R (R (R Z2453 u103 103) u109 109) u127 127),Z4919,Z6526⟩,⟨(R u121 Z1271 121),(R u126 Z2812 126),Z5100,Z7566⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R u65 Z1701 65),(R u126 Z3198 126),Z5379⟩,⟨(R (R Z704 u80 80) u94 94),(R Z2212 u11 11),Z3789,Z5754⟩,⟨(R Z1022 u92 92),(R (R Z2556 u114 114) u117 117),Z4947,(R (R Z6806 u4 4) u19 19)⟩,⟨(R (R Z1367 u11 11) u19 19),(R (R Z2899 u54 54) u64 64),Z5148,Z7791⟩⟩,⟨⟨Z459,Z1871,Z3413,(R (R Z5449 u36 36) u100 100)⟩,⟨(R u65 Z853 65),Z2245,Z3859,(R Z6016 u4 4)⟩,⟨Z1118,Z2657,(R (R Z4995 u36 36) u100 100),(R Z7051 u11 11)⟩,⟨(R u28 Z1405 28),(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61),(R (R Z5235 u36 36) u100 100),(R u28 Z1405 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u62 Z1519 62),Z3018,Z5314⟩,⟨(R u76 Z529 76),Z2071,Z3596,Z5620⟩,⟨(R Z916 u114 114),(R u126 Z2390 126),(R u3 Z4181 3),Z6396⟩,⟨Z1227,Z2699,Z5066,(R Z7477 u80 80)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R u28 Z1623 28),(R u121 Z3060 121),(R (R Z5358 u36 36) u100 100)⟩,⟨Z626,Z2145,Z3759,(R (R Z5669 u36 36) u100 100)⟩,⟨Z999,(R (R Z2477 u46 46) u64 64),Z4927,Z6600⟩,⟨(R u28 Z1290 28),Z2825,Z5118,(R Z7624 u19 19)⟩⟩,⟨⟨(R u71 Z366 71),Z1712,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z5387⟩,⟨(R u71 Z748 71),Z2223,Z3826,Z5809⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R u50 (R Z2585 u49 49) 50) u54 54) u58 58),(R (R Z4954 u36 36) u100 100),(R (R Z6816 u4 4) u19 19)⟩,⟨Z1386,Z2911,Z5163,Z7810⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z3489,Z5501⟩,⟨Z864,Z2271,Z3868,(R Z6188 u11 11)⟩,⟨(R Z1126 u94 94),Z2661,Z5014,(R Z7212 u11 11)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R u121 Z2952 121),Z5245,(R u28 (R Z1419 u12 12) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z1560 63),(R u57 Z3022 57),(R (R Z5340 u36 36) u100 100)⟩,⟨(R u76 Z574 76),(R (R Z2079 u100 100) u103 103),Z3708,Z5636⟩,⟨Z958,Z2401,(R (R (R u3 Z4421 3) u36 36) u100 100),(R Z6428 u19 19)⟩,⟨(R Z1232 u87 87),(R Z2714 u114 114),(R (R Z5076 u36 36) u100 100),Z7510⟩⟩,⟨⟨Z292,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z3092 u58 58) u64 64),Z5364⟩,⟨Z652,(R (R Z2162 u46 46) u58 58),Z3776,(R (R Z5677 u36 36) u100 100)⟩,⟨Z1008,Z2491,Z4935,Z6708⟩,⟨(R u28 Z1302 28),(R u63 (R u53 Z2836 53) 63),(R (R Z5128 u36 36) u100 100),Z7641⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z1759 u100 100) u114 114),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5401⟩,⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z2236,Z3830,(R Z5956 u4 4)⟩,⟨Z1077,(R (R (R Z2637 u19 19) u35 35) u49 49),Z4980,(R Z6883 u4 4)⟩,⟨(R Z1391 u92 92),(R Z2925 u128 128),Z5195,(R Z7832 u35 35)⟩⟩,⟨⟨(R u76 Z479 76),Z1937,Z3546,(R (R Z5591 u36 36) u100 100)⟩,⟨(R (R Z885 u2 2) u17 17),Z2280,Z3876,(R Z6232 u11 11)⟩,⟨Z1193,Z2665,Z5024,(R Z7263 u11 11)⟩,⟨(R u29 Z1461 29),(R u121 Z2956 121),(R (R Z5251 u36 36) u100 100),(R u29 Z1461 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u62 (R u29 Z1507 29) 62),(R u121 Z2961 121),Z5274⟩,⟨Z484,Z1973,Z3577,Z5606⟩,⟨Z902,(R u45 Z2310 45),Z3881,Z6292⟩,⟨(R (R Z1207 u8 8) u23 23),Z2671,Z5048,(R Z7307 u19 19)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1605 u87 87) u93 93) u127 127),(R u57 Z3033 57),Z5347⟩,⟨(R (R u76 Z594 76) u80 80),(R u57 (R u45 Z2095 45) 57),Z3719,(R (R Z5656 u36 36) u100 100)⟩,⟨(R (R Z969 u67 67) u87 87),Z2434,Z4912,Z6472⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R u53 (R Z2740 u49 49) 53) u54 54) u61 61),Z5086,Z7559⟩⟩,⟨⟨(R Z297 u69 69),(R u65 Z1695 65),(R (R Z3123 u92 92) u128 128),Z5373⟩,⟨(R (R Z701 u80 80) u94 94),Z2187,Z3784,(R (R Z5699 u36 36) u100 100)⟩,⟨(R Z1018 u92 92),(R (R Z2506 u80 80) u128 128),Z4942,(R (R (R Z6757 u4 4) u11 11) u35 35)⟩,⟨(R Z1339 u94 94),Z2878,(R (R Z5136 u36 36) u100 100),Z7774⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z1813 u67 67) u100 100) u103 103),Z3373,(R (R Z5444 u36 36) u100 100)⟩,⟨(R u65 Z847 65),Z2241,Z3841,(R Z5996 u4 4)⟩,⟨(R Z1102 u54 54),Z2652,Z4989,Z6980⟩,⟨(R u28 Z1399 28),(R u57 Z2940 57),Z5206,(R u28 Z1399 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 Z1515 62),(R u126 (R u121 Z2992 121) 126),Z5296⟩,⟨(R u76 Z523 76),Z2030,Z3591,Z5614⟩,⟨(R Z913 u114 114),(R (R (R u45 Z2320 45) u46 46) u61 61),Z3885,(R Z6344 u80 80)⟩,⟨Z1223,(R u50 Z2681 50),(R (R Z5061 u36 36) u100 100),(R Z7410 u80 80)⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R u28 Z1612 28),(R u121 Z3048 121),(R (R Z5353 u36 36) u100 100)⟩,⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R u121 Z2123 121),Z3738,(R (R Z5663 u36 36) u100 100)⟩,⟨(R u28 Z988 28),Z2454,Z4921,(R Z6576 u35 35)⟩,⟨(R u121 Z1276 121),(R u126 Z2813 126),(R (R Z5115 u36 36) u100 100),(R Z7585 u19 19)⟩⟩,⟨⟨(R u71 Z361 71),(R u65 Z1703 65),(R u126 Z3204 126),Z5380⟩,⟨(R u71 Z742 71),Z2217,Z3801,Z5759⟩,⟨Z1023,(R u50 Z2576 50),Z4949,(R (R Z6809 u4 4) u19 19)⟩,⟨Z1378,(R (R Z2900 u54 54) u64 64),Z5150,Z7792⟩⟩,⟨⟨(R (R (R Z461 u2 2) u9 9) u12 12),(R u53 (R u45 Z1879 45) 53),Z3415,(R (R Z5451 u36 36) u100 100)⟩,⟨(R u65 Z854 65),Z2248,Z3861,(R Z6020 u4 4)⟩,⟨Z1121,Z2658,(R (R Z4997 u36 36) u100 100),(R Z7104 u19 19)⟩,⟨(R u28 Z1407 28),(R u121 Z2949 121),Z5238,(R u28 Z1407 28)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u62 Z1520 62),(R u63 (R u57 Z3019 57) 63),(R (R Z5315 u36 36) u100 100)⟩,⟨Z535,Z2076,Z3615,Z5622⟩,⟨Z945,(R u126 Z2391 126),(R (R (R u3 Z4205 3) u36 36) u100 100),(R Z6404 u19 19)⟩,⟨Z1228,Z2701,Z5071,(R Z7481 u80 80)⟩⟩,⟨⟨Z287,(R Z1630 u64 64),Z3071,(R (R Z5360 u36 36) u100 100)⟩,⟨(R (R Z646 u69 69) u93 93),(R (R Z2157 u46 46) u58 58),Z3762,(R (R Z5670 u36 36) u100 100)⟩,⟨Z1000,(R (R Z2478 u46 46) u64 64),Z4928,Z6616⟩,⟨(R u28 Z1291 28),(R u53 Z2826 53),Z5120,(R Z7630 u19 19)⟩⟩,⟨⟨(R u71 Z367 71),(R u50 Z1729 50),(R u63 Z3229 63),Z5388⟩,⟨(R u71 Z749 71),Z2230,Z3827,Z5845⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R u50 Z2586 50) u54 54) u58 58),Z4959,(R (R Z6817 u4 4) u19 19)⟩,⟨(R Z1388 u92 92),Z2914,Z5176,Z7811⟩⟩,⟨⟨Z472,Z1924,Z3509,(R (R Z5587 u36 36) u100 100)⟩,⟨(R u50 Z877 50),(R u76 Z2272 76),Z3873,(R (R Z6208 u11 11) u35 35)⟩,⟨(R Z1127 u94 94),Z2662,Z5016,(R Z7213 u11 11)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R u121 Z2953 121),(R (R Z5247 u36 36) u100 100),(R u28 (R Z1420 u12 12) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 (R u29 Z1566 29) 63),(R u63 (R u57 Z3029 57) 63),Z5341⟩,⟨(R u76 Z576 76),(R (R Z2081 u100 100) u103 103),Z3710,Z5645⟩,⟨(R (R Z964 u67 67) u87 87),(R u45 Z2402 45),(R u3 Z4425 3),(R Z6440 u19 19)⟩,⟨(R Z1233 u87 87),(R (R Z2715 u100 100) u114 114),Z5077,Z7520⟩⟩,⟨⟨Z293,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z3105,Z5366⟩,⟨Z654,Z2164,Z3778,(R (R Z5678 u36 36) u100 100)⟩,⟨Z1009,(R Z2501 u128 128),Z4937,Z6712⟩,⟨(R Z1313 u58 58),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z5129 u36 36) u100 100),Z7659⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z1761 u100 100) u114 114),Z3326,Z5415⟩,⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z2237,Z3833,(R (R Z5964 u4 4) u11 11)⟩,⟨Z1079,Z2642,Z4981,(R Z6915 u11 11)⟩,⟨(R Z1392 u92 92),(R Z2926 u128 128),(R (R Z5196 u36 36) u100 100),Z7846⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z1945 u46 46) u54 54),Z3550,(R (R Z5593 u36 36) u100 100)⟩,⟨Z891,(R u76 Z2281 76),Z3877,(R Z6244 u19 19)⟩,⟨Z1195,Z2666,Z5026,(R Z7270 u11 11)⟩,⟨(R (R u29 Z1469 29) u61 61),(R u121 Z2957 121),(R (R Z5253 u36 36) u100 100),(R (R u29 Z1469 29) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17826 ok17826)
