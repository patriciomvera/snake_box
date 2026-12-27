import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s21484 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1130507970409906202) (lf 286725) (lf 286725)) (node (lf 11879702695) (lf 8191246189211708604484) (lf 11879702695) (lf 11879702695)) (lf 8120901657) (lf 3359091)) (node (node (lf 1695919) (lf 1130525565817438282) (lf 1695919) (lf 1695919)) (lf 1405189058732654616) (lf 15637979301) (lf 98966515908636)) (node (node (lf 117659959230610) (lf 666609712812425228) (lf 117659959230610) (lf 117659959230610)) (lf 126457663250626) (lf 13577312605488510992464) (lf 136353804124246)) (node (node (lf 11208532131) (lf 882809985133166624) (lf 11208532131) (lf 11208532131)) (lf 16040845519) (lf 3326223) (lf 126457528238156))) (node (node (node (lf 2483134469) (lf 138003608223776) (lf 2483134469) (lf 2483134469)) (node (lf 132503030849709) (lf 8560289158177139441734) (lf 132503030849709) (lf 132503030849709)) (lf 1117015867454554264) (lf 3383707)) (node (node (lf 96766755176584) (lf 666607517010395144) (lf 96766755176584) (lf 96766755176584)) (lf 1564735) (lf 131407277777063) (lf 100067101294636)) (node (node (lf 237595) (lf 7305604284502109274124) (lf 237595) (lf 237595)) (lf 5436383241) (lf 1859795) (lf 9150449846254446313516)) (node (node (lf 11611185285) (lf 7969849213937586257956) (lf 11611185285) (lf 11611185285)) (lf 963886882651390098) (lf 3309873) (lf 136353804124246))) (node (node (node (lf 83572548509828) (lf 1130534359494672422) (lf 83572548509828) (lf 83572548509828)) (lf 12282388643) (lf 6510338135) (lf 7822284261949826400280)) (node (node (lf 86321931657363) (lf 7231916385199915925512) (lf 86321931657363) (lf 86321931657363)) (lf 1581246) (lf 8121032807) (lf 136351522422836)) (node (node (lf 86322065875085) (lf 7010456383720266088468) (lf 86322065875085) (lf 86322065875085)) (lf 13691871426) (lf 16577781943) (lf 8486457135990288580660)) (node (node (lf 385067) (lf 1044928579018293290) (lf 385067) (lf 385067)) (lf 1761367) (lf 3342673) (lf 1130496974085505032))) (node (node (node (lf 112710479093893) (lf 1130531061630828592) (lf 112710479093893) (lf 112710479093893)) (lf 12819292327) (lf 1585320401054597152) (lf 98966515908636)) (node (node (lf 6641530511650192507012) (lf 891787498379329544) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 5704884293) (lf 7315497005) (lf 131954281152576)) (node (node (lf 12819095707) (lf 8781623037976501747732) (lf 12819095707) (lf 12819095707)) (lf 1695823) (lf 3318163) (lf 8265096213702441074752)) (node (node (lf 96768634470564) (lf 7305793463174249873470) (lf 96768634470564) (lf 96768634470564)) (lf 1777753) (lf 3408225) (lf 1130496974353940492)))) (node (node (node (node (lf 1335429) (lf 137999044706330) (lf 1335429) (lf 1335429)) (node (lf 12819226795) (lf 999906875724660804) (lf 12819226795) (lf 12819226795)) (lf 136904298930391) (lf 3424633)) (node (node (lf 2214731789) (lf 138004279394384) (lf 2214731789) (lf 2214731789)) (lf 1414164371881738282) (lf 15168209060) (lf 8265060165114212745244)) (node (node (lf 18143619751945) (lf 6493920523659648335884) (lf 18143619751945) (lf 18143619751945)) (lf 5436399685) (lf 132507124957360) (lf 1835104)) (node (node (lf 11476983971) (lf 1071961172301299744) (lf 11476983971) (lf 11476983971)) (lf 62128917192781) (lf 3211553) (lf 8265105231896812109908))) (node (node (node (lf 11074084997) (lf 1130514568150859812) (lf 11074084997) (lf 11074084997)) (node (lf 132503030833297) (lf 8560262138778398425162) (lf 132503030833297) (lf 132503030833297)) (lf 190221820510282) (lf 100065759117336)) (node (node (lf 12013707411) (lf 882780298318970888) (lf 12013707411) (lf 12013707411)) (lf 105565935550638) (lf 131407143526567) (lf 126455380754476)) (node (node (lf 10604478619) (lf 891789696731185164) (lf 10604478619) (lf 10604478619)) (lf 7047159889) (lf 991349) (lf 116559775957036)) (node (node (lf 1324114368627269666) (lf 882796791798988838) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 119311307530437) (lf 3277113) (lf 136354475212896))) (node (node (node (lf 83572548509828) (lf 1130512369530224682) (lf 83572548509828) (lf 83572548509828)) (lf 93091568025196665124454420) (lf 123710025162911) (lf 112160387203096)) (node (node (lf 117108525670547) (lf 7305766411889671651336) (lf 117108525670547) (lf 117108525670547)) (lf 5033746499) (lf 136905372803303) (lf 116560447045686)) (node (node (lf 120956816408724) (lf 792714901499150356) (lf 120956816408724) (lf 120956816408724)) (lf 44535388921869) (lf 13872496543863466164312) (lf 117659824472116)) (node (node (lf 11544125602) (lf 7231979457584931782704) (lf 11544125602) (lf 11544125602)) (lf 14564384979) (lf 3473749) (lf 1130512367248523272))) (node (node (node (lf 918820095555379332) (lf 1130514569895690302) (lf 918820095555379332) (lf 918820095555379332)) (lf 3691421721) (lf 15101313240) (lf 117658213859356)) (node (node (lf 7822230220957683957892) (lf 8781541966586139164680) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 14295867589) (lf 132507192058063) (lf 123158993305676)) (node (node (lf 53328528793629) (lf 84667764310042) (lf 53328528793629) (lf 53328528793629)) (lf 7449747535) (lf 3178761) (lf 9150548936441364922432)) (node (node (lf 1433647) (lf 8781532989073698357310) (lf 1433647) (lf 1433647)) (lf 6510288983) (lf 3514795) (lf 1130514566540247052)))) (node (node (node (node (lf 1597603) (lf 1130534358689366042) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 8560199086184591867974) (lf 16040583343) (lf 16040583343)) (lf 123709622493337) (lf 3187075)) (node (node (lf 3288473609) (lf 1130531064717836382) (lf 3288473609) (lf 3288473609)) (lf 499757) (lf 61029942616103) (lf 9150539909450900865052)) (node (node (lf 5972959257) (lf 7453151215494289850380) (lf 5972959257) (lf 5972959257)) (lf 5973352519) (lf 13651122103079349665842) (lf 136355548954736)) (node (node (lf 15235113123) (lf 999906875724562464) (lf 15235113123) (lf 15235113123)) (lf 5839167571) (lf 3162407) (lf 9150593983432754987092))) (node (node (node (lf 13221601413) (lf 1130500274633703462) (lf 13221601413) (lf 13221601413)) (node (lf 1080961229026328720) (lf 1044957166320730192) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101305045) (lf 126454038577176)) (node (node (lf 1728659) (lf 7231871349203642138632) (lf 1728659) (lf 1728659)) (lf 1581121) (lf 9076870068535266394310) (lf 100067638165556)) (node (node (lf 18143888236565) (lf 882782498147827724) (lf 18143888236565) (lf 18143888236565)) (lf 12101532535098593296452) (lf 8121147495) (lf 136350985551916)) (node (node (lf 127005875298467) (lf 7010555475006696325162) (lf 127005875298467) (lf 127005875298467)) (lf 121510599237781) (lf 3547567) (lf 138002266234954))) (node (node (node (lf 9887652997286160605188) (lf 1130525563669954602) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 99517749035156) (lf 122609909481630) (lf 8265105198911463276568)) (node (node (lf 117108525703317) (lf 8781505937789120135176) (lf 117108525703317) (lf 117108525703317)) (lf 15235326147) (lf 1630363545496207434) (lf 131953610063926)) (node (node (lf 1302559) (lf 81369229426708) (lf 1302559) (lf 1302559)) (lf 12249124496039062568972) (lf 16712007896) (lf 105565330604086)) (node (node (lf 26941055131661) (lf 7305793455477668479024) (lf 26941055131661) (lf 26941055131661)) (lf 14564384967) (lf 3424599) (lf 1130525561388253192))) (node (node (node (lf 253969) (lf 1130531062570352702) (lf 253969) (lf 253969)) (lf 8120623129) (lf 1892579) (lf 136349911810076)) (node (node (lf 12282224793) (lf 999873890375827464) (lf 12282224793) (lf 12282224793)) (lf 954875284410613892) (lf 131957436039342) (lf 1671244)) (node (node (lf 53330676293657) (lf 891797393983979546) (lf 53330676293657) (lf 53330676293657)) (lf 6375989319) (lf 3178765) (lf 123158187999296)) (node (node (lf 7449485359) (lf 8781541996272953114686) (lf 7449485359) (lf 7449485359)) (lf 5973401625) (lf 3285391) (lf 1130488178797658132)))) (node (node (node (node (lf 1409359877) (lf 138001460477984) (lf 1409359877) (lf 1409359877)) (node (lf 11216124826914795126800) (lf 1071965570347958342) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1008925627905638552) (lf 3416479)) (node (node (lf 5436219409) (lf 630578716770140168) (lf 5436219409) (lf 5436219409)) (lf 4362575901) (lf 61029808136231) (lf 126454307012636)) (node (node (lf 119307280490633) (lf 8559955859918876213260) (lf 119307280490633) (lf 119307280490633)) (lf 5973270537) (lf 2023603) (lf 98967589650476)) (node (node (lf 11611185315) (lf 118753162035232) (lf 11611185315) (lf 11611185315)) (lf 14295916739) (lf 3309863) (lf 9150593984532266614870))) (node (node (node (lf 7231862348606289805445) (lf 1130514568285077542) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 434227) (lf 8781650096957661364312) (lf 434227) (lf 434227)) (lf 14832803997) (lf 7822194189957278826520)) (node (node (lf 46731190542357) (lf 765686708812726280) (lf 46731190542357) (lf 46731190542357)) (lf 35738356162593) (lf 9076870068535266164902) (lf 117659824472116)) (node (node (lf 33537051025421) (lf 972854491232206860) (lf 33537051025421) (lf 33537051025421)) (lf 647243) (lf 16712130791) (lf 105565196386356)) (node (node (lf 126456052375714) (lf 891806190077001770) (lf 126456052375714) (lf 126456052375714)) (lf 990910679573217428) (lf 3375437) (lf 1130488177992351752))) (node (node (node (lf 95117487743109) (lf 1130512369932877872) (lf 95117487743109) (lf 95117487743109)) (lf 34638307680295) (lf 53332287299617) (lf 123155503644696)) (node (node (lf 99516339626117) (lf 7969876220142187741192) (lf 99516339626117) (lf 99516339626117)) (lf 14161633475) (lf 893005) (lf 116561118134336)) (node (node (lf 4228112411) (lf 8191237155624174780436) (lf 4228112411) (lf 4228112411)) (lf 120960038027460) (lf 3187075) (lf 136351656640566)) (node (node (lf 97318390292621) (lf 972874282441506864) (lf 97318390292621) (lf 97318390292621)) (lf 14430134471) (lf 3490139) (lf 1130488178260787212))) (node (node (node (lf 1433745) (lf 138001997496390) (lf 1433745) (lf 1433745)) (lf 8120705049) (lf 15504007331) (lf 9150359765465805717532)) (node (node (lf 14429905043) (lf 8781623031379431981064) (lf 14429905043) (lf 14429905043)) (lf 127007486173379) (lf 62129856913489) (lf 131955623329876)) (node (node (lf 1335331) (lf 855780690384781344) (lf 1335331) (lf 1335331)) (lf 14966972619) (lf 3211535) (lf 116561923440716)) (node (node (lf 4228243495) (lf 8560262132181328658494) (lf 4228243495) (lf 4228243495)) (lf 5973385241) (lf 3408241) (lf 1130493676758532122))))) (node (node (node (node (node (lf 548899) (lf 1130511268944838682) (lf 548899) (lf 548899)) (node (lf 12819243183) (lf 8560181070686570725444) (lf 12819243183) (lf 12819243183)) (lf 123709622509781) (lf 3252619)) (node (node (lf 113261375897744) (lf 1130531063375659082) (lf 113261375897744) (lf 113261375897744)) (lf 4228358171) (lf 15571108036) (lf 8855256896282189807644)) (node (node (lf 117659959279768) (lf 6051198665889813790732) (lf 117659959279768) (lf 117659959279768)) (lf 126458200121538) (lf 13577312604388730732592) (lf 1753174)) (node (node (lf 11476967587) (lf 104458973855776) (lf 11476967587) (lf 11476967587)) (lf 1071978770998051014) (lf 3227925) (lf 9150666036628746534988))) (node (node (node (lf 4630683653) (lf 138004279394336) (lf 4630683653) (lf 4630683653)) (node (lf 132504104607919) (lf 8781695123058330501190) (lf 132504104607919) (lf 132504104607919)) (lf 6376022043) (lf 9150287705672744402968)) (node (node (lf 1812111379) (lf 693629111553441800) (lf 1812111379) (lf 1812111379)) (lf 4362592311) (lf 135805324288199) (lf 105564659515436)) (node (node (lf 253979) (lf 693631313797922828) (lf 253979) (lf 253979)) (lf 7047159877) (lf 1859763) (lf 105564659515436)) (node (node (lf 12148056197) (lf 972867685371740196) (lf 12148056197) (lf 12148056197)) (lf 12544308436063486623812) (lf 3522869) (lf 126458870415456))) (node (node (node (lf 9664798852) (lf 1130500274902138922) (lf 9664798852) (lf 9664798852)) (lf 12282388627) (lf 6510338127) (lf 7896071238244798824472)) (node (node (lf 99516071190675) (lf 7305703361494888349704) (lf 99516071190675) (lf 99516071190675)) (lf 12953567408) (lf 8121098345) (lf 1474612)) (node (node (lf 121506572230797) (lf 7231817312605183361044) (lf 121506572230797) (lf 121506572230797)) (lf 13826089154) (lf 16577650871) (lf 8855392017465150701620)) (node (node (lf 96218878664867) (lf 8191327239711350259754) (lf 96218878664867) (lf 96218878664867)) (lf 103367511432038939215151174) (lf 3375445) (lf 1130500272620437512))) (node (node (node (lf 112711552835717) (lf 1130534360165761072) (lf 112711552835717) (lf 112711552835717)) (lf 16577454263) (lf 123710025212121) (lf 100066027552796)) (node (node (lf 7822122132367603810436) (lf 7969885227341442498568) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 117111747289283) (lf 1957999) (lf 136352327729216)) (node (node (lf 1564831) (lf 855768595756744730) (lf 1564831) (lf 1564831)) (lf 5436465227) (lf 3350935) (lf 8486457142587358347328)) (node (node (lf 96768634470540) (lf 882809985938522174) (lf 96768634470540) (lf 96768634470540)) (lf 5973401685) (lf 3440993) (lf 1130500272888872972)))) (node (node (node (node (lf 1597573) (lf 1130522264061280282) (lf 1597573) (lf 1597573)) (node (lf 16040452267) (lf 1044942872669454404) (lf 16040452267) (lf 16040452267)) (lf 123709622509721) (lf 3449251)) (node (node (lf 3288473613) (lf 138004682096720) (lf 3288473613) (lf 3288473613)) (lf 1414163271698956314) (lf 15570862244) (lf 8486421093999130017820)) (node (node (lf 2214797333) (lf 7010429357724455305228) (lf 2214797333) (lf 2214797333)) (lf 5973270597) (lf 16175186096) (lf 131956831289446)) (node (node (lf 12013854883) (lf 891820483057057824) (lf 12013854883) (lf 12013854883)) (lf 7584096337) (lf 3244321) (lf 9150548947436481200212))) (node (node (node (lf 13221568645) (lf 1130525563267301412) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607889) (lf 999917870841004112) (lf 132504104607889) (lf 132504104607889)) (lf 190221820510234) (lf 116558433779736)) (node (node (lf 14161191059) (lf 891787497707929608) (lf 14161191059) (lf 14161191059)) (lf 105565935550622) (lf 135805726941383) (lf 131952938975276)) (node (node (lf 10470252690) (lf 76971182915596) (lf 10470252690) (lf 10470252690)) (lf 5973352457) (lf 958549) (lf 123156845821996)) (node (node (lf 1324114369164197927) (lf 891803991053746214) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 121510330785989) (lf 3309881) (lf 131956831289446))) (node (node (node (lf 1155085) (lf 1130514568553513002) (lf 1155085) (lf 1155085)) (lf 99517816152213) (lf 123160269340878) (lf 7896161310237346398232)) (node (node (lf 117110136283283) (lf 855758701360300040) (lf 117110136283283) (lf 117110136283283)) (lf 13356277955) (lf 16712081641) (lf 117659958689846)) (node (node (lf 120956816408716) (lf 855765297221861396) (lf 120956816408716) (lf 120956816408716)) (lf 44535388872717) (lf 16712122600) (lf 123157382692916)) (node (node (lf 11678343330) (lf 855780691592855600) (lf 11678343330) (lf 11678343330)) (lf 122610110881991) (lf 3490133) (lf 1130514566271811592))) (node (node (node (lf 918828891648401540) (lf 138001460625470) (lf 918828891648401540) (lf 918828891648401540)) (lf 8120623157) (lf 15101296856) (lf 123155772080156)) (node (node (lf 7822230220957885309060) (lf 909801896888844296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 117111747289221) (lf 132507192058031) (lf 126457528238156)) (node (node (lf 35736342732825) (lf 7969759136447480545306) (lf 35736342732825) (lf 35736342732825)) (lf 5302214727) (lf 3227913) (lf 117660629778496)) (node (node (lf 3288719403) (lf 891817185193279550) (lf 3288719403) (lf 3288719403)) (lf 66526963769431) (lf 3359079) (lf 137998105182220)))) (node (node (node (node (lf 106663500726404) (lf 137999849668640) (lf 106663500726404) (lf 106663500726404)) (node (lf 1450033) (lf 972886377069412422) (lf 1450033) (lf 1450033)) (lf 136903762026649) (lf 3219847)) (node (node (lf 5435957257) (lf 1130534363252768862) (lf 5435957257) (lf 5435957257)) (lf 499741) (lf 57731273252903) (lf 116558702215196)) (node (node (lf 10268876937) (lf 666609716033650700) (lf 10268876937) (lf 10268876937)) (lf 7047094343) (lf 2056439) (lf 1966192)) (node (node (lf 8338730055520019054755) (lf 108857020432416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 696403) (lf 3211559) (lf 123159530176596))) (node (node (node (lf 11074183301) (lf 1130507971215212582) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564880016) (lf 1071978764487606352) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15101305037) (lf 131951596797976)) (node (node (lf 12013756563) (lf 7305658325498614562824) (lf 12013756563) (lf 12013756563)) (lf 35738356260913) (lf 9076870068535266394278) (lf 105565196386356)) (node (node (lf 18143888236557) (lf 8560172032700990390284) (lf 18143888236557) (lf 18143888236557)) (lf 1663051) (lf 8121147479) (lf 8855256909476329340980)) (node (node (lf 127005875364007) (lf 7969849217236121141290) (lf 127005875364007) (lf 127005875364007)) (lf 119311307415701) (lf 3227975) (lf 138003608412254))) (node (node (node (lf 9887797112474236461060) (lf 1130531061228175402) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12148048020) (lf 1843297) (lf 9150548914451132366872)) (node (node (lf 99516071190661) (lf 7305793433487435923464) (lf 99516071190661) (lf 99516071190661)) (lf 13624729795) (lf 1630363545496207402) (lf 136351656640566)) (node (node (lf 2214846491) (lf 972858889278324756) (lf 2214846491) (lf 2214846491)) (lf 12249124497688531337228) (lf 208914994790460) (lf 112162400469046)) (node (node (lf 59926672416805) (lf 882802289357127728) (lf 59926672416805) (lf 59926672416805)) (lf 16577667287) (lf 3359067) (lf 1130531058946473992))) (node (node (node (lf 385055) (lf 1130534361105285182) (lf 385055) (lf 385055)) (lf 4362510361) (lf 1859779) (lf 1277980)) (node (node (lf 14429708441) (lf 1044909887320621064) (lf 14429708441) (lf 14429708441)) (lf 1630279) (lf 1080995317645164718) (lf 117661971955796)) (node (node (lf 87045020344130017658339344) (lf 7969885237237047148570) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 7449731143) (lf 3195149) (lf 126456722931776)) (node (node (lf 3154468903) (lf 7969903271426765963326) (lf 3154468903) (lf 3154468903)) (lf 66526426882073) (lf 3309935) (lf 137998641659924)))) (node (node (node (node (lf 2483101701) (lf 138001997414432) (lf 2483101701) (lf 2483101701)) (node (lf 91882494649641645491191824) (lf 8191327255104513048646) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 9150593986187843240088) (lf 3441021)) (node (node (lf 9731940489) (lf 5682263782215928414216) (lf 9731940489) (lf 9731940489)) (lf 4094074925) (lf 108203214782563847118798918) (lf 131951865233436)) (node (node (lf 118757524668552) (lf 8781316788803793485836) (lf 118757524668552) (lf 118757524668552)) (lf 7047012361) (lf 2056419) (lf 8855256905078282829868)) (node (node (lf 12148056227) (lf 127550328799264) (lf 12148056227) (lf 12148056227)) (lf 14295916691) (lf 3457325) (lf 123159664394326))) (node (node (node (lf 1188963496839159812) (lf 137999850012710) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12282405043) (lf 8781695132953935151192) (lf 12282405043) (lf 12282405043)) (lf 14832738461) (lf 9150395792063801491480)) (node (node (lf 46732801155093) (lf 7969759126551875895304) (lf 46732801155093) (lf 46732801155093)) (lf 4362477601) (lf 9076870067985174806694) (lf 123157382692916)) (node (node (lf 18143888187405) (lf 1044912086343876620) (lf 18143888187405) (lf 18143888187405)) (lf 113813212455107) (lf 16712130775) (lf 112162266251316)) (node (node (lf 126456052433063) (lf 7969885246033140170794) (lf 126456052433063) (lf 126456052433063)) (lf 972894631594852500) (lf 3440973) (lf 137997836353544))) (node (node (node (lf 112710479126669) (lf 1130514568956166192) (lf 112710479126669) (lf 112710479126669)) (lf 105015642841255) (lf 1585320401457315920) (lf 126454038577176)) (node (node (lf 117108525670533) (lf 8191237149027105013768) (lf 117108525670533) (lf 117108525670533)) (lf 15235375299) (lf 892973) (lf 117660629778496)) (node (node (lf 6375596059) (lf 7969885233938512265236) (lf 6375596059) (lf 6375596059)) (lf 112713499443340) (lf 3195139) (lf 8265060184905422045248)) (node (node (lf 95119232770189) (lf 8560262124484747264048) (lf 95119232770189) (lf 95119232770189)) (lf 135804653068487) (lf 3277151) (lf 137998104789004))) (node (node (node (lf 1695889) (lf 1130525565549002822) (lf 1695889) (lf 1695889)) (lf 1405158271735988248) (lf 15638225093) (lf 7084360458003596869660)) (node (node (lf 14429905055) (lf 8560289124092278980616) (lf 14429905055) (lf 14429905055)) (lf 127008023044291) (lf 62129856913457) (lf 136353669906516)) (node (node (lf 2617548835) (lf 96762392346656) (lf 2617548835) (lf 2617548835)) (lf 16040714443) (lf 3244303) (lf 117661435084876)) (node (node (lf 7449468967) (lf 8781623061066245931070) (lf 7449468967) (lf 7449468967)) (lf 66526426865689) (lf 3457393) (lf 1130494776270176282))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1130512368456482842) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040468655) (lf 8781541999571487998020) (lf 16040468655) (lf 16040468655)) (lf 136903762043093) (lf 3375481)) (node (node (lf 1187857) (lf 1130534361910591562) (lf 1187857) (lf 1187857)) (lf 4228276251) (lf 15571108004) (lf 9150449837458353291292)) (node (node (lf 117659959279762) (lf 6124985642184786214924) (lf 117659959279762) (lf 117659959279762)) (lf 126458200178887) (lf 132507192074417) (lf 131956428636256)) (node (node (lf 12013838499) (lf 972881979022753824) (lf 12013838499) (lf 12013838499)) (lf 6510223437) (lf 3490077) (lf 131955086458956))) (node (node (node (lf 9463472261) (lf 138004682096672) (lf 9463472261) (lf 9463472261)) (node (lf 106114751766673) (lf 972888576092667978) (lf 106114751766673) (lf 106114751766673)) (lf 6375956507) (lf 85772107743256)) (node (node (lf 1220755) (lf 693629114774667272) (lf 1220755) (lf 1220755)) (lf 106115691372719) (lf 128108608413863) (lf 117659287601196)) (node (node (lf 221203) (lf 855760899175350284) (lf 221203) (lf 221203)) (lf 5973254153) (lf 1728691) (lf 8855355984270085161004)) (node (node (lf 810742502000967812) (lf 7969849215037097885734) (lf 810742502000967812) (lf 810742502000967812)) (lf 12544308436063486623764) (lf 3178809) (lf 9150666047623862812768))) (node (node (node (lf 10201669764) (lf 1130507971483648042) (lf 10201669764) (lf 10201669764)) (lf 1482805) (lf 12913153249393488019486) (lf 9150449835259330035736)) (node (node (lf 117108257235091) (lf 792708306576998408) (lf 117108257235091) (lf 117108257235091)) (lf 1581232) (lf 16175145191) (lf 105565330604086)) (node (node (lf 121506572181645) (lf 7305604288900155785236) (lf 121506572181645) (lf 121506572181645)) (lf 1679437) (lf 2039929) (lf 9150539922645040398388)) (node (node (lf 95669055742114) (lf 8560262121186212380714) (lf 95669055742114) (lf 95669055742114)) (lf 12618104419557713788998) (lf 3391829) (lf 1130507969201946632))) (node (node (node (lf 112711552966797) (lf 1130511271360757822) (lf 112711552966797) (lf 112711552966797)) (lf 1107989974220161190) (lf 123709958095064) (lf 105563585773596)) (node (node (lf 7822230220957885309074) (lf 8191246156226359771144) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 13758931139) (lf 7584211047) (lf 1572928)) (node (node (lf 1826975) (lf 882790193923620890) (lf 1826975) (lf 1826975)) (lf 5436465223) (lf 3482023) (lf 9150539929242110165056)) (node (node (lf 95119165653132) (lf 7969876249829001691198) (lf 95119165653132) (lf 95119165653132)) (lf 66526426882133) (lf 3473761) (lf 1130507969470382092)))) (node (node (node (node (lf 1335443) (lf 1130525562596212762) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 8191327254005001420868) (lf 12819226791) (lf 12819226791)) (lf 136903762043033) (lf 3473785)) (node (node (lf 5435957261) (lf 1130525566756962392) (lf 5435957261) (lf 5435957261)) (lf 532541) (lf 1892455) (lf 112160655638556)) (node (node (lf 1677893641) (lf 7231790286609372577804) (lf 1677893641) (lf 1677893641)) (lf 7047012421) (lf 16175136944) (lf 136354877866086)) (node (node (lf 15235080355) (lf 107757508788256) (lf 15235080355) (lf 15235080355)) (lf 101553901350691461298487312) (lf 3277089) (lf 117661971955796))) (node (node (node (lf 10000375941) (lf 1130534359360454692) (lf 10000375941) (lf 10000375941)) (node (lf 864788446912544912) (lf 1044953867785797712) (lf 864788446912544912) (lf 864788446912544912)) (lf 190221820444698) (lf 117657945423896)) (node (node (lf 1269907) (lf 74772159660040) (lf 1269907) (lf 1269907)) (lf 105565935485086) (lf 135805726941351) (lf 136350985551916)) (node (node (lf 10604470418) (lf 7969786150348663422988) (lf 10604470418) (lf 10604470418)) (lf 7047094281) (lf 958517) (lf 9150666019036560490540)) (node (node (lf 10847144912193109418018) (lf 8191327237512327004198) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 117112149942421) (lf 3359035) (lf 136354877866086))) (node (node (node (lf 42333143965709) (lf 138000118448170) (lf 42333143965709) (lf 42333143965709)) (lf 12148162724) (lf 123160269340830) (lf 9150539907251877609496)) (node (node (lf 86321931657349) (lf 7969849198544423469064) (lf 86321931657349) (lf 86321931657349)) (lf 13624713411) (lf 136355549880550) (lf 123157516910646)) (node (node (lf 990878240020267148) (lf 882786895388737556) (lf 990878240020267148) (lf 990878240020267148)) (lf 12249124497688531386436) (lf 16712122584) (lf 131953475846196)) (node (node (lf 1417261) (lf 7969849220534656024624) (lf 1417261) (lf 1417261)) (lf 14967054551) (lf 3539285) (lf 137997836746760))) (node (node (node (lf 918828892453732493) (lf 1130522266477199422) (lf 918828892453732493) (lf 918828892453732493)) (lf 4362526745) (lf 1859683) (lf 126454307012636)) (node (node (lf 12282175635) (lf 8560199052099731406856) (lf 12282175635) (lf 12282175635)) (lf 13758931077) (lf 131957436235982) (lf 131955086458956)) (node (node (lf 53328528777241) (lf 7969849208440028119066) (lf 53328528777241) (lf 53328528777241)) (lf 6375989323) (lf 3260681) (lf 8855446067257749012544)) (node (node (lf 3288719399) (lf 7969885257028256448574) (lf 3288719399) (lf 3288719399)) (lf 53332287348761) (lf 3457387) (lf 1130525561656688652)))) (node (node (node (node (lf 1089541) (lf 138000118136864) (lf 1089541) (lf 1089541)) (node (lf 62126769446957) (lf 999907975236288582) (lf 62126769446957) (lf 62126769446957)) (lf 136904298930329) (lf 3375485)) (node (node (lf 3288604689) (lf 5460866824533992112136) (lf 3288604689) (lf 3288604689)) (lf 4362575925) (lf 61029808365607) (lf 117658213859356)) (node (node (lf 14563877013) (lf 7969660049559096819724) (lf 14563877013) (lf 14563877013)) (lf 5436399625) (lf 2023651) (lf 2031736)) (node (node (lf 1351717) (lf 972886377069330464) (lf 1351717) (lf 1351717)) (lf 712787) (lf 3227943) (lf 131955623329876))) (node (node (node (lf 13221666949) (lf 1130511269750145062) (lf 13221666949) (lf 13221666949)) (node (lf 1080969475564863632) (lf 1071984262045827152) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 15101304989) (lf 136349643374616)) (node (node (lf 1220629) (lf 747672310303211528) (lf 1220629) (lf 1220629)) (lf 4362592305) (lf 8781695141208057757862) (lf 112162266251316)) (node (node (lf 33537319477275) (lf 891789697402585100) (lf 33537319477275) (lf 33537319477275)) (lf 5167996995) (lf 8121147447) (lf 100067638165556)) (node (node (lf 100067236438178) (lf 7453367404769078444074) (lf 100067236438178) (lf 100067236438178)) (lf 121510330671253) (lf 3293511) (lf 1130480481410842632))) (node (node (node (lf 9887797121270329483268) (lf 1130534359763107882) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1499191) (lf 53332690018385) (lf 117657945423896)) (node (node (lf 117108257235077) (lf 7453367386077380771848) (lf 117108257235077) (lf 117108257235077)) (lf 14161600707) (lf 1630362445313294378) (lf 1490998)) (node (node (lf 4228128799) (lf 7969759133148945661972) (lf 4228128799) (lf 4228128799)) (lf 112713566560397) (lf 2056413) (lf 117659958689846)) (node (node (lf 90673421238059478307651620) (lf 891809488611885104) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 122609976631495) (lf 3391835) (lf 1130534357481406472))) (node (node (node (lf 1216014783430770704) (lf 1130534361507938372) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8120705077) (lf 1859747) (lf 7084324429206577840156)) (node (node (lf 14429905049) (lf 1071931485487497224) (lf 14429905049) (lf 14429905049)) (lf 6912925767) (lf 131407076245678) (lf 123159530176596)) (node (node (lf 87046201075363972919820304) (lf 8191327230915257237530) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7449862223) (lf 3244301) (lf 131954281152576)) (node (node (lf 4228243499) (lf 972881979022901310) (lf 4228243499) (lf 4228243499)) (lf 6510288981) (lf 3342703) (lf 1130534358286712852)))) (node (node (node (node (lf 4630585349) (lf 138002265882656) (lf 4630585349) (lf 4630585349)) (node (lf 11216124835161333678096) (lf 8560262136579375169606) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1117012018962530456) (lf 3473789)) (node (node (lf 11879456909) (lf 666607513789169672) (lf 11879456909) (lf 11879456909)) (lf 4094074909) (lf 128108608643239) (lf 136349911810076)) (node (node (lf 1269787) (lf 7010456379322219577356) (lf 1269787) (lf 1269787)) (lf 5973352517) (lf 2056403) (lf 7822284272944942678060)) (node (node (lf 99517413499013) (lf 1044953867785797664) (lf 99517413499013) (lf 99517413499013)) (lf 14430134467) (lf 3178801) (lf 126458199326806))) (node (node (node (lf 84122371432581) (lf 1130525563401519142) (lf 84122371432581) (lf 84122371432581)) (lf 12148170915) (lf 1008927826794610844) (lf 98966247473176)) (node (node (lf 46732801187861) (lf 8560054936911655288840) (lf 46732801187861) (lf 46732801187861)) (lf 12953567408) (lf 1908841) (lf 126455917625396)) (node (node (lf 33537319477261) (lf 8560262104693537964044) (lf 33537319477261) (lf 33537319477261)) (lf 113263389532354) (lf 16712130743) (lf 7896161325630509187124)) (node (node (lf 1035927981531652258) (lf 8560181056392919564330) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 990909030104334484) (lf 3457357) (lf 1130493675550572552))) (node (node (node (lf 112711552868493) (lf 138000521101360) (lf 112711552868493) (lf 112711552868493)) (lf 12819292339) (lf 1585320401457315872) (lf 136349643374616)) (node (node (lf 117110136348821) (lf 8560172030501967134728) (lf 117110136348821) (lf 117110136348821)) (lf 8338874188302428700867) (lf 7584194637) (lf 123158187999296)) (node (node (lf 6375858207) (lf 972858889278717972) (lf 6375858207) (lf 6375858207)) (lf 120960038027404) (lf 3219847) (lf 112163071557696)) (node (node (lf 97318390243469) (lf 8781623053369664536624) (lf 97318390243469) (lf 97318390243469)) (lf 14967038151) (lf 3318163) (lf 1130493675819008012))) (node (node (node (lf 1433759) (lf 1130534361642156102) (lf 1433759) (lf 1433759)) (lf 11511308769138041061400) (lf 15638225061) (lf 8855247889082935050268)) (node (node (lf 100066162573458) (lf 8781695088973470040072) (lf 100066162573458) (lf 100066162573458)) (lf 127008023109831) (lf 62129856716849) (lf 1736788)) (node (node (lf 2885984291) (lf 972874282441244704) (lf 2885984291) (lf 2885984291)) (lf 14966972615) (lf 3260687) (lf 9150593979034708475980)) (node (node (lf 7449600047) (lf 891820483728162884) (lf 7449600047) (lf 7449600047)) (lf 8120967257) (lf 3482023) (lf 1130496975293464602))))) (node (node (node (node (node (lf 1204357) (lf 1130514567479771162) (lf 1204357) (lf 1204357)) (node (lf 11745452199) (lf 972885277557784644) (lf 11745452199) (lf 11745452199)) (lf 119311441764505) (lf 3408249)) (node (node (lf 1140957193) (lf 138003608223824) (lf 1140957193) (lf 1140957193)) (lf 4228210715) (lf 127558517031076) (lf 105563585773596)) (node (node (lf 1253401) (lf 6272559594774731063308) (lf 1253401) (lf 1253401)) (lf 1035945575865442498) (lf 16175186152) (lf 136354475212896)) (node (node (lf 15235063971) (lf 999903577189629984) (lf 15235063971) (lf 15235063971)) (lf 7583965261) (lf 3178785) (lf 136353133035596))) (node (node (node (lf 10000343173) (lf 1130512369127571492) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607917) (lf 1044946171204337738) (lf 132504104607917) (lf 132504104607917)) (lf 5570650139) (lf 98966247473176)) (node (node (lf 10403094675) (lf 855758700152094728) (lf 10403094675) (lf 10403094675)) (lf 106115691372703) (lf 131407143526599) (lf 123156845821996)) (node (node (lf 86871888846994) (lf 882782497342226444) (lf 86871888846994) (lf 86871888846994)) (lf 7046995977) (lf 1126035161941164210) (lf 112161729380396)) (node (node (lf 1324087980348203042) (lf 7305793449980110340134) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 12544308436063486509076) (lf 3227961) (lf 131956428636256))) (node (node (node (lf 10201727113) (lf 1130511270018580522) (lf 10201727113) (lf 10201727113)) (lf 3557072917) (lf 123710025162959) (lf 105563317338136)) (node (node (lf 99516339626131) (lf 7231979435594699227144) (lf 99516339626131) (lf 99516339626131)) (lf 1597507) (lf 16712016103) (lf 112162400469046)) (node (node (lf 86321998758028) (lf 693635711844433940) (lf 86321998758028) (lf 86321998758028)) (lf 44535388921925) (lf 8121032793) (lf 116560312827956)) (node (node (lf 11678351531) (lf 8781623050071129653290) (lf 11678351531) (lf 11678351531)) (lf 119311441748167) (lf 3424597) (lf 1130511267736879112))) (node (node (node (lf 774704907479523460) (lf 1130512370872401982) (lf 774704907479523460) (lf 774704907479523460)) (lf 4362526773) (lf 15101313244) (lf 112160655638556)) (node (node (lf 7822230218758660702340) (lf 8560181037701221892104) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 14295802051) (lf 13503521126143398363182) (lf 117661435084876)) (node (node (lf 14966841503) (lf 891797393312579610) (lf 14966841503) (lf 14966841503)) (lf 6376005711) (lf 3514795) (lf 116561118134336)) (node (node (lf 96768634421388) (lf 8191237178713918963774) (lf 96768634421388) (lf 96768634421388)) (lf 48934106603545) (lf 3490145) (lf 1130512367516958732)))) (node (node (node (node (lf 1597587) (lf 1130531060154433562) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 8560262135479863541828) (lf 16040452263) (lf 16040452263)) (lf 136904298930389) (lf 3506553)) (node (node (lf 2214731785) (lf 1130534362850115672) (lf 2214731785) (lf 2214731785)) (lf 499765) (lf 61029942616135) (lf 8486457122796149047324)) (node (node (lf 2214797321) (lf 7305577262904345001996) (lf 2214797321) (lf 2214797321)) (lf 4765294601) (lf 974931) (lf 1884262)) (node (node (lf 12013887651) (lf 972885277557686304) (lf 12013887651) (lf 12013887651)) (lf 1728595) (lf 3309861) (lf 8486511196778003169364))) (node (node (node (lf 11074117765) (lf 1130496976098770982) (lf 11074117765) (lf 11074117765)) (node (lf 1080969475564880044) (lf 1071975465952673872) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 190221015138330) (lf 123155503644696)) (node (node (lf 1466515) (lf 1044909887320227848) (lf 1466515) (lf 1466515)) (lf 105015575691422) (lf 131407143297191) (lf 1409068)) (node (node (lf 1286173) (lf 7969849200743446724620) (lf 1286173) (lf 1286173)) (lf 7047159817) (lf 2023543) (lf 131952938975276)) (node (node (lf 100617059360931) (lf 8560262118987189125158) (lf 100617059360931) (lf 100617059360931)) (lf 121510599237829) (lf 3350935) (lf 136355548954736))) (node (node (node (lf 42334217805837) (lf 1130522265135022122) (lf 42334217805837) (lf 42334217805837)) (lf 12148162708) (lf 123160269275294) (lf 116558433779736)) (node (node (lf 99516339658901) (lf 8560145008904202862600) (lf 99516339658901) (lf 99516339658901)) (lf 14161584323) (lf 7449698347) (lf 126456051843126)) (node (node (lf 120956816359564) (lf 891794094777696276) (lf 120956816359564) (lf 120956816359564)) (lf 12249124497688531386380) (lf 136905708339416) (lf 136351522422836)) (node (node (lf 26941055131685) (lf 8191210149419573297200) (lf 26941055131685) (lf 26941055131685)) (lf 135804250415303) (lf 3359063) (lf 1130522262853320712))) (node (node (node (lf 918828892453707908) (lf 1130525565012131902) (lf 918828892453707908) (lf 918828892453707908)) (lf 8120705079) (lf 843875) (lf 131951865233436)) (node (node (lf 14429659283) (lf 972852292208951304) (lf 14429659283) (lf 14429659283)) (lf 14295801989) (lf 131957436235950) (lf 136353133035596)) (node (node (lf 53330676293661) (lf 882790194729222170) (lf 53330676293661) (lf 53330676293661)) (lf 7449731147) (lf 3293449) (lf 9150593972437638709312)) (node (node (lf 4228259887) (lf 8560181067388035842110) (lf 4228259887) (lf 4228259887)) (lf 8120901719) (lf 3260783) (lf 1130534357749841932)))) (node (node (node (node (lf 872488965) (lf 138000520839200) (lf 872488965) (lf 872488965)) (node (lf 11215908654132681342992) (lf 1044943972181082182) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1117015867454570708) (lf 3391869)) (node (node (lf 5436088337) (lf 5682227753418909384712) (lf 5436088337) (lf 5436088337)) (lf 4362575917) (lf 65428391780391) (lf 123155772080156)) (node (node (lf 14563877001) (lf 8191020978444014092300) (lf 14563877001) (lf 14563877001)) (lf 7047159879) (lf 2023635) (lf 8855247897879028072492)) (node (node (lf 10773132750418740527108) (lf 1044943972181000224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14430150867) (lf 3260711) (lf 136353669906516))) (node (node (node (lf 13221798021) (lf 1130512369261789222) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 8560289168072744091736) (lf 3691421747) (lf 3691421747)) (lf 14832804045) (lf 1245208)) (node (node (lf 29139004497941) (lf 7231889363602151653384) (lf 29139004497941) (lf 29139004497941)) (lf 4362592289) (lf 9076843046387410583718) (lf 116560312827956)) (node (node (lf 15944730714125) (lf 7969885229540465754124) (lf 15944730714125) (lf 15944730714125)) (lf 630859) (lf 7986798679) (lf 7822284277342989189172)) (node (node (lf 126455515504802) (lf 882798990822244394) (lf 126455515504802) (lf 126455515504802)) (lf 990910679573217476) (lf 3408201) (lf 1130484879457419272))) (node (node (node (lf 9887797121271134814221) (lf 1130507971886301232) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228309031) (lf 53332689952801) (lf 9150593950447406153752)) (node (node (lf 117110136316053) (lf 882780299124572168) (lf 117110136316053) (lf 117110136316053)) (lf 15235342531) (lf 925805) (lf 112163071557696)) (node (node (lf 6375612447) (lf 7969786154746709934100) (lf 6375612447) (lf 6375612447)) (lf 121509793800333) (lf 2048220) (lf 126456051843126)) (node (node (lf 97318390292645) (lf 7969885249331675054128) (lf 97318390292645) (lf 97318390292645)) (lf 14967038163) (lf 3440987) (lf 1130484879725854732))) (node (node (node (lf 1302673) (lf 1130514570432561222) (lf 1302673) (lf 1302673)) (lf 8120606745) (lf 15504007363) (lf 8855211860285916020764)) (node (node (lf 12282224787) (lf 8560262102494514708488) (lf 12282224787) (lf 12282224787)) (lf 12027736550504854511682) (lf 1974385) (lf 126458065109076)) (node (node (lf 87046201075363972919787536) (lf 972870983906312224) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 13893198023) (lf 3162383) (lf 136352327729216)) (node (node (lf 7449468971) (lf 1044939574134571070) (lf 7449468971) (lf 7449468971)) (lf 8120901717) (lf 3375473) (lf 137999044313114)))) (node (node (node (node (lf 1409392645) (lf 16844980256) (lf 1409392645) (lf 1409392645)) (node (lf 106114751783085) (lf 8781623065464292442182) (lf 106114751783085) (lf 106114751783085)) (lf 1117015867454570648) (lf 3506557)) (node (node (lf 11879456905) (lf 7010429355525432049672) (lf 11879456905) (lf 11879456905)) (lf 4094009373) (lf 131407277777095) (lf 98967589650476)) (node (node (lf 1946378259) (lf 7231817308207136849932) (lf 1946378259) (lf 1946378259)) (lf 7047094341) (lf 2056371) (lf 8855301941074556616748)) (node (node (lf 12148121765) (lf 1071975465952673824) (lf 12148121765) (lf 12148121765)) (lf 14430134419) (lf 3244337) (lf 131955757547606))) (node (node (node (lf 83572548509828) (lf 1130531060959739942) (lf 83572548509828) (lf 83572548509828)) (lf 12148170899) (lf 1826911) (lf 100065759117336)) (node (node (lf 83417800140907063963435012) (lf 7010555456314998652936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953567408) (lf 7584161895) (lf 131953475846196)) (node (node (lf 10478020867438799962132) (lf 8781623033578455236620) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 13826097355) (lf 16577781975) (lf 8265096207105371308084)) (node (node (lf 368683) (lf 972870983906623530) (lf 368683) (lf 368683)) (lf 990910679573102740) (lf 3178833) (lf 1130494775062216712))) (node (node (node (lf 95118293049477) (lf 1130525564072607792) (lf 95118293049477) (lf 95118293049477)) (lf 12282388647) (lf 12986944728738332016672) (lf 94568469331996)) (node (node (lf 117110136283269) (lf 8781532959386884407304) (lf 117110136283269) (lf 117110136283269)) (lf 1613893) (lf 7584194605) (lf 126456722931776)) (node (node (lf 1302683) (lf 8191327227616722354196) (lf 1302683) (lf 1302683)) (lf 120960037978252) (lf 3252619) (lf 7896161332227578953792)) (node (node (lf 792728653582860428) (lf 8781695110963702595632) (lf 792728653582860428) (lf 792728653582860428)) (lf 9076798002144061571270) (lf 3375457) (lf 1130494775330652172))) (node (node (node (lf 1695903) (lf 138002265931850) (lf 1695903) (lf 1695903)) (lf 1405189058732671000) (lf 15235326117) (lf 9150395794262824747036)) (node (node (lf 117658348617874) (lf 5682263784414951669772) (lf 117658348617874) (lf 117658348617874)) (lf 117661570228418) (lf 62129454063665) (lf 123159664394326)) (node (node (lf 2886000675) (lf 999895880608120864) (lf 2886000675) (lf 2886000675)) (lf 16040714439) (lf 3293455) (lf 123158993305676)) (node (node (lf 11879702699) (lf 7969885260326791331908) (lf 11879702699) (lf 11879702699)) (lf 6510288921) (lf 3506545) (lf 1130500273828397082))))))
set_option maxRecDepth 524288 in
private def p21484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dae0c081a496d301dc1164b678ad615d2215c395088210aa5b2c16116c7080c1564b5396a601d25b0c4e90a0d2d7e09680a7029d2d760f381e503fe072a5adc36706da0dc458f881c9633131c2a545c1813a077458c45638ac617025acc189040e072a5abc20103692d562a986070c32185a5a9c5f10af92bde03b8af68acf159c2e54b5184022aea2eac6190ba918263058608969f15fc03a45c58c3217125a6c0cf049d2d2e56788009693072c4224b4790d20dbc4394b4582c20aba5a1c2570ff52b3e0af8ace8c2b18542a94b418ffa133c4034a4f949e1ee259fc381089d2cf616480049677009c0224b2386e20db45914b39814e2b7a3f9c7f316721f5c09887d8967304ec09987f08fe71fcc3fb81370fb52cde0148044966b0dcc1b78369163e1fa4155c02505552cce4258a7710912cc60bf81bf15e52cbe10481c7039607340bc8af2965b2b440d5849910912cae03a85a115a12ca63018594964f162c2b5c6030ad52c963e58a770f912c8e41c8a77106d16b631085ac964301fc1574b1f94ee21e258ec0190075291e41c849910ed15ce309857284332b2c10c460184aa2b42288c5110aa6291c3004b1b8fce2c5c3f6461b8c36154a58cc02f00cd16862d08594962f0df4580405382a604cc03a8053162b15dc3088570829b1554012802702992c4e1b7837310ed158e03a85630b01157e2af8b118af601d2587c17903952c360bf81a896172164584c499160f0b2417b4b05820e0102581c00d03952c061ee845095ff0dbc1b9885b14ee216257eca7710f52bee4028a77100d2be601480428437086c1b487cc95ef009c01f45a18c0615ea2b0c0430f85086e0f88af50f9a01d427e857f043615842d04af5813202443e64ae385ca120a56ec20d02c62ac2563c03b00ea2b1c2b44ad380ee2ac22aec55d041a2b4c56dc163055d2b4e130855d8aba2b4c41247f584aa0ac43fa4ab394e2085a2aecadd105a21040bd855d15c62acc57a88630406076442a81f315b6058c1578255034e1654301857b01060d8403a4adb95b6209257acadd105a21040bd8ab3039a084c0f08af515e602544124af584122b8c1b08ac10106059c4494af383da01d4566857b0562157c154859504aa069a56ec1630aba2acc0ee8add041a2ac256ec841104a2b842ae8ab303ba218c0ed885502fe02540f581cd057609543fac21714e2069a2c8c6110b2115765598af303ca058c5598ae7104a080c3f781cd055a0ac457a855d025e04cc09488108abb022456981730b1215742b98051002a007c00b87f515ba1f5257ac1070216043c3fa87d5006629e2579cab315ce080c0eb81cb00120034579816305592bce56f882d1566073428f82b1049a1fbc010882501122b4c2aa8811029604cc02886610ae6091c2ae87f50b120384083817295cf078c0f3820915cd2bc60f38ae78306072a571cab300ee01e4156822505892b1653b835510fa21d4184888a9567058c4128ab315ce04bc5718129058a2044156807915892ace41281070216043c3fa87d5004e2acc01f4ae795aa21545708261108207cc0bf8255104a2b4c5738079010a0ab41588af095cf2b5442a8ae104c221040f9817f04aa20945698ae715e62bbc101886295e70aec578c1a702e61644308858695df0ab404182b106c22bb60b98aeb80ea2ba6563858695cf20942aa8089011e1fbc3ea8025159e019c0a48ae582260102571c12f025220445628133013a1fba570c2a9055e080c1624adf82c204b256ec11314f12b6e04b888a95b315842cc4ad78b3201d42b0857e95ab08240e34ad382a2054c567881095a305fc0d34acf815a04b2566c217159701d4564c59d158f18442bb45598132085c2ce85590aee01d41b18365157d2b16097813102661fd43f78ac3805a019a560c37106da2afe43e8a7711092abe5578042957b083455dc18103692ae610685fb830206da2b2c5650bf52ade0218ab580ee2ace03c809f15630b141564aaf8a3600a40158488955b00ac0214aab81360102554c00b00220692155c09b00850aa6155807d05512a9e10884f500fe0ab2552c437076d2a8e202854c9543062c0c685268acf159c307405b80b60d7a54fc5310982152209fc121027d2a760678a98953714dc17a83c2953308ec1274a978482004a54ac53d0a992a4e5368012952314ec206854c951f0e5c203843901a20ee2546c0d7049d171e30585c689931324545c5390a95174e31085d28b87170c2e7c6210b9d2a26115822301052a1e21d805b02952a1610381c4950710dc17483588bc7152422d86090c16178a540c52b07c60e441d14a7f800e003c1784a7d830629ee10481c494f3027c01f4a7786ee0b4c1a14a75814a0382539ca7311de0c4c4714a7394de23cc18b88e094e31644308859c94df0ca418888e694db06140c3852694d70ddc17f4a698fa2299e1bc834294cb141c286820514c70e040414a6181560e8252fc43306b9297629c854e94b70d8c1c64a59814a038a52bc43306bd295604f804294a708142794a518aaa11aa527c7cb084a1f42226c2cb0601112e226807f089529361ce839f0a4a0934525c1a30336004a524c43b0aad291e3108614948b10cc2ab4a43866e10ba1cdc3990736004a520c4db0d56067c35f4a3f88820e542144a3d84de1b422a4c5290a911df61c3838b0ef9) (ReplayFast.packedGroup 6 0x7ec4148075003615dc2bd86110c0615a42ca803b034e041c12a80fc961b054c4104a71843a29c4568437186e2157c2ca830f161a20d259ec42517692cce426831516652cae18d885295e721ac18a8bae8cd713142864125824a048409187e50cd62cac4378211055e098441e87e504220abc12a82ad110e024c5798bbb11012bce4438363167a2bcc4284b3d910e0d8c199811d0aaa2cbc42f8b7b0fda0d740a583490ccd2cae143885116b2082c5de81cb107a22040bc818303f220ac00d888701260d8c56b8075091a15e427a861306fe156c59e887a8cd72d6c5d18baf04221f941568425024619ac5958bbb86f6020c278822b15a52cae43f8367165519ae5d18b5b084a0484091866b174e0d9c5de887e9747048c090842516b60dc43358bbb04222e8a5ddc123084a0dc4595837b067e15541a182cd06be1f94041809d062a2b4c4354b2b8fca21a443f821101260abc12a826110722bce0f98b2a8cd71f942aa866b06f60cfc5de8343108a0b34108835f01060274569466b823a1f942aa884b10d221fc1048b59038e0ab404981cb107207340bc8af310b62dec113814b06ba19bc233866b0712199a5adc42502460a1c5ad8ba716b2082c0e5817917762ef610581cb00220dec1a14bbb90ee21fc41c837f01260d9c0fc84f5176f123456b4b5b850e1094444837b0686004418a884d0416072a444c31510fd1f963f28acf00fe01f44448bb7100a29dc5c98b5a963f0da458f45818b0201d25dbc1650fca22245ac8ba702c62ec61438baf90ce21bc53b8bae974f2ccc5c8c42510a122265c888890fca2d640b1884510e62e9c2678868974f2e4403f8343172b0c3c166886497232e444448acf00fe2d6c5df834297230a1c3f28b8d96b22de618a884c96b71f945ac8acf16932d044084b2383ea2e42589c30f108d22263f28b8d06360c544444b0f962621f41b58884958315dc03a4861973207bc422483f80ea15dc308859d057608723f2c15100fe01f40b28163158213c427b87e510c2204c419883d1646023c03a85770c22167441f8b8f106120fe4308ac116f220fc196883a90c31f9403f807d158213d4246816516922184410808f161e2e5442f82b9175205e40bf8b5a972b01fc03e84f50a36144c5bc84b7110e29dc1b18880961f054403a857b0c06165403e8ad7161a2c3a5adc1cb10a121863f2807f00fa2b0427a848d159e054443087f7011e2b245ad8b83839605e456b4b5b8ffa2bee0bf8ad695930db41b88afa90c31f9403f807d158213d4246815110c22b245ca8b5b15ad2b2603e817902fe2e9a430c7e500fe01f456084f5091a054428d8513011e218425e84b705e629dc564817902fe072c2128b3295932b5c1b3836d10fd21860478b490fca01fc03e8ac109e213dc0a88b8310c22ec403a82b915920872430c07f00fa13d41b6837110c20ae45d4817902fe072c599486190c2127c42c4bb1959e2b045d887ff16f2203a5d8c07f00fa2b0427a8b8310c2127c42c831510b92e0e03f807d09ea146c2898b79096e29dc212888296931f9403f807d158213d4246816302ca054440c8b4910de023c5c18ad68fcb01f40b18165159e15545d881f903da07cc5a5881910de211442b8b7b02961f942338bab10d52ec603e816302ca2b3c2aa87fb102620cc41e81f503de20bc4188b7b02961f7c233883b175704cc22b866a9583058c5608b9d973a07ec0fe8832973b21040fc887295832e5c0b1816502a201f45ce882510e6224c56080750aee18442b48bab10aa072c0c1882d021e2e825d5cacf050e204243ac30f10e92e765cb816302ca2b3c5ce883d10de20345d5828710a12bf657e88809757054403f807d039600440bc834311020dbc56b848d09320c0443d4b9d973a2ec45de8bb71756109441c4bab975601f40bc81cb084a212a5d5c15102c62ebc5dd8bab05722f025d5c37517562f06212885a977b058c1ba8acf02a201f43fd88010fee1ffc3fe82b9039605e45d54bb182c62e741ba8acf02a22ec43fd88010fee1ffc0bf82b917552e761ba8b97159e01fc5ce87fb177a2d0453b8343100a2efe166830f10052ef6567815100fe01f40e5801102f22b5c2468499060220125cecbb1176e2e745ddc42510392e761ba8b9702a201d45d88bb70aee18442b8807d084a212c0e38b7b039a2e743f44bb9839605e40d44bb780fe01f4199834300220b340e58bb5908e0c3c5994bb182c62ec453b828717492ece18a886697630a1c5d7c42510d12b5e56b81a8975b17742cc81a896f301fc03e8b78970f0dbc1b98b86975707ec04880750aee15ec30886030b3a165410e84e503512ea60f6807f00fa13d4278848d09ee06a4538821c974f072c40a4b4980fa05e40bf8b48974b219c5d1c31510d52e8600d803a973b005c5ce4b9f891a13d25cec13300a12e6e18a883a973307d40f58856972f023c5cac093103d2e4e25784f4972307f442a4b8f857208725c6c07f00fa128427a4b0f961e21425c5c37515812e262d081aa9047208c2828824970f207453b881a95d301d45748176970b0db403a4b8386da0d9c1b88b1f10d12e0628284ee96ff081427a4b6d83062db25bec165079a03fa5bdc1d9038d2de628284f096ef2c5403a4b75805e076c5b9c18303492dc6102850696df02741164b6d83ae0722593cb2702e5)) (q (ReplayFast.packedGroup 6 0x204001805706fa15e443382af04c2015c1be85790006219c40d815301021f9415782550702157c1bc8361106e07ec08f80750b422cb22bcc00300ae0e042af837d0a36144c18a886b0af22b7441d84bb09321c3a2bcc7e50102000c18a886b055e098418a80570006207c0a983810abe0de41b0883b03f6126408f8ad702fe21322b8c37d10f1000e5cb800286e3080404141258a36144c0924285841e2e4a12cc37d070221f210bc20f09e213d4250850c824b081427884f50a0a12da001c287000504761c0888a8007056402b800306660de41a182cd024a04745de8217163e2afa10bca7706e61faa0d5cb6700a904963f2837908a20f041a182cd058e004453b82a1023a2d645de81cb173a07fc03a857b0c0616cc3f581ab024a20da0d5c83505ed04761998b328007015c3f283710afe015c3f2800316b22e342cc4003823a07f40ac80570d36047c001805702b206ac3f28b17106d06ae0fe80750fca2c5c092c57b0c0616542bb86110b3a15a40fe87e510b204940e681c9001a05e40c181a7104e09545d0810701f904960fe82170572206a001c1fd02b201d42bd86030b2a16cc2bb86110ad21f9417982591072291c0d481ab0006000412a82f700760f04092425997360b2403a857b0c0616cc3f2849905ee0f0422880811705047e03a80570fca07fc5b681d3038e072c0e68179023e0a0c12c8876850715541be8451050a113a12cc5790c26156c2bb86110ae2209c3f3801b0505047e03a85790c26156c2bb86110ae21ec400d825910721f7c164811e8f6315e4309855b0aee18442b888290fba0b2400b811f823e014234dc7e516f2166658b8848823b015c1b8811c8aff2c5c587411d8fca0474288cb1710f90dc61c0837116b2083c5c984f51092128459543718fca0cd42138371162e125e24b887706c621e224bc36b06ca21fa213c1ef03f220c21b8c7e50702056403a857b0c0616cc2ca8371162e2124213820b173d125610584f109ea127c2864427906e21241058bb886e31f941c084510782222416482f7091a0c5427a820b10990cd61c082b388a2113c2aa851b0a26081427884f50a0a12dc142c3cb08d5096624c8ad6824b041c081405780ae049453b887b062a221a092c057024a023c41041d383fe2dea092c12500ae224c440836f03a621bc12c87e516b2082441e81cb055e07ec0bc8255034e16642ee857f161a01d20e9c12500ae224c0e98b5904b1074e09280571126074c12cc4cf10a1074e02b883d024a224c1b7815903fa01d4213828510be074c27e888683a707f403a857b0c0616542bb86110b3a1ecc10e8219056607340e4817903062b5c0d3882b092e125412c81d30a210a162bc86130ab615dc308857100ae07fc5bd81c703961fb40e68179002e0a0e3d88051066a047e08f800480af2e5c02b8285050e0a0c56e8af2850704945c5805705060a14143855f0fca08040ad81f700ea15dc308858702420dc443582ad103e0ac44394371840201d42bb86110b0e29dc416428580ae1a6c14382850122024c435820310b90a16092828300ae1a6c143855f01020d0c16681e914ee2e2c0ad8285040621941b8883589320c3c41a4285850a2eba34dcb970d35219643388371662216234dc1251716056c02b869b0abe07dc03a857b0c0616541418a7710ca056c0fb8075024221d2432c86510f121d62bb86110b0e20b63f28315105a115c40d4873821e05ca432c1f70fca20ec435817f09320abc12a81ac905b219c15682b102ea206a34dc28700ad17ce166809d06bd047618a888a80af1f9402b811d16b22114211c20d1775047602b828308460474040820906862e545d74285861e219208ec423024a015c2af8283023a155414285f303e207ec418883b16f61f7c233814b1756204a2f9c1cb00220d041a281c7039a144c53b851b09762e2c0ad80750aee18442b887b10be60d545bd869a8abf1574439442380ae0a0c53b81251716056c42a882f108a07ec41682850abe108a416c28301020d0c1668b3c884716540fd87e5055e095459640578506015c0408343059a108c5ac8b13174d108e141805701020d0c008842303fe07240928513050629dc28d84bb06860b3419f87eb0d3715541af850b00ca048434d47eb90ea21f202bc28500ae2d645c68ba6850b02440438093109a21745bd87ea80af04941508b9d050629dc5c5815b00ea15dc3088571050a108c0e381cb00220d0409080568f63005c02a4057868a073403a85770c2215c4289851b0976015c2f98b7b00ca142c34dc69b09ca1a622f9c7eb062a1f9a211cb79174d0a1642a81c7039607340088183068220b41a28ac5003601543f74283824a10942118b8b02b621fc0498b5b0506212c1438869041a080c41c8b3110b50a0e5c5815b10fe024c0f480750afe17742f988850f6208245ac81ff10d220e442d84fd09ce08641428283092e125426d851096b7109443f8093024a22145c5815b0fca2d6c5d1884b03ee01d42bd86030b2a2ed41438869177709841574bb583ee1f9441c828710d2180630082ae97472d640e58839002205e40fd8ad7091a0c045234b5b884a21fc0498125110a2e2c0ad87e507060bcc5ad884b03ee01d42bd86030b2a0a1c5d782af04aa2b44130883896b7049421288851716056c3f28b59039620e400681790306) (q (ReplayFast.packedGroup 6 0x11ac2058040892f0cd442e881f110e02545c2433586c601d404c8097102d06ae00182c30aaa0d740d582870aaa119c42187e1102a214442683490572115c3ad42b380020a1c3e041ab8702113c2b8845080e30a1c5c84003800601dc0b28aaf0249000e000800303fe072c004807114aa1ee2038c00303fe072c004800100e229543e2407180e2000c0ff81cb038e07340e98b6d02b206ac12cc09f05e506ae00087cb00021f541b781aa824b00045274071800604941bf838103fe072c000807104b21f12092c1ff0afe13c2038c071000607fc0e381cd03a62db424b82b3024a01ec0ff81cb05e7002402142b3800206ac3e54259801a147c289851d04ca03f4082811707bd06ae00087bf0f9a1ef43da81f900420d24046805596ee0152001c00300e22d240ac8869108a069e267855e80e301c44008335105901c619a81a6800709640018b4900e2027c557407180020a1c3e24003840a01c400080030f7220243fb809f0355000e12c8003024a2c5c1798bb0800709640388003050e21ac04b8818850700043dd80970f990966425825910aa0dbc00087c10ffa01c440a8283056601d404487e1092b009452a42b390aa0dbc2bd86030b662e4458b845110920f04164882305ed0a0e42580010f82027c21287e7109a01261848311108e213c015811700910966426820500021f0404f8071102a06ae04b8003010501c603881f503e620ca038c7eb1089000e1c08003058201c40d58b43100106ae1bf807b040a08cc282828700e721ac433831310e101c61b0837f00ea15ec301859500f6081403887fb100a05fc0d684930b4208ca038c36100ea15ec301859506fe01ec10282330a0a0a1c419886710e205fc24981ac8007212c5c887fc80031f9412c8423159e000c0008a770505000656781ab000201c4039825900061f943fd87ff05662b5410481cb039a0ab415781790fe90ace001800100e201cc12c87e510721ff410882ad055e0ac412a8a7109ee0acc27841ab800201cc00187e5092a2b3c3fb8157101a2c5c40280570b6a0f0418a883708a1015e1c081248003125412c80010fca108a000cb9700022b3c12c8003100e1fec0f681f30ffe1ff45b681d315aa1fdc3fc87d9039a2024087801b17420d240d54001959e000412c82a100061ffc40387fb0be60dbc02b45f3800609643f28075165e15ec41c87fd0c0608442ca86008003096400187e504060abc12a8acf100e1fec3fb8001067201d2000c5770af6184430185690b2a000212cc0031696096424aca770006216212cc49510ca17cc24a8259173a2b3c00187e5102220e43ff8807100a0dbc3f88b1710591fc604880750aee15f430885f10ad2176c0488003100602943f88b1d02121fda401c00310e62e8401d87f9002a00740c180130596200a439c0030fca2c5c406810701fe0f041e8844507fe202a2f9c4950be621965ac8acf1071218642d8843099e218a2f9c49504b22e7456782f3161e000c40887fb0be6126400187ff012220d612b87dc892b0964439821710ca21cc12c8acf084e000c3f288050ff62c040018805092a1ff40bf87ff012220b44068ac9176e13b427b81bf043117ce0aa87f68b7f2e64430884285670dfc141c809062a201212cc2b304b2157c14184cf10d229dc5d2428384b220d40ff884484b30acc3f2855504b20a0c5ac82010b7e20e419f83430be60dc2141c25900061f94432828314ee0d0c402800f02590a0e43282b3173a096456780030fca201440887fb100e20e41b78b6d03a607fc2bf82830ff21f64416817b010e2b5c43ac4e50e2516d61798b0f000620443fd8807107212641648b6d05ee1fe42da817b175916fe2aa85be9073000c5a448378102000c3f2811d06f2202443f812d099e00340e5884c84b30964001883884b30acc001831504b220b441b8b59164621d241bc003062a096441682b3173a21d212cc0810fca09641418379106e133c43b4875959e024c1b08081000620144088a771682201c5b681d3038e1fe43ec81cd00ea006c1a48b1500a9208e42a8499105d1fae0fc882e8b43141440742b3840a000c3f28555056620044358129025a029c2d0837f17650ace10280030fca155443982b3101216fe094812d014e168643a8082856721cc00187e50aaa0c541598285100a04a40968371014e21d2159cb9710e6049453b8315040a13c428287eb03ea000c3f282b3105a168403a85770c2216fc411832d1105208e28284f7172e138c19b8a5b065a224422b882290e7000c1bf885990b2000c56788048fd7081400187e50aaa1fac5ac884d0ffa04a409680a710e60dc443ac09d029d21ce1bf8315106d20d600187e5100220d442247eb840a1f94439812509ea13c424f857f0fd62132439c20506fe20dc432c00310b30c5441ccacf101120de00187e5100a212441acb03025920b60ae8acf101920ae57f886290530d845de8495092d209e16583d105fd1fae19688528fcf21441be8848834f05640ad886e8003043c01d8001034d1f765c480748f67056c58647b183e62b4234dc1ff010516861b3836315f9166612b81ac8aff071c2bcc2290105000e5cb800280af157c10887e51561000e02b87e50006113c22885550ae30f34235411f813a0dc2001c00300ae0df41c0855f0af215c408f88590a1613f4389411f8fca) (ReplayFast.packedGroup 6 0x165e0b180a501f901c62cb857104f500660a98131003201c2168c2d1059e149a2ecc5530b52116a2e8c029007d172e07f854304c916f60f78b8e8b6b12f453945b380f22b4a2d8c32b14dd09262968248874f14ac1d343a58a560e921d1c52b074516be30585d08abf18642af45a78c06169a2c1c6030b0516ae3088ac08b4716c42d145a98bd2179a2d0c5e90bb1166e2f485ca8b0b17a42c245958bfa17b22c7c5fd0b79163631085ea8aff16bc2fa457d8bba16aa2bdc5dd0b1d15de2f885da8ae317c42d445618be21632002c6130009154e30f85528abf185c2a9455b8c3a154a002c55b000901c604780708ab314ec551401586660052288c0011649125e1698a6a892b00043ea449380021f4221fc0010f9d109e00087cc867300043e5433580021f2217bc0010f8d0b2600087c2850b00043e0425980021efa12bc0010f79086e00087ba83a700043db41c780021ed20d6c0010f7106ae00087c4834f00043e94071964e00ea02bc5fd0b3500960128aaa802b2b3c00180150083080c56d40158aaa010404f801503a6052c02980710fe60cdc333401580821254001851302c6155428d814b002a2c5c02b84bb0aba2d24267882f102a1f84424813309320cdc1ae868a802b15540a58041013e00543fb880d0fb20d74404846708ae0d2434480530fe500562f980030082058c00a4159805229e2029c02715c90056101809f01060d843d98425066e20f442887ed03e604cc044805315de00545824041800215543dc87bb0082074c0a587b5026619ca020c25500021ee43dd815300021efc3e081f3099e01043ea407595a206fc55940718aaa0d72001cacf000501260148a548083000410287cd05060d8c03a857b0c06165402081ad02f205fc0e587c080830814000848d09de13d4282837f0fa6124c3e4400380062d64024880716920104402836b059201c45ac88010fee055402088050ffa07d43ff809500ea15ec30185b30aee18442c382b90586083c00087b902b200a40c08045036e041c2468177022e0bdc1f4880a82b31ffc5ac87fd0ff207840e786a280e301240018b5916920104402807110120c4c4074073848e1b02038c20109422e02024c07110d2000c5ac88450092069c10b838102b101c60018b590672000c02482c316b201c4143850b1086215440a884d057215fa038c00300922d6410b838100e10126024886900062d644228073034d0126024800316b20ce204dc2f3036d0126001807301360a1c024414d80160c02024cb59040221340248849029a141c12c8175894a06da024c09f16b201220a6c09f04020b04119409b96b2125a039c14d000608041c0804109e214140398003040205341c084f10a0a01041438b59013621320a6c14d10d20566212886e829b000c5ac833900062d64038409b90920c4c429404186fe0a12001c00300821ffc3fb880105720b0c3fd851f0a26099412b875080830104419800310ae07b4434881902a6025404d855f168e01d42bb86110b3a0aec10e84fd10d5026e42b881902a620cc0f682bb084a21bc43588571032025419a85770af61844301859d0b66026c10e411d841613d204dc363070213dc27f84f109da21c403e848d093e114443383c1160d01060208003084e0b0c08e814d10b6207415c809501360594440414d823a059400185b50355047600182c30082109c0ac8001023a1f2c42d8885103a0ae404a8339013622040a6804b02ea113c21f858d0be215f459a807482eb0d840e3414d903a15543f4814b0ac1026e00087cb103a05642aa8b8b00ea15dc09086110d0e161c0a6814b02e6026c582411d80060b0c02085710b4216d40ba811d056a2c5c41288130a36144c25d881b09321dca08ec42705720474420850b0afe20ea08ec0950572056408e836f00ea15dc30885870436071c21f844e838f02040e381cd1599086e0ac809506de01d42bd86030b660ae4000821b08a20f0458b8b090f91086e0008081038e073410d411d812a0ae40ac80010faa0474227843f0b1a17c42be807506d6144221fc453013600945828176823b020408e81c7039a15620bac43f084e05642cc8081089e114422983c102ea204c4128b870fb6022c03a857b0c062c5c2d98b09103505d60ac82b9012a18043ef813302e918060ac817502661fbc1b780750af62c6c30182c9093216cc17b45b5800616d415581248b6b0b0c2aa814b0b6a17ce21288208b6b0ae421285610fd9168621380010f8620c440b882b10c6109442f82ab02b21f8c04480750af6180c2d98599010211441e08b171615166657881c68ae3010424b82ab0ae115fe27e87748ae3000c02082c310c215540a58287102a1f8415c856182661a1a24bc0010faa133c3e040418082082c0e381cd0006109c0ac849710b6207415c809510522b3224bc0030082082c0e581790012125c03b8561008600043df87bb15ea0ae45d44561801200042b044978416071c0e5818303ce05e40e6842702b2000441484970702020c04d85710f85125e0d58497084a20f224bc159084e125c2bd86030b2a15dc308859d0b32123427784f7084a208404a8b8e8ae300043dd8af505722b32020c33900820594038404180820ce6143884a82eb05d42c6833916a50ace2be80748357109442f4041856615540d5809b004a01c41c0844f08a2)))) (q (q (ReplayFast.packedGroup 6 0x17543ed4af384ea1b9232ec77704e61972578c39d00252bbe29f83de95db144c2ab41918322060c2424ae5839600441a14ad389861522568c5a908c12b361bd84f09593131c2b14ac587162082560c4c715152afe13386d4956702f405d862494d3115c1c645b1873e149a046c08d0b61286e3d687a105ea110450d45df8ba6177a145c28f0515126e17a849a92cf0bb44b1c1a10911254e294852b0e8919ee14682930cf518a613b8628929302f40b78949056a252a432c95312ba115c4af473584de1cd23dcc4350f7107be0f78864902b026440a444586ce111209fc293027d23ee18d88fa832f258c4b341098036065a00cc109003116f604a85bc913310ec44c442382c6108a2d9c09d0b6500060008a6894df04ac007812900fe0d0c0b080029373127453749b7937226dc18788b88bcf0df42f341bb840206ea0dcc18103712ac60148b6a955f040c2f9811a955700cc0744aa388620ee2543c5370a661eb24a0c315132116d62a084710961023604685b4923b027c11945b1811a23cc2d888f6811b250448e4051802e014202ac08d06d20152542c52705a229e623c801294e7127c30c4a7183122a1241ac1f9106901460438051007513be087808f007513b6276808109dd29be28a851b0a422a8410081b694d700c403343ed87ce0fb41f9879090ef126443b4a638876053a52dc30911e1293e30387ed87261fb243ec17b10f9164e2c981a8904320842304573834a1222044c0890ae5291e1d085269317107c21c898a932326441908327142d26464fe832d140500160bf80048fc310e43f0498f8906263629083bc93170e5c1de48a9915222b418488aa91f70c4c47d456388e2120a1c6c5630719159e2b3854892db0c5c19188d292cf259c4ff832f1405259e19283271439258e187831b0632283a4a0c319062a0c6c516492591ce0c2c46e4923802a0ce2490c98b062a263248ec91d06560cb450e491d94260cbc50b48fb861a235a451c471090912e62668471091112d625c85150969227600b8ac69137226c4b381371251226e09d813112411f961cb84370fc92266032835e912f225c44e88950266226a44bc897113204dc4514897827604c444b4893862a0c4c47d48918a76152a445c3910745222629e854a910f067c442c7f50499220e23884b691030e4454d845b0b9e177a43fc009036921f60f68ad690f71484292819290f305ec43bc1fb035121ce015804490e3002c008839b077521be25285fa90d701ec03c84f490d3055415b8aec90cf2a840da4865856a0872431c0a9001208f40704861859a00d400947b982961ee4053812c90bf0e5c42ec5430a4d216e21a846686a70a7c1a947f9890a120c01b87f886a71384027855b0b1e0d4a42cc54307bd215e11f80cb04a12156018806e90a7104c2a648518a4a09322e6c0b90b99213e1c38500909b08c4162484b88121fba424c43b06b9211e291824c908b10c420187e088530cdc21445cd87220f9c1d245a38b461732421c4cb0a9d20c62ad85650a010a261488288905f20c4417894b026e2492418c83112c515f62be856e90830124162483d8006155a41dc96d130a04cc49748398ace0e9241bc13b0262248a2e3c5c70c3520ce3f883a29063250409d891c905f04c4099890a905b081c0c481b6905708042fd4455806201aa144c4db037e0a220c7c18f0322149a1b6c36d0b55065e0bd8196888b115422248299052115422c89909053283422b898e904b0dfc18247c583ae1f121a4c00f10360e6c071434786920d1c486460d8aca1832411c03301cd01465b38050904316a42a9481f8412020a40ec0370025206e23b88198a82149a40bc22500ba078a04dc08100f6026a40ac4fd0439204e0af80ad020920461e587ff86fa0c1211ac3770ffd08be11a8079045d1fa621d87e8901f080c157480d882a1542405c43108d5202621a8556900f146412748058862155a3e6c431076d03ae29e87cc81cb03ac00380e49007067c12648018a42120a3ffc2d306011ff62ad85650a051fee01883550ff30b3417847f7899615423fac52309111fc62cd85528fdf14ec2a647ed8b8a0e8a3f5c19f04a11fa6032814e8fcf067c12947e585d20ef226ac55b0b2a13523f1c521090a120c01b82cf05e11f861cb83b88fbf0ba424447db8bc2116a3ecc4750025171e2e383a48fab082415647d3871213741a747d188ea1dd22bcc2210af11f3e11382c48f9b132c2a547cb844e0b0a3e4cb550a911f1e113850a851708e414547c5830607123e1c36f0b551f0600381a48f7f2a1c041457382e615cc02847bd806201a23ddc33f06860b3452b47b9886a053a3dbc15f02511ed603d807909e102ce05981268f67027c556477588e6004a3adc09f008d129e25384ab0a4d0b5e21c855685ab0b5c16a85268d1710cc1ac468985a20bc2310c4390295187e101822c8c3b14542a5461986fe0c0230bc23b0499184e0b180828c23059407e460b840a08b2301c2050a0a08c2300c087002e00ea2fec4370aad15d60b385748beb038c07580a9049917ce05281048be300dc1784589891a0c022b9c5730b1117a6003803e851317a414445ed85960bfa2c1c26304ba149a2bac21114c502fe02880bf0b0615d2038c0710f6117ae1ee82fe8bd316b430a45e785960f2c17f45dd85960bc22edc37f0899) (q (ReplayFast.packedGroup 6 0x10ec4ea8a9d08420d6411a82d910b21d9c5fcc2790c6d2fde0358a4f813a2a5a4eac71513a709bc36a475d8eba293a462c8c513a60c3c4ea4bf5823a221c5e64bf3861a238a5f8c19f17991d9e225876697df0d343774bed828a046a5b7c707070a1bba08ec11d161613145f68b6e960b292c5ed8b0497db07742864beb8a822fa65c4852696df143458b8b6e97cf02742864b8385962f6a1f9c3f317052f9636a82a30dc90a2611c82888ca30ff43284b6596ca1b6a5f1c9cd1342073c4d94be18162149a5efc07900ee0ab2582c0c7049d0476155811d00622c1404e806b06aa08b4100892314912f762a185b0908f211c2424bd9890a148c239847504a2031c0094b05823a2f641668355160a11525edc23d047e004a5eccbd908762f6c2854b8f8a862e3a5c4c24117112f6e553855697b3047422a8a9790d6142a42fc0f9152e217a1e9c3d30792149a31cc6390f21047608e81dd090214325ebc2cb01192e261218012954f2a9c001411d80ca2d0408e4b6584ea1ae208ec03116ca0474173863d01ba2f525bfc43f0aad04765b2803100ca047415582f100222dfc2858221036e2e16491855697072f3430b863e96ff0514129863c8f232e245bf83ff0f212d965c281e1170610e4068855700062d940a44b83970a0784110803100ca0aac1788011036e248c4048557055605145c187658eca046a5eac85704a208f40094bd3866e1dfa5c2c1d90062019408e850a8ed31da435d43f38e722f321a6c4d90699047608e81e10a0a121428d847307e50476105811d039601fc1bd80110faa000c1f9c2d705e10f9e1f983e6873f150c1cf82430a4d2a7e21c839b002603241dc4a1b953e21261fb8b848ecf286c3d4475d8eba0b843b3476f80ca212239cc0cf04a5197629282648c7b1ce431e865c8e73191c3bb82770e7118f613a863c8ecb108407a84168ec31d843b283f50edd1d861fb8760953f1e5c1fa87a8949f1ddc3b98767149e2a7a5e8c2b5056e25f24e7c63704e61b0a4c3c4410ca925fe4bf82b50576261a4bfc9cf056e25fa5e7c03505e2039c11d82d08ea31b8c369826d0c6918fe38a863f04e218da31fc75104f218fa5e6c71515e72bcc3614b8384a61902054c0a90156149a5bcc27509861b82586c6fb07c61c0255fc12d028d297e3618abf0dc91e2e5bc86ba8ed32c3436e43fb870a0fea3afc5310f39190e10282328c831acc5c143fb85c20fd450343e787ce1d921f9c3f307ca0fcc1fd864287e71d7c1f9864087f31e2c1fc8bcc8c8b2f3c52f43e78ed20f9c3224bcf8f760cec533463987ee100431c464b87ee1004325478b8f160fc43264bcd87c6194a308c61107bd1d3e299879e8cbb19743a74bcb8a3215325e4c2cb06052f1e2a084b2978b14cc3e4449b89ca126a5e1c07b0ae52f0603d8450977f10542a64bbb87260e543c54bb988720ee25dbc53f0a4e29e623b8a78976b2cf40094bb38db209bc36447358d861b1613586d48d671b1439a4295852a1aca5c1cb830e9d298e04c84fd03e20862030c06114c52ec6068841307712ebe0a4814b005a039a5d6c20f10cd2e565ca84829647136c5914ba78a56154c2cd87c90a1e2e9a2fbc39d1495116e2fb845a9757285451f4ba986f20cfa5d3cb9f07492e961a6873a974703640d18250973f02d412745ff8a96154429d84188bef16a42ff458d8b1a17da374c3870dd12e761c387fc973701ac04e82c48acf14cc2b38a8097330b845404b9788e2121a5cac03703490d361c9833707ea0b841c283a3069a2e4e2c785c89723002400882f0971f0f5c293481988e2206237bc4c10ded2e36170877e97170b942444b8987f22dfa5c3ca7707bd2e161fe87928ec30ff43b04b838da6099c37146c584ea09ac3624b7f8cae0fd432647898f120fd41fe8b7e9703130c31943ed8f120fd41fe864d07da1e2a3c4c78907ee2e02409c81302911e263c483ef0f212e061f1879896ff0fa43c547578a6a14c43ab4b7b8872034420983b90a2e214a269c46f09ca134a216c45b0bbe10b25bcc4410e911ace35982970d3d2dde0ff8b71813a08c25b5c4c30d7d194620083ef0ca12d9e23a819295eb2bd419f47db866e1f6a0e2c1ff03892d6e30a85d314852d56209855096a7136426d87268e5f136c26b872e8fb711043ed8a3e969709dc3244295852a0a6c391472589b2136c26b87248e5b136c26b872c94bb131c52e4b49898e153a5a3c4b709662d0e1bf82fe96830b341a04a158b5e175a504c5310f9123c65048a15061e23c259ec54108f2149a59ac02d013a019a599c5210a2e2cca39ac7350e712cce0d884ba8f9314a43e44b3186520c8c18b89fc965f10444054b2d88e213142414b2b8a621e02593c53f0a4d016e21d805a88db11b4241463d8e7209e431e4b25872620ca591c2970aa52c7e05c863c96132c5c58442db867e0d041bd87c705b52c7629e826496370d4458b8a8b09e91f66245848505da1f6258bcb710a192c565bf850c9627103429d854e9123132c44848438a76210a419c52b106515ce54482c486a3132c28342db8022002c16d404f809e0d4216dc2db059a15ca587c02f00d12c3613a8706961711c426284848fe31fc41d34b0986f613d2583c2110a152b9603c807b15c92c1603d8342960314fc25d4aff801e0d0a57ec07f06852bd603f80fc8fb7) (ReplayFast.packedGroup 6 0x301232ec4390779145e28b865c924f0604130820d0369247e48f81370262249a48fc91f027625924a2c945121d301e4a18133129925164a781331289301610884f09807062425081b6980329bc0d64bf7806e2fce17380129597098415e481583e22b2c40a400583e600124dcc09f05891dc60c482070369191e0528af701f917a6081810100ee17a2312c37705a60c1a0b8c23b0066093a0b5c16b0ee2191c0b6868682d705c434b816b0cb105c60b8816f0c49164e4dc882b09110016002859297df02940804bed82c6040a22ec44108b92f9e0d881a497bb2f6c00980c3049d2f4623b82fb096d2f0e06e8a9897630a9415f4ba7886e0d7a5d2c39b076d2e6e15382bc970f299c5c34b95806e1c625bac4d709b21bb25b9c4a5089916de2e285b696d30c3c5054b5f817a0e9a41cc8390a912d364c68488902b07c440a4afd8a762bf25a2c43917610d2629e8bbe838300441a44075838201d258ac225043e020a582c03514fe038a57ec4090a9d2b8e0cf81e695b700d41784abf847e093a551c41115452a1e208846494d32c542834a1b83ce079410f81ca93ab18ac13b86b6936b01f403f84f092ef065c46c8bf311ed25ae5c48bdc90bb11cc424c2e70905208e5e889cd05762612256c48b090a11cc178422d8ea20b0a044c01f02aa0222110c4ad0a4d03ce2a084b680330064079822d033e093411e82208ff715041cd8be88f8311d40cc84848eef06ac00941918322072a073c03501cd0a8e15187768f2f0e7416e47918416142a3afca870ebd08860f281e70442072a3bac045087d1d860d18b0481e708b40798019029e052c0638bf68ebb08ec40d41d5837e07520c2c2c9030a071a2e5c2e707320ef22d8c53f0b610a860668038835711cc571416189821c3a0afcb5f0295050e040816081e710d421c80f30032172c11682a10286143423e81ab02be1e420d5c439086a1d843c48555035617de11d85f6828710d421d84390286172c335822d0eba09e43ba89d48ebb10ec07984390eb9182e271850a82bf033c305815f028d1dd654e86368c3f00dc24145cb887610e42aa80f300320a2411682a107e6182c31f8a99018e172c4158b2d0a822f3a305cb4d019e08fc55f43f380fa2da2150c0f307e50a265ef861e845b03cc5e641c990d6182a0b0c07b045903ce00c80f3086a0582079c01901e610e40b0418595aa1abc0e8828481e7006407981608307060c0e441618296053c59c82c0823b148c0c28b9481e71f3c50d843b023a0064144816105820b1411182a10496031c0a1819b0842068c07987970eea120a3cbc1a3008a1084395cbd705e103ce5a984bd09021c240798291174e1bf2150c14715322d120b0cb4d019e08fc0b042898876047442e87310f2e208c06681a516e600441a082f105820a8414487930e562f4c5c681bf13691e5e08e8731003205860a3812d02c20b02398c00d0f81047600c811d0aae146c24487298296053c60080a7167200d40018719859a004a31cc8490f2116ce4aa86c2823b047430b83fb85820b141118ada85b70d0423982cd0911047621d8019023a0b04150885d0e120a265a9897705121aba0a2c291051e1c620a1c79717de1ea208ec22703cd006608e8019028a050c404851f169a216c528841d0892111c2b94145887203742ab851d0a3e0ef45d1825109020ba40cf8be700d5050e00c811d0556050c0cd819f005e05142ab851f03922d341428421087e06fc31c4145887601ac03b8bc2828700640a185570a3e09320a1c14504a503ce39483fb0e4d006608e80190872155c28d80f30fbe0b6c08e84390aae000c28d848900621f7c4b540f3823a006421c855705560b042d98b75050a00bc27b821b0f9e0b140d2806b00220604600834504b2248c0d681f3068600040a9842705060d845344019823a0ac415587fb086a10ec0a281430f9e0b04162809d044601ac00481c901e62fb450d8afd0e62006257ecb530e1225544bbcba50e8d255613b86368ff7255408e85570a3612243fd800305560b14211c4231245255608e802f12aa10ec3e78b9a92ab00bc08e82ab0aae25543e782c5034a00440c0885b14ce248a4aac11d0aae00bc4aa82db000625ae2d987cf00d5255608e8557005e0aac03281a5001a00440c08c0112aa10fc3c482c1175e03d40b18ae092ab105c21080f505820b145708afd124503ce20b842101ea03cc15748bb8412072a00cc96b117625dc00c895498030044006812d15be01fc0a0c3430005047608e814108722f3406e8bff877a2ff6292824e97f709940b180fe97ef057c09645f78d922f742fb4141823a2cb415581411012109c17b8bf7063a10fa5fbc2f7084e216c4088bf586120cd25e0c43508d5254e03b8bc090bb14b44a94141828204745e68885005e2c123b3c0ed00251d6610681b68ea3084427a4731837e1cc2151c2a30eb1172e54e823b0b951b2611d885c828300445fa800b023a11cc24481a509062cb415581c90ece1e241ce8bf702820aa454e823b0a8618e429381bf050905063b0814103562fec3a841ab84de0fdc36441418f120aac11d8a990a860504293828503560a1c0d647678022002c0d282ab0ece2fda5fdcb4d171f147c5244a09887e29223b3c4bd141227543b38a9d0476112c210843f171d282639187770ee6136c1488a088ecf))) (q (ReplayFast.packedGroup 6 0x4a13dc3d101fd081e6168c248223244c48080ad003a04440a982068223044448487b3121a0bcc1e683d104f50f3608889090f6619fc48642f3815a007407f8117122a0bcc43b890e85e7045c48a8901012a245c0ab8913022224243d9831d121904461e682f31202025c1ea890f0576044404a891706ce240415d810702ee161c17985aa8223240404b80ad003a03fc1e883dd122a245c088836715d10f56184890d0622245408b8872879b2404056845708b20f5448b415d82ba30ea1b5c36b06df0cb448c436b831605d20c6c81103190c1e6238894840f04b447f41df92260d9c48b418d86562452056c0ad11fe077c0c6891b0422082c1e6890a831b02b447f81df031a2424101890b03fe0f320c6c0ad11fe077c0c68905041a242c10383cc83e7001c021418d83e6077c040818d001e0c1c48b837506d6243c2c48c2d15f6241c104883512150dae616849910fa30c4481430795ae30b40f981df031a2d3c56c8307121607cc0ef8081001e17ac2544307841215dc48341f3815a30a20efc1df122215ac57f41df803a128448581df01f20aba0efc36b121e129c48d836f003a15ac04180850942242c0ef8905015a23fc0c6800f060e123441381f286d7129c48d81df120a12641b544a78ad6128448580b1015e003c3eb8751091a129c487856106d700742b58083010a128448581df120a02b447f818d06d6209c48b8c270fba0954550482782b61f7412a82ae8ad702b447f856b121e0df41bb8917084a24422b5c913000e01ec18a8311112a30bc01f456186862442254c90f093220d2250c0ad11fe00340e583cc83bf02b447f81df04c2242c5ac83cd850e241a0f4c0971225077e00681b4831b06340ef891b03ee30fa0efc1e906fe0e04489890f122e0c540ef889483d306340f4800d003a072c48381eb1212300c44a84a1036d0886254822083e7114448b418d920a07cc48381e91605062e1e687d7031606341e3891500220024180807b065631121e6c01106050ace1208b33167907d618a890e81ef0dfc00e82051805024e15880971202055c5758092812b03dc0fa89190016295448482d312220b2c486891306c6025413dc31d122902561798901012a20441e6849f123613f441f41f581ee0b2c486831f1225054600e81e903e2300c48440f786fa17aa00ec01d02ca245a00ec1f5112a244c04b80f7121e0074482815100fe01dc1b3827b020e174401f890300160c04246887d186509ee489890108ae0d9c04b801d120a05440b1890b03f20acc2b082b702ed07d648980f7121e01fc1958321122a209c4864097812e240207bc9131896023e18a88948077063c0e5401d803a225443f80f100ee011a00ec901021e0074480808f02ca245c0b1890b02a200ec2b6856b0ae203dc3b8890703ea0d9c48940f79202058c485825501e20adc13f895504f5007603e87d700360074481890d030206dc0da854104be03dc353487f80ee01f443f4c4b80ee2ab44868309122531260eb8230988f0cb44894c4580862252621c163020919fe184890e8127024c087867e9883097c29382d101620e6c1d04c3f96b2241a222c91b09fa020417d844495af0dcc1b78ad7121d30f60aa8c3b84c2242a250c4af094130e60578be082fb05f40f981a8986f027c2f7c5ef1129128648784a10636246261ac4a501360c02601c09f01052c4640e891283eb07d45884b7d8bda2076190890c86cb244c07a836506c6243c24b89108d4f0b4440e43cd82a2054c47f8117079a02b407f43d5922a045c5be41df86262464184890d0f6624241798901012e0d940ab85ab03bd0bce0f481eb03da07c448389051806246a0efc90108ae055c184890d0f66242401580970b0e011408382bb02ed073e0c0890305e606263eb8009002206340c58c350312065403d809f1212077c0c48907039e2454489890108b200443eb82ff07aa11a43534c35878e0bfc03d804298671d6c484487f90fe010a618c913062a22540148311008a30be08b8914843302540ab8218985b02544804ad794ee244210cc4fb092207b456b821902f205fc0e68a7b120d30ae48b8157120130a647f8c2782a62402612c21d05762402550c163184a040c1e68aa0984b17bc44a81171543245443bc311122517be18a89128aef05fc2bb8877121d15de0bf81fb0352123411a84cf122111160fe836905fe0c041e083dd07a2123448b891502ba139c22285770bdd0f6e1ed88d9062a281a1edc309061e23ba1e7c24d153200cc07143c7879e0f1c29343d587aa0f6c550464f8d02193a611c03501d12c7e36f82750d792ace416882b03c91a065598b1f0d01308618a830911b9307e18f8a12881b1054206844a827f05bc09f4b27872e2c9a60ec4f10b69306e1c883e50749264628c85230961251625e831b1321226e44d8944931b10dc174898d0fbd258e17789629833079460bc09d00d1261e23a81990fbd1a4614f855e8cff115c0ab817682b305641624509962a0b0a05dc691017619fa275c4eb0a1120564c386588133026440a4c158976305412d8526982b083443341d585220752609c23d049930460cf88a2981f10dc17483b692d725ac009449b897e126a048c091012a026445645e38a6611042f14c0d88722e92605c141059a000a604c8450862100c01a83b688530e5421449658702) (q (ReplayFast.packedGroup 6 0xd1e052861082ff132c242400582fe001219bcbcb04990c1e207855085e70264259428b837e0a2a13dc3e90882176210ec291051a19d20c6c3790319086629587f0841b0b5417f420b80120034071420786860d6a060c1bf018102ae0558af083ff111c234416d84761d745da413d8fa2067c2444139833e2f5209ac02d00d101360268715086e013409a813d09b219cc1d8843107c2104c20286550f3605b41c281ff153204e43a441ff8caa1d540fa82690e9107d612781ef847e040209ec787080a1dea09ac437026a1bc209cc52d053a208209ac3e1086219cc09a804d027204f40f6c4410e1105a616a8302827b0e5421485d70baa16bc2f08a9b0f460e140b6845e82730f8409c813d08261eb419b8441072a2eac54d413d8782205432d83950852285454d4135809a0ebc21883e1026a04e41c287da82731ea42098658826b0f040838ac9083d0136339804d086e0cdc21883b1075e2f4c09a864904e209dc09e8752826b0f84203844b0ef614cc2208395026a178c2a486070c0a183c2ea85cf0b5210ac1e1845d02620c244ac404d8ce60ebc1d8843708620f84026877f0272135c5a9878501ee2cb409a873b1656152430385d5147e1dec2038b4a82730ebc1d883e1027104f654c873a827310dc29481350272154c3e485a10a1e04842174139886e0a7414f873b01ee1c9a09ac4bd0982120c2388780809b0134218870881ef067c07b404d875e0f841c28135097a11b41c281350982130c26c8529009a0d3c2c782930ab5013626c804d052620842ad84d502d204cc2ca842d09a2110c0fb84e70afe160209ac4d90a5204d41a781390a1e15243e4860f027a2b4209cc4d9027220840998b5a827304f409c84610bbe290a09ac4d90a5216ec2dc858f0c12174c2f2855b0a92118409a850f148503de07b87f504a107a63e8848683bf089c28641cf97b609420dec4870a4609420b8c1710c2d06a623b82fb0961063616683428317003c00580e082fb11043cf417980fa06da0aec3db0642238a0a8c9650ab904461cb8c0e81ef0b9c17783b517a9030626b84d2815b03043f440a1833a037c12840998a461454132409786aa2d0204aca7706b5024e03c81b4811f0604353401d811e024c00e80950141024e049890f186e0072049c01d00f6025444a85ed16210076088890f003a024c1be8c2a8127023c4898111121e02545be8894811f244c088890f012a054444a401d9226025444a881d0222243c1658097120e244c088890f012600740478301103e020c17f890b04161112047c093185a023c48281ed0222243c1bb891106fa245c1b6859d12260dfc48d84fd043a0ac404b8907003a02643ea890a8133024c047890503da30b4088890f06ee24441be891706da1674489837f123613f40f740979226025c088890f0126023c48281ed012a22546168afb091a0c8448682cb046a186448884cf1235025e088890f015a007404c809701fd0266088890f015a00741b28105012f0f740ef408f812a225448981f51226023c0408095112a025c5b9881c812f244c04a836f1129023e4898095112a0dbc0478093185a025444a80ad003a1294437818d1206245c00d8367012e246c0c581f1037a0cac0ae891501ee2b1a04bc01d06fe020a049c095112a242404c891902f2244c0498905040212941b540938126240c48980991232025444a84811039024e489890902f2024c00e80970ad216440be8879120e246c1bf869a812f025444a8097015a00745d0832b020e09ec48a418983fe31220bdc4c5105505e64878111812a17ba07bc10704f5024e48980991232024c088891b01ee241424c890f091a025444a8321121a0b2c181815186560f4448a41118a0a190a049c0f7120a026448c81110a0a088c48d891303f61264487801d15ae025444a808306fa024c48b411181ee241424680991232044430182311236020424c890f089a2434489809506422252088c0f7120a087c2468111121e1264276891a829b15ec2b74111891a03dc4828913003a08d4041837d02220dfc48d4111922e24441b18095112a07ec04940f79226123407b808f921e025404740f78402025444a836b1225026618380959226026407b81111232025448d891306fe054418040f78222246404a891b01ee242448980ad091a12bc48281ed029a167c59481a902f205ec481802900260546165831f1219053604a891b01ee24240888919095e24140f6891309fe081a04ac111123202542468491091e2414487814d120617ec03c809a829b044448c8095091e243c2488905091a053403c8189036d05360888919012a1234247890f0922241404dc0430136053204ac913012a02661ea890e812b138c04a81111232244c27c8099121204440a885070e15054603d811100922ab45cb4099812a0ddc488890106fa245c0ab891308ae044448c84f9012e0d8403d81f1071a2ab41a34095803a025448280991212027c1b84099812a24140e7890102a2242c0aa82b912260da404c891282a3240410681b5122630f41b482bb01310256088891902a2240404a891702ae086448581e9121230b427d82f30b7907a604a89171202055c1ba8151003a027c34d890703d22bea10cc37502222464480801d043224241018c0285e702b42cf859d16521f0c0d48879122205e448182d30052) (ReplayFast.packedGroup 6 0x107c08e8037097a1f8c53f8045087e05b431e45cf806e11c42a084bd0b9e21742e8cb4703621d9a2e7c03708e2150425e8b9105e2105c3c480858596220c00f843f010912c60478545165a2c2c01b84710a8212f417482e5082e1e245a381b1003e10fc620408f8a8a04745968b0b006e11c42a084bd0962023c07a80f310ba0e5c5f58c0b0a1a03ec5b1446d8aaa0d0c236850d06ba07741f9411d965a2c2c01b84710a8212f42e7811d10ba2d1c0d887fb16c20984605411d8ba22cb458580370a8212f417887e314fe105c3c482cb1106007c21f881902da096c3e5811c8ba32cb4585803708e2150425e82e905ca105c3c48b470362007c009843f01522a640ef81a48b9f2cb4585803708e2150425e84b1011e03d4079885d072e2fac60582a715121432079c54105e21f8c21081a905f6173c1ef408f897a150423884b1165a2c2c17480f5084218e4047843f18162ad42e8408f965a2c2c01b82e5171211c425e854110320e7c04780f28bcb0b8427088328bc721ec2b040bd853a02f41da421d852608722f0c2a7058112c627482fd0961177e25e8a8909d6020a2ebc81504ee1e2a1dcc5270aaa0ee22eac9230309070600581c08ba708ec07f80a5049d170e06f85c285c710dc2e983b9076e0b8c06a45d3886e0e641cd80d505d60efa2e7c0fb167d03ce29083d901e5171e1e683bc8b7b16f41324409881216022e1c0cb00250bce2a08203040a0bca2dfc1dd0f7116f615380fe84930e4405e8249074916ee1ce8bb68177100c05d45b9858a0b04407816710b516de032843b029516be06885ab959e05222d4c0d71531168e21c814e8b4307840f2809d0465167e06e8bfc8b3b01b404e850a83ef07dc2d5420d847608322c4c2e3154916060d88bc6842f2b4c261860d042d15fe05280fe8af730e407f449b861e26a2237c46f093515de0cf88468adf203c160456b861e264a280c43d0aad13fe06e824689cf01940f3449d81ba2ff432e444589ae139428044078cee0a7438b437386e623cc5b48a168413035c10482c115322a3420380ae86cf148c28c851f0a4a12dc5d689908413035c1298a8d0a4a0eec01b823f06ce2fca01dc20900750dce4a0844511cd0d9e11e8a8c861b0ba421b898e81130a74044424788720efa10bc4dd109d07f605483ad079907ae23a8181090904de0f58137026625420f5c01d026224aa04dc2470f15024e27c84ff13b900a656e8002803f00a40c0804301262cdc03c85fb003e026c2b182cb0ecd04ee1868c1e8227283c50e8309145902265af80bd0491007e02480290086007c03d8216810b03d4620401f830200a4049804300f217ec2da801f07c200a40c08093166e010c03c85fb090201ec03b811301da03d400984c708a221c40fe401f83d600a402180790bf6060404985b5003e00a402180790bf606040498b37020e021403d807700920aac4938113022e2b2c07a882309022cb4228846901120d9c1b9813b1272127449f437388d2258424e895c86cf11a44cc849d133d04ee09d8373147227ec517836710d10dce2348373093a21a44fa449d89fa1db41848828811327744be892d13b227344ab836909cd007e0248b37003e045c4eb401f80522cdc0c08093020e0aac04481cd156229c41228a9d0226045c3db895b126e26ec00f897281132cdc08380490556249c08981171046256c49b89ed132a04ec04441f192a611a20f5c029008601e42fd8181012616d42b58a71093a012459b81f1022e27740f589c68ad72d6402482ab03c512761f08029008601e42fd849d0302024c2a0807b00ee012459b892704be03d42df8527098e11441cd81fd88d21e220f8c04903fa07dc0f88927136115a613786a08ac30e6c1de43658d961b6c137870085b30b641b2455d8cc619c4137866485b30b643ae42158e221ab410a86e289f7044c0528af701fd139e09d886882a3054400144d5875a2982269caab18461222268c53d10a512be1ab87bc89530bd444d40bf94e22b54132409b986a1294008809b00f206da049c0930085022e51784fb13b1007e00f808b03a202fa253c16305820fca250c16301f902fe0518137017d051e567814689332b7c0a34491886614341ae809d091f0d74535835886630f8c54085b706610e261c4850288db0ab41018b06816f1a043278693016e1d1a230c00f001603a222fca7f184502ee1cb87cc8173117c05d80b9016e1d1222fc64d0c4602f431d445d8a5614b439b44598a5614b435b444d8dae09d435a42498b46092201dc5190a3e149401d40af815e310a06ac0c501aa004a026c439009911161898c2083ab136c0ea444383b22dda0d4c53f035106165738184885f044c323442d8a7e2f42215c5450ebd10a61cb8c088813144c28d84ed096e0dfc53b8c0500050fe653f8bce8487090c5f043dd86d2298a1aac35507f10f6e1208b3c87ab125c1ae43cd80662a4a0aec15d07b60c64188830b11ad05760ae83cd064a0c7447043cd93fa0cac469415d82ba27fa1e2c5150a46146c0b443c3836e20ac23a8484832706c40c943b58a56171a1cac38109e10e3623887de86fb102442143778b860f121bac54500310dc62188a8686df10cc233415d82ba284a1b6c4c711110dae3d684e50f5d021e043889c86cb2f740698a9886c71384348435587de192a1a7c7311555))))) (q (q (q (ReplayFast.packedGroup 6 0x9241a982e109c22c921a9c6a9053e19b20eac1d506fe015c25e82710c62211c0d1819b0c8e0a2e0078bdc83ab130402b81d484930ca4191835283ab021436741218caa0782079c95308cd034623880f280af10242618085097a015c60881d480af015c20484c3010a092202bc0570812130c04286d104e22e02058c2e7047a170a02bc0570412102425e805708e203cc2618085016210e454780d1102502c63928529016218542d6812104d61d32090c71b0e661a0c090828a862f0c5c46444eb928a23ec469831f11c10b0e0c282c286cb0d9413582710c4d102602b8b2d05de12f442e8b0b06fe066c203cbdb074f170c127437f810a1cd21b2c6290d61092651e86e080af015c114c4c30e2508664da82ae8163101c058829f0cf90756368826b16d5015e04284bd00ae075460886b283ab015c0ea8085176507562a380570a8a0064042855d03aa0a7c14c86a283ab021402b8545165a0b7c0ea83650722124441941d5810a2c2c0ea8b2d006e0b7c11485c70432136c35041d580ae021435940578dfa1f3c02b41b5853a092202bc3f70b9e2c2c0ca8b2d05be021425e837f033606d409c85190a1a084c12780b5074e172402b81d50d5d06d65a884eb03690dfe0428b2d05be10241bf45cf8f9e2cb416f808506fe171e5858b2d006e0b7c2a28019010a1024114846d0432124626d86ae88db0a4c148865e84332e7c10c440984d61b0a1bfc6a109b60a4459242ff8a3e2022114c4bd06ce069617d8bda82db11c425e885d092105064168140827311c444182cb168d03ce17484828163091414d8406811f11cc2414085811e03cc0478085016204e40b684710a8212f4451885d090618ec5a381b105fe102460885ce82db10c425e885d045206940b6839b08d904e61cb8403108a10a407987cd08e20b9c5f580f516761932058c08f01e6150409c84bd1146066c11d847109060dfc608808f0c76102440c80b10d4d10260c18285098606fc355437f898612f4238848305be04e430b8a9d1822091404786ab0cde1be414f8393081229044194139811e03cc0478b6b0b8e0dfc25e8471090600dc2a081390f82174417882cb1106023c5b58b790bbf098416045d1806e0b943b3413988e2120c01b8541155204e22e7cb6b0b8f09dc5c0440989860fdc37c4085811e0214079430d89061024186457380fa13a603b82308813029407f807d02c619620a0c1b704020782079c4c309821c2a042c4710a8212f40a087c1090603cc042885d05d22d1c17f834103d70984001408581e612f423884830a8a105c042863b17ae151407984170f1212f40a080850c7610fc238848503421f0400980b117d502162a280f3082e1e240a084bd08e212140d084830f82150404284bd08e2050424281a10f821d9a079c141097a11c424281a10f8203cc42e81df81f2004a079c141097a11c424281a109061f042a280f50c76108431c80f3087e0b944b541418a8a05040f5841f0ca2102411d81df06fe2cdc0cd81a3087e0e6c40c41df83d6102425e85450282185c11d8651083e2cdc21f8819011e077c25e8a9914c20be40464491968e06c417f84828813023c0a081eb0ca2151420f84bd06fe2cdc398843f03be0f6603f80fe83d705042a284bd03d60f6442e864e87b311c421086390c2e2cdc21f85f683d711c404784bd06fe1cc455483d9072e124401b8bf717d607ac20443d982820dfc59b8545097a1084046814106fe2cdc2a284210c7210fc554847109d200dc1ec8bea89d311c4248c4bd09050dfe23884bd0909077e2a081a5155208340ef42ff88e20bbc3fd41df8b6a220c0d984f0834b11c42a08b4705fe06cc60e416d88e215040f5858106fe220a0a0c4bd114611c42418545028203d42e74141897a228c2388483006e150417280f50ba104e60d281eb01ea2d1a047c08f0a8a12f40a0843110ba08a40b687c1073611b409c81df0c7904e62e1813888db0354551416d897a050442e864f011e0504218854502da11ac208863c82db12f458b85070a1a10c4597822b0c7605b41e1846d06f62e12236c4bd14d108a600382ef02c30584324416d897a21742a08b2d161611c427485df006e03ec0d281eb168d058625e885d0906148428d85150b8d050604784bd02da05040b084bd0fc611c42f887f90a1a12f459682cb0b6a1504441822908da096c2ba881b0aaa119a236c5411106000c12f88188283141c28681411612089c5538a44828314341138507165a2c2c27482e5148a11b40a043538a521304354866d06a61baa0b6c5450032023c0b084bd0a822cb458580370922003c17282cf05960b345548855110616d40b6801f09d2000c0c28289054e15ca248cb0b08e212f42f885070a1a124427485c10f75196623a81b7013117c624185f10909195658781e28c9f185c54c80cb149519362a3843e8c97160c160408f811e0582324c4bd0916121417787d0875f120c1d785568c8f12f43bb4643897a1f4435384828c772cdc439848a8c631304318462397920232307c2e91002303a306ca4b08e617da302c48b05ca1f622f7c0490a1917b607687d08bd700cc08d44b190560afa08ec85d05d20c34241847501a9023e2a284bd0a822cb45858471006e023c25885cf083e194408e885d168e06c400f843f0ff504760478545165a2c2c25885cf0ca2) (q (ReplayFast.packedGroup 6 0xcc0bd8107002e0ac43e782c5058204542a8837505aa01c43c485070ea20e04234407184c6091421f80710336190a16ac26304c20b54259851b05e50b5616a808c85e712d426a84f885ab125c5a184ab12460b520bdc1550da20b140bd820d9532093c11f820c85b3149c23983cc82f7005c061817b05b2083424b89230496030c01982c104c60b5432b8a6114d90b66240811502b9014e029825284fb21043544219893608620fcc19f09d1040e2918484810f2d4455e82be802f021c3488087002e15141aa841d03f2040c2e38487172e0f144bb4103810e005c0fc827d08fe0b642a28355083a015c08189c5011a125c51484cf05962d0c51d42d983f2005c2a28087083a0d5421f867b0c4509f600b8545010e0d5402b841d03f2283c47b8321145907e600b80870caa151426684710a8a10741aa843f0cf613a20aac84103f1021e043815503f3094c06986a682ab2104043413d84a6034c126823d0cb5021e09e801704fa0b640cf84ef033e0dd41a98057034e068c0cd81070a8a0ac4122878911ee26745168071057a27e42e082f302aa24f441584ed135e28ec0fc8369010d01c612a8a7d04c201c216cc27d033e0dd416c84ef858a0b04101846912a608c21bac3750c020af216cc0170a8a09f416284cd0f1210fc24082d884fb0b0408a86ce841b310c16040178da2005c0f8c1f5031308ec32e4017841a15dc00b82c50582080c3678231022a07c200bc8410312105c3c4820d087e068c0cd8577020e0ac41228353002e0af453e837504c60954565865711061c4433b8070802f0d4c21f81a3033615dc08382b1048a1704300825504fa15c42b682f306d613b449f899f11f2005c27742f38aee1504179865704621ed42da44778476150423b8264841b083434d86a984a6009c353c9b900851a6e420820d841a1a6c30b81f48d37083409e465b8c520b945ee420d841a0b12251c4a309f1195e11d84f985aa004a106c189041a1334238841d06aa10fc33d81f4841b062427c819f099a11c432b82c104061b3c118807b0f6a13a42a084bb022a29441064657833e12042668789082e10fc16c8601894e2aba16cc5c103360b641ad850089f3177c5a841898d56196c0c4888905031954274418985621aac32d854b0a3209341278a8b09da041c06182c1058a1704101828103122f242be87c50d4e1aa418988e909f21c4a2bec19b172906261b98497060a01ec0c486a70d520c7c34d428189da09140cf8a7d05022f2430080170cae066c43042818d6215f414046ab8d222104355465b8cb61b4616080af049904f612686170a3e0b1409e84e884331b4445a42118422086232dc4c70cb51b46458830911651b3e057824e8cb7067c32d82c108ee13a232dc2c5033e12041608203046201dc03d86cf0cb62b8224dc49b06420c544d3449b893626aa367c30502b913ae460830911850dce27583728d3722dc46f84cf11a9180614085710ada13bc300869a8d6700d401b82528d6318043588321065a24ca358c93b064e24c2355c3370232094a354c8f511d6133c45c46578cae0cb418d89348caf195c18a893a8d4f23b445e84cf11f91a6e49583151251116e1c5845a8d27065c49246579446284426789bc8ca7109c5fa82f687e30fc41ff83e90ca50fc632b83f10f311a4659d8b3704a5022e0458a3b13b613f45164683810201ec426467f96a22d5c126886304a519f6272879c82fb05f43d34477854e174a1d3c52308ee0e9a33dca99079e15040544677897e1c32257c96508d104f6443819f027a08942ab84af1722286a33ac3850f0519b625d8c1516a2214232fc0811641116e22d85028cbb0934127803314b1196e08a8a988cb30c3c4b840a1910e0ecc0504655910e067c2e3c5c704a513a616282c1101e080c274464f85c218c617a83308ac31f4442f4343931a0ba421b85cb06be00bc2b0898700ce01ec1a18a8287d714cc1f587c8839f2d340d08560827b067c0e780d3018604f41728630839f067c12881cf0a462e2a0e7c19f04a2073c29189668c9b067c32644d989b21f22326c24d0c93148c11f823d09120b94176801285c70aac3d981e681ef261c17140a181ee067c05087eb0b960bbc5ed46478356292c302463197b60932314c4b90915189e2108610893b127417385c88c2b036c06487d08be3226438c876e8ba31b6460d86da89b7136c26b871e888b0e2c2224581890a148c2c041038202040c006807d039516065d18bd88143215c09e84890a460282179c20105e5135623c8580859f0b3c26a401b803613ba2e7c5550e5102be12e80ae879f08ec1e74537965a12e21e1c201078511be29b846e8b931d8406c45c7806a17d20facbef03e9037606e87e08b5b11c459345a3851a0a4438e459f81ba167c5dc44c38a7e148c2618bda8a8f148c28c852505ba2b3425d43a788f20e9a261c2fb097513061f783f70f1901c64e28071135d024e1cc85c28117024c0454409851e0a4438b437f82ce203a1bac163155d0d4e052811a853b0a3c33d429385260a7414d865e85270a4c330426f82ce0b02123c24708aa168a124c1bf0e4508a6292823f0c210366126825301b22f6a0eac9d30dc9015e114837f03aa0dd402b41d5897a15da02bc1d509820dfc02b80850d9e09bc13886df041218c20eac1d50982015c37b86a90dd6) (ReplayFast.packedGroup 6 0x2a442ac8280810f005c1f882c5010e028406582350156094c12785c1035a0d6a055c0cb0156089c0508087166a061c11a835b09020d4a0c3c087049a148c0d68488819702ac1138087002e0bf406540ab810e02840558187046a06941658301033e1a0a0d2c14d06b5061e266824d0a4606b424140ab810e005c17d83d9010e005c0c3853f0155061e12681ad0c51021e162808707fe04f611380cb894e2a22055c24b149a029416c4087810e133405080cb0156093a065c0cb010e133405086470186108404640ab847e191a043c0170a7e032c09e81a5049e09340198087015600340c383bb096e141416241a5802e14fc1b38523058a0b04282866c827b005c06580a1027a06941278033033602aa0d2c0a1019604f400b85250a4608fc0d18a4b034a005c29f81c5182a0af20e2c211057906961b3848116a20eec1028546827b005c29f824d0a4a08fc09e8626815714fc12580ab176e030c2108346819717f405040b39522156432e40a1802e0fc405040b181ea0622050c0a1002e156428040a1858a0fec05880a104a6093c5b6823f0166067c1938a53046a032a059cb6d033e0c9c059857d14a6032e26681f503e2270451384cf146902ce266837281430b1405883fb099a028400b80b30066092c06581a501861f441e38070834b038c32a800f064e0c02065c24b0066032c06187d1099a0f4c04640cb88422c140ae40b3899a093429184870d662c145c18115011902c605082c507f6005c29f80b104a6093c292823f047a1284059836702360f4400b40b384a6093c29280170a7e08fc11e84a10b822d4424081a3033e130c271849f0c0601dc059811b07c20abc18f86630cce19bc29a82168163005c23880b10066092c0cd82fe8163028400b824d01622e5c23b8ada8163005c29f82c5049a02841fd80b101a60694162801707f6028429f824d0a4a0da40588471019612ea0dec4dd08b5032e126852509360b02058c23d084218e42fa86550452002c19381c514e60cf40fa8a2f137e133c51240a187f6028426680b104a6093c11f840681630fec05084cd01be032c3e88209049602c40de4209899a09344248a4a814302841278209092e0b02050c2c5002e0fec050824b0b590286126823d002e028417d85c28143093429180cb002e14fc104867f072e184425d80a1040a0c9c27844a1802e108430882fb0346004a24dc53f12ca0f7e08a83de892f08fc250447785f60d9a203c85d14951006448801687ff197c16043fb802e0fec1f8c617153208ec1f880f50cb90fc62a1823b072e032c16c43d984a6093c11f8a4a877714fc53c84ba835b1acc5c1415382a62b3c0d640dd81ba18e421f43a794ee18440078b8686eb2bd4007834082071fac0cf810286d3080443343538596176c1808507064f020403d8230864711242238a8884c7266c18a899680e302342ee826300e20cbc191832911ad065e4bb819712da1a4a01dc32700760c3c19089ea864f278c463831513c10c7e33882af9136225c187891f003a0abc099894285ff16c42dd801285ab0c8418a89d0855f2534187894e84c701c41318325063a23ca131c8dd0656282a106c3210cb107d60fa838507161bb20fac6e90e09036606c863507fa18ba06cc40107fe1c1a00bc20d01b2005c0678b3a81e7185c15740d9802e0b5406c8435058a0b0410181f5033e03cc11841f585fe093206cc01704c6036424e841881b3005c18f80d9152a07d206cc017064e036417285c881b30c9c00b859f01b21acc39540d9864e005c1a9848105ca03621a9c327002e167c18f84810c2e29fc0804327864e005c27f831f06aa01c2193c01709fe0c7c1aa843f05aa0c9c30b8a9902e208ec0cd80c7099a128c0ae4327910e0b54274431f819e046a038c071064e0c7c19088f6864f23bc1938a2c85ab005c13182d5099612742a585ff05e7144c40442d58032005a131c0cf041907a62658018837b06f406f81e88077232418488ca802f005c10486910075023e35982cd080d00ee00b808f00760934218851f0aad00ee00b8263011e005c01d814d08620b5415f81850aad0b5604384310aae0bdc21380150612144201dc0171532032c16a80171532032c11d803b011e10c41048557165a144c0ba85bc8077005c131803a85ab0b9c525403b802e023c2188bff019600ec3e68399149507c602b86770e2100ee01d8017011e10c45ff80cb0412158c16a837282eb2ae4258403b802e023c207803b0862082427484cd0aae11dc17b84270612129419a414d8b820b12047c017011e093412980b1110a023e00b8263029a005c10481f1083e023a0a6c1f1090205d426280170412107c0a680cb02ba0b561ec830483e305d43fb801703e2152c28c8515049e0ecc24141f1899605d2047c14d01be066c047840682eb005c0cd81a303e205d400b803b0d060c141b981a303361a0c23e82c50b82101c1cd82dd174e0cfa0bac2c5002e05d4131c037033607c6173840682eb005c1d3848303e2005c0a680df0336092c065817502ba125c49184a282eb066c100817502b907c600b82091582107a01dc017033e093411e8a1b03e2078401d82bc83e3093412980df0a461f7c60b417b8ca20fc20a6cbfd077504260a6810882ab236c52d88e480e3283c503832d11b1005e0f8815502f6211c106824b0186))) (q (ReplayFast.packedGroup 6 0x2a5420282a501060b1404e875b04c203fc2bf800d001e263453d833d12460f940268246807303e41cc847b00721f421fbc10f11410526567857f0291030635780c10e250fc6295852d0e7a1cfc3a183750e810fbe17282ed17110f9654a888908f60f7e29e82ef07520b9c5f443d989da0f62052c54101490f661b589de87a715cc5cd43cb858208ac2ba43c98bc20f1e16082c50f720a945b843bf822a1532139c6b90c5a09cc36d43bb939e1b921dac44b09250eae2f0806502bd0e9e5fd85fb00fa03fa1d2c62f0d7609cc36e420b841605e60bc8759014905e613281790afd0e8e54b804687330f242c14393810e257a175c44b010e0da40bd841f14550b5628d892314ee2b34580428d88062f0416a40db851a2a7c17580db077d0dd6222858d08dd0da63be86750f4902960528bfa86cf03c415642fd80be0bf21b1cbdf04650d4e0418b1517610d362998702868f18cc13b86be865701f403f84f48623019421d87e90622052a060c0c10e1d0c4605380e6861b039c1af42a1959a1dba030c0cd00c100b60168b5c84d71ad413586c6849b058c1264297898e14da0c9c47903250a460cf8580851b0e642c4427d85d20c32126c5d317d9092e22686ee848f0ef401c85e284530fdc2b341af80be0a820c7c1af0281015e02b822915e500b6016824a823f03d431e40d98912050404c405780ae047c0c7854501b1064617782e70ac1047e1268057031e03d408f418f831e10c402b83e108d5063e02b8229051a015c12680f50981047e1fe829680af0a44162824d0a8a006402b811f048e18a417782e705b2063c0ec8191001a2a7c07c841e832309f40098485032613320c7c629044a2ab410f81e5031e13340c842478a8a0a4408f8057048e0b1217ec43901b6053a123c2d905fa027422a806b0012036c4c5824685fb2b3c31042d9887216ba08fc057165e0c4202bc54505220064162822900ae047c1128629155a0b7c17e8b7505b20a3c3a3873b069a1d2a17ec8090b9e025c17bc4230005047e11481450b660934148811f00ae0b14109854500321c94294855b0f9203d42b28346823f0b142a2829100320c9c17b8471086a11ac42d88a305fa10741e584490f72027408f860316010bf617b8229028a0bf217bc54505220064392824d0452015c0a287c9069610aa148c2c5049a0bdc238832b044a12243de8aad06a6063e0f284710912150450d8b5905b6248c148818e86a70cac17b847109120b1411287bd03ca087c5c881ca869703d42d943478a661d3c3bd83890f350cae11482f7052616cc17ecb0b0e4a09341628057042614a407a87c90a661d3c5ce877a85ef0b142a282f7044e089410f8629099a1ef417e42f785ee0c4611485b285fb06440f242f78452093402b80f508560a4c5a987c8848f091c06d8c0c85b314a42a987c90b36143c1d186fc832709040c942d5908a10a4161c0f901c10a7e5ac88bb04c90a6600c84cc852f0fbc3cd42918756155a146c3f713a90a0621c84890c2a2d3213ec4750fa2017c50d424d8d8a08a436141fb8d4a1b9c1b18668809f2e4c027405583f601520d7c82d035e1682125c0fd026a01e40e5423f8362064c28b80f10fa901b6036886b0b3908a630b8228847b2fe437242358c56306c31640d38186034c0094229802e075210bc62d07ca18aa108c5690d4508260ff82bb037d08162078a9483ff231416a84ea83e307c4244401d923e301c00e41f985ce170a0f8c2d1148d071652b813f949e019a09dc5290aa61f242c2859b0a1e14c41d2868f0ec604fc3c740f381e61c84079813a837f22a449083210ad506b60318038834b0e0422841878522061a086c10d113e043c4a5410d821a042c45340df81be2e920c3c28d0e41060e03c807b09e505360a68311065623a20a6c8f506322862058c0b10f4504ee14c86788227044c598814d14160c445014113822604ec503831313fd053618e830b142d04f646789f7062a27ba099c415066d03f660c81e081e70a7c14b868481c710c423340dd93e626cc26789fa819725e44c484fd130502ce1c983b4816311043ce40a186760b72043c7a908821e8200bc27d002e021c05080b1086a0b1416082a7054a057c04e8083088e216a058c0170142021c5e18a9d016602c407580a10c2e005c0438a9d178602cc058888915320b142a1823b033e131c193817504ca248c15382a516721efc19f40b3810e028454c80c7002e183430b40b188420372050c0870162067c39c80a104a502c6043801709d2224400c40a18b2e0b02043c0b3010e005c05080b081670b14059822b0446021c00b82c10196102c0ff8612819702cc1138017010e028432e84a7047e03f2059c1f9058a13a410f82c102c603ca050c4031015021e00b80870a3e02cc05080870a3e09340cf851f049a060c142814d038e300410d8133019612040d38085037e19e2065c1c7180204cc2aa82f7084e0d7c1a5868c8143021c28f824d049e005c07180cb029a144c28e80a114ee0f7c1bc813c81c7021c28f824f049a00cc00b82c516a2248c0c3855907fe2bfc0714187810e147c12682c50b82093c00b85550a2614740508375074e10841d9835e827b04f416140cb810e147c0fc824c8143000c19c818516a20052043c017010e2a442ac8189010e100405040ab8ade0b12050c087002e) (q (ReplayFast.packedGroup 6 0xe7c17f80130a4a0fbc17d80a115de03ec22740b981ea02e426681ab01f2081a05cca9500c6011400884750332090414a80b903ce2acc58e83e5073102e61ab80a387ca155a008c06301f603e400987d105ca00441e8879680230cec1a98ae5102d00160268015000a0044039cb9105290046002801500220db4238804d0f12105c08e807308c2028c31480b905562be402480790396078a05cc011009a0db420b8471000a1e2408e807308c2046a051c54105960b3401184811106098412f800305a101ce03980ed09a501ce00a87670342008e02b836912ba01cc4d14005802211c42a0836d009a00543c48417017203b4002819904820a54171843f03e1001600a801108e201341b680b901da134c4b3848d00260b1c0d582e5052e05b43db800503ae22ec15f40058896105c3c4816112be25d450689c3135a008c051800482db013400880b906da105c00a847101da134c4b3801305ca06ac14b801f023505860f6870281730db405c4155891606843b340d98dde1c4426e827a80d30a5406c401182aa01340b0847308c20044266848510821d92008c04d02c2004400a888902da0504160817509022104160800b05021894182807b087a01a42ea8556850310f4329855682eb002c00888bb01f905060ba814082db00540b0847305ca1224162827703ba0cec1ad40c181821a520b0c155009a00540b0828102da062e26687c10342062c3144281899a03b4103c7c100260684302416186060554083804d002a15140b0816d00120684160820702820ac412a8a1b11760aac0fa827f0b4a16444db87b10431081e00481a1031700c45ae416d85e205b20b0c01500c6058407680e880c700240d080631435058600a8b8902c205b614a876682c3112c444848105c6058404dc1d30926026c12b4161911211ec240853d17c207c20aac04d08322a5408ec5b30e2902e61f6841b089616cc05c404d802a013407a8155023a11c41cb818b05d1055608e855901aa0114238839717d60b0c3f280f90026109c0cc805706d104762ac80f7899a1f0442e81df01ab06841778628810f055418a8321140101360b68015023a11c40268087052a0a0414d83b6810f03dc23889631682021c1cd83ad03320316171811a810f11c44b182e7171215041dc8beb01aa06640d882c505c6248a026c015023a11c44b1854108960134062800d033209044c3829500ae0b8c1d48a85010e124a062c04d02da047400a844b05020c9c1d983b10232031406a816106620b141098207051f124c2ab4207810e1e2c0be8529051e07d4103433188e209dc050c2f901410c9e140847112c61d9c174c5cb05371554325427785820b141538b14823b013400a816d023a09da14ac47503321222140c52112c60e6a13bc0f70896133442e814f09da0d041c182c501e22c5208ec04d089605b41f084cd023a053c13b80870f1605f4042842b051e135c3e4427789da133413b808506d60da451942779462288408b889282db013400a844b04ea09dc2a0841f02f622340b68a3705020e3402b82ea850311c44b1848103321fec0c5887084ef013413a8277089613340bd860f146e0214175415f82be1c1a13bc04d083d09d62eb8086809b0134384420789ae1ff2026c36d058a13b454a853d10a61d6c2258207009a124c24a867d02f901360268a94840f0134027c44b0882124a01cc2e90501005614a829b01ea09d413b805700721514193829b00322cbc1a7820715520c0c39886af0dfa013c19982c5009220ac08d80f1002a2a241d0855708c60b041c185830a0a11fc1b9404f8e0619cc02786f084ef00e4193820704ea151400c827706de04fc00582ed14ce1a2a193c03907a60f1c01c829b04ea2cbc260872f04ea0a4c04282a5978a1c0a14dc5b304e9013e2708b9905c2013a13ac275052b00e41dd83491799050e1f9814308a109ee3608671017a1bea13bc64506dd09d638a803901d60f2413a80390692081454a83e101d61c9414986fd0d0202cc37e4275807203ac1628433109615cc193845108cd0446201811084630e1c198403980721c220afc6bb04ee18ba07fc6e104ea1afa01cc0ff069600e40af8019040e03fc1fe80850a5210ac2a48607052612442af415f81fe02140af83fd0e9e102439787c8840f150459684c5161604e401b8be6817302e4072839282bf1c2407f834b046203fc04286c30d5e1c0c14d83ea81ff00e438a40c1897e0dd201cc03901d61c4a01cc70901822a4407f803906da081c0af823189be1aba103c3f507d21bca0afc15f07160a5422c855b158a17642b282bb016212fc281415f88ba0e2c14a827b0ed5053e1e28bc90905052e272883081ff1344060c3bb00730db4075803901822224240873115522a5429e885315220b0455c82a5022e0b141938231013a081c19e892301fe12641d083cc818300e44448a95166e2aa423e8481058a0b040ba8573064e0a94041809d040e0cf4491804d07321062026c04d0aad00e607580390bc2052c16082c5054a08c404e80c1028b10ec0af40c188b21c940a280c0829700e42f08439058a0b041528231013a053c0a580c9025900e601c853d10a603fe149872f08b203062ad8595018100e64448a950d060b0415282a701060b143ad809d01fe1064072803907cb0394123c0b703a503fe16082a70d06) (ReplayFast.packedGroup 6 0x8a012c43b071a108431c8b7e802300242a1854b00122a441dd8015004a0014004804d08fa002400a829501f2001402681a100260e740ac85e1025a03ac54a801103ea109c2c182bf07a2075c01d89b7009e0a1c050404f850e25ba026c29509122d7402f80b6804b0eec00480050ab200542f0802514fe04b454a847b175e0b042aa8398804b10ec1d5400980122f341b680ad00120054002804f0f82016c02c8073009a00940a782f500321da41258385018212fc50b405b8f82022a02cc889009f001414c853d0a9a03ac02784bd015a002400283e1082601640348213040608cc02d808c80d300140568059009e03b403482ab02321262034c0ad002a0014076806900f6021c0ed825d002a0a54056800501d614f43ac8255013615540b481ff0412086404881f500ea26da043c2951176078a03dc065030a2922034c4890fa2045c0d74059802a0014056841301d6013c004848100b2080c1b1405989ce07845c888ba809f001414c80ad00120054002853d009e153403480eb0a7a041c02c8265022a2e3c0a381dd03ea01ec372405980d20a542a2812f04aa06dc2c9801f00fa0204228830503fe021c10481bf0122055c0b9858b0b4e09fa027c0eb0a7a02b40048015000a0b7c240818f04ca0fbc54a80eb031e145c5a284bd07c21c2402c8213009d02b600483ba813704542d54099852a22ec0f040098012005400280990a8211c404d84170f1202b405880bd1146120c3f181a105e204e4165801f0b6a10fc12f8220817b00140048019017a0b143d98049097102f60028009002a026404d84170f1202b405885410eca10fc07680cd05820974344829509f20572058c01900ca03b403080b10086027c05e40b1887601941ea843f016202f657382bc8163018410f82a1056617c2056c015000a002404d80ad003216cc17540ad8f12105c03180451411026e00282d9000a002400a801902be05ec20f82750896026c1758a2b07160d1a04dc439130e036a04cc0050012005400c84cd0f82026420b809b058a022c3d98019099a02b40c58070815b06ac056820681371e2420b80190316133431d843f149201c204cc019099a1f040c5885d153e004c076841e80130054002836d01d6222454a84bd07c217840048b7b058a012c109808d809e1dfc3cd87a30f261e9c5c682f50461013e027808d0f0a1eac3cf83850c9d0236046809909ba0e2417087ed0bf10266220877a811b06f43c080990ef5013e3c687790f2a11040de4009952a106416b82fd008a13b4004849502fa1394058404b80ca0512004c3b505ad0016002800901d62f32012cb650e0100260128015000a002408f854304821f040cc84c7031e2d9c13281c301f60ab2004c015004a09040cc800d000a00242a081b103262fec13281c306cd002601280150f82133429e854d002a00943e084cd052a11d4004800500962e4426883df074a011402782728097005401287c1052a09040cc8475001a00244c380e9099a14f420c82e3081a026c0f84025804a03d4002804b0a8202345a48bcc811b0234025836d082d0236012800509a22f32045c48308e60552026cb1f0e19012e01280f5002a0014012804d00961e2420b80c1099a053c05e808d123a044c55681830115030607f8710817b01e40898aad0119007600e889b0612025609b809512d1028610688a481330e2c4404095826e20dc4a3405983ea016403dc07b05760adc4e5407b92f60ad44c140598dbe1b6431886da809714f42a68005053a00940608015009a025407681170142012c06280590342077458787670fa201ec5ef8483060a145c25e80bd05ba0fc419984d70ab6163c04c87d30e11026610486d680b300540028025012a030405080c501da03c429e84890a461f4404c829f00b22d8c09040c5905a06dc03c8201024102863db8025022a045c00a804d012a10f420680c5051e028434b40c58fe6155a060c0950a7a0054012804d08be03042a78481018903060128005053a0f8400a804d05be1c4c26b8b250df9025654a8095111102f610486e0814311043344095800a009400a804d0142259c3b38073022e11841f0840d012a074c6008493043604c40be80c10d2d025638487b701e2118424480bd04ba042c0ee80950e260abc060410b88c2042a060c0c10d31042e37e86e512fe1e2c4a48672817b259c007829d097a14f427c8527071e052c1328b630e260fc437e810b017a1c3a0a5c4bd0eb2164c0a58712810f021c478414b87e21bf408580bd016225fc3b9410b84121a1a05ec4d7017a052c3c58086814301cc239847d01da045c08a81ad002501ce17282ed0ecd013626884cd01aa21743b340258776001600a87cf002a01340508073000a03d402680e5004a11c41b680a1000a005431c8421004618a40d08b3703be10fc1ce82fb10b20b741bc80fb0b061422011c4210c72150c00a887314fe008c21f81a109021a24009825f085902e62d9836a804b0284026801500e6001407a8005002a028402680b9004a01141f28500804b03940d0818b152a2d741e880250c6e07d40df810b07ed02e643980b900160584266842100e10586444848102ea0b0205cc2f1034200c450d40b788e6077a050c005009a005405c836d01ea0054238896701ca18e4210815f008a10fc05083db07ae02dc43240a188e2)))) (q (q (ReplayFast.packedGroup 6 0x141a011c49f1049005603e80770465004e1968313119100463f5819f0fe9002644b8095062a226a002c00901ea001401180091532004411d8543017e005c30b8033002a004c075819b0aaa03e400c83cf03f2037c201816b0435004e1178012802b00fc00f8ab504c9004e14282c904920aec10d4011800a002430b8171033602dc2fb4009800a004c004801100462cb4262801516c2302c144850c802b004c002823b00222cb440c82cf049d00460088009000a008c11780130a8200a454e8015163200b42a0823b04ca13ec5ef8ac3030900b630b80d7045e007c1648215022a130421f40158026001411d80290022002440c802d01a6035c00a81ab0fc500b6238823b033608fa00ac4bd001200140098541002200a406b8b19153a02d401180150a520d3426085490c1200b200ac0f3161a1cb400a4029802600140088009004608bc59d836d0052012c0d382c9010a0852025c0130a8211c4002823b002202940d880290c2e00cc0258b3b103202a427c82cf032d00a60258005002608ec00880a503620db459d8009004608bc026851d0aaa10fc0148355011e0eda026c0050476004c00880a5097a012c0d8836d001220641c78093049a0d5405a8023045e208c26d804d069a0a9441c85a2809b061c00a404b80120014009823b002202940d8836d1676008c11783e1083a2f0c2e181f90382158c16484bd042a0d340264013809600140098a9d0c2e08ec54c80c7074e14f45e18009009e0f9c13c8216809f185c54e823b1532031c1d380850a5e02d45e185490c0e171411a82790ba1012e0028013153a185c11d8a99018e0e9c29e8019000a004c54e861704762a6406383a70a7a0024011804e802b02cc37d4013800a008c0098011016a00540258529010a10ac26086fd0a92181c2e28c1b03f500960798024802b001400880150e2a005c06b823c809f133411782150e2219dc1ec404d8a921824294802d88da1cbc30d40138022001400981a303360054011802d0312030c069864705ca13340e280050026066c0088023002a00b40258017010a02d43c4821d092204ea025c0150e2900b611d80d7086e2bb40bc4025961a1bbc37d87010d5a0e442f24023833e185a00ac005002214f400a823b077e082a00ac53d047616a454c81790336185a009c6170009004654c80048013005c002c00500120d245e68015000a0b0415382c500221ee4404804b0556077416d82611245004600a800500120b0407a80110a8211c4009848304c204e2009c015000a002416082a70252004401184710a820b1411282770f9e2cbc07a8349097a009414a84b9034201240ee80ed04c2004c17c84bb095e045418f87030dfa08a417082af0d1900962408b910f7a2d72011c27706c20b1411287cf0562041c229843300c6155c021846704360a0c1bc81510c8a054c0bb84430b0e07dc1424011858a089416087cf165e0d2426683c30316016c3e085ed008612140ee80730fc61fe42ea85828013001400a80090022212c31e80251146008c00280111096005400480251146068431e87cf0c761f04238802d03be0e7417d842d035206cc027839510b100b645181a105862112012c01500220014425863d0012131401282c50582202410f875b04c20b52012c009000a004442584c50c7a00542388025005a013414a84b903422cdc0ef839d05f6013c42c844704ed013e072884b0c7a091c1cc82c0809b1204022c0570e2900b6072863d0866018c2ab8045048d009608880bb108a10a424080e1001a00b2011c2c50bc216fa008c005002222240048541002a11c424181391146068431e863b00460d5420e8025087e1a2412d82c0804711c4241880501a22d040f5401180120014263863d00220024263863d002a001426284710a82008c1aa841d004a013414a84b903422cdc21f804f04860b04009827705f212bc25d404f8bbe18f2026c48100ae2eec06c40258866018c3ba8556804713142a08431100a035428e8023004a03f42408a750779009628f8b59053e00345fd402394ea0d0a004c005002a0024425863d051a008c3e0863b0f9e062c07d80f9016e004c096839d004a10d45d74025851a0b041f285828047212c0114009802a0014004863b029e222431e87cf03160094026841d032e18ec4448355083a10fc25687e30c7a11fc325404d900a02e42768494804b222431e87cf086609f42ab8355083a02e4276888e80130054004863d00471f3c2664009800a00241dd8011886a17840a4400987760014102853d002a002414a814105820a9c008802308fa2cdc1f2857a80470a542448b5d0132148c60b800717f5004610284330aae018c55b83e48013081429e887300122e4453f8141058209745fd4009840a10cc0514005801203d400a80250f82004431e87cf0012150c002863b009a11c4241804f03ea109c1cf819107f2008a027c47109060344188404d804a005431d87c1002218f43e78009031603dc21080f9002606ac0384025802a00440048005003213342388025052a12e40d08b37113207d4026842708420e7c00982fb02b9013600a80050012004400c80250972068444c8b37052a13342388439039e032400982fb0f2e194c17f854304be12ec1bd833e804b00440028019099a11c4004848110e6009402b8369084e0e7c0c880e71722) (q (ReplayFast.packedGroup 6 0x4200cc1e90005004600184cb0e29001e1f084688007007c002801b0822000420a840b000614542428483003a0bc400881d500322f3401a80248007000400d8411000e1214241801d05e2000c008c0170f9e2aa2001c0070002006c20887f90fc6102c20a80110006149c5e68001090629fc01a823b0a1a129c0824011800e000400d8411003a1fe424287e3081610540088bcd006a00640378021015e149a003c01b0a3600042918411000e1a24238840b078a00441b94007804e001c160801b081600ae0028c42804f006c20a80270916068c5e640278a36202400d841508e2000401b8057006211cc2088adb08160f143db803e8037006c004800b08ca10c40088001004e122c56d811a804f006c00885ea803b187c242401b800200242328431086a004400d84830aa200740138029802e00b2013c001001211942188011086a006c241801d002e0bc4165800502360aa4151805f001d007622f811a803700242328001086212b4008847308e211fc014819680230024000801100360074242848b0a36148c28a802b06e21a2200ec5ef0037131400d8af900922a5a00dc4cb00220024234811904a6006c3d9805c8037002400884690232094c205800110b613142658057055612241e28bcd058a027c0f9812b003a1a72008c011098a1d6c1d14011801200042f78485091611cc01580e305e1002601c80090002059c00d87cb00ee009c0088bcc804f00e40134009801200bc26287ff0072016c4a981a50076013c38687a10086118c17a8a19143e018c18e8aad1409010e00481a500361f1c228808100022ea4156883c805f00240178039003601fc0b387cb14d230445e64039899600240178ac106560d4200dc0090072006c26581430a1900ee0d2850a8037006c38a403980720b04285800506fd00e600489530aea0b0200dc01b005a14341e58506805f254c532401b805a1314004802f0a160cac0d2400980022ea4223806500360024191822d0a1500261be8009004f013c38a400980022ea4032801b06fa111c00c806d0892142c54b875100122be4023804300ae03d40778027024e0a8c4178670801300041be8045088e00045d480650036142c3a8837d14d200640368449090202ec01c873115522aac0938301037e002401d81ff005a0ae4342403988fa2ea4553803903aa1c5200dc53f165a11c458584c508920004532850d013a006c026884510ba07f2026c03708e20bc43f18b9115521b240264065888e11242bc80650cd62a5a032c37d088e11242bc80190002020c3c8812080b7138c305804f06a21c52027c00100ae1514027819f00b5013e017802c807317dc228402f8002005c115822304de015c3988083088e0014082400186de00e400c836f086600bc58585570a360004244818d009d00be1b784330aae191400085c1005e1432031c14d143d018600b800517c9017e02f832f063227ba02fc317119d01761628bcc80b7089c5e6402f890213141af802f027d01562658bcc80a3152c5e6404f86ba293c24740338a961454289801f0bfe0ebc2a8401f8c6e007c57e811d003e2bf400b8032803f013c00f800500a20d943694051802e016a027c01f00b609a413880170d81007e02a801f060e016c00b854b0a5e15441f08a8b04d2198435e804f00a21ada02dc01f00661544183854b0a720f84297805504da199436d86df00a21b6202ac0050da901461c885cd05ea0dda00fc01f05e6152a00fc0050b7200ca009c13d002627ac18d88ca80371314585847100aa0082007cbe5055210bc4668985021e003c06780c700b600ca007c2a917ca003c21788cc801f0aa400788230dc9003e154800f17ca269412289850036007c2a2855d0f6e20ea00fcbe50552091400789a5130a006c5f282a9125e1edc41d801f00a21fbc0e683f30be5006e2e08b3513420734084801a80b71fbc080401f85521574151883a801f0aa4007801f066e007c007805d0ee22f945f181e10d3e1a8413386a2803f016c007c7710c8200cc1548be500be2aec0c0801f041e2334030819d17ba003c06e8b9505a6279418789ec80c31dc41548be500be2d444e68abb00f226cc436806103a224bc0178067149201aa02fc6410ee20aa45f2805f17c60784030c2110d59017e6098b5680bb29740dd405b94ba06e202ac50d0092121201cc4cb06a20e0458d40018a36259c01c8a6f000212142418055012e0aac21381a706260ca419a843f0bce049202ac05500861ecc03c859903c501560d380210666144418984268043000c49385d48003155402d80010902076c1af400180b62d6401c851b068a073424482e505c6300412b825900ba079c0e3892300422ef40008427092a056c02a405d839a025c02e81d900060ce421382c900be12542ba84250925017e09183dc80b7146c02d81e50912078404b87b305ed016e2aa848106be1554240835914ee0aac32940398072016c24088988073193421d806500721fa42db80a700be01843e884890b9e155a02fc7e90b6e029c032843b0619016e0d582070fd2029c2db4035833e12b408180350915004600c8ae3026a1ef40084059800a1b0c13486d4809f1ae4134862c8097012c027831b062622b2027c993065a22aa026c47705fd012e13188ae807f1c3433884a90e0100ce002863e805b00140ea40298c32) (ReplayFast.packedGroup 4 0x1a440068af900a500360038a910019004637a800f07c61bfa006c03d00ee0014082800d0515001e00387148017272415d8980801318dc366826d0db9001e0148006800300042658019003e0f840088b1316aa152c00b800b0a26145400e817f0906065416f82f1149200b401082390112002200dc0590c6d006600c8001099207241a8401989961432005c00b155221740d584ac8003006c30e801b090a067c3e7800109ee00140288551003214ec01086db04ce00c2010c00109ee00ba00dc4cb0f9e2fc400d80330f9e015200dc00500ae132c3e78001179a2dbc00d82a3055200844c140338c92200a018c00109ee0064365402f80321ae2016c00109ee00643794009801219a2013c85301ae201a012ca910c6d0086371867102de1c1a00fca9505820104162401b83d20a4200cc7130032002426583e10dfa1b9429580030a9614542bb84830d5e0b7c445859b1645006600484cb0782104c31d84c9029e006424e8413077500660b5804a8023132c0194009899603ac00b83e10daa1b0c11b80090826152c3e786fd0a2614542418485003a065455481b505e229243394009802e1b0c1348636800f001439a4003800a297a000c0190006000400884c5097a001c00d800915e61f3c1494009800a09ac3ab84d8800f0024003401b8052))) (q (ReplayFast.packedGroup 3 0x1c000800700fe01f40178bc9001a0074013801700c2003c389801509e6004c06584810e72094c08a801f0021002e00b8061001e260400589e313ce115c36e402f9582001a00ec061003900b608285f3157d008e46888bf09fa232a00fc6e502de19ca00cc0170551003e0308007002e001400c884b003e10545df880d0a3214e400682a9000212040148023049e008400788d1064a27a2014c029005a232419289ec805b0c2c18788cc80532794463831913c1008643a870e803f00141548005000e212c00ec63717de17a40864019800e0064002884b003a07bc128401d800e0064002884b17dd00660998006801b) (q (ReplayFast.packedGroup 2 0x14003800b004a003c00b810700120aa4030800d000e0004389838b1306043c465400b8032002c017800d00c200b403f8305003a004401481150fcd002e003800d00c200bc016807f060a00440b2807d002e0fcc00580010e2613cc0108023061e27c2008c00d005e01845e480110be6094c24080128023) (ReplayFast.packedGroup 0 0x50002000a002c0010036001c1608a9102c600ac07680aa8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21484 : (runProg 6 (evenMask 217) (s21484,get4 s21484 0) p21484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h75 h80 h84 h93 h94 h100 h104 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u29 := (R (R (R (R (R Z5114 u20 20) u63 63) u84 84) u93 93) u127 127)
  have u45 := (R (R (R (R (R Z5171 u20 20) u63 63) u84 84) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s21484 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6260,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1161 71),Z7800,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u36 Z2262 36),Z3833⟩,⟨⟨(R u71 Z332 71),Z6664,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 (R Z1420 u20 20) 28),(R u114 Z2602 114),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z6886 u80 80),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,(R (R Z1814 u67 67) u100 100),(R Z2899 u64 64),(R (R Z5163 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z7453 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2023 71),Z3390,(R (R Z5746 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6340 u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1212,Z7830,Z1212,Z1212⟩,(R Z2294 u100 100),Z3881⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z6743 u104 104),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,Z1553,Z2646,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u45 (R u29 Z609 29) 45),Z6925,(R u45 (R u29 Z609 29) 45),(R u45 (R u29 Z609 29) 45)⟩,(R u36 Z1831 36),(R u121 Z2961 121),Z5245⟩,⟨⟨(R u114 Z909 114),Z7535,(R u114 Z909 114),(R u114 Z909 114)⟩,(R Z2131 u109 109),Z3550,(R (R Z5816 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z6448,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u121 Z1276 121),(R u45 Z2402 45),Z4828⟩,⟨⟨Z467,Z6831,Z467,Z467⟩,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R u36 Z2674 36),(R (R Z5086 u20 20) u84 84)⟩,⟨⟨Z683,Z7059,Z683,Z683⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R u121 Z3059 121),Z5377⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z7680 u104 104),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,Z2189,Z3696,Z5984⟩⟩,⟨⟨⟨Z291,Z6528,Z291,Z291⟩,(R u75 Z1384 75),(R (R Z2480 u46 46) u64 64),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z487,(R Z6864 u104 104),Z487,Z487⟩,(R u36 Z1723 36),(R u62 Z2792 62),(R (R Z5124 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),Z7169,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1977,Z3326,Z5610⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z7769,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2242,Z3759,Z6056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6276 u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1169 71),(R Z7809 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2274,Z3860⟩,⟨⟨(R u7 Z336 7),(R Z6684 u104 104),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R u29 Z1469 29) u61 61),(R (R (R u114 Z2611 114) u118 118) u122 122),Z5005⟩,⟨⟨Z557,Z6890,Z557,Z557⟩,(R u36 Z1819 36),(R (R Z2926 u118 118) u128 128),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z7460 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2044,Z3470,Z5754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6380,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1224,Z7838,Z1224,Z1224⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R u65 Z421 65),(R Z6785 u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1601 u93 93) u127 127),Z2652,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z6939 u80 80),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,(R u36 Z1835 36),(R u62 (R u57 Z2966 57) 62),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7607 u104 104),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z2164,Z3585,(R (R Z5852 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z6468,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,Z1313,Z2434,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z473,Z6849,Z473,Z473⟩,(R u1 Z1672 1),Z2697,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z7071 u80 80),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z1928,(R Z3092 u64 64),(R (R Z5389 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z7697,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u75 Z2219 75),Z3712,Z6004⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6580,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u28 Z1397 28),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z4912 u20 20) u84 84)⟩,⟨⟨Z491,Z6868,Z491,Z491⟩,(R u114 Z1755 114),Z2857,(R (R Z5141 u20 20) u84 84)⟩,⟨⟨Z762,(R (R Z7302 u80 80) u104 104),Z762,Z762⟩,(R u7 Z1987 7),Z3351,Z5623⟩,⟨⟨Z1129,Z7775,Z1129,Z1129⟩,(R u36 Z2247 36),Z3763,Z6080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6292,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),Z7821,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2281,Z3866⟩,⟨⟨(R u7 Z340 7),Z6704,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u62 (R u29 Z1509 29) 62),Z2620,Z5019⟩,⟨⟨(R u28 Z565 28),Z6895,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u36 Z1823 36),(R (R u57 Z2948 57) u61 61),(R (R Z5190 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z7465 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2086 57),Z3498,Z5772⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6408,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1231 u84 84),(R Z7846 u104 104),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u126 Z2386 126),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z6810,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,Z1606,Z2660,(R (R Z5073 u20 20) u84 84)⟩,⟨⟨Z653,(R Z7011 u104 104),Z653,Z653⟩,(R u36 Z1839 36),(R u57 Z3020 57),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨Z958,Z7634,Z958,Z958⟩,Z2175,Z3620,Z5930⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6484,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1339 u94 94) u122 122),(R (R Z2453 u109 109) u127 127),Z4869⟩,⟨⟨Z479,Z6855,Z479,Z479⟩,(R u65 Z1695 65),(R (R u53 Z2740 53) u61 61),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨Z705,(R (R Z7077 u80 80) u104 104),Z705,Z705⟩,(R Z1949 u46 46),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z5442 u63 63) u127 127)⟩,⟨⟨Z1079,Z7705,Z1079,Z1079⟩,(R u75 Z2224 75),Z3719,Z6020⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6596,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u28 Z1404 28),(R u121 (R u114 Z2535 114) 121),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u75 Z525 75),(R Z6875 u104 104),(R u75 Z525 75),(R u75 Z525 75)⟩,(R Z1760 u100 100),(R (R Z2875 u117 117) u127 127),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z777,(R Z7378 u104 104),Z777,Z777⟩,(R u7 Z1995 7),Z3372,(R (R Z5637 u63 63) u127 127)⟩,⟨⟨(R u7 Z1139 7),Z7781,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u36 Z2251 36),Z3823,Z6108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6316 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1205 u20 20),(R Z7826 u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2290 u100 100),Z3875⟩,⟨⟨(R u7 Z344 7),(R Z6716 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u62 Z1516 62),Z2632,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z587,Z6899,Z587,Z587⟩,(R u36 Z1827 36),(R u121 Z2957 121),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R u114 Z897 114),(R (R Z7479 u80 80) u104 104),(R u114 Z897 114),(R u114 Z897 114)⟩,(R u121 Z2117 121),Z3505,Z5800⟩⟩,⟨⟨⟨Z87,Z6428,Z87,Z87⟩,⟨(R u57 (R u29 Z1242 29) 57),Z7850,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,(R u126 Z2393 126),Z4774⟩,⟨⟨Z453,(R Z6824 u104 104),Z453,Z453⟩,Z1614,Z2664,(R (R Z5079 u20 20) u84 84)⟩,⟨⟨Z660,(R Z7027 u104 104),Z660,Z660⟩,(R u53 (R u45 Z1885 45) 53),(R u121 Z3046 121),(R (R Z5351 u63 63) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7668 u104 104),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2185 u122 122),Z3671,Z5968⟩⟩,⟨⟨⟨Z285,Z6508,Z285,Z285⟩,Z1352,Z2472,(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z483,Z6859,Z483,Z483⟩,(R u65 Z1703 65),(R u62 (R u53 Z2780 53) 62),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),Z7149,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1971 u104 104) u118 118),Z3318,(R (R Z5508 u63 63) u127 127)⟩,⟨⟨Z1105,(R Z7723 u104 104),Z1105,Z1105⟩,(R u75 Z2230 75),Z3739,Z6040⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6636 u104 104),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u28 Z1413 28),(R u121 Z2548 121),Z4935⟩,⟨⟨(R u75 Z535 75),Z6880,(R u75 Z535 75),(R u75 Z535 75)⟩,Z1803,Z2884,(R (R Z5154 u20 20) u84 84)⟩,⟨⟨Z811,(R Z7435 u80 80),Z811,Z811⟩,(R u71 Z2018 71),Z3384,(R (R Z5716 u63 63) u127 127)⟩,⟨⟨(R u7 Z1146 7),Z7792,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u36 Z2257 36),Z3827,Z6240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6264,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1163 71),Z7801,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2269,Z3854⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6668,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u29 Z1450 29),(R (R (R u114 Z2607 114) u118 118) u122 122),Z4963⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z6887,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,(R (R Z1815 u67 67) u100 100),(R Z2904 u64 64),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z7456 u80 80) u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2024 u104 104),Z3415,Z5750⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6344 u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1217,Z7832,Z1217,Z1217⟩,(R u45 Z2308 45),Z4749⟩,⟨⟨(R u1 Z392 1),(R Z6764 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u29 Z1554 29),Z2647,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u45 (R u29 Z615 29) 45),(R Z6927 u104 104),(R u45 (R u29 Z615 29) 45),(R u45 (R u29 Z615 29) 45)⟩,(R u36 Z1832 36),(R u121 Z2962 121),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u114 Z910 114),(R Z7557 u104 104),(R u114 Z910 114),(R u114 Z910 114)⟩,(R Z2157 u46 46),Z3570,(R (R Z5846 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z6452,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,(R u121 Z1277 121),(R u45 Z2403 45),Z4829⟩,⟨⟨Z469,Z6832,Z469,Z469⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u36 Z2683 36),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z687,Z7060,Z687,Z687⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R u121 Z3060 121),Z5379⟩,⟨⟨Z1050,Z7682,Z1050,Z1050⟩,Z2210,Z3707,Z5988⟩⟩,⟨⟨⟨Z292,Z6532,Z292,Z292⟩,(R u75 Z1386 75),Z2481,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z488,Z6865,Z488,Z488⟩,Z1743,Z2825,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z7298 u80 80),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,(R u7 Z1981 7),Z3328,Z5612⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7771 u104 104),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u36 Z2244 36),Z3760,Z6060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6280,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1171 71),(R Z7810 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2275,Z3861⟩,⟨⟨(R u7 Z337 7),(R Z6688 u104 104),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u29 Z1472 29) u61 61),(R (R (R u114 Z2612 114) u118 118) u122 122),Z5007⟩,⟨⟨(R u28 Z558 28),Z6892,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u36 Z1820 36),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z5184 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z7461 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u36 Z2047 36),Z3471,Z5759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6392,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1228,(R Z7843 u104 104),Z1228,Z1228⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z6786 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1602 u93 93) u127 127),Z2656,(R (R Z5070 u20 20) u84 84)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z6941 u80 80) u104 104),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,(R u36 Z1836 36),(R u62 (R u57 Z2971 57) 62),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z7613 u104 104),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z2167,Z3586,(R (R Z5867 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z6472,Z247,Z247⟩,Z1322,(R (R Z2448 u109 109) u127 127),Z4859⟩,⟨⟨Z476,(R Z6851 u104 104),Z476,Z476⟩,(R u65 Z1689 65),(R u114 Z2703 114),(R (R Z5093 u20 20) u84 84)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z7073 u80 80),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z1937,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z5402 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z7700 u104 104),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,Z2220,Z3713,Z6008⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6584 u104 104),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u28 Z1398 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z492,(R Z6869 u104 104),Z492,Z492⟩,Z1756,Z2858,(R (R Z5143 u20 20) u84 84)⟩,⟨⟨Z770,Z7339,Z770,Z770⟩,(R u7 Z1990 7),Z3353,(R (R Z5624 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z7777 u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2248,Z3784,(R Z6084 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6300 u80 80),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1182,(R Z7823 u104 104),Z1182,Z1182⟩,Z2284,Z3868⟩,⟨⟨(R u7 Z341 7),Z6708,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u62 (R u29 Z1510 29) 62),Z2623,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u75 Z574 75),(R Z6896 u104 104),(R u75 Z574 75),(R u75 Z574 75)⟩,(R u36 Z1824 36),(R u121 Z2954 121),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z859,(R (R Z7469 u80 80) u104 104),Z859,Z859⟩,(R u57 (R u45 Z2089 45) 57),Z3500,(R (R Z5773 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6416,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1233 u84 84),(R Z7847 u104 104),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u126 Z2388 126),(R (R Z4765 u20 20) u84 84)⟩,⟨⟨(R u65 Z430 65),Z6811,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1608,Z2661,(R (R Z5075 u20 20) u84 84)⟩,⟨⟨Z654,Z7014,Z654,Z654⟩,Z1871,(R u57 Z3021 57),Z5324⟩,⟨⟨Z961,Z7656,Z961,Z961⟩,Z2177,Z3645,Z5942⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6488,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2454,Z4874⟩,⟨⟨Z480,Z6856,Z480,Z480⟩,(R u65 Z1698 65),(R (R u53 Z2741 53) u61 61),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z7078 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1950 u46 46),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z5463 u63 63) u127 127)⟩,⟨⟨Z1089,(R Z7707 u104 104),Z1089,Z1089⟩,(R u75 Z2225 75),Z3733,Z6024⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6600,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u28 Z1406 28),(R u121 (R u114 Z2541 114) 121),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u75 Z526 75),(R Z6876 u104 104),(R u75 Z526 75),(R u75 Z526 75)⟩,Z1765,(R Z2876 u127 127),(R (R Z5148 u20 20) u84 84)⟩,⟨⟨Z779,Z7379,Z779,Z779⟩,(R u7 Z1996 7),Z3373,(R (R Z5646 u63 63) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z7783,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2252,Z3824,(R Z6112 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6324 u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1206,Z7827,Z1206,Z1206⟩,Z2291,Z3876⟩,⟨⟨(R u71 Z361 71),Z6732,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u62 Z1518 62),Z2634,(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z6900,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,(R u36 Z1828 36),(R u121 Z2958 121),Z5219⟩,⟨⟨(R u114 Z899 114),(R (R Z7481 u80 80) u104 104),(R u114 Z899 114),(R u114 Z899 114)⟩,(R u121 Z2119 121),Z3531,(R (R Z5801 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z6432 u104 104),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u121 Z1265 121),Z7851,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2394 126),Z4797⟩,⟨⟨Z456,Z6825,Z456,Z456⟩,(R u28 Z1623 28),Z2665,(R (R Z5081 u20 20) u84 84)⟩,⟨⟨Z663,(R Z7029 u104 104),Z663,Z663⟩,Z1898,(R u121 Z3047 121),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z7669,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R Z2186 u122 122),Z3674,(R Z5972 u80 80)⟩⟩,⟨⟨⟨Z288,Z6512,Z288,Z288⟩,Z1378,(R (R Z2475 u46 46) u64 64),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z484,Z6860,Z484,Z484⟩,(R u65 Z1704 65),(R u62 (R u53 Z2781 53) 62),(R (R Z5118 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z7154,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1973 u104 104) u118 118),Z3319,Z5601⟩,⟨⟨Z1108,Z7728,Z1108,Z1108⟩,Z2232,Z3754,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6644,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 (R Z1415 u20 20) 28),(R u114 Z2589 114),Z4939⟩,⟨⟨(R u75 Z538 75),Z6881,(R u75 Z538 75),(R u75 Z538 75)⟩,Z1805,Z2885,(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z7439 u80 80) u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2019 71),Z3385,(R (R Z5724 u63 63) u127 127)⟩,⟨⟨(R u7 Z1148 7),Z7793,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2258,Z3829,Z6244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6268,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1165 71),Z7802,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2271,Z3858⟩,⟨⟨Z334,Z6672,Z334,Z334⟩,(R u29 Z1459 29),(R (R (R u114 Z2608 114) u118 118) u122 122),Z4989⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z6888,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,(R (R Z1816 u67 67) u100 100),Z2911,(R (R Z5175 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z7457 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u36 Z2041 36),Z3456,(R (R Z5751 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6348 u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1222,(R Z7833 u104 104),Z1222,Z1222⟩,(R u45 Z2310 45),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z6774 u104 104),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,Z1584,Z2649,(R (R Z5064 u20 20) u84 84)⟩,⟨⟨(R u45 (R u29 Z618 29) 45),(R Z6937 u80 80),(R u45 (R u29 Z618 29) 45),(R u45 (R u29 Z618 29) 45)⟩,(R u36 Z1833 36),(R u121 Z2963 121),Z5265⟩,⟨⟨(R Z911 u84 84),Z7601,(R Z911 u84 84),(R Z911 u84 84)⟩,(R Z2159 u46 46),Z3581,Z5850⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z6460,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,Z1288,(R Z2426 u63 63),Z4836⟩,⟨⟨Z470,(R Z6834 u104 104),Z470,Z470⟩,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R u114 Z2693 114),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨Z696,Z7061,Z696,Z696⟩,Z1924,Z3071,Z5380⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z7683,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R Z2213 u11 11),Z3708,Z5996⟩⟩,⟨⟨⟨Z293,Z6572,Z293,Z293⟩,(R Z1389 u92 92),(R (R Z2503 u80 80) u128 128),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z489,Z6866,Z489,Z489⟩,(R u114 Z1744 114),(R u53 Z2826 53),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z7299 u80 80),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,(R u7 Z1984 7),Z3335,Z5615⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7772,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2245,Z3761,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6284,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),Z7812,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2278,Z3862⟩,⟨⟨(R u7 Z338 7),Z6692,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u62 (R u29 Z1504 29) 62),Z2613,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u28 Z560 28),Z6893,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u36 Z1821 36),(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z7463 u80 80) u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2054,Z3472,(R (R Z5760 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6400,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1229 u84 84),(R Z7844 u104 104),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R Z4759 u20 20) u84 84)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z6788 u80 80) u104 104),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,(R (R Z1603 u93 93) u127 127),Z2657,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z6988,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R u36 Z1837 36),(R u62 (R u57 Z2972 57) 62),Z5310⟩,⟨⟨(R Z943 u3 3),Z7627,(R Z943 u3 3),(R Z943 u3 3)⟩,Z2171,Z3589,(R (R Z5868 u63 63) u127 127)⟩⟩,⟨⟨⟨Z262,(R Z6476 u104 104),Z262,Z262⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2450 u109 109) u127 127),Z4866⟩,⟨⟨Z477,Z6852,Z477,Z477⟩,(R u65 Z1692 65),(R (R Z2717 u84 84) u100 100),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R Z703 u94 94),(R Z7074 u80 80),(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1945 u46 46),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5416 u63 63) u127 127)⟩,⟨⟨Z1076,Z7701,Z1076,Z1076⟩,(R u75 Z2222 75),Z3715,(R Z6012 u104 104)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6588,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u28 Z1400 28),Z2507,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u75 Z522 75),Z6872,(R u75 Z522 75),(R u75 Z522 75)⟩,(R u114 Z1757 114),(R (R Z2872 u117 117) u127 127),(R (R Z5145 u20 20) u84 84)⟩,⟨⟨Z771,Z7366,Z771,Z771⟩,(R u7 Z1992 7),Z3355,Z5635⟩,⟨⟨(R u7 Z1135 7),Z7778,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2249,Z3806,Z6092⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6304 u80 80),Z35,Z35⟩,⟨Z1197,(R Z7824 u104 104),Z1197,Z1197⟩,Z2287,Z3873⟩,⟨⟨(R u7 Z342 7),Z6713,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u62 Z1513 62),Z2626,(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R u75 Z576 75),Z6897,(R u75 Z576 75),(R u75 Z576 75)⟩,(R u36 Z1825 36),(R u121 Z2955 121),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z864,(R Z7470 u80 80),Z864,Z864⟩,(R u57 (R u45 Z2095 45) 57),Z3501,(R (R Z5787 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6420,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1234 u84 84),(R Z7848 u104 104),(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u126 Z2390 126),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨Z440,(R Z6813 u104 104),Z440,Z440⟩,(R u28 Z1611 28),Z2662,(R (R Z5077 u20 20) u84 84)⟩,⟨⟨Z655,(R Z7017 u104 104),Z655,Z655⟩,(R u45 Z1876 45),(R u57 Z3022 57),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z7661,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2180,Z3649,Z5956⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6492,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1341,Z2459,(R (R Z4875 u63 63) u127 127)⟩,⟨⟨Z481,Z6857,Z481,Z481⟩,(R u65 Z1700 65),(R (R u53 Z2744 53) u61 61),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z713 7),Z7114,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1957,(R u126 Z3198 126),(R (R Z5480 u63 63) u127 127)⟩,⟨⟨Z1098,(R Z7713 u104 104),Z1098,Z1098⟩,Z2226,Z3735,Z6028⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6628,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u28 Z1407 28),(R u121 (R u114 Z2542 114) 121),Z4924⟩,⟨⟨(R u75 Z529 75),(R Z6877 u104 104),(R u75 Z529 75),(R u75 Z529 75)⟩,(R u36 Z1773 36),(R (R Z2877 u117 117) u127 127),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨Z782,Z7392,Z782,Z782⟩,(R u7 Z1997 7),Z3375,(R (R Z5651 u63 63) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z7787 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u36 Z2253 36),Z3825,Z6168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6328 u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1207 u20 20),Z7828,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2292 u100 100),Z3877⟩,⟨⟨(R u71 Z363 71),(R Z6733 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u62 Z1519 62),Z2643,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z599,Z6923,Z599,Z599⟩,(R u36 Z1829 36),(R u121 Z2959 121),Z5237⟩,⟨⟨Z907,(R Z7484 u80 80),Z907,Z907⟩,(R u121 Z2123 121),Z3545,(R (R Z5810 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,Z6440,Z178,Z178⟩,(R u121 Z1270 121),(R Z2396 u109 109),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z459,Z6827,Z459,Z459⟩,(R (R (R Z1653 u80 80) u92 92) u94 94),Z2666,(R (R Z5083 u20 20) u84 84)⟩,⟨⟨Z666,Z7032,Z666,Z666⟩,(R (R Z1920 u69 69) u117 117),(R u121 Z3048 121),Z5373⟩,⟨⟨(R Z969 u67 67),Z7671,(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z2187 u122 122),Z3675,Z5976⟩⟩,⟨⟨⟨Z289,(R Z6516 u104 104),Z289,Z289⟩,(R u75 Z1379 75),(R (R Z2477 u46 46) u64 64),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨Z485,Z6861,Z485,Z485⟩,Z1706,(R u62 Z2786 62),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z7163 u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1974 u104 104) u118 118),Z3320,(R (R Z5607 u63 63) u127 127)⟩,⟨⟨Z1114,Z7729,Z1114,Z1114⟩,(R u75 Z2233 75),Z3756,Z6048⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6652,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1417 28),(R u114 Z2590 114),Z4949⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z6883,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,Z1808,Z2888,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z7440 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2021 71),Z3386,Z5736⟩,⟨⟨(R u7 Z1149 7),(R Z7798 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u36 Z2259 36),Z3830,Z6248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6272,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1167 71),(R Z7808 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2272,Z3859⟩,⟨⟨(R u7 Z335 7),(R Z6680 u104 104),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u29 Z1461 29),(R (R u114 Z2610 114) u122 122),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z546,Z6889,Z546,Z546⟩,(R Z1817 u67 67),(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z7458 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u36 Z2042 36),Z3469,(R (R Z5752 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6376,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1223,(R Z7835 u104 104),Z1223,Z1223⟩,(R u45 Z2313 45),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),(R Z6784 u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1585,Z2651,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6938 u80 80),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u36 Z1834 36),(R (R u121 Z2964 121) u122 122),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z7605,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R Z2162 u46 46),Z3583,(R (R Z5851 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z6464,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,(R u28 Z1302 28),Z2432,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z472,Z6848,Z472,Z472⟩,Z1659,(R u114 Z2694 114),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z7063 u104 104),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1925,(R u28 Z3091 28),(R (R Z5381 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z7684,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2217,Z3710,Z6000⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6576,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u28 Z1395 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z490,Z6867,Z490,Z490⟩,(R u114 Z1746 114),(R Z2850 u63 63),(R (R Z5139 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7300 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1986 7),Z3337,(R (R Z5616 u63 63) u127 127)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7773,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2246,Z3762,Z6076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),Z7813,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2280,Z3863⟩,⟨⟨(R u7 Z339 7),Z6700,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u62 (R u29 Z1507 29) 62),Z2619,Z5016⟩,⟨⟨(R u28 Z563 28),Z6894,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u36 Z1822 36),(R u57 Z2940 57),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z7464 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2083,Z3495,Z5769⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6404,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1230 u84 84),(R Z7845 u104 104),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z6791 u80 80),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,(R (R Z1605 u93 93) u127 127),Z2658,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z652,Z7005,Z652,Z652⟩,(R u36 Z1838 36),Z3018,(R (R Z5311 u63 63) u127 127)⟩,⟨⟨Z954,Z7628,Z954,Z954⟩,Z2173,Z3613,(R (R Z5872 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z6480,Z267,Z267⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2451 u109 109) u127 127),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z478,Z6854,Z478,Z478⟩,(R u65 Z1694 65),(R u53 Z2735 53),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z7075 u80 80),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R Z1948 u46 46),(R (R Z3121 u92 92) u122 122),(R (R Z5417 u63 63) u127 127)⟩,⟨⟨Z1077,Z7702,Z1077,Z1077⟩,Z2223,Z3716,Z6016⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6592,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1401 28),(R u57 (R u53 Z2518 53) 57),(R (R Z4918 u20 20) u84 84)⟩,⟨⟨(R u75 Z523 75),(R Z6874 u104 104),(R u75 Z523 75),(R u75 Z523 75)⟩,(R u114 Z1758 114),(R (R Z2873 u117 117) u127 127),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨Z774,(R Z7372 u104 104),Z774,Z774⟩,(R u7 Z1993 7),Z3357,Z5636⟩,⟨⟨(R u7 Z1137 7),Z7780,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u36 Z2250 36),Z3822,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6308 u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1203 u20 20),(R Z7825 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2289 u100 100),Z3874⟩,⟨⟨(R u7 Z343 7),Z6715,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u62 Z1515 62),Z2631,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u75 Z581 75),Z6898,(R u75 Z581 75),(R u75 Z581 75)⟩,(R u36 Z1826 36),(R u121 Z2956 121),Z5205⟩,⟨⟨(R Z885 u20 20),(R Z7472 u80 80),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u121 Z2112 121),Z3503,(R (R Z5788 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6424,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),Z7849,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2391 126),(R (R (R (R Z4767 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z452,Z6821,Z452,Z452⟩,(R u28 Z1612 28),Z2663,(R (R Z5078 u20 20) u84 84)⟩,⟨⟨Z657,Z7018,Z657,Z657⟩,(R u53 (R u45 Z1879 45) 53),(R u57 Z3032 57),Z5342⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7662 u104 104),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2183 u122 122),Z3653,Z5960⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6500,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u28 Z1346 28),Z2463,Z4887⟩,⟨⟨Z482,(R Z6858 u104 104),Z482,Z482⟩,(R u65 Z1701 65),(R u62 (R u53 Z2774 53) 62),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),Z7124,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1968,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R Z5502 u63 63) u127 127)⟩,⟨⟨Z1103,Z7714,Z1103,Z1103⟩,(R u75 Z2228 75),Z3737,Z6032⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6632,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 Z1410 28),(R u121 Z2547 121),Z4934⟩,⟨⟨(R u75 Z531 75),Z6879,(R u75 Z531 75),(R u75 Z531 75)⟩,(R Z1791 u3 3),Z2878,(R (R Z5152 u20 20) u84 84)⟩,⟨⟨Z783,(R Z7430 u80 80),Z783,Z783⟩,(R u71 Z2016 71),Z3382,(R (R Z5652 u63 63) u127 127)⟩,⟨⟨(R u7 Z1145 7),(R Z7789 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u36 Z2256 36),Z3826,(R Z6236 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6332 u80 80) u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1210,Z7829,Z1210,Z1210⟩,(R Z2293 u100 100),Z3878⟩,⟨⟨(R u71 Z366 71),Z6739,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u62 Z1520 62),Z2645,(R (R Z5057 u20 20) u84 84)⟩,⟨⟨(R u45 Z606 45),Z6924,(R u45 Z606 45),(R u45 Z606 45)⟩,(R u36 Z1830 36),(R u121 Z2960 121),Z5244⟩,⟨⟨(R u114 Z908 114),(R Z7485 u80 80),(R u114 Z908 114),(R u114 Z908 114)⟩,(R u121 Z2125 121),Z3547,(R (R Z5815 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6444,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u121 Z1271 121),Z2401,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z461,Z6830,Z461,Z461⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u36 Z2672 36),(R (R Z5085 u20 20) u84 84)⟩,⟨⟨(R Z675 u46 46),Z7033,(R Z675 u46 46),(R Z675 u46 46)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R u121 Z3058 121),Z5375⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z7678 u104 104),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,(R Z2188 u122 122),Z3689,Z5980⟩⟩,⟨⟨⟨Z290,Z6524,Z290,Z290⟩,(R u75 Z1381 75),(R Z2479 u64 64),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z486,Z6862,Z486,Z486⟩,Z1712,(R u62 Z2787 62),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z7167,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,(R (R Z1976 u104 104) u118 118),Z3322,Z5608⟩,⟨⟨(R Z1123 u94 94),Z7732,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2236,Z3758,Z6052⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6656 u104 104),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 (R Z1419 u20 20) 28),(R u114 Z2596 114),Z4950⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z6885,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,(R (R Z1813 u67 67) u100 100),Z2897,(R (R Z5158 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z7441 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2022 71),Z3388,(R (R Z5737 u63 63) u127 127)⟩,⟨⟨(R u71 Z1158 71),Z7799,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u36 Z2260 36),Z3831,Z6252⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21484 ok21484)
