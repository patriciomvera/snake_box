import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s18071 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116559775957036) (lf 286725) (lf 286725)) (node (lf 12819226795) (lf 738672804676943880) (lf 12819226795) (lf 12819226795)) (lf 140202699612367) (lf 3383707)) (node (node (lf 1302667) (lf 1026926274868150330) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 6125012663782550487052) (lf 1564735) (lf 1564735)) (lf 15973761194) (lf 105557411708939)) (node (node (lf 120407060603027) (lf 123158724870216) (lf 120407060603027) (lf 120407060603027)) (node (lf 1646665) (lf 6493992586751244533782) (lf 1646665) (lf 1646665)) (lf 2039929) (lf 85767678656540)) (node (node (lf 55528357437477) (lf 1026940568519524438) (lf 55528357437477) (lf 55528357437477)) (node (lf 6376054807) (lf 891813893100847152) (lf 6376054807) (lf 6376054807)) (lf 3244337) (lf 475176))) (node (node (node (lf 1597587) (lf 9150566939844758159404) (lf 1597587) (lf 1597587)) (node (lf 12953460881) (lf 108856349032456) (lf 12953460881) (lf 12953460881)) (lf 15101313232) (lf 954848892238331932)) (node (node (lf 3288604689) (lf 17046683706) (lf 3288604689) (lf 3288604689)) (node (lf 1144019871287656606) (lf 891813890684928012) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 17114718415) (lf 954868679756480523)) (node (node (lf 121506572230797) (lf 8412697192288196706376) (lf 121506572230797) (lf 121506572230797)) (node (lf 14698537163) (lf 6272640667264605274138) (lf 14698537163) (lf 14698537163)) (lf 14093884496544902529118) (lf 1116978477548388380)) (node (node (lf 819750800901554310) (lf 9371981942711529554020) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 696393) (lf 8191246189211708604484) (lf 696393) (lf 696393)) (lf 3277119) (lf 15033172008))) (node (node (node (lf 188423) (lf 7379562420672666271798) (lf 188423) (lf 188423)) (node (lf 11437512784544503578662) (lf 891803990382395400) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15369789637) (lf 9060401192)) (node (node (lf 1220629) (lf 1144040757645852730) (lf 1220629) (lf 1220629)) (node (lf 106115490054320) (lf 738671705165398036) (lf 106115490054320) (lf 106115490054320)) (lf 679987) (lf 14227767307)) (node (node (lf 4228112407) (lf 15301640278) (lf 4228112407) (lf 4228112407)) (node (lf 16040845519) (lf 114361557975072) (lf 16040845519) (lf 16040845519)) (lf 3547567) (lf 8412670146501176623132)) (node (node (lf 11745452195) (lf 1103496269055787046) (lf 11745452195) (lf 11745452195)) (lf 122610245066955) (lf 3318163) (lf 1144037459110920232))) (node (node (node (lf 1155085) (lf 9150539923744552026166) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 999903577189629960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076870067985174806694) (lf 94567328825388)) (node (node (lf 100066162565254) (lf 954868679890862144) (lf 100066162565254) (lf 100066162565254)) (node (lf 125908377182341) (lf 882806691967041556) (lf 125908377182341) (lf 125908377182341)) (lf 8121147495) (lf 123154362794070)) (node (node (lf 2885984291) (lf 136354877866086) (lf 2885984291) (lf 2885984291)) (node (lf 14698569875) (lf 7305793448880598712356) (lf 14698569875) (lf 14698569875)) (lf 3522845) (lf 94561892663336)) (node (node (lf 792728653582860428) (lf 891789696731021320) (lf 792728653582860428) (lf 792728653582860428)) (lf 14832853205) (lf 3375481) (lf 1035922479140782124)))) (node (node (node (node (lf 1106053) (lf 125355869110316) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 855766396733407240) (lf 16040583343) (lf 16040583343)) (lf 1144037465621479582) (lf 85771235426332)) (node (node (lf 1695879) (lf 109956934729786) (lf 1695879) (lf 1695879)) (node (lf 69823350956079) (lf 7674539165976971395084) (lf 69823350956079) (lf 69823350956079)) (lf 7315693613) (lf 116553870163979)) (node (node (lf 981870491076804746) (lf 139651399532616) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5436416071) (lf 7305703369191469744150) (lf 5436416071) (lf 5436416071)) (lf 1040507) (lf 94568469331996)) (node (node (lf 125905692565637) (lf 1026943867054456918) (lf 125905692565637) (lf 125905692565637)) (node (lf 8120885333) (lf 1071961177267748926) (lf 8120885333) (lf 8120885333)) (lf 3424565) (lf 12885426216))) (node (node (node (lf 872488965) (lf 9150593961442522431532) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 747687700647411720) (lf 3959873587) (lf 3959873587)) (lf 1876195) (lf 1008892087766876188)) (node (node (lf 14027202705) (lf 1117009263874179130) (lf 14027202705) (lf 14027202705)) (node (lf 35738356162593) (lf 6051207677487115059220) (lf 35738356162593) (lf 35738356162593)) (lf 1958097) (lf 1026926277217255488)) (node (node (lf 990878240020267148) (lf 8412724213885960978504) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7449747535) (lf 882806692369694746) (lf 7449747535) (lf 7449747535)) (lf 140204310388959) (lf 8412580074508629049372)) (node (node (lf 8486322024707295297670) (lf 134703328296968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 991329) (lf 3506497) (lf 116554004594728))) (node (node (node (lf 1368199) (lf 9150449851752004452406) (lf 1368199) (lf 1368199)) (node (lf 105015777091751) (lf 882802288551657480) (lf 105015777091751) (lf 105015777091751)) (lf 1892455) (lf 125351036780555)) (node (node (lf 117108525670547) (lf 8265042170506912530496) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235326147) (lf 855765297221861396) (lf 15235326147) (lf 15235326147)) (lf 2023651) (lf 15033491552)) (node (node (lf 14966579355) (lf 123159932829786) (lf 14966579355) (lf 14966579355)) (node (lf 15101206729) (lf 999913472794427424) (lf 15101206729) (lf 15101206729)) (lf 3178765) (lf 1026906483659030556)) (node (node (lf 26941055131661) (lf 1103496271069052996) (lf 26941055131661) (lf 26941055131661)) (lf 999920078253867210) (lf 3424613) (lf 819749694074175532))) (node (node (node (lf 95118293082253) (lf 1035927976699150390) (lf 95118293082253) (lf 95118293082253)) (node (lf 16644513974) (lf 936857579513495560) (lf 16644513974) (lf 16644513974)) (lf 1892553) (lf 1008900880973791243)) (node (node (lf 188437) (lf 1035933474257289280) (lf 188437) (lf 188437)) (node (lf 8412670170696942895236) (lf 693636808134836246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523800663) (lf 126452897726550)) (node (node (lf 11476967587) (lf 1008922871206690900) (lf 11476967587) (lf 11476967587)) (node (lf 5704818709) (lf 7305703377987562766374) (lf 5704818709) (lf 5704818709)) (lf 3211559) (lf 94563771711528)) (node (node (lf 3288719403) (lf 81366008102920) (lf 3288719403) (lf 3288719403)) (lf 14832803997) (lf 3473785) (lf 8043645201829859950636)))) (node (node (node (node (lf 1597573) (lf 9150539918246993887276) (lf 1597573) (lf 1597573)) (node (lf 91880723694654925561987088) (lf 84664543035400) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6510338141) (lf 85771235573788)) (node (node (lf 7600842271574581133446) (lf 1144024264971190330) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691372703) (lf 891789696731185164) (lf 106115691372703) (lf 106115691372703)) (lf 1958119) (lf 119852807700491)) (node (node (lf 18143888236557) (lf 9150539933640156676168) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120437257) (lf 7305793441184017317910) (lf 44535120437257) (lf 44535120437257)) (lf 1007709) (lf 8264961085922410414108)) (node (node (lf 125355399856260) (lf 1144040757645852758) (lf 125355399856260) (lf 125355399856260)) (node (lf 794711) (lf 936857586492899398) (lf 794711) (lf 794711)) (lf 3359031) (lf 1144019866924613672))) (node (node (node (lf 10000375941) (lf 9150620983040286703660) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 882795691481792520) (lf 12282388627) (lf 12282388627)) (lf 1859747) (lf 1144000075715018763)) (node (node (lf 10403094675) (lf 126450683002938) (lf 10403094675) (lf 10403094675)) (node (lf 106115691421881) (lf 828744804740546580) (lf 106115691421881) (lf 106115691421881)) (lf 15973613744) (lf 1144019866924613643)) (node (node (lf 990895282651824268) (lf 14227783764) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14027448519) (lf 101166075904032) (lf 14027448519) (lf 14027448519)) (lf 140204243271902) (lf 8412616103305648078876)) (node (node (lf 26940786647049) (lf 1103472078591655956) (lf 26940786647049) (lf 26940786647049)) (lf 104576584825608357357961242) (lf 3227975) (lf 125351037157416))) (node (node (node (lf 106507) (lf 116560447045686) (lf 106507) (lf 106507)) (node (lf 135802102669479) (lf 107764488110088) (lf 135802102669479) (lf 135802102669479)) (lf 15504007367) (lf 819749699509993516)) (node (node (lf 116558702747794) (lf 116561118134336) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161633475) (lf 6125057704176870785044) (lf 14161633475) (lf 14161633475)) (lf 1859763) (lf 16643981323)) (node (node (lf 4362346527) (lf 139652607492186) (lf 4362346527) (lf 4362346527)) (node (lf 1728595) (lf 7305676355290286866468) (lf 1728595) (lf 1728595)) (lf 3211535) (lf 9371927859933582409756)) (node (node (lf 11068532857727317475340) (lf 693631310173929480) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1810525) (lf 3457383) (lf 8412535047308448284716))) (node (node (node (lf 774704907479523466) (lf 8486511180285328752694) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11585104751532957909034) (lf 666609712812425228) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16711983305) (lf 100064886734902)) (node (node (lf 2214764553) (lf 8412724209487914467392) (lf 2214764553) (lf 2214764553)) (node (lf 56630687899719) (lf 747680004065984534) (lf 56630687899719) (lf 56630687899719)) (lf 7986667575) (lf 1008926169741606923)) (node (node (lf 12013854883) (lf 8412697198885266473044) (lf 12013854883) (lf 12013854883)) (node (lf 117112149942421) (lf 936849888703545382) (lf 117112149942421) (lf 117112149942421)) (lf 3408169) (lf 1116987273641295912)) (node (node (lf 3154468903) (lf 101165002031112) (lf 3154468903) (lf 3154468903)) (lf 69825498701915) (lf 3375485) (lf 9371810775139363586092)))) (node (node (node (node (lf 1204363) (lf 1116987273641639980) (lf 1204363) (lf 1204363)) (node (lf 12953460911) (lf 96760244731912) (lf 12953460911) (lf 12953460911)) (lf 123710025212113) (lf 10469212171)) (node (node (lf 3288473613) (lf 15033172026) (lf 3288473613) (lf 3288473613)) (node (lf 140200551833775) (lf 7453250294686092181516) (lf 140200551833775) (lf 140200551833775)) (lf 17114718439) (lf 125351036928011)) (node (node (lf 10478164982626875817996) (lf 1026930672914841672) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13490512069) (lf 855768595756744730) (lf 13490512069) (lf 13490512069)) (lf 2007229) (lf 864776894657544220)) (node (node (lf 88858040197222780681601030) (lf 9150621008329054142554) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6510256201) (lf 7305793463174249873470) (lf 6510256201) (lf 6510256201)) (lf 3391803) (lf 1117002666804314152))) (node (node (node (lf 13221666949) (lf 100061329965110) (lf 13221666949) (lf 13221666949)) (node (lf 169328146415636) (lf 1071946878649925640) (lf 169328146415636) (lf 169328146415636)) (lf 1603340847750594596) (lf 105557411561483)) (node (node (lf 12013723795) (lf 1117015860944044090) (lf 12013723795) (lf 12013723795)) (node (lf 869299194305118384) (lf 6125012668180596998164) (lf 869299194305118384) (lf 869299194305118384)) (lf 1007715) (lf 1026930675263766600)) (node (node (lf 6375612447) (lf 126458065109076) (lf 6375612447) (lf 6375612447)) (node (lf 14966972619) (lf 891803990382395424) (lf 14966972619) (lf 14966972619)) (lf 1148553160883421374) (lf 123155772080156)) (node (node (lf 1400875) (lf 16443179040) (lf 1400875) (lf 1400875)) (lf 122610379350227) (lf 3490133) (lf 1117012562409111592))) (node (node (node (lf 1155211) (lf 136351656640566) (lf 1155211) (lf 1155211)) (node (lf 7010591510958326464662) (lf 130854232637448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577781959) (lf 11543863340)) (node (node (lf 5838921751) (lf 125357211287616) (lf 5838921751) (lf 5838921751)) (node (lf 55531042054213) (lf 6494001592850987663380) (lf 55531042054213) (lf 55531042054213)) (lf 2007269) (lf 116557561380948)) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (node (lf 14698586323) (lf 891813892295540772) (lf 14698586323) (lf 14698586323)) (lf 3293467) (lf 9371954881531346681884)) (node (node (lf 103915460059301) (lf 765688905285599240) (lf 103915460059301) (lf 103915460059301)) (lf 6510321749) (lf 3359091) (lf 900814488306401324))) (node (node (node (lf 1187975) (lf 9372062982216054931510) (lf 1187975) (lf 1187975)) (node (lf 12953559213) (lf 6051207673089068548108) (lf 12953559213) (lf 12953559213)) (lf 16040878251) (lf 954863185889493046)) (node (node (lf 1269787) (lf 9372062987713613070400) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 891795194289324054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114783975) (lf 774704900767809564)) (node (node (lf 1351717) (lf 8486529211176512684116) (lf 1351717) (lf 1351717)) (node (lf 1098995421161226388) (lf 828759099868315690) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3391789) (lf 12214255656)) (node (node (lf 11879702695) (lf 936830091722391560) (lf 11879702695) (lf 11879702695)) (lf 140202833862875) (lf 3473789) (lf 8043681230626878980140))))) (node (node (node (node (node (lf 548869) (lf 11543429164) (lf 548869) (lf 548869)) (node (lf 16040452267) (lf 747680004065902600) (lf 16040452267) (lf 16040452267)) (lf 140202699612319) (lf 3408255)) (node (node (lf 1433739) (lf 1035933474257109050) (lf 1433739) (lf 1433739)) (node (lf 35738356244535) (lf 7231817308207136849932) (lf 35738356244535) (lf 35738356244535)) (lf 15973564586) (lf 109955995090955)) (node (node (lf 711654513434574986) (lf 125357748158536) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 44535120453701) (lf 828752501456273430) (lf 44535120453701) (lf 44535120453701)) (lf 25233924214) (lf 1008892084880736284)) (node (node (lf 6778331173) (lf 1035947767908483158) (lf 6778331173) (lf 6778331173)) (node (lf 5839052823) (lf 7305793455477668479024) (lf 5839052823) (lf 5839052823)) (lf 3260721) (lf 5771837480))) (node (node (node (lf 1597603) (lf 9371927868729675431980) (lf 1597603) (lf 1597603)) (node (lf 864788446912544912) (lf 114354578259976) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101296848) (lf 85767678558219)) (node (node (lf 5436088337) (lf 116554004594746) (lf 5436088337) (lf 5436088337)) (node (lf 1144019871287591070) (lf 7305793435686459179020) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 17114718383) (lf 105558888153099)) (node (node (lf 103914386137229) (lf 8486484168583169130568) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698504387) (lf 7305676349792728727578) (lf 14698504387) (lf 14698504387)) (lf 14093884496544902529086) (lf 1144000075715264540)) (node (node (lf 1035923583015338118) (lf 134700106678280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 991317) (lf 8191291226307494019142) (lf 991317) (lf 991317)) (lf 3375425) (lf 15301640232))) (node (node (node (lf 319495) (lf 105565330604086) (lf 319495) (lf 319495)) (node (lf 11437512784544503578646) (lf 936839987327189000) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369789605) (lf 5771689995)) (node (node (lf 237589) (lf 1144050653250650170) (lf 237589) (lf 237589)) (node (lf 13356277955) (lf 747678904554356756) (lf 13356277955) (lf 13356277955)) (lf 13651140118577370775602) (lf 14228217940)) (node (node (lf 6375858207) (lf 15435874390) (lf 6375858207) (lf 6375858207)) (node (lf 12396644407632502259728) (lf 130854232637472) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3383707) (lf 9150539909450900865052)) (node (node (lf 783720904639398026) (lf 134703463465030) (lf 783720904639398026) (lf 783720904639398026)) (lf 122610245066907) (lf 3514795) (lf 1117018059967332392))) (node (node (node (lf 80999653353768227677749252) (lf 981884780365398070) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 136902151184567) (lf 891820483057057800) (lf 136902151184567) (lf 136902151184567)) (lf 1892581) (lf 981879282806915079)) (node (node (lf 819742003734659206) (lf 8265096213702441074752) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1026937276696404162) (lf 891813891221798932) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8121147479) (lf 123151745466379)) (node (node (lf 2886000675) (lf 139653412798566) (lf 2886000675) (lf 2886000675)) (node (lf 981901281160872082) (lf 7674737337554715590692) (lf 981901281160872082) (lf 981901281160872082)) (lf 3277089) (lf 864785690750451752)) (node (node (lf 846773498580123788) (lf 1071933684510195720) (lf 846773498580123788) (lf 846773498580123788)) (lf 14832853149) (lf 3408249) (lf 1116987273641410604)))) (node (node (node (node (lf 1138821) (lf 136350985551916) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 882787994900283400) (lf 1450033) (lf 1450033)) (lf 1144037465621381278) (lf 774704907143184412)) (node (node (lf 1433759) (lf 981894675969933370) (lf 1433759) (lf 1433759)) (node (lf 69823216705591) (lf 738667307118886924) (lf 69823216705591) (lf 69823216705591)) (lf 1957999) (lf 116557561364538)) (node (node (lf 981871590588432522) (lf 954873077937373256) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120453641) (lf 855785094336987158) (lf 44535120453641) (lf 44535120453641)) (lf 1007707) (lf 819740897981153308)) (node (node (lf 94569074278532) (lf 1117015860944044118) (lf 94569074278532) (lf 94569074278532)) (node (lf 712789) (lf 891820490707484740) (lf 712789) (lf 712789)) (lf 3473717) (lf 981890277923356712))) (node (node (node (lf 2483101701) (lf 9371954890327439704108) (lf 2483101701) (lf 2483101701)) (node (lf 3959840803) (lf 765702099425329160) (lf 3959840803) (lf 3959840803)) (lf 15369789603) (lf 1026906483658555399)) (node (node (lf 114361021636748) (lf 119852807929914) (lf 114361021636748) (lf 114361021636748)) (node (lf 175926223028272) (lf 6124994653782087483412) (lf 175926223028272) (lf 175926223028272)) (lf 1958065) (lf 1035933476472012864)) (node (node (lf 990895282651873428) (lf 9150593976835685220424) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7449731143) (lf 891813891624452122) (lf 7449731143) (lf 7449731143)) (lf 140204310388927) (lf 9150449837458353291292)) (node (node (lf 26940786663461) (lf 134703462531080) (lf 26940786663461) (lf 26940786663461)) (lf 991305) (lf 3522881) (lf 1117009263874179112))) (node (node (node (lf 1630343) (lf 109963377180726) (lf 1630343) (lf 1630343)) (node (lf 105015777091735) (lf 891809487940616200) (lf 105015777091735) (lf 105015777091735)) (lf 61029808136231) (lf 126452897726504)) (node (node (lf 117108525670533) (lf 8412616123096857378880) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624729795) (lf 882786895388737556) (lf 13624729795) (lf 13624729795)) (lf 2023635) (lf 15033524320)) (node (node (lf 12819095703) (lf 125358956118106) (lf 12819095703) (lf 12819095703)) (node (lf 14027399313) (lf 828753601907441700) (lf 14027399313) (lf 14027399313)) (lf 3195149) (lf 8265123215508996046876)) (node (node (lf 24741897609229) (lf 1103496271203270726) (lf 24741897609229) (lf 24741897609229)) (lf 999920078253867162) (lf 3457381) (lf 7084369473998944649260))) (node (node (node (lf 95118293049477) (lf 8412697182392592056374) (lf 95118293049477) (lf 95118293049477)) (node (lf 136352328261814) (lf 999907975236206600) (lf 136352328261814) (lf 136352328261814)) (lf 16711999689) (lf 1008900883859898412)) (node (node (lf 2214780937) (lf 1116998268757917760) (lf 2214780937) (lf 2214780937)) (node (lf 1026937276495052932) (lf 828747003898052630) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523800631) (lf 136348502523990)) (node (node (lf 12013838499) (lf 1026937269984608340) (lf 12013838499) (lf 12013838499)) (node (lf 12544200348022960848916) (lf 855785095410728998) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3227943) (lf 981879282806915112)) (node (node (lf 3288719399) (lf 738671705165299720) (lf 3288719399) (lf 3288719399)) (lf 1008927827197329564) (lf 3539321) (lf 8265006130714777223212)))) (node (node (node (node (lf 1204359) (lf 981879282807259180) (lf 1204359) (lf 1204359)) (node (lf 11215841098488869093392) (lf 101165404733448) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6510338081) (lf 864776894657298443)) (node (node (lf 1187857) (lf 14227767354) (lf 1187857) (lf 1187857)) (node (lf 140200686117047) (lf 936825693675978764) (lf 140200686117047) (lf 140200686117047)) (lf 2089199) (lf 119856096297018)) (node (node (lf 15944730714125) (lf 9371900862525073948744) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899512329) (lf 7674737329858134196246) (lf 4899512329) (lf 4899512329)) (lf 893021) (lf 8412535038512355262492)) (node (node (lf 1026915284114751620) (lf 8412724223781565628506) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8120885321) (lf 999907981276201030) (lf 8120885321) (lf 8120885321)) (lf 3424567) (lf 13422362664))) (node (node (node (lf 11074117765) (lf 9371981911925203976236) (lf 11074117765) (lf 11074117765)) (node (lf 100067571941522) (lf 891802890870751240) (lf 100067571941522) (lf 100067571941522)) (lf 1876069) (lf 94567328481320)) (node (node (lf 12013707411) (lf 1008926169741606970) (lf 12013707411) (lf 12013707411)) (node (lf 106115691421873) (lf 7010438369321756573716) (lf 106115691421873) (lf 106115691421873)) (lf 1007735) (lf 13422878792)) (node (node (lf 2214846491) (lf 119860995244116) (lf 2214846491) (lf 2214846491)) (node (lf 14966989007) (lf 891802890870751264) (lf 14966989007) (lf 14966989007)) (lf 140204243271870) (lf 116558702215196)) (node (node (lf 1333091880732508196) (lf 134702523645972) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 104576584825608357357895706) (lf 3293511) (lf 126450683002920))) (node (node (node (lf 221195) (lf 119858981978166) (lf 221195) (lf 221195)) (node (lf 105015642841255) (lf 108863999754248) (lf 105015642841255) (lf 105015642841255)) (lf 15504007335) (lf 94561892663307)) (node (node (lf 116558232961156) (lf 12885606464) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 6493992585651732906004) (lf 15235375299) (lf 15235375299)) (lf 1728691) (lf 16644137080)) (node (node (lf 4362346525) (lf 125359358771296) (lf 4362346525) (lf 4362346525)) (node (lf 5839167571) (lf 828759099465662500) (lf 5839167571) (lf 5839167571)) (lf 3260687) (lf 8412724189696705167388)) (node (node (lf 97318390292645) (lf 76967961526280) (lf 97318390292645) (lf 97318390292645)) (lf 6510321755) (lf 3285391) (lf 8486322023603420708908))) (node (node (node (lf 774704907278172292) (lf 8486529194683838267446) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11585104751532957909018) (lf 6051198665889813790732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 2040009) (lf 864791193073483830)) (node (node (lf 270357) (lf 9150593972437638709312) (lf 270357) (lf 270357)) (node (lf 98531217785703672605851654) (lf 792716001010778134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114800375) (lf 1144034160575987723)) (node (node (lf 15235080355) (lf 9150566961834990714964) (lf 15235080355) (lf 15235080355)) (node (lf 121510330671253) (lf 7305793449980110340134) (lf 121510330671253) (lf 121510330671253)) (lf 3457321) (lf 1144008871808172072)) (node (node (lf 7449468971) (lf 855765297221763080) (lf 7449468971) (lf 7449468971)) (lf 69825498701911) (lf 3391869) (lf 109962706092076)))) (node (node (node (node (lf 1335435) (lf 1144008871808516140) (lf 1335435) (lf 1335435)) (node (lf 106114751766673) (lf 12348293128) (lf 106114751766673) (lf 106114751766673)) (lf 123709958095056) (lf 10470121500)) (node (node (lf 5435957261) (lf 15301640250) (lf 5435957261) (lf 5435957261)) (node (lf 140200551833759) (lf 828759097855049740) (lf 140200551833759) (lf 140200551833759)) (lf 17114718415) (lf 139646432919563)) (node (node (lf 10478164980977407000588) (lf 1117002666804428872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14027399365) (lf 882790193923620890) (lf 14027399365) (lf 14027399365)) (lf 1810621) (lf 900805692213379100)) (node (node (lf 88859811084653856798556166) (lf 8486529217773582450784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8120967253) (lf 7674737351848366751806) (lf 8120967253) (lf 8120967253)) (lf 3440955) (lf 14227767336))) (node (node (node (lf 13221798021) (lf 1026920777309962294) (lf 13221798021) (lf 13221798021)) (node (lf 20669825044) (lf 101166210138120) (lf 20669825044) (lf 20669825044)) (lf 1603336999258325028) (lf 109960223064104)) (node (node (lf 14161207443) (lf 1144037459110920250) (lf 14161207443) (lf 14161207443)) (node (lf 106115624304824) (lf 7231817312605183361044) (lf 106115624304824) (lf 106115624304824)) (lf 1007699) (lf 1035937874518523976)) (node (node (lf 2080595991) (lf 136353669906516) (lf 2080595991) (lf 2080595991)) (node (lf 16040714443) (lf 104465953177632) (lf 16040714443) (lf 16040714443)) (lf 3187075) (lf 126454307012636)) (node (node (lf 10994466657705893576714) (lf 134702523777060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 122610379350219) (lf 3359067) (lf 1026943867054456872))) (node (node (node (lf 1269899) (lf 139650191573046) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925142) (lf 882809985133166600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15503777959) (lf 954857684640038923)) (node (node (lf 819742003734659206) (lf 126456722931776) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125908377182403) (lf 8191102047635353419796) (lf 125908377182403) (lf 125908377182403)) (lf 2007253) (lf 981901273039798283)) (node (node (lf 6510092321) (lf 126459138850916) (lf 6510092321) (lf 6510092321)) (node (lf 14295916739) (lf 936849888569327652) (lf 14295916739) (lf 14295916739)) (lf 3375389) (lf 8486529180390187106332)) (node (node (lf 95119232770189) (lf 792710503452475400) (lf 95119232770189) (lf 95119232770189)) (lf 6510321693) (lf 3391859) (lf 11543199788))) (node (node (node (lf 1302673) (lf 900825483422728250) (lf 1302673) (lf 1302673)) (node (lf 12953559197) (lf 6272568601973985820684) (lf 12953559197) (lf 12953559197)) (lf 16040681643) (lf 100064618528822)) (node (node (lf 50031738724379) (lf 116561655005256) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035937878814244998) (lf 1071939182068498454) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17114783927) (lf 864776894657396764)) (node (node (lf 2751766563) (lf 9150611997831264501844) (lf 2751766563) (lf 2751766563)) (node (lf 9003002017000365523092) (lf 855785095679164458) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440941) (lf 1026920777309929512)) (node (node (lf 12819243183) (lf 999880487445102600) (lf 12819243183) (lf 12819243183)) (lf 123710025195679) (lf 3506557) (lf 8486403088396713525292))))) (node (node (node (node (node (lf 286739) (lf 119858310889516) (lf 286739) (lf 286739)) (node (lf 12819226791) (lf 792716001010696200) (lf 12819226791) (lf 12819226791)) (lf 1144037465621479630) (lf 3441023)) (node (node (lf 1695883) (lf 1116998268757737530) (lf 1695883) (lf 1695883)) (node (lf 69823350956091) (lf 7305604284502109274124) (lf 69823350956091) (lf 69823350956091)) (lf 15168258218) (lf 475147)) (node (node (lf 8043492070650799079562) (lf 126457259802696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4899528773) (lf 6494001593950499291158) (lf 4899528773) (lf 4899528773)) (lf 16712130745) (lf 1026906483658653724)) (node (node (lf 6778363941) (lf 1117012562409111638) (lf 6778363941) (lf 6778363941)) (node (lf 6510272597) (lf 882809992917844030) (lf 6510272597) (lf 6510272597)) (lf 3375413) (lf 136347495383080))) (node (node (node (lf 7158066364012550996100) (lf 8412724198492798189612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 450611) (lf 122052099178504) (lf 450611) (lf 450611)) (lf 1859683) (lf 85771235803164)) (node (node (lf 11879456909) (lf 981901273039798330) (lf 11879456909) (lf 11879456909)) (node (lf 9371810785588483047582) (lf 5682272796012252938260) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 140203773452495) (lf 981890277923356683)) (node (node (lf 121506572181645) (lf 9150566955237920948296) (lf 121506572181645) (lf 121506572181645)) (node (lf 981897982089117834) (lf 7453250302382673575962) (lf 981897982089117834) (lf 981897982089117834)) (lf 14093884496544902398014) (lf 105563585773596)) (node (node (lf 1035927981061849222) (lf 134700240912392) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8120967241) (lf 3408193) (lf 16643981352))) (node (node (node (lf 581639) (lf 8412580088802280210486) (lf 581639) (lf 581639)) (node (lf 105015777091763) (lf 792726996127137800) (lf 105015777091763) (lf 105015777091763)) (lf 15369543845) (lf 123154362794024)) (node (node (lf 696341) (lf 109964048269376) (lf 696341) (lf 696341)) (node (lf 13624713411) (lf 792714901499150356) (lf 13624713411) (lf 13624713411)) (lf 2023669) (lf 14630469643)) (node (node (lf 10671579287) (lf 16643981398) (lf 10671579287) (lf 10671579287)) (node (lf 14027448521) (lf 891820483057057824) (lf 14027448521) (lf 14027448521)) (lf 3178761) (lf 981870486714236956)) (node (node (lf 1417261) (lf 134704134553680) (lf 1417261) (lf 1417261)) (lf 122610245001371) (lf 3375461) (lf 1144039658134208552))) (node (node (node (lf 9887652990688889487364) (lf 1008906378532274230) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12886417590) (lf 936856480001851400) (lf 12886417590) (lf 12886417590)) (lf 16711999717) (lf 981879282806915083)) (node (node (lf 2214780949) (lf 981890277923536960) (lf 2214780949) (lf 2214780949)) (node (lf 954873085387358340) (lf 7305793440084505690132) (lf 954873085387358340) (lf 954873085387358340)) (lf 8121147447) (lf 123154631229526)) (node (node (lf 3422904355) (lf 139654620758136) (lf 3422904355) (lf 3422904355)) (node (lf 1744981) (lf 8191246171619522560036) (lf 1744981) (lf 1744981)) (lf 3195173) (lf 900814488306286632)) (node (node (lf 846771849111306380) (lf 675621309442588680) (lf 846771849111306380) (lf 846771849111306380)) (lf 15101305045) (lf 3424633) (lf 1144008871808286764)))) (node (node (node (node (lf 1204357) (lf 139649520484396) (lf 1204357) (lf 1204357)) (node (lf 35737416605737) (lf 891795194289242120) (lf 35737416605737) (lf 35737416605737)) (lf 1144036915530023070) (lf 819740903416971292)) (node (node (lf 1695903) (lf 1008916274136809530) (lf 1695903) (lf 1695903)) (node (lf 96114251522628260181950494) (lf 747674506507845644) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 69826438291535) (lf 5771837451)) (node (node (lf 1286173) (lf 8265096218100487585864) (lf 1286173) (lf 1286173)) (node (lf 4899528713) (lf 882806692101259286) (lf 4899528713) (lf 4899528713)) (lf 1007675) (lf 7084369465202851627036)) (node (node (lf 125355869642914) (lf 1144037459110920278) (lf 125355869642914) (lf 125355869642914)) (node (lf 6510272585) (lf 936856486981271620) (lf 6510272585) (lf 6510272585)) (lf 3506485) (lf 1008911876090232872))) (node (node (node (lf 4630585349) (lf 9150611975841031946284) (lf 4630585349) (lf 4630585349)) (node (lf 3959840787) (lf 792723697592205320) (lf 3959840787) (lf 3959840787)) (lf 1892579) (lf 1026906486276390940)) (node (node (lf 1812127763) (lf 123151745466426) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028256) (lf 6272568606372032331796) (lf 175926223028256) (lf 175926223028256)) (lf 16040730801) (lf 1116998269764829248)) (node (node (lf 990895282651873420) (lf 9371954905720602493000) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7449862223) (lf 747687700647411744) (lf 7449862223) (lf 7449862223)) (lf 140204310257855) (lf 9371810766343270563868)) (node (node (lf 22542605918217) (lf 134702523580428) (lf 22542605918217) (lf 22542605918217)) (lf 1794139) (lf 3547567) (lf 119852807929896))) (node (node (node (lf 4899282953) (lf 8043681236124437119030) (lf 4899282953) (lf 4899282953)) (node (lf 135802505339063) (lf 1071953475719790600) (lf 135802505339063) (lf 135802505339063)) (lf 13208400242012121219110) (lf 136348502523944)) (node (node (lf 85771907383428) (lf 9150485886046581620800) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161600707) (lf 891794094777696276) (lf 14161600707) (lf 14161600707)) (lf 2023603) (lf 15301959780)) (node (node (lf 14966579351) (lf 126458467762266) (lf 14966579351) (lf 14966579351)) (node (lf 15101206673) (lf 7305658340891777351716) (lf 15101206673) (lf 15101206673)) (lf 3244301) (lf 8412697168098940895260)) (node (node (lf 26941055082509) (lf 1103512764549021776) (lf 26941055082509) (lf 26941055082509)) (lf 999920078253801626) (lf 3539301) (lf 100067101294636))) (node (node (node (lf 702640716170477700) (lf 9150566945342316298294) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16644571321) (lf 999913472794427400) (lf 16644571321) (lf 16644571321)) (lf 2040037) (lf 1026915282100977708)) (node (node (lf 270359) (lf 8265123235300205346880) (lf 270359) (lf 270359)) (node (lf 1026937276696404100) (lf 7010456384819777716246) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7986798679) (lf 139646433148939)) (node (node (lf 15235063971) (lf 1117009263874195540) (lf 15235063971) (lf 15235063971)) (node (lf 121510330785989) (lf 882806693175001126) (lf 121510330785989) (lf 121510330785989)) (lf 3260711) (lf 1008900880973791272)) (node (node (lf 4228259887) (lf 747678904554258440) (lf 4228259887) (lf 4228259887)) (lf 1826911) (lf 3187075) (lf 8412580083304722071596)))) (node (node (node (node (lf 1335431) (lf 1026915279752052780) (lf 1335431) (lf 1335431)) (node (lf 106114751783085) (lf 90162369658888) (lf 106114751783085) (lf 106114751783085)) (lf 53332689952801) (lf 900805696441352220)) (node (node (lf 1140957193) (lf 704570) (lf 1140957193) (lf 1140957193)) (node (lf 140200686117039) (lf 828752500785184780) (lf 140200686117039) (lf 140200686117039)) (lf 1958095) (lf 123151745236999)) (node (node (lf 18143888187405) (lf 981894675970048072) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436416009) (lf 738675003700281370) (lf 5436416009) (lf 5436416009)) (lf 208915397443676) (lf 9150404801462079504412)) (node (node (lf 125355869642884) (lf 8486529214475047567450) (lf 125355869642884) (lf 125355869642884)) (node (lf 712777) (lf 1071965575314260038) (lf 712777) (lf 712777)) (lf 3522871) (lf 109956934729768))) (node (node (node (lf 13221601413) (lf 900819985864540214) (lf 13221601413) (lf 13221601413)) (node (lf 20669939748) (lf 936838887815544840) (lf 20669939748) (lf 20669939748)) (lf 59930162274341) (lf 3892641803)) (node (node (lf 14161191059) (lf 1026940568519524410) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 7305586274501646270484) (lf 106115691389105) (lf 106115691389105)) (lf 974947) (lf 109960223178824)) (node (node (lf 2214846487) (lf 123159530176596) (lf 2214846487) (lf 2214846487)) (node (lf 16040730831) (lf 792724797103849504) (lf 16040730831) (lf 16040730831)) (lf 140204243140798) (lf 10469687324)) (node (node (lf 1333088032240467976) (lf 1103473178237517846) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 104576584816600607743361050) (lf 3178833) (lf 136347495612456))) (node (node (node (lf 352267) (lf 123157516910646) (lf 352267) (lf 352267)) (node (lf 105015642841239) (lf 114361557975048) (lf 105015642841239) (lf 105015642841239)) (lf 16040911047) (lf 864785690750451723)) (node (node (lf 954848892909928580) (lf 119859653066816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 828752501322055700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108019663920054450) (lf 116557292945492)) (node (node (lf 6509830173) (lf 126458870415456) (lf 6509830173) (lf 6509830173)) (node (lf 6107603027) (lf 7305703376888051138596) (lf 6107603027) (lf 6107603027)) (lf 3195163) (lf 8486511165991677591580)) (node (node (lf 103915728511147) (lf 738667307118723080) (lf 103915728511147) (lf 103915728511147)) (lf 6241869909) (lf 3309935) (lf 9371765739143089799212))) (node (node (node (lf 81605370723245044590002182) (lf 9371972910223507357750) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11585104751532957843482) (lf 6124985642184786214924) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 136354878750920) (lf 900819990092513334)) (node (node (lf 172041) (lf 9150620994035402981440) (lf 172041) (lf 172041)) (node (lf 98531217821735768226848774) (lf 101165136347158) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16712130791) (lf 1026943867054456839)) (node (node (lf 12013887651) (lf 8412724220483030745172) (lf 12013887651) (lf 12013887651)) (node (lf 1098999269653364932) (lf 7674728331454972461094) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195179) (lf 100059450884136)) (node (node (lf 7449468967) (lf 882786895388639240) (lf 7449468967) (lf 7449468967)) (lf 52232909938767) (lf 3416479) (lf 7822320301741961707564)))) (node (node (node (node (lf 1597579) (lf 8412697176895033917484) (lf 1597579) (lf 1597579)) (node (lf 12953460909) (lf 104457765650440) (lf 12953460909) (lf 12953460909)) (lf 15101313244) (lf 954848891969896476)) (node (node (lf 3288473609) (lf 15435874362) (lf 3288473609) (lf 3288473609)) (node (lf 864796144030826654) (lf 855785093665898508) (lf 864796144030826654) (lf 864796144030826654)) (lf 17114718383) (lf 900825487650652224)) (node (node (lf 103914386186389) (lf 1144024264971305032) (lf 103914386186389) (lf 103914386186389)) (node (lf 114362699792580) (lf 891797393312579610) (lf 114362699792580) (lf 114362699792580)) (lf 16376365244) (lf 10469457948)) (node (node (lf 88859811120685952352403462) (lf 9150621011627589025888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 794709) (lf 8191246185913173721150) (lf 794709) (lf 794709)) (lf 3506491) (lf 704552))) (node (node (node (lf 1105927) (lf 1035927976698921014) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 855775192826560520) (lf 1499191) (lf 1499191)) (lf 13134568224772871192612) (lf 1105960)) (node (node (lf 12013756563) (lf 1144039658134208570) (lf 12013756563) (lf 12013756563)) (node (lf 106115624304816) (lf 7305604288900155785236) (lf 106115624304816) (lf 106115624304816)) (lf 1007667) (lf 1117002667811340360)) (node (node (lf 4228112411) (lf 139652204838996) (lf 4228112411) (lf 4228112411)) (node (lf 14966972615) (lf 107764488110112) (lf 14966972615) (lf 14966972615)) (lf 3318163) (lf 136349911810076)) (node (node (lf 11745468587) (lf 101166076616740) (lf 11745468587) (lf 11745468587)) (lf 122610379350171) (lf 3490139) (lf 1035951066443415592))) (node (node (node (lf 1400971) (lf 954863182332723254) (lf 1400971) (lf 1400971)) (node (lf 9076626847213796245654) (lf 891817184522125320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 127008828350631) (lf 954857688331354156)) (node (node (lf 86871553228934) (lf 136352327729216) (lf 86871553228934) (lf 86871553228934)) (node (lf 125908377215173) (lf 828759098391920660) (lf 125908377215173) (lf 125908377215173)) (lf 2023543) (lf 119855827861590)) (node (node (lf 87046201075363972919820304) (lf 136354743648356) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295916691) (lf 999900283352629284) (lf 14295916691) (lf 14295916691)) (lf 3440925) (lf 9150620974244193681436)) (node (node (lf 103915460059277) (lf 101164465094664) (lf 103915460059277) (lf 103915460059277)) (lf 6241820701) (lf 3424627) (lf 981879282807029804))) (node (node (node (lf 1433745) (lf 12885426234) (lf 1433745) (lf 1433745)) (node (lf 12684992669) (lf 6493929530858903093260) (lf 12684992669) (lf 12684992669)) (lf 15235375275) (lf 100064886964278)) (node (node (lf 85232590831888008332066826) (lf 13422477384) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035941177416278150) (lf 6125057705276382412822) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16577781943) (lf 10469310492)) (node (node (lf 6778298403) (lf 9371981933915436531796) (lf 6778298403) (lf 6778298403)) (node (lf 1098999269653250196) (lf 855785096081817648) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178801) (lf 1144014369366392872)) (node (node (lf 16040468655) (lf 693636807732150280) (lf 16040468655) (lf 16040468655)) (lf 140202833862863) (lf 3539325) (lf 9150485875051465343020))))) (node (node (node (node (node (lf 548899) (lf 123156845821996) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 101165136265224) (lf 16040452263) (lf 16040452263)) (lf 1008928926708908190) (lf 3539327)) (node (node (lf 1433735) (lf 13422362682) (lf 1433735) (lf 1433735)) (node (lf 69823350956087) (lf 7453178237092054122508) (lf 69823350956087) (lf 69823350956087)) (lf 130857051963562) (lf 1138746)) (node (node (lf 981871590655615114) (lf 136352864600136) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 40136939708425) (lf 6494019608349008805910) (lf 40136939708425) (lf 40136939708425)) (lf 136905708437688) (lf 1116978477548240924)) (node (node (lf 88255274378863047984037892) (lf 1144034160575987798) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5839167561) (lf 891817192172601406) (lf 5839167561) (lf 5839167561)) (lf 3391797) (lf 139646432919592))) (node (node (node (lf 1089541) (lf 8486511174787770613804) (lf 1089541) (lf 1089541)) (node (lf 483379) (lf 130849265942536) (lf 483379) (lf 483379)) (lf 6913040483) (lf 981870486713761803)) (node (node (lf 14026940557) (lf 1026937269984591930) (lf 14026940557) (lf 14026940557)) (node (lf 1144019320927797406) (lf 675621310113693716) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 140203773452463) (lf 1008911876090232843)) (node (node (lf 846763051944411276) (lf 9371927884122838220872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6376005711) (lf 8781415875692177211418) (lf 6376005711) (lf 6376005711)) (lf 14093884496544365527102) (lf 864776896133988380)) (node (node (lf 1035927981531652230) (lf 16443179016) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 794697) (lf 3440961) (lf 17046683688))) (node (node (node (lf 1237127) (lf 8486367065097252634678) (lf 1237127) (lf 1237127)) (node (lf 101717107957911) (lf 101166881308680) (lf 101717107957911) (lf 101717107957911)) (lf 1099004218327990436) (lf 123151745089547)) (node (node (lf 5704491029) (lf 900825484362317888) (lf 5704491029) (lf 5704491029)) (node (lf 14161584323) (lf 101165002129428) (lf 14161584323) (lf 14161584323)) (lf 2007267) (lf 14630871130)) (node (node (lf 12819095707) (lf 17046683734) (lf 12819095707) (lf 12819095707)) (node (lf 15101206735) (lf 936857579513495584) (lf 15101206735) (lf 15101206735)) (lf 3227913) (lf 1008892084881113116)) (node (node (lf 26941055131685) (lf 134706147819630) (lf 26941055131685) (lf 26941055131685)) (lf 120410684874907) (lf 3391845) (lf 1117019159478976552))) (node (node (node (lf 95117487743109) (lf 1026920777310191670) (lf 95117487743109) (lf 95117487743109)) (node (lf 136352328261814) (lf 999906875724562440) (lf 136352328261814) (lf 136352328261814)) (lf 2040039) (lf 981879286095626284)) (node (node (lf 1543675913) (lf 1008911876090413120) (lf 1543675913) (lf 1543675913)) (node (lf 1026930679425286276) (lf 7674737328758622568468) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523800679) (lf 125351037157387)) (node (node (lf 11208532131) (lf 981901273039814740) (lf 11208532131) (lf 11208532131)) (node (lf 51132995624981) (lf 828759099599880230) (lf 51132995624981) (lf 51132995624981)) (lf 3162407) (lf 11543085096)) (node (node (lf 846773498580074636) (lf 693635708220506120) (lf 846773498580074636) (lf 846773498580074636)) (lf 15101304989) (lf 3449251) (lf 105564659515436)))) (node (node (node (node (lf 1335429) (lf 954857684774584364) (lf 1335429) (lf 1335429)) (node (lf 35737416572945) (lf 1071939182068416520) (lf 35737416572945) (lf 35737416572945)) (lf 1843297) (lf 85765799510027)) (node (node (lf 1695919) (lf 1026930672914726970) (lf 1695919) (lf 1695919)) (node (lf 106115691372719) (lf 882782497342226444) (lf 106115691372719) (lf 106115691372719)) (lf 1648378493358686254) (lf 9328836666)) (node (node (lf 18143888236565) (lf 8412670170690432434248) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436416069) (lf 891813891356016662) (lf 5436416069) (lf 5436416069)) (lf 1007725) (lf 819740899860201500)) (node (node (lf 1026915284114751620) (lf 1035953265466703958) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8120967255) (lf 1071964475802632260) (lf 8120967255) (lf 8120967255)) (lf 3522869) (lf 1026926274868150312))) (node (node (node (lf 2483134469) (lf 9371972904725949218860) (lf 2483134469) (lf 2483134469)) (node (lf 12282388643) (lf 101166075904008) (lf 12282388643) (lf 12282388643)) (lf 1859779) (lf 1035913685531148316)) (node (node (lf 10134659219) (lf 125351037157434) (lf 10134659219) (lf 10134659219)) (node (lf 175926222913568) (lf 6493929535256949604372) (lf 175926222913568) (lf 175926222913568)) (lf 1712305) (lf 1144019867529101376)) (node (node (lf 8117414155484147122316) (lf 9150611991234194735176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027448523) (lf 792723697592205344) (lf 14027448523) (lf 14027448523)) (lf 140203773386943) (lf 109961632350236)) (node (node (lf 26940786663433) (lf 1103496267310956556) (lf 26940786663433) (lf 26940786663433)) (lf 52232909905947) (lf 3162439) (lf 123151745466408))) (node (node (node (lf 79791760605864921497911300) (lf 9371846809433940754486) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101717107859607) (lf 104465953177608) (lf 101717107859607) (lf 101717107859607)) (lf 13208400238163494748198) (lf 139646432772107)) (node (node (lf 954848892909928580) (lf 9371846814931498893376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235342531) (lf 936830091722489876) (lf 15235342531) (lf 15235342531)) (lf 1859795) (lf 15435874315)) (node (node (lf 14966841503) (lf 136354072559706) (lf 14966841503) (lf 14966841503)) (node (lf 1008921229322158224) (lf 828755800930730020) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3162383) (lf 9150566931048665137180)) (node (node (lf 11068262641749675245580) (lf 666609712007053320) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 990912328639266970) (lf 3359079) (lf 819749695953223724))) (node (node (node (lf 774698310208405636) (lf 8412724203990356328502) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638576050203) (lf 5534689831825006821388) (lf 34638576050203) (lf 34638576050203)) (lf 1876169) (lf 1144008871808172043)) (node (node (lf 188425) (lf 8412697187890150195264) (lf 188425) (lf 188425)) (node (lf 56630151028807) (lf 738672804677025814) (lf 56630151028807) (lf 56630151028807)) (lf 7986798647) (lf 139647305891926)) (node (node (lf 11476983971) (lf 1144030862041071700) (lf 11476983971) (lf 11476983971)) (node (lf 121510330785941) (lf 891813892429758502) (lf 121510330785941) (lf 121510330785941)) (lf 3309863) (lf 1035922479140667432)) (node (node (lf 7449485359) (lf 792714901499052040) (lf 7449485359) (lf 7449485359)) (lf 53332690034775) (lf 3219847) (lf 9150449846254446313516)))) (node (node (node (node (lf 1597575) (lf 1035922479141011500) (lf 1597575) (lf 1597575)) (node (lf 11879702701) (lf 91262015504392) (lf 11879702701) (lf 11879702701)) (lf 6510223393) (lf 900805696709787676)) (node (node (lf 2214731789) (lf 14630469690) (lf 2214731789) (lf 2214731789)) (node (lf 140200686117023) (lf 828755799320117260) (lf 140200686117023) (lf 140200686117023)) (lf 1958063) (lf 123151745237003)) (node (node (lf 10478164982626875818004) (lf 1008916274136924232) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 114912455614661) (lf 747682203089240090) (lf 114912455614661) (lf 114912455614661)) (lf 2007261) (lf 9371765730346996776988)) (node (node (lf 56628540153895) (lf 9150612001129799385178) (lf 56628540153895) (lf 56628540153895)) (node (lf 991319) (lf 1071971072872398928) (lf 991319) (lf 991319)) (lf 3359035) (lf 1008916274136809512))) (node (node (node (lf 11074183301) (lf 12214288438) (lf 11074183301) (lf 11074183301)) (node (lf 20669939732) (lf 999889283538255880) (lf 20669939732) (lf 20669939732)) (lf 1603340847750594628) (lf 105562176487464)) (node (node (lf 10403111059) (lf 1026943867054456890) (lf 10403111059) (lf 10403111059)) (node (lf 106115557171377) (lf 6051225691885624573972) (lf 106115557171377) (lf 106115557171377)) (lf 974899) (lf 1008916276754251848)) (node (node (lf 4228128799) (lf 125358553464916) (lf 4228128799) (lf 4228128799)) (node (lf 13893198023) (lf 101166210138144) (lf 13893198023) (lf 13893198023)) (lf 140203706269886) (lf 119857237147676)) (node (node (lf 1333091880732491784) (lf 134702523662358) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 104576584825607806998102042) (lf 3391829) (lf 1026940568519524392))) (node (node (node (lf 614411) (lf 126456051843126) (lf 614411) (lf 614411)) (node (lf 135802505322647) (lf 122058139484168) (lf 135802505322647) (lf 135802505322647)) (lf 16040911015) (lf 900814492534374444)) (node (node (lf 116558702747780) (lf 123158187999296) (lf 116558702747780) (lf 116558702747780)) (node (lf 1613893) (lf 8191093040436098662420) (lf 1613893) (lf 1613893)) (lf 2040053) (lf 116554004594699)) (node (node (lf 35736342732817) (lf 136354475212896) (lf 35736342732817) (lf 35736342732817)) (node (lf 6107619411) (lf 855785095276511268) (lf 6107619411) (lf 6107619411)) (lf 3277083) (lf 9150593952646429409308)) (node (node (lf 97318390292621) (lf 747674506507681800) (lf 97318390292621) (lf 97318390292621)) (lf 6241869853) (lf 3482023) (lf 864785690750566444))) (node (node (node (lf 1187979) (lf 9371981917422762115126) (lf 1187979) (lf 1187979)) (node (lf 11585104749883086422042) (lf 7305577262904345001996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 16040878283) (lf 12214951990)) (node (node (lf 270345) (lf 9371981922920320254016) (lf 270345) (lf 270345)) (node (lf 927851487757353094) (lf 855766396733489174) (lf 927851487757353094) (lf 927851487757353094)) (lf 16712130743) (lf 1117015861950873696)) (node (node (lf 15235113123) (lf 9150593983432754987092) (lf 15235113123) (lf 15235113123)) (node (lf 1098999269653364884) (lf 7674737338654227218470) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260715) (lf 864791188308672552)) (node (node (lf 11879702699) (lf 891794094777597960) (lf 11879702699) (lf 11879702699)) (lf 69825364451415) (lf 3441021) (lf 900814489246040108)))) (node (node (node (node (lf 1335443) (lf 8486484153190006341676) (lf 1335443) (lf 1335443)) (node (lf 11879686289) (lf 107756703186952) (lf 11879686289) (lf 11879686289)) (lf 123709958095056) (lf 954848888546885643)) (node (node (lf 5435957257) (lf 16643981370) (lf 5435957257) (lf 5435957257)) (node (lf 1144019871287656622) (lf 882806691430170636) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 17114718439) (lf 12885426187)) (node (node (lf 103914386186381) (lf 8265123239698251857992) (lf 103914386186381) (lf 103914386186381)) (node (lf 13893198019) (lf 936833390257373210) (lf 13893198019) (lf 13893198019)) (lf 2089087) (lf 1026906483658801180)) (node (node (lf 100617059360931) (lf 9371981940512506298464) (lf 100617059360931) (lf 100617059360931)) (node (lf 8120868937) (lf 7674737355146901635140) (lf 8120868937) (lf 8120868937)) (lf 3522875) (lf 14630469672))) (node (node (node (lf 73735) (lf 1116992771199549494) (lf 73735) (lf 73735)) (node (lf 34638307581975) (lf 882796790993436680) (lf 34638307581975) (lf 34638307581975)) (lf 1603340847750348836) (lf 116553870016523)) (node (node (lf 14161240211) (lf 1117019159478976570) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272048) (lf 7674539170375017906196) (lf 106115624272048) (lf 106115624272048)) (lf 811059) (lf 1144024265575612488)) (node (node (lf 6375596059) (lf 15033172054) (lf 6375596059) (lf 6375596059)) (node (lf 16040714439) (lf 108863999754272) (lf 16040714439) (lf 16040714439)) (lf 3449251) (lf 139648446742556)) (node (node (lf 11611234467) (lf 134702523793446) (lf 11611234467) (lf 11611234467)) (lf 121510733439179) (lf 3539291) (lf 1117015860944044072))) (node (node (node (lf 1663115) (lf 8412670160794827784246) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651826838) (lf 936853181466918920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135805189808295) (lf 94563771711499)) (node (node (lf 100065692762246) (lf 139650862661696) (lf 100065692762246) (lf 100065692762246)) (node (lf 117111478853765) (lf 855785094202769428) (lf 117111478853765) (lf 117111478853765)) (lf 8523817079) (lf 119856096297046)) (node (node (lf 2617548835) (lf 139653278580836) (lf 2617548835) (lf 2617548835)) (node (lf 14698569923) (lf 1071957877390688292) (lf 14698569923) (lf 14698569923)) (lf 3490077) (lf 819749693805658152)) (node (node (lf 846773498580123812) (lf 882782497342062600) (lf 846773498580123812) (lf 846773498580123812)) (lf 15101305051) (lf 3252619) (lf 1008900880973905964))) (node (node (node (lf 1695889) (lf 105558888153146) (lf 1695889) (lf 1695889)) (node (lf 105565801250972) (lf 6051225687487578062860) (lf 105565801250972) (lf 105565801250972)) (lf 15973761226) (lf 981884783653765174)) (node (node (lf 120407194837147) (lf 119860189937736) (lf 120407194837147) (lf 120407194837147)) (node (lf 1035941177349128326) (lf 6272631657866327261206) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1144050661371723958) (lf 954848888546983964)) (node (node (lf 3020234789) (lf 1008926169741606998) (lf 3020234789) (lf 3020234789)) (node (lf 6376054855) (lf 882806693846089776) (lf 6376054855) (lf 6376054855)) (lf 3211569) (lf 105557411708968)) (node (node (lf 11745452199) (lf 82465519747080) (lf 11745452199) (lf 11745452199)) (lf 140202833862815) (lf 3359103) (lf 9371846803936382615596))))))
set_option maxRecDepth 524288 in
private def p18071 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7261cc27d03c902a60fd814f0151095e24a809084ab095c12a84d4986f0cf417f4c35867a0bf2619c429090930c61618c11867a2ef25e5c22704e12f0e11a85870b4a0aaa5dbc46d031923361618bbc918f008c173460189ae14722fec5fd0539064e019806c82d705ac0c945fd841214c22d9c01f032507a60f485b28297052c07045fb814e01b22fac5d3176e033422180b509aa093428282688be711140c645ef814e01ba2eac1e90ba90b2616482c709a9179e12085dd8b2216122ebc1e9038e17560b085b38b6606ea2a5c0af01b90a362ec8bcf0bfd097e2a5806284b30964266825e8287050c146453b80a214ea0cec1f50339000e02280028543142415045d3806e2f0a2b6c8c7119900a6028802889d714342b6404f8a1213aa01fc03f009d0ede28583b68767142c1d9406580a201920ddc055037503f602980fc85e70114179406380a2018a17ac04505e9066e021819a8a43142429042718a1a09c21dac50b07690ec628583b084ef143413b42758a1a09d2139c50d04e5148e28485228a4f142429345c98bce17722c9c5e70b25170e2f385c88b5b17d42f945798bea15e22d5c5ad0b55167e2d6859e8b1f16b42c745618b5a15822dec5c30b7916e62e185b88abf170c2af45d18bae17422e5c5d70b95130e30084c28b9f18042e745c18b8217522b1c5d30ac515962f785648a2b17f428a45f98bf614522f9c5f30a2917de2fc85148bb317dc28a44c38bb2130a0ccc04303312f260248c108a4b14242924bc780ba2f2a5dbc037178d2eb602e8bc8864b017c192407380b201ca0d0c0490341069602481a4834701240d141a78092069a0e1c05d03852e9602e8bac86ef136c1bb42f980960be2071c04701c501c602c807081bb011c06e444789b2111a1bec4db06f90de626d837886eb136c1ba437b89b60dea283c4d70a0d168602d8ba4820b016c082410380b6040a084c05b02110bee02582fa85fb012c17e43f585962eda0d4c049035106560238194842310bc012412984f2077a093c1290a36049a0f6c1ed01420aa4108428d87ee0fd42d0828c85ff012c17f4577892614da2abc5770aad30be1f988128e33059c0c84553866612c203ac55300e902a60548333012114ee29d80648e171c2c14387188b5f1d8c3b082850ee515162d78544833307c40cc4c2d843e0242615c03b05cd30a6199840c805300a40324415814e079a1a1c415068516862d080748bb717d42ed84c2984f0a143ba4c25806e0332611c21d057916062a385808b43154c2e985a081bf011c06f4c21808e053406e4bed82d2078a2dacc0717da17fa29dc53b00e915460b4818a8a9f154403a434380ea0d0c2da854e81b7011c0a580da983f14041364c1d83f60a8a0d9cc07036615cc2f442af841a0aba60dc2850555306630185998bea16622bbc5d30aed305e11382370b1e16b42f58c0685ef012c19882c305ed30562f285a69827178c6034c1183f20682607c503181b14542f185f50be5302e2c585738bae15ca604c047015e037a603c4df0a05300e27285028bcb179c2f24bfd8692108a2dbc5f50b6d165e11382368a870aac2a185968a4b13a41f985248bff089c11a45df8c0217fc5f8456d844e300a0cec0430aa615b403a848d033915d60dd807517fa15d22b5c5df0ad530160a5824b01c1151e2ef854681c3011c0704c03846a2f7413945f18c02165a2f6c2350afb2fb4281406f80b201ba2a5c57d0a9516ce2ba857d9806084a2b7c5ef0a95159e2be82128a93130c28a85f10bb114f62b485ef0ae914ee2a785ed0a91000e2b3856f0a7614f42a285b30006013a2d8c5df0b61300e2f7857e9803017c19780908007000c1794249840a012412481a097ff174c2ab498983062622036c05900d915562f785548b5f17b42d74bfd8bde1542083c05b020d065605780da831b063400781948333058c0cc457d80ea15f42f6854e97f701ec03e82a697f3012c16182fa97ef00445d4c0230315042e02d810a8543137c5d4429f8542022c14f4bf5811a0a8a2cac4990a6515062a0859497bb2f742cb417182e205cc26a4bf381f6045a5f8c4df0b112f465e8859697df08dc5f6c5e30b0f17d42c34beb84160aaa5f4c14f0546023c2054be789ee135c131850697cb05ac01245438a86168a0c7c1690066063a275c4eb0a492f8e0ad82ac97c3168c2c8c6010b212f7e0ac82ac8b131424292453f8b120ab429f85a697bb18042c24bb9846e14545dc858897b703641214bd9832e09022eec5dd098516ee2dd86010ab52f5e279853297ab0bc40268a5297a718042dd4bd18c0217825e7c5e70b110866110821901212f3613d851c979708040e14bc982d207640e14bc7816603325d8c2cb17612f1605780cc9787033400f8190978301ec03f8406977f09e428e4bbd80960bda22cc45108b213525ddc5150b922ee62f385f682d705ac0b684d4976f012c19b82f6976b13cc2024363816a0d8a5d9c4d709e6141a2dac5ed0b692ec602f83370649102602f82c517611016204808d08092ec61978324975f09f428e45f18c0217c25d6c16f03852eae28184390bc6171e2fa85c69753140c29185e1174f18042ff4ba5817e0412475c35b06ba0092464c50d04520a0c13841a982de07fc0d448c7918e0e3c1c988c8918f231c1d288e6919b23ac479838d1199) (ReplayFast.packedGroup 6 0x274c0898a1093a3045408789d099af0614244843e85e7334c52940078a7e165a000c00700020bca66ac279043a0b02669c30b06222e2a668c2b509562f5a667c049008e03bc07b8af0978708945e14afd87062bf2666c1830d512da6025804914822d365a681b116d11ade66686b7070e1b82666c38507321ad2665c629046916062c08212999306bc07a8ad2998f281407489ee998b11cc6224cc38092011c6618a0301ea2aaa661c04901de03a44f64c45988a1b841d386b4988b0e441ca86b6941f012c0238a0d1402283c502864b889606ac325467b8dd219ec0cb8640958f03b45034ab1958e03ac0788ab0958f2b1c0738af497c316ac303466d82fe060c3364bdb87c614725cac1af035a2d4a35dc63b0cea065c35d4089811201e41a7464587260e3c31d83490c89000e001819a971f2f841564145828a03725b7c15f03ea066a5b6c3e906e92bae0088017003a008c475837895930cfc17c4ac5858a0c92559c4fb0a650f0e1e1810a955b05c40d04aa585a61352539c47709a929be13e812d18a627ce058810a8ddf030c06287408db3005c0048bfd05cd187606180c50c391b4e02481a300360242366c5e30b8e10da365c3b10b7716ec08c468f893213e4298468b87ce107a343c4fb052614d233fc4b70a0519f621481bd090119e601a80728cef2e3c52c8307172919ae51d8b6d060e2dba137c68704de0204283805f00ba1324242426f84de1b4a2cac4f90b29199e0e68a968ca3017c02d83e30799152626b8c48825f016400c800b00b619c41f1812e84df19dc13783a90ca2152430d80830ce219e428685150b1e198606185968a931b0c13783a90ca2198430d83dd04521394286805f00ba016c24284cf084a0f3c2a4466184de0ea436583df07a208a4272850d00be017424284250a93020c361854906aa1b1a097c0d3025d194630486ca8c17101c29b45238916148a137ccc30ca209bc3288081198619c4333805b0cd6182c07d8aeb01b21982335c609075219aa32ec5870b2d09be11480190016017402d865d01a6031411b85850b2209bc330467987ae1b1a317c0590016017400d819103c918b621c86298b96162a312c27900b2017410e81e28c43089406182368c2f089411b460984f6016402d86088c232b040888a728c1b161c2ff4081810209a2304c3e70259020e02f805d09121b32040c08104f63112040ccc301021844061801900160334041801b03421834304862501b218841f283950c2e31f4235862d032218bc0c1819715f9188631283910c51184600c800b019a330c02e805b0c4218343088229046e16142c8862504df08a4137467180be016c1f08cc48c43188400c800b019a330c02c805b0d1e188404080190016033464189f28c43020400c800b019a330c02c805b0ce229bc11382370b1a157c31083d7190619fa310c0ed1906045c07d867e810318840408679071619f2310c0c3018a1882040c0810032002c0668cc300ba016c3458229046e16142c886d904df13c406c826f0485020600c800b019a020c00d81a11986020430486ef01ee279406c86248ddf2b0c4f48aa7047e06bc56482b51589020600c800b019a330c040805900b61a3e53780d90d1d020600c800b019a020c00d81a1198602043774a6f954a29bc0888aa693e7330c041801b03421bbe114805d00b608dc2c286ef04de036411f86df01f62ae2137caad04de2a92377c2290b2217c413980fb0dbe1b962788bda8103006400580cd0106330c040805f00b6331c1e686e507f20a9c1c586ef05162acc07789f2998f0f7c372c39d07161b92622c0590032002c02d8c45024d33161ac83ce9987020400c80e2998317dc2e58436997f002c00d8190997b090c2a085028d9b30cc3664cbb80be017461f45418a8217aa544c115021e2a2265cc493096132de0ff816f034532d60fc8cb0996705d40bb84d49963059c0d144178bde09f403641dd823e077403944138826105c53641d7814a075c0374caf828e040a656c4e70a4532ae19f82fc995307dc0e98ca782d2070a2efc5df0bc132961928486994709942834ca1806e034a64fc1fb0539327602e82010121326e10281a0993300ec2228190992f00ec0124c95828a02dc0714c87866e321a649c14704020a72648c0a500dd323e5e785a681530b040548422991b109c21c4c8b87ca0dd206bc0b10205034606b800d01a132261ac8374990f0b2c17c42ed89ae2eba171c2e300220bb2642c035058a0b922fcc5b90bf1320e1f0835906ed32061ac837a98ff0a1413a4c7d85ba0df263dcc750b362f3c2cb4c79898208da63bc42908fd31d6029805504ed318610082a2985b0f6c6304217842e30b2639cc5f096131761ea8c5c98e3127424d8091069a107a637c49d012131b660a82ac98d70d5c1db411b818e046a634c2810559319e10e84b098cb0a04631c4930a6509de113827698c3014c02881590231317e199834d012131761aa83b498b700340c54c59806a01b22a2c03703210bce1798545007d315e26c819098ab10b423f4c5387ce04c2628c30d06262e0a627c145016e040a2d0c3c30b41313601a806e842310c41084c4b8666102a624c3e90a39311e27d8530859f0b3c16684d4988b034c1f4812c9887007c06642b7856e1472620c4a10a6130fe2498482987b023c1a74c3b829e)) (q (ReplayFast.packedGroup 6 0xaaa2bfc9770afe0ea41bf896c92ef25dc67b8d3892ef25a44bb8393121934e64958387131534de26f84e509c221da69ac0dd04b134ce19c833b19e934c61c888189a5f0e5c1d589169a5b023c2034c79871e0e9448e43b198f20ec25d0c35109822e82695c17f04692e865d0837a95cf05e42f6457b95ce15ea694c17f19e12eae6038a119756178c25f8a109a4f12dc6654d258c52323240fc185103d348e0c2880c8edb06140c1876c9a4302942584771830a060c3b84d1f8bca33924c3c4df130d34760c2876a930f138c4c34d1b87c20d641ba8c831a330b1468bc03905cd1f06415817f0f81258e27089629a2b05fc3dd4d138e7a0f6c4ab4d1191ae0f6c3924d0f87c20d6401d803706f50f4e1e989329a1b082c2dc4d0b86ae25b21e9c3d3126934262e586f69a0f0d4c4c24d05830a060c3b14d0387aa252a680c1a108c1170e2e185a699ff0f541ec894899fb178c67dc0c3163933e611284ef098533de1c4839f122d33d6279853099e70614678c22504692a961688aa499df061428480898112145221fc18504750b4e011801105a60b1421f4ced888e11bc1724ceb99d61ccc1ed893499d70f641ee873899d318a411c4ce589c2140a526c4e119cd16e61978a4c8977060c646436b8b1a163c2dc851509760daa671c4fb0a69336663c836a97772eec21c4c478b0e165c11b8225107531160ea84b09827017c475837506ee0b14064802497e705543944bef87520eac4944bdd84f218025d6c0b10199019604c80648d7f00f435f46bd807a1af234ec03d0d3909de07d8276974b007c0854ba1818208da5c6c22504712da613689ba969b085c2584b1397ba2f2a588c285180e2f445e549f789f21182302c9f70c0927d628489f4961316b42ec85e3179e336428145f98bf20daa573cbcf04752b962c28234956b2c742f14ab189e63102537c0110321299e262851c949b0cec2584a1f8436079a507c27717ba17fa505cc1517bd27e60c4844693ef179460349f58b5a304a275c28509d525ae01e8614921f25ac1c6890e8367065c0d946cb89e614d22bfc39907360e1448d414587ae1b2a082c3e714dd02de0a48104812b02dc0a24029812a00a21e1c1490785114e229857e93c708045d645a1829216824f0c1ff17490006225800093bf0d044ebc203012126ae0b381a093530a4c55946f78302122464646e983f2069a370c01f001a0642001c0a700e1000600080028db30f541ee87368dab0f941bb41879562281c55881868d9b0b643c943c3817e0f0a35bc3df0c970d641e540d78292035a322c3d717e50f1e05f83c70215084e5a681af042519061518c470539177e1f38bae8aff132426384cf02e207e40d1437f87160e441cb897681ab138421386cd0a0500f61bf80d5007a0c34023856781e627fa082c3c5020910fe0c5844686ff03a401e40e78996134c13040d5807a03541bf80c101cd0dfe01e80f101a9084e0d68b5481ab012c01e8047141a039451040898b1e08ea01ec5670602005c004803d07ce0f94172801300120354025808913ee0c4c5724089861a0c144fa403d8112159c01e843f0afe0dfc10983010096011c35b8313062a2e7c589837307021b521bfc57f06021adc186830906fe0c1436a837314c915fe009800907ce0f940674567807a159c1f68301083631122b5cbef0a05159e2b38089860202222b3c03d0acb0fb420e443f809610fc186831515cd10fe02589f913ed104e18683151721084e1f6804b008e28842098a0d07021b8201ec03d061a084a20bc4af08450bbe2448185047618a421f4213807a012c0238213062a03bc5894213807a0c4c37b8ab50426106400a84170aca2e3436c82ef08da193432286408acb012c0238b10882f12bc025804701de2c22177c20b035e2da2109c30100960c4c6728ba0807b1bdc55a8301009600f41778a69061e084c53142ef86020c24182821314c90ba62ef8c068427338c211419b94a60c2452a418781da286a01ec6f7156a299c1808419009600f40c389a90336278418289de830f012c02480170012005417482e7033627844eb84af09522e3423189db13c6192c4ea403d8092011c01e815f940603b450b403d8602012c00b8009002a105c1738433007a288404b8b8d095e28cc525815f005e06ac0e681eb030e084c2b2857e807b0c04004801705ce00545c684af0952118c50783830dd2014401e82ef0896289c5268a39026a025c0f581ab039a159a29dc3051495105e0238417141603b450f44178096011c1828a0d01da28820cdc0790012105a032c1eb02be073429d806505de15342b5819a9353012c4d583051351339e2be861685d3005c00484db09b20ba2533c301009629ac1828a6719cb1074671c01700120dcc1724b458026002426d80d296232d145884cd9896e08da37bccd9198a1bdc1c986e0956b338c02589f7008e2ad40758acc882f105c28e4ce3861a011c670c9e501da27a24fcc30913f133662078cd899bf004c004851d04f603322b9c58b0ae606d25c6c4450a892c762c3823a961b2c340758b3c95230c1c5c64a85950a2c740898a90950b04540878a84968b03ac5a24cdd89b21472073c04b008e2be40738acc99b7137c2904cd9998a0e941c686ea97e30a145f84a118b0e08d24f3c1830bfd27464e889e9139e04444f349d193a2) (ReplayFast.packedGroup 6 0x10741e281268af7316c4c245278a4e259463c899f0f8213842be45278afe15ec69784291a761a5446e83590a4e34c4414457b8af626762148d7f088d15ee697899d1afe06e46b18c7709161a542bd4be1844e35ea45dc4291afe111c6b1896318ed1ff60bf87fc851b143414647c18f8222ea4ccc49109011e4600a80491aa2062c3c8465d8cba16923efc1790bfd15ee46e857b113e0a144cc8be11b0115ee3ef857a8a4f227c293817f0f49149e1428d6709d617fc0dc80f90b0a12041e58ba709160fb42934d8192ee1e926bfc99d1952341a6b1cd6317a92de614287fc969f24ec1ec89568ccf2de43338b4e974b2e940e14b7b88522d9c223803916f535ce6b9895897b3017c5ec4b7b96f633b26bec287050a1f226bdc28504e51f063e085fe9af300dc0984d5f87b223426a8c079010e088a080c1011abd07f60478d5083ef07dc0fe848098b710a462d8b6705a612ac67684811aeb003c6b8c1f7038534ee1f483e31a5e35c44c2cd071309324603d8d3a930b32444c28b669ae3316c6b14d65895631da6b1c429088e12ac63b8481058a07dc1928d5180fe088a697c4d904f6244c13d84d91ac5341e4158985192312542dc8c76990b01f40478d7498b732a4626c42909561202613c1470215306600f8c5a97b30b140124bd5858a16e41924b7b858a111a5b3cc7708521fbc517c00f004633b24cec4290902121424a898585a60c924b9c21d03cd23d61348cd48247048c13d84d9189223d24b1c4a9084523d6091899d109122e61138bd8909309ec66e414385a20c92091c4d91092312442483e90286048c1be453f8a7e08d2459c03310f122b61f3841c9093050c42488798852111a1d7c5990bb60ebc13948498afe25bc01985ef07ce108a41fc205034520ce461828310f120c614282ac8ffb1ff44bb482b885231dc24281690fdd0d561aa8d0712e503fe07f83ca90370a146b247fd8c1a16923e3cc070bc6161c2ff887c8f2300f42b6863a8f0f112c3e3414388c6050a3bec4fd104613523bbc83f109107761428834828707740e280351922050a290c17f1aa1050e29081428d2f1df43c382830f2114861f381dd038a2084211414383ba071426c8143190a313403f8ac506b20714626807f00f620aa144c17f141d050e22281dd038a050c14f8267189a01f40d3856d0f4e0a2434b840b91ea309c3bb428980c207742bf81c5189a01fc03d840b05121a54290469796f62d5c0e38b7c8af31fbc63b456d96ce28bc5ca8b4a82871ff40ee81c5189a01ec03f840b051201840a18c330a4306e463b848b11ba259429088b90f7e05fc6b3452192ca261429087a50c0615e440d41438ffa07740e28c4d00f601fc2058289012608f403089630bc615e42b6814318651a561d48d2e828706e463b848b0d2a0a840a186048d2b206c3d3428986b235a20a1c985050a0a2434a88ad11661a5c0a1481b82fe08340e7481982fe17fa3ffc0bb09a91ff60ee81c5006a3134172807d0046070c61941dd806a25bc64881dc8fdf121424b81c283bb25bc26c81dd190e3214626807f158a313403e807b054601fc1f488211832107c25883ed091609b43ff860510321fbc3fe88310fc60bc41428b868fff1ffc3b9883317aa206a60cc35910570fa420583cb023e1472411c22f1af1208601a85ee83bb11044b784d918ee121424584a9092a125c0ee47df90520fc4410457b8c0a30620eec1c3004606e401a8c4d05ca01ec1f4851d03ba0fa4211840b079a15ec406860510321ff41c688288af7208c2bd87df10522c443f548239056208c1f7881a98331fbc3f1822718312d9e6b88b669af308c40124d7786660d3a47ac28705161dfa45fc03d0c75221610381a28a43148429384e7117e0a1447a4849910a0a2c4244d75869e12c24c2c3f107e6261458888aa9ae70f6449e4d71836206ac51d4c1387d2304a656c3e911d600940648376933b0f9c2bf49998a4e32b44cc83f1133935be14282709a7f0e7469f4b6796ce2e545234d6d8072034a41fc287050a20fa60cc28504e230642934d6b87ce1802059c0b3016a13526b4c3e30791359e2ff82851625359629f85fe92df25bc13e84d908da11bc6b1c51d07d215fa6b0c0690259041604880690209357e1b083ca9abb09b469a49638a06301c4b14cdb850a0a825e1c283178525be26c85de92270f9c28e46058c0a336a488c3e7177d203e48883a1101d24464b783951225203e1c5891c802f002400b804b05d60c723fbc91107420e2c48d47f58fea0e7c1c487f68feb203c1c987f4922325b41ca8910975706145d54657807a195a6adc3d510a535661a384229a170ff429b4c7187ce31c4298435586aa342a6abc3e906ed35561ec89369807163c2f58c029aa708641604d279a4e10e26a8c04d145d353e2bc85a49a3b0ccc2034c2f8d96352420345c983063472278c22509e217222bdc3f1185d07460c2857b03a135361018bd69a97323c11b4d4997ae0d043654d478672101a679ccf3100131a61f68c690d9535162798ca28f171fa40c0878a9a870b3c17f4d418062034a69fc3a70722242a69ec3a10716245a69dc08d069d182e04782030c1533fe05d80de975313e4299403b80762ea4172444d8bd2174422643d399fe0f4a69cc4e5181d33de007802305c919fe33f82348d6700f43594977841a))) (q (q (ReplayFast.packedGroup 6 0x1b7c36e84b7046e161c2d282ab041631ca082c1050e891ffe314843a8fe3261c27184e10932260a3f2c4e30f591f5e010801101990dfe1bf87d707460ea44b447d786fe262c1bf839d12d91f560a48d468f9709ec15d4547843a0ae21c0cac70a8d090e1218381009d117e13d82bc88bb00d45ec4171871e0e6c47040bf82e2068a05ec0bd017e117422f84d48f1b14c4264847e83db04e40f64777939e03dc538434387823292193c0b90ffd07b6193834282bb0b2464b413783da0aa409b815c8e3325dc6478d2a8aa7024447c8553188116c6244880c8adf0e8c1d4897486570cac460828310ed15a61958287050a20f22a6c54d0f961f5c14587f08a9b35f43ea82830fc9151e50d80ef15e90b6e3bb82da865303bc07a80f7154d0bd617a81cb038e29f217aca7903922c0207fc3e301fd027e5868a5080c702842eb403f804605cc51782ea8053087401489a68057136438c402989ae087413680290f1a136c10e8d41137203c44d940298ad2027c0148519136e00ac26b821d038a09b44d6856f00c615342d88547007e06b44df84ab156e116c4e3844908d2270c194892f072e0bd22b7c4d7021a2a322b4c4d7043a09b44e24029936e136426b84db038a0c0425784ab08ea112418a89af139a00a44e0845b13960c1c4e44029835a2dbc2b4856f005126b626b826d135926de10e89b70f1a087426b8b6909b603c465089b2936f135c13689b88f1b135c10e826d15821e3405789b701d626e24e2c4af13891e36560821d09ae1e32497c4d909ae24bc0c187989367135c13689b2958308744d342ff867e0bfa55bccb7196a07924e4c2e313912a3626d80d10f1b09b44dc80f113650ef60a483bd020d1bee3c6815b02aa1bea3c6c78d02a61c0a545c0bd0205077614381dc8f1f34143c74a8587ca31f2349c50b0a1a1a4a361c05900ba30e235fc6bf0d8520ae113882a8c23184455b4a4595162c540898ac0945b044c54649db981617fa3e8ca850fa1276602c805d13ab276451689d5038e276a516c1c9039628b2515c05f00ba121200ec01d00160b9a4ecc9d91456073452245738ae608e255ac183156a301a622c493188a3322119c023004208ca6d2c5131b2130ce02e805f186527e617089f89a2b02940364453996e114c240457d89ca15f4678476d8eda3454412498993121eba6d1c4bf0469269e26b826d134d30366068ce49b2712246c94da1829e10726cfc4e512251d0e06287429b3b13f41304d9b885a12026ccc1830b69365e03481e69b2b136c13e8c489b2706142c04b6389aa11840b88d92946b28d41868b62918f003c4634d93840a094c0d04d91830616025d5c28b09ca22e42a08c0696370d0419c8c549587137c2448baa957b136c1f0851c9573146c0f14a8180720dd24ccc42d133123de01885ee879702c405a83ca9107124462a412b8a32145c0954847822a043c540432b91ee220c145884680030cac0004a8f86620bf2541c8330a6929de1ee85ac94eb29d4089810f151d29d6541811516351f463e88a768b07160c53a47d1959a044455e4583957204445614563830605fc3e8415d82ba158c2c14ac781ee2b1a6c7c0f701da28126c6c0f701da2802128c1a7034609440b84d8b81660332056c0ad01f9362613d812c996732cc0e149e581da27926c3ccb3178d36161f284db0a390ace159851c95db04dc576431785ce008406642f7862e0bda4fec0f701da27f2674c00d19d12abe1148272829b053407046b7955e1adc4f74ce980420b9a66bcce919ad1c4613e8d6a83ff1c4438181970ea905be0b781ff0341360e69881a70176022c07142cb866e0b2c17f472782b605543934d8188a632d42234d2787be0fe41e54a11840e069a2c0c581096a349a2c0ca110a05027604e8581007d35fe2ff87da9ac70f9420e45b986720c9224ac5b9092a11fa6a8c51b06ed352e19183c89a77163c2ff4c2384f2308a698c171034918ce02e805903c218ca0bbc1c302ee11fa557c0f101d62aba697c4290901332624984808c970f843254cc5852609a2637c27b0c012f361f484db17991bae239869c8cf711ac33d46c9998a31bc37583910d9132b61418c6c991309ec5ed4c6f87521b22636c22704e5316e286822709852e862c3850d044e130c2d683d11741314e51d844b14a52dee114828304812d9e2498c7682030f8c0804a1f87c23222032c04500c9086e0d68cc8842b086c10a8090841313cc29882090d95129e27c84a70a6526760638596930b0864258496f80720b92489cc6d0a0523e624d8c6e91770ff46204833852e0a54048482b9a9620c2414c069143d1f0601a8039024d1e4624089e108c11b1e12684d48d7f0f5436346b781e20394502460584f6314a293c35906ba042a01dc96f007510ae118810a85b720cc47c41c196d606b45274123885628ba01dc46309b234bc69d852702461fdc697803b0d7e149c69d84d90c0a244c21488bb0ce2320c6448039023a0b6c35b842307f60702302c03b101d15ee24b81f7096100ee2938d3b1a5e136401d81239226048c3388c83191200e408e82db04da1adc21183fb08521e440e0ccad18be070424b8480824734bc69d88bb0a4d00ee2938d3b024600ec2bd8429088e20ac20e83ed0c0a122c2408551006e1f022bdc99d0077149c69d8123007615ec5bd8b670f83) (ReplayFast.packedGroup 6 0x330c01e80170092098c00a804708ca11ac31d86750d72012c06c8183140101e6024867b0d69005602480150012064423886b280df0c1c5ba4049809218f2036c27b0581012602486bd007a01241cb86b480931b2400b804900de0874036869d124e2efc07586dc80db005c237827900f200241f3806d12ed01be037834907ca17e2037c06f01a6002400980cd002a062c00b846f0cda130430e89b1056e2b52069c009002601bc0668015031611bc336865709821872037c01700f2004c00484c101a601bc30240eb8092011c35b80eb136a06bc4d240eb81d603944d1469d802e09e4004801518ae147232bc04915a227ac0d78ad28c9b2b644f781ad15a518561ef851c8a8b0f846404087940606ac500404b81ea03bc0d68aa8802f012c29d8047002a005c043870d0d59005e00b864d0092011c067c6dd1b1e03dc0768d8d0356280a043c54508e209b200bc6c9009612bc23784c1002d012e364803d0096004c00480870cae00a425785df0c2a108c0a983e5019e1ab232bc657134e021c2ef869c8caf193432b81af199d195e07780f7008e2bca043c64d0096021c03c80470446195c10686af9b1e28640778af28d5706b4582406193aa03bc03046a9875a0c9231dc46b0c75193635486ab0c991ab6023832913fe03a44f446ab88e622fa34ec04b008e004c004869c8d53307c29d469d92d60334061870a8ce709f40ef4637884e1b7a2fcc46f002d14ee0238380889b18dc5ac42a189ea141a12cc53b1491012e34e804b08d21aaa025c5f90096012412c82a1089a2d645a5863788962d7a226c69d08de333431b42a180120054545869c84b31ab402385f900920a8414082590ce6122c270869d08de18dc354819719ca109c22642a18916124c35682a10d5d1ab634e84730d591846060837c8bf31bac13644c187ca2ff2101c47f090a080c659436b86d608dc25e84c10bf1150614188b90a82339208ac1150c21044e3ac811302222b3a3acc777021e2a4a3a5c74b0e8e0fdc3ac4115948a04540878a7e838f071c54a4ac78a620a9a543c05100ae2a1a560c4d515730f0419c8142951711bc0c8436189aa0d7e1b0835f0049277e299840c86c70dc41b148c3806606420ddc6410a6d0506284850d118504f60b181f1037504d621881bf090104ce099813b026a050458c413393be04cc09e8af693bf2bb4574472380ba277a2aec14715150ec62ae83b10e452ade2138183087524761f883ef12392a9e49d83dd0e79121e2178323090d2a366bb84b08d8f208c3634a7d824e04c41f18c2692571a541c8892a94f7302c0db491b8d2a246c1d3898a94f30f0c06b83bd06ed29c64ae8489101529a60c18d2513cd299613e873c94c7124c2984a2f89ce0fc42c4489183ba22424f2c49f18a90ab614282ac93af060c381471b81861c6a396c33b06491c5e1148c03046d1c3619480f313c90ab61568c15180d07e60d18cb703f2078200cc01901991c2e0a9832913d1157638583b18e2e1cb4145870c822f0f5c08b855d0ab62f3c5e983b08e87030c3a149cb8186272a4e7c89907b61c7238bc28505061c5a4e6c1591061096e268825a9397054c41549c99126271e1cd8898938b25641cd893c93872b7c59d80e51615026608880989383043c418498782060f3a414c27b1051182e045860a82370f7408d4973898e261a0c7c1db031d04a610e8128875f14341d74065835601922fac0370be9074624481d08c170a543054927968a337a3fbc27912e515d62ba87f6923f0b0c166837a922b245449383f3123d26fe23f8485067e275a4dcc18d032205a455c47d5878a1f524dbc03717c926ce06680d10072287a12fc27d1ae1026604c825e935f26bc1868309060a29924d7c9af06260c3c53449af973e0c5453142f385e62e424d6c3e50835261e26484d10fe1081610281a6930723840f3497f893226a24bbc21d11c225ca2e1c6f70b860aba4bac03b08e91b9611486e48f97037405780bb0da902a61f3827b01521f2a4b4c1531061243629b84ad057905ae687816a8a8f09e42a3416d82da110c2a240d581aa0b5c67285e317421782485c401188115d61d583970746242a17acd3f1a7a24341ca896884bb01542ba406180c20bd453d4239844e08e212dc25b04ba081405f496d830617da2edc50d0452176a208c41105d117de2fb85150b96163c21c4967891206142e385870873368c21c492f884a12d4291c5230901239610c845e91c306345f68190919f084424245ed88ae2842252c4f907fa1294298414989c217b2081c103021205241e446cd8d9a1e8a030c06105ea2bfc0e68b06918301840e48666859f0b3c5de46cd8d9a1e6a431c493135117f62fe853490270a0c14588ce8bb30cbc19244b98bb212e421b47ff84f22af22fdc0310bf51fc616782fa8fcb0cec56246df83061ffc11d46dd8dba1b7c50c81ad16691b7e0d881ab142d1b765978a15035e2cb224bc28302a6367a12bc49704ad12de271897f020b04141f284db130e1fc427184e510c61374299829311ca1f9414c82810a620ffc36f84e113061b7425b8719102614742168c5f188904162718967130e1fc427184e510c61374299829311ca1f9414c82810a620ffc1fe86df0dba12dc38c88c11026031c08248c1930e1fc427184e510c61374299829311ca0a64140853107fe)) (q (ReplayFast.packedGroup 6 0x160a209c16f0bda34ba023c0470d2a104a4c5c3e5177d24765208305147d2456240848300be034a33acbc919360af2181cb8116fe0c1c523406f80de0c0c52143118cea245448e892c860728fc1818a4080df01bc188830b16e501be0378b768ae30c4c1868c5103622d82179c2f30ae22a4452a4413874e0e544c5419b8826066a4fbcc35195633d22b8ccd3060629420dbc571036d27be1cb894093d3225c1eb871c91d3138427188e893832f844e0859693ab356c42844b98a06178c2f285c7097126fe2868d38936f03044db41e580ba01640f246c38d86085c6cb8090821f0a0c656810f1b3d26de16b85448abb157426a48e3830633c2460c6e9034e28446424541936e054c5f988f0859b0b341ba416789c2150201fc167007d0b4619c82d08abb13342ae436386e2238a163c2c706c5090e0298a8680cb13a4121402f805e01921a1c20b118100fe007803e85a30b441a14137814204da000c1f5000126de394815b0ea51576269855d1a4d26d6211837e923324643cd49b381be30241ae86d493630f5c3cf433586660cd4563484785be00dc1be456983ea07b2195c5690655160e2c18847145a2c5a4d3cd03126d22e629788b892d713844b549a59aaa254a4bec3a312f9268e42a83d910a1261e13482b8930b1cfc1ee893c92ef23441ee872487b71e841ed86fc92d7138c2728868925324a40ef49219242320a4b1c0fb141d15761fc855d0a6924ae0458d2c88570254215826091cf00cc6bc449d8532127455948e3816a35b2158c2b10a3905c60b888e70712238a494c19303c5239627d829b11c9249e0bb848292430d641f0891b930e02c41e7491987b21e8248bc27912ed23de14d82990689232e26d84d49187136c1ac84d4868b0d141a58090915b0a64048489183be230c0f1488f801a01ac53e488d95020dda444c397075226320b5c35902d50cc619882ce8d0f053c04843418d0e0d044d4401787be005a427c4db190626cc21680b2908317fc6478c1a82d7136c0b54813852202423cbc22515cd1e561408c228e470c8c23f4675922a0fc41fb89168caf0364484404f85162e9c2f8804f07da2abc07c864a8bfb06e449740a98c1202a445641dd83ba21040ee881310f50776448828303ba213a08bc67518a9036647d811701b207ee1318293135212ac15f40d983f623ec08b818d01b2195a2fcc3e517661804158841592c62f5a06cc4f309b6124c63185f919ea0a540d3841507c2036455e82b3056215b42fe879683f723ec32b81fb022d17f61c8879483f709e46c287ff09e6124c6318cf518ce0a5c68e41178cae23ec0fd811709e60d6426d8c631b0e346c61f41fb91f607ec444811709e6124c65d8c6319ea0a6c14c872283f7222432b88fb09e617f444681fa8bfb23ec444888e83f717f42498c63053a01f40fd8a8c911f13cc2498c6311ee33d2444c1170cae23ec06c888f11f613cc32b84db082b124c20a8c62822f195c47d8d95022e232c44484f30e5e23144808159044e1e4c0c18c650a7d223620186cb028e192a444c88d07222222465c0d90e61223e67a84a913591cc6279849318c633d40a784931976318c02482010a75045e465811712520e4448c41178cae3654398888f07ca036420e892107da03ec0618153022d17e624984f9085a17e444140d5884e138406a48fb919e241a2ddc5bb076923e61408bca8dcb318c2988415882a01222eec5dd0dc9184616b861087970f2c4d948f7829e34b414e48eb9b1a23ac0778aee91d7363450a48e587fe14d2160c45f198a0b02467c39711f91d960c28764917f0a0c0ad8b8f0dc922e61ff82bd1167088410c86dd1a1501c605280708c5318a455b4723880e01fc0fe855280130024391436180120d821afc00906bd20ce00489b68d8f00243634823801226fa054c00901511fce00488ce8f23002447242578012095a3bec00918011176004845c82bb00240ae45538012154a3acc0090ef91c360048a82842b002410a470b801220ca375c00913091b7600488f88d9300245ec46bd801231c235dc00910451ae60048d528d6f002460946b58012327210bc009042d1ace0048c5e8433002410c409180120242012c00900491ab600488ea8caf195c47d469d9a76173233dc20118c5000e0018d2100e119d61fa84608257002413d83e3092632ec28e84c5098e242c631853108fe20cc1e28221025635846c488f7096119b624487f280f3124c1fc8079031615dc26584fb1992324c693400782a6030c0034657871623f231ec1830c77109c1128cf915c9187631486f68c0b10b43c845f987ea1e4229dc0091176317c5a64415840205dc0a18d86809330fc0248cc8805700243478595029e126427c842d1106266458d8bb102860c9464e89f70f222d8c008821f0056146420a84b088ef10b44418b1b17620c940118d0088e3002415d8297042a0b020a1c4cb02862ae4620432784f20b02039c0730cf222ca108c00906be352c012418b87be0fe426784c9079211dc03c40eb8852332206cc3e1002d034e004821080f30fe4298404b8faa11fa024c42f0b71011e495891a802f0fe420e40158a1a221a009c32701b9002636480170012004c0248015019a00f613d8d6a802b14ec01e80170092098c00a807919850056024853b19860054239803d002e012413186ba802b) (q (ReplayFast.packedGroup 6 0x1e02168c53d19910a4e25c84b509663302148c85b11be1cfc24b88a084ef2c2425984bd0ad509be1bb888d062e0dd2108c5a1148907d62178a8083af133c1684195892211da0bbc27908e104ae1eb85ba825309f44474125879a0842051c3e10796320a020c4cb1ad1000e09480030082025e4d482930956117a020caef0252000c2808041043a18944148987052e0a5436e8553151a13e423a40418252124c04b8aef0252000c2808cbb02562f341e981f5052e0a540158205158211d415a84af04320c044b581770a62075c262819505662a0c092804101462b2c60740a3830615ba020cb5f16622a545818b4b16b62d740518051008215a20bbc049067205da0ebc29719760864095827b0f1a14c418f84c509921964664857b001e075c53e41f58256261c2998577099229d44ff8048812f04a40018609012e0a4c1a088e50f21025e57781290006140404b860904f622e40fa40978c12025c14b827b03ea0ff413486b883eb182413d868b069a160a04bc595012d01c60c1857c8007000c094807103db0a4c61140718a0223d4001c12910c6000c1488aef03da2b2c1ed807083db12946c840719b261d844df875e800709bc094827700e20a44280812915de07b414081f5030a000a0fac7610ebe1da42ee86f883db09bc375407184de04a413b8291030609bc37581290a022bbc14b826f08ea01c424d821904d22c32038c3490602081414b826f141201c415a821916962cc454a8b5f16b60ff402181f500a2026c0f68b5c8dd714040948aef012e12ac13482be812f14dc1fe83ff04322822001c26f09261bac0018297052a045c0d38ac1056a08645a58b31152a2d7c1fe8347008607d423a809700a22d745ad830103d91bae08b857707fe22cc23a83491971129658a8c0315990a4657789ee84ef129c25285950d1e126414b86b30dd5045e08b89e1133104a613b877304f21e5409489c509b63122094c79504ee0a443b98129037227143ff87a70e7e22844a8818312c522de6c887a68f2b09dc3b982e90ddf24f41c48946852309dc577895e84ef09dc3b98d9516321dcc13b898b0ee609dc1488aef0add09de3778c070bc616643b98aef025206e43ca8a3f0ffe09dc6cc8ae915691e5660385e30b3222dc38f8795179522de60385e30b0e19841d488b684ef1e0437e82770f3d28fe60385e30b0e28fc58d8781133a1bf258dcd9913911bbe3b986ef05d22c661d18a3f912636643cd46ef8ee62bbc17486ef182e0e8c453498b87d2136c5df42e989b6262a036c26900d90a46094821d04f228fc22f828104020a4417486c307da0d1c3454a3f8a0223d23b9caef16322c6c51f8d931b221dca58dcb1915861d9c6cc87da96332bbc58c895e8c0b0fd43024b1995de202460385e30b0e2bbc3d1881911352c5e28084748df31be4310875e930f09ec4c34b1591c62b32586c56d0bda2822565cacb0f450f3602d805f0799254e4a58489100923ce47989529617308420e4b0792860e3c4aa47e5885212143f28d2e960b0d4c62d4aff957211fa57bc08f17e92bd61098a411465096e267825a925b14041bf439398f20e4c4964af387d2032c098439387262632577c87915de0b74467c3ab119d2bbe2808aed88de15d2574c0c30e390aee14982ba95cf210c41b8b1110b5229606288a48b070d1c2c1441787ca105a572c51b03cd2b4e2498ad295bf09fc6c24ad988de00ea569cc77159e12c40fe8ac4959f12a42048c76959b12243e64acb89121d9a3f7cd71189907060e08b568af7008400f87ef090217642bd81c2959334bc63b81c3011e2b12563c4a9135d22b614d88ac943b124c50e8c3e941312c41a484748a7b10bc2498a09187d06660cc853d027929061098a410356292a08bc49309f211a421681169583124c258834508e91c8e2498722839f353c0e74abb8a5a14bc29d480187b22002557c6e908bd129e14a84a6955313941148cbc95271cf41eb894e899b134426682d5037a3322548cc2309262a3614a829715170d146334941891225020b9c1a502de05cc6644539892630fc23f84c90cf5127e24f8d9b0d1e2ea40de8538950f13e4216868f1582279233dc67b05a929fe1f28422820f023408342d5892629fc631402585aa0092541c50b0a1a225a29cc3ff0539128e0e18bc70116023c25189df0a71120e2408483085e0c9229ac14d0a6903fe20180fe95030c7c250847e94ff30ec2984a758a5216e423f435f84ae120216ac35f05a928fe2d8895e8e47245402e80d30e46009250ec3bb0a61196624986590dca12c42648d711991196637285d90cb128262dc83250a6e0234320492189c613844c748c38ce2230a372c4930dc923ce24488068eaf346c490472b91e61cac0ad87569187034c461472b91e61caa076ca1d01ee03b45044a1d943a03bc57b42f9990e0be40118a3e948f0c6c2114a45816e040a521c0df030d286650d8a19167928fe21787ee926f24dc24488008cdb19b448142d586460b5232cc4c90fdd020e041865891e705540a988f2945b133c51586ac94330c1c59f42f985f22b24643808f124d1fbe3f7847e942b111423a49ff804635c208ac11513a11dde3e889d1060e29d43bb89ff02222aea4ffcacb060e2b324f5c9eb035627b2486ca7d05790cfe19f85308c0b124430245838e16243208ac115035a) (ReplayFast.packedGroup 6 0xc9416981c5043e09a42a382db005b2e145b58b87149e2df401681eb060e06bc04e406f8002110c22280e1020e11b4237803b08c6321c02f819301362fdc2ec8325011a0d7c2a88037120e044c03787150eba065c383409b88da308c13380e108da0b6c52780f716750006070846d08de00ec2318c8715de21e4562840900fe0cec62c83f90fee099c16d849117122dac5c38a4f153a070404d830b00010fe643c80e108da11bc01d8ac50fca023424b800f003e038c13480cd030d09463d281150e79041e236846f0076041c0108108820f041c19240e181d60944222846f18c613cc2bb833909f613646548cb901c2099c1fc853d1846329a1fcc41907f22efc5fb85b881c332e463184f309f615dc25283ff01c112966488407143e15fa128c42908de318c27980eb0b2a13ec2bb83390596017c2238aef158a100c1fc82510432099c070c0e1070112465ad8a5516e22e445cb81ad0f0d094663184f30b2a13ec0d48cb90a7a0944248826684a315b412844918352308c0e1801f01c60944288894484a31e643da838d0f7d081e103845704a11186682878f02fe1fb21cbc1830ec905be0b784691b2a13f41cb416f885a12444418999086611a40b783e91a362ec423084cb111a0dd446386b6892f125c5644079831a11bc0b48bc700f1097e248847480f32edc03c8493092225d203cc079176e05a425283e3031a00ec66e853704be32e42c08d76894b2edc0c6803b18ee129429b407987ce2edc0b4818d0076337422189e304f62fdc2bc84970a6e01e42dc458180fa329a18bc4bf062e24ba2bdc62913cd15a64638c988acf01f403d829c8a2314442b38569035629041c18a028ad328cc1c18a008acf084c0d881af15f9086e07a821b01de2aaa194c3290ad203a42b3456986523382288c51107062c043558a048817102c34b441181be33fc0068021082115762b88511060a29222a2cbc11aed14f603e8c3c8a7726bc28287f08a2329045aa44cd840a28445eb411393a2044c18587d089872a844ee8307153d12f606982fa82c72b8c4f8830715c1010e02181628973318460e81e283e30a042a3416382c607c412e411382262c7c0898a89157d12d641f888517ad12ce3eb8aea807f360401f81a2894b0b4c2dc449b89b213ec2498c6301d614c463b829b1b0e0ce41e0c3c1080d125e23c847b0af10cde19b882287330e64487447782a61d1a217c48919dd0aee13c82ba81a71f5c48f40258a8a032c06480d300491046173837887b7200440343cb89f61b921cbc60511050da60df810084af01ac579414984ae2a2a092c4cb099e0522080c3e3020204921b3c8330527008c5374291951a11d2036c50104ee0874036810e84ef10cc0c7c18d0005052633d8cc8828709a42a3410f88660524087802b02f215f401581791b26215442187cd0736214426d814310ae26640dc83cb106e2c4414841498292062e272879700550526087802b10aa05244cc8883092206340c78c670736245c42880111a1e17620a4c1790286215a087c10f005605e42be802b02f21604566814910ae266424f81b915cd05260158179028705241138836821f00ac28088f50319035601b85b3019900ae577802b13dd01c62f185eb0b0e16642d589c08057000c0c58367005601c44448d91021e03541ed829308ee09dc16b83e101820de4583814313c9043e4e7842f052626dc13b4071980e27d42f185eb1a22273c2c385990b560a144e084110e7100ae1b4800303160d9c038810f072e125c1f0888909f6126c25284fb093a00ac63182d1050206e45e5859b0b3217942d28ce517be2552252c8990056318c44e82811416339224dc87d11aa00ac63180fb11b60a046368bd119c9125e1b384db00e2000c444849709f6127465d84930a3a318c1688531053607545e08552892f01c41b3867109f62bbc2498c6312160a6c10b84b111ee1d5a238c899071e22521e6c0c119050e5e39c838f0e69043e13f85b109f6043a0c5c367072e0f341f280711b221bf423884fb031626c423bc2930c2209da217c9e9085e142c44b447186ce0e5c45b83cd80e212241e6800315be11dc28185e30b0e11c223bc4e3063e251a238c31f0cc222821e9cd930fcd0e5e0018369072e27d41e98c070bd616ac2f185990b0e36944e08780872f000c6c9847086d30da400183d302a60ab41cb889487a721f40618c1686d31224001847086cf24b4001836912ee0d9c4c283d307ae0f7400b893287a71ccc00b86d886cf301c2f585ab0bc616642c3836707ba27044494367980e17845d384df0a221c743998227182e0f4c1b384c286d301c45778b1908ee0a4c1b48277018e224c2868c0f09c624c21b4c73306d209da23bc48908ee1bbc18fc4fb11ca124c65d831e88ef24dc1c48802879b186c39f870909f623941e64435818e08ec21a8cd888e3301c2f585ab0bc6161c392871d183620c45888d990bfe02842ea418b89b60d640c5855c885f136c13b80c105260b5c6078c0d09c60de42698a8711610f4e58882850bf90f36249831f893a14ec298410f89b62af43724071821e0c7c03880030a02099c0c18d91137612941e5c4cd106e2a1c113814910ad0c7e087831f00e2216a18fc10f180e178c2c388e3021e366441b4317837235ba087c77909ca000c3c485030bc6166437e8ce7021e))))) (q (q (q (ReplayFast.packedGroup 6 0x129421d85c50b9a173c2c78239106a1dd441c806f05e212bc2278b95146507c6112814b084e0b5c0f582370dbe162c2e584370866335456541ad923a0c4c1868b72829711b428384cb013e052c0f881eb05422ecc5f381ad038a063415f88771342125c1128489137a2ee215fc42f12b507c61e8837504a106b615081ad19aa1dba0d6c09f03d60a845d98be7035a21a443b887310e21f4c0c1883d047216145d381f10a4906b604f81eb0a0e137426482a1176606b40c18b1d171a180c2c285f1057e267c44c828b179606e429142bf87220a844a141ad813e0a844c7899b071a11cc481414b813e07ac1508be705ae3354239846d029606b440b838d0ff506b666a846d17ce0a840f5809f05ae052c23982ef12060e344c7414b90e2266c4138225030a335a054c35f16ba06b452b409f8a0e132c04f83e5015211cc236826e813f335405480d108da063423981eb17ce027c2578421029a061a04fc2bf07b6052c04f41eb8b6607ac15080c5127107ae2d882a117ce03140f585b30b761ea22d9c46d08e6141c06084cb17ce16da0f5c5070182132c5f381eb06f211cc23685b283d7175408680c50b620a845f385b906be065c0f545d585422f9c2dc85d50b620d7c0cb86fc8bab031428380c1099602a46ab839112690ae610286e9057116ee0cb835f0b73081437482be8b6311b423980c10a0e132c5f385b10b6f0de42d9cce9148516c65f380c510a1034e0698bbc8b4f12bc0f04583800206322c0c17f1029086e2cb889883630fbc3a84087835e086c2c080e9010d06be32689eb036206bc56845818436331a2bcc455182233d2204c40915e115a651380ef15f506ae0d58a30813f0b8c366809e86d703141b545638bfe226212ccc5104b1151e11285e70c2d150e21388e3030618b205ac0b506f914ee26b806f0ad214ea29ac0390fae033468b8441016512e6239879284af09f412b425b8992096a09dc27d1ac1023e046808e8173005c398403b817200ea056c13b015912561ff8aba88bb132453a441784f6243212dc4c704b50cd613e86c2811f023c19a4317850a0c5a15dc5a717d5098e13182ba87f70a6c10b43df892603ac63b81b911f2038219fc17f14f634aa172c179005506de0c1820d12ce06da16ec281028508464cb81830f7107de19e833e83770b741f28a85006e02d20c4c14b0579044e2368ad8813b17fc449403f818e0daa01dc24701bd00b61ff849d0d650006016803f00020f7c01b800d083a30841944001807e000401d8d06807f00b4236846f0852111c1708574807700ec000802d031210a4223803503ce146c20e403b800200b40c48429088e00d40f081bd15de11b40f38a650a36004423789f912de13642ef800d08c6125417e8c33042200fc1fd8acf022600ea01fc0910d6602aa01dc46f08da00ea016c00108c600b421184a91a5e32dc63b834d083a11b42378429092a30cc01f832307f6024433e809d088a0b945778c830f4a152c067409d88521544223403f895231dc69784d90a3a10a45678325088e0764169402d87ca11b4576400188de000410e84ab005a35d4697402d9aca087416984291866136423184af0956114c01f8ced07ca0acc20f802d06720fec10c40019aca10a4000803f088e0b1420b82e4807f12ac697809d0aa100060078d65085207dc26c803f09561fbc69781d5000218540dd8534807f10a4223809d0fdd0006231846d001a003c6b2842903ee136422e82e1007e12ac3f78d2f03aa185429a808d09723574000453588520c9456282d3013a111a27fc1fd092912962b1875f030a1dea24bcd230f8a05fc4174491829614d2221c19706bd10d656b8adb035a27ea205cc5314b110260778a168177152c06e80bb06f10ff618c8bf887f30f9c01542ff834e13e4556423385fe08cc6a143db95aa2b740d889f0816f0f1405b80210b710f661a783b187ca0b8a1b4c3ad081104261d6810886bf0d7c59b40b581a2033405a837486cf32fc1b3435f81ee28ea185c17f16f10bce0c2869d191909461af8251123205fc12883690616246410683b1134613dc17988410ffa31946b943b184a20da41858919041a2f0c179436986d2094467583d11092364c4d2436987a233ac13d8601169d0946128835f925a2d3a19dc20b0a8609c2185cd5f11ad0bce44c83d911250b6e13e81e703be01ac1b4425187b633ac111c3d105d907ae06186fe80131ad400489de837702341fe81ba83bb0ccc34341d3801e310a0e0c1c1061a0c2451141c1968e0c5451041b3875a10120c9c7710f8605fc41641119626165a083c5b70b0e29dc1ee84348137178c0bc860c80e7119406c406f946a0c541848a3280772bbc483402d80be0b4c1928429011e01fc046835f194e0b4c192807f10f22bbc00085d9005a10a402f808d06be0cec04780e108da11bc01d807309b22e940e181230962088c15b837304a100b603f842900be02341af808f0386007c69a400181c211b42378463000205e4222806f005a2fdc2ec832504d2321c1798d0d0f26212c48281b3121100b62368269038a000422280e1020e11b4237803b08c6321c2a3809b0326027401681dd0762102c3358303098606bc50d81111425027625581d31a5d026e23680e108c6136403f8325046613fc552406f80021114070846308de321c236806f00fe) (ReplayFast.packedGroup 6 0x14c02b811b0ab62f4c2f8819b02e2069663a869082370694069810100a60144309811b0d410696069805300a2069408cc1530231069630f838b0c45066e62e83b506ae1b5a003c00701a618c408086b102e21bcc029805700a21bb4095c35702a604aa0b8c007033605c434d419b82e2005c44c817107221a320b8c0d3023e31ec0b880c50c3d05c61e68c7a823f030c63d400782021a7c342828501a6001c30c40d38da204040b881a5023e034c02980550362066c63f82850b3216941558831039e08340ad8668839f2f8c323419b80a601540cd866e8363034c44c865300a2015431a815b041a05fc0e782ae834b034c32a868100a601540d241a78b3231d20d2ca0f02fe18e20cdc2890c9d048619780a708e60d3a08fc11f092633d208fc4f318c6047c0698121033614bc02a8053164e12040298055085a10c436782cb1646112c41f8b20833734cc27984d708f62f5c0a783c11b0d048608f84f301a6135c090847b19ea2f5c1e18d868243047c09087d509e6135c02880550d9633d41048147053a0f1c54b824514e5047e06984d70336047c0d080d300a6015c02a8b250402124c49341a189e6318a090c4d7023f047c090851c833713cc26b805700a2015454c824303361b2c5eb83c308f2080a0cdc4f300a2015c02a8a990486135c6c38201028e0f0c249864081a7034c6ca86c10d8a014c02b8c5d0b7e167c0c4cc750d0905de63a868082e31c44239817107ce05dc0cd81890d1a0e54341419b80a6015c32f865318ea31ec2ce80c10b7a320c332856518d506260298055141e06140bf80010c9105c60628c7b0ca600040b8417780a6015432d8689141e05fc31f417180a2015406281d118f61a62080c03b0da1034e1f182ec815b01b4056817100da02b40878d931b2a1f9a056c92d01a60404056813d871e2262056cce50bc216442f1842709c2043c0868d93015a36543e640ad8b320a0c4648cad16f6176c554813d06ae155c05640d381a604061d4893e81a724b4087816f113a215c45f8954819f09f41f182db11ce040200cc00b0031033614788128153008c0c8409f8016027a051c26902ed01de5f681e68047008c03b409f803630cc0404077886206fc03b40818322079203bc4810e5a1212039c5151772163c113823b0f0a05fc3f1403d80f601f403b8221068a32e201dc473007a0bd401d827b0a9100ee2368be7007611cc2e98411065100ee01d8be700e60de467f832880e711b40548be718120ae44758073019e00f410e82f080e7074c01e80a917ce19d40cd827908ca0bc201dc09f09ae033401d8373056d00ee5f380cd01a60ae401d82df1a2a02a403980a30102119c01e8329192a302408a81890e960fcc0d84189886a0e4407a81ff047100ee5f3809f03120ca4282803a83131f5c2368d1681a71ba45e4846508d6231a066c09f019a034c282846717ce135c69883630651034e06680cf057103365f38cff181235440c4403b99fe302401d84110882232a040c073057202a404f8be709ae13cc3658cf509220ad42f6851103ee11541194073807a2f9c26b80cd07c2101449580d30102133422d82ff08d601cc1b68545135d034e01e80cd07c2027c2028cd1013e135c28d8be7029a0af42fa83288103027c066803d07c22f042028bb50a362f9c0a680d301020bba069c03d019a0f8404f8cd10809033604f84d7056e00f40668359125610141ad8be7034a26ac0d080d303a60df20d2c0cd06b60d740d38bdd0349069e05481a717ce053428882b8834f0afc60840d381522f9c0a682b901a61444266846508d6129c46381a0834b0634612844506f9034e18c8c10819b027c06980a917ce053415c8375111a0ddc3eb80cd03a6069c1e78bdd0672306418881a504de23342098510834b11ac15f81a50a210c4626b82b6834f0ddc1ba803d09ae2ed4239853481a716844468bad06ed00f618883e5083a0c441f2842301a600f418883e508e600042fc826f06b230a2069c03d013e0c441f2847301522f9c4d982b909ae022c046814f01a6308c2338001056e06340d38510862300f404f8be707b630140a683110842146c25782bc87b70344194419b8336074c0d24311829a1072178c3910ed90bbe15c80a9057a14440fb870a857f11ac61b42b981520e5425c40a98f3a119c23980a88543165c30b87c8846f26e40f3420585f62fe457540a991fa250c0548be7009a081411b819701822f9c11c81a5003e037c194423981e6285a11bc0c30e1d081647e89430152027c5f38205046e1f5c17d81d3034a08e40cb83a710c908e647e84d7035a141429a4237809a135c1d3850510ca065c4f68d830651081647e804d128602a45f3820501a20e8442e84ef032e151c4f684cd101e0a2c451420592862f9c10282370f9e05fc11d80010b163424433423787ca2f72102c3e512862f7411288fd009a065c2b9800103e3060c2c0419b840a2aba054c4730151052e23682e2815331bc1f483e705e9027e0a5850709960a845d98be708e611b40f8809f05ea0de41ba8a1f16da174c3eb851b080a0bec15c856d015212bc0cd831083e311cc0a5850709961e4c1d08395074e1ea464587ae83d71224692414b88da052c239890319aa06341ca87b10a4220520a5ccd5054211cc5fc8be703e2052c213843305ae07ac28384dd031a)) (q (ReplayFast.packedGroup 6 0x12c0b48c6305360a0465d849d00ea17ac2d58023005a24d446882ab041632e41a280408097318c14d8cbb092612741f1890b009604ec048402d80a6318c140849d00ea178c2cc800900460b440dc839b17962262014c0750bc6002412880290b5a14344e44029801205a449b8169073623ca004c08f00a6002403a85e3005a12744728053117600041f3827d066a177c31780290122239c03488e0801322ec00b80230926318c298848307fe159c004402d802e00b435f8693010616b2016c49d11ca014c45d808f07ce005c35e8091005a32e41e580a50a320152047c02b0b06005c0298c63117632ec249853107fe1254024807d0d69014e029809f011e005c27d851f01460e7c1c481050a160f5406780ff1b26200a07fc389102a219c4a08d38819f014c04f83890146023c27d84c50bbe043c3a48867115e031c38b40a38002023a04fc08f0002023c00b84f309f613e4051896106aa21844bd809f0f55028e27d808f098a028c08783e7175e033c6c987f4819f023c27d810f07ce13145d78937002e137428f8301020a140c28585e3181e161c67989d4814713ec0478017098a269c42f89710a1615f469c8179126e0fe45d7802a80a705a402984f312b9014e02980a309e61e92051c4f309f2258404f80a306a624ea051c4f31289027e31e850f0a85014e2798052811f13cc1bf408188960d7a02bc66700ae071c54d402382d2008c14b8c23031d008e011818e80ab04b44f9813080830e9406c402380aa09ec02080cf01fe0a5401184c914ce14ac23f809f0bb21df41978215002201a44dc88288047046402a80cf01fe023c13d80410a02008c04080a281ff015402080ff08be085425081f50a66117429b40cf80aa03fc067807f0dba319a091c6e1000503fe13d862e8103002c04040cf842a015428080fe80ab06940158055197e2a4203bc76d0ac5015658b80550d1e129c27c8041032901564bf8b168083048c02080cf00ee1ffc02a852902d600aa02ac04100ee19c402a8123002e26a40368bef143e0c6c65c40778246005c03b81ed00da15ba07fc27b0581033e13d8501058209ec0978055008101de091818e8083048c0da804101fe063c03d865104f608540348077019d03fe02086510e161c3429b84cb01fe1b72020c3210082242a0daca630992048c015850114561a3c249857719920a541488ca68247048c00f41b189da2c120d3c46f074a0e3c47e41778806338a0bacab307f612c20b4c46f08da0004023412388de1ffc23680010afd045e6ca801e822b276c0da40eb830a05da070c49d09f602442a9834103f9036e08a87d113a20c343c9401f800210a407581170246007c2238551194e343c305401f8246218c08b8bcd16ce03ac26c82e101c22f1c00f817501b632bc0b48bd50c9614b44614169856a0acc1b981868247045c000812309362b4c0758b6701c2324c1008c3b0c95048e08b8b6705a603ac214844709fe15446878324822f2d9c0758429022e111c0b48bc701c1045e000846d08de03ac2318a15022e32e409187ee822f14f467b81c280eb01d428184e3180e251a03ac11700ea140c27084e3180e218c1c98469132101d60d386950a061374631828119761384271846f08d223dc3d9892111d232e40c180750575069e6038888822f0004280831f022e11d40c683f917f906960c6802a80eb2f3c2f2867e800f001c03a419d800e153a0cdc0070339065e5958b29060e284a025c27d07c62f6c53384c7009614c20c4c3f107ee21920bbc4890bed0516279814509ae1b920aac15502a623b20a2c0b90076051461781771766099412284670a3e0414180843313ee1e7c0c1853a828b13cc01d814482ef2ecc28f8105086600ec132830102ee12a467a41778a8a00b402e8059197e169a0b8c34f1aee2ac20a2c08b18c60a6c16a412b8076328a08dc03b1a8904164a881050236036408fc473129d046e237846d1249041628081050236047c231892309c204ac3c98ce50bc216440f6884d044a065c16e82408257046c231892309c21fe428187930bc605fc2c385ff1115047e082846f0237252c431806c8233000c0f6818c820b23fc082811908de22d208cc105023205e4577894a823317fc2c785eb023212dc28141198bfe16142f88105071e0f7c4c0410591aa225c1138105015a13ec24e8cbb18c60b4414088f703720cec65c4105820a140c2f185870bfe05e401583491972172401485de8203140c2f185870bfe225a069c1c9039a2d4202bc6670686072c5a940558802100c10c405389f62162003c057000e034c2f1850309c6014c02a868d0c860464373405780ae040400341198306283a080c46319ca1b3a069c5990311015e34281a70bc5014606884db1b15001e0698619023205c408080070de21a94616855b0be20692003c1010232014c02880070d4e1a8c1f7835702aa0512003c00702321b44029805700a2046c09586e282370f5c0298057185a05642ad855f17a616a463483b2823305c406981190236047c31383d50c3d047e1eb83dd0db5046e08c83d1083a0fb40b880d30236183c1eb86908237034c029805718ea31ec2ce80c10b7a1b541a883b70186189a08cc17101a6014c02b811b07ca10741f681190b7e0ecc313811f0d21046606981010ac2167c0bb8c7500a6014408c860e8237) (q (ReplayFast.packedGroup 6 0x35fa043c179000625740c187a4805f043400e402184f601b200eca65023d006e2208064801b046c00d800d07fa0b0c18c8578801b006c47284f3003a1f2c06e8013001a008422082ea803b02e400e8bd709561b2c00d88e502d600bc09980ef07ca106433c80d10156034c043413387ce03ba069cbd71a92115c06940ef803a1052017c01d17ae2ecc00d88e502d602e400b84f3081e0ca401c82c702aa10ac130813309a208bc02884a3021a0f9c2118a47104212b400a802f01dd0076239818119ea0a6400d88e508da056400e86b2830314bc254842081a712d40cf86d2803711cc00a816b176600ec279826511ca127423388bb13ee059456384af069a2f5c04882590036017402c8249026e18cc4ec830d0626034c551416b81722eda0b3c31b185505964d7831d0029057604886b51a9904de0d68af50aba15c418281aa805f03b447586af00c204dc204802f061a274a077c0ed0d5e018409b8af901de28820acc3b1084501060208bae82ab0104103415380820cc205fc041017d051602083ca827f01041b3413b8082322209cc041122104c602086e4825f01043f8412d8082116208fc04117b5046602082b08027010400941178082177a082c04106c10406020825481ff010436340fd80820aca072c041059d02f602080bc818f01040ae40b380821d62057c04116c5028e0208cb281430104059409f80820b2203cc041177d01b6020851c80cb010426a4055922a1204057826d04b5014e130854b01ba0d741bd40458afa21ba003c57d10bd0016002846d112e252c3cf8065000e011400a81830bfe162c2e58c8d156e254c16c8d95126501160028467129900a617d83fd0599001e2398005808201944a7800512a200a408b8d95000e01141e5886a808b00144a7806512a200a46ca8d931009001e003804500ca00144a8894f005236540b7881f0af901160208065000a25444a7802900a608f42498d95020a0c0422482f9000e1b94264826b199206e40d4807906be1134022859b00aa232444b405580ca00144a8894f00523654029878a808b347c4a7400780ca00144a8894f0052014c272811711de22d41138283155215ac0728912800b253c032851f000a001c56c886b116a01144ca8bab0f6d01160038053000a019428f8ad910d622d411488ef050e26640dc805504e1001e020894f000a019405685df0146364c4a74005929e01d42f585ab0bc22e9c2f485d10bc6166411e84df00a60194086804500da1fa433187dd055a306c66d8bf1027207bc050832d000e067412e8555000a059407e8d7a80db253c03a804500ca147c56c8ac30bc6161c029881d11de22d440c85ff044e018a022c897129e01d42f585ab0bc22e9c2f485d10bc616642c3823d09be0194086806d055a306c66d8bf1014204e410581ef065a001c0dc87df0ce5001e1428d6f04ea12fc116822b01fa15645ff85c10336001c2478045089d023e60385eb0b5617845d385e30b322f8458882ad17e2306c66d813f03e60284196825c80db2354029c08f129e014c03680750bc610cc011895100ca000c054817904ae2c742da88a4811f253c13b805281070b6400a40638bd616ac2f185991062306c0318d6e80cb020c0328015018e03fc04f802b02f206ec047874d19fa01d204fc0ff0106027c06340ff8e6e031c08780750bc6161c06cc0c305ca08ea063c065023e0052032c0650756253a05ac04d036d027e00083a312e1019603283950e890196041809f07ca019436a835d16160ca4032c395013e020c18083e501861eb40268467128612f403280b5006e11b44c081830c6e0c14519406581860b5c31b8064814b010429a409f874224ca041c737013e05540638951014a030c41588990106033e1d38014810711cc04140c7810611b428f8145020a0e9c4c940838106029604f88d4810725244a78083071e22aa041c227018e05e42ff85870b4a02942ff858f0bd601d404140c78056031c2ff85870b4a089c052c74f02b2273429f895105020a0c0528c62818f00ac0b48210814b13ec43640a38fba36643b5409f8076253c011895109be0b94080408f821e062c4354083805605e42be885280cb11b44c04055851608a42cd859f0b26181c032898080a705a44a5404b861e0052020c0410a2e135c26d89b48083135c26d837f069215d200ac8fb08ce24140258657002a231401d88fa802b23ec00a84d700a6177c397815301860102029c8fd07222402020c82b110d005647d846d0082240c00a87930cda25b2025c46d11f50106020851311f611b4481804b00a61e4c25d81830b9a163c11d871b044623ea029c8fb08da240c11387930a2612ec0c18cca809723ec23689030a261f641138793072e332c25d404191f611b448187930dee17342c7818107a2206411d804110f6180413d871a808306dc07885c2807f0f7401f4009808200a4004802300a605a40258055126a23443a0897902b21384632891280ab05a40118009009600a4020805501061c4c3ad87290e0a059c38f40838736031c4378a4d1335015600489c700ea178c2c380290059012e0148009021e01d42f18587009624d444c8563133a275a025c029021e01d42f185870736012c4f3879a80970e6c449404188c611a41d580d8805b0b942ff4029801200a405681690add00a602980090052) (ReplayFast.packedGroup 6 0x32ec01980a914c6318c47b8545099e11f41e78c4f0651020602b805d00da01e465d80330152298c63188f70a8a005424e81dd014e12bc249816900ce33240f08c3f090e133c6588167016e05b41bd80aa80f302a45318cbb092632e40ba81d5067230fa02ec0570152298c1de851b093a318c65d849302d2019c040890b157a01e402e83b902ea23dc0538a8f002a0b8c0f38cb10dc204fc055c7770e760b8c00a80ab04960ca2055c40b143203c40b1408180ae218c24e80a914c6318c0a784931976019c0198bc1080e154c19e84530156046c08f826d1686020459f40ab8152298c0248057093a32ec631814f00662f042a98ca9080e0cf443181dd02d211cc00a81c10df615040c1806e815313ec02b4091823601f602a8a690049017627d890b093a024202cc05900ba32fc0f04079843e13ec48588ad02ee085a034c473118d015e034805700fa13cc01980a880d300ec03e405780fa13cc531840318c632ec485805702ba00ec2b3405780fa13cc531840318c611cc0198a1d00d232e402b817100f2159a034c0fd193d015e03e846d031a13cc50e8c3f08e6318c0348033197205c40908567023215b402b876681530b544958a6280fb019c08d8025013a01a42218267005e026c694858b0b961bdc0b4800280d305cc033c49909f216543478469110610b455c83f5015d00ce0068001000600cc017831f093e046c2138117002e0014285808f010e01c404e835700aa089427880fb0506166c1394033802e001400680010006023c0a2809b06ae02740c28131002e0014285800d09f218ec08d402f984600cc10e84b1005e05a412f403380ce18941a3834d0065019e01e802f0afd00f601782e9008d00ce0338cd4805f00f401781bd0066023413c8625043a335415e8067819a09a2019c625029100be01e8279043a05a40f181df006624a401780a8807b00f4034821d04f2078c0338cd51846077c036862502d2224414980a90dc22fec21880ff077e1fca034c07d00f600f403482a7028501a610e827900da18942348cb7069612c423c81bf01a202ac13c806900ce0c9c15e824d048a01940828a2d07d5034610e827900da04e41f280d301a202ac0ed81af0049000e001895c805f000c017401d80060072039c00300e5047e001872a8237000c4b041138006064a087c003152503be001814081bb000c55340d9800629c2069c0030e85032e0018d12815b000c49d409d8006216204dc0031015023e0018944810f000c46e40758006255a038c0030e7901ae001881080c7000c4b240558006227a022c0030fc500b600188a88057000c390402580061e92011c0030f69002600187aa800f0d64002400380c6001c0118009043a04ec0018123015201ac01b84168013002401583a9004900ae0118117000d009601181c5004a1bd444c88f1162216d40b0808e80130094004895e8047002400381130012009404d818f12be226c404830b11b10026003809d0a02008c004802d0056011427d83e909261274531892715720ddc0518054808b00ac27d802d000e00241f4800f0196124c24e8a6306ee070c0eb892680570024011800707d202740128169024a0ddc060802b188e178a016c0071b2a0022003c169000d00ae03a896b0a05001e01580750bc6161c0038025010d00ae003818b004a219c1c7886e800f001c00480ad002e0f94467802b108e02a2003c025005a001c0c58866800f00940168045005605e41c48006808b00b403880ad004a0ba40158179071e0112016c071015a009403a85e30b0e00b41748087805605e42ff8563071e22ba016c0750bc6161c01280710a0200b438f80870bfd00b603a85e30b0e0094069802d114d034e0128389133a22ba038c07100ea178c2c3802501a60364016888081b301d42f1858701b201d42f18587015a071404d80250c561c7c2ff817b011d034e012802d117901c6012818b108a1c4c43a80d300e220ea069c09d004a339443940ad82d2069204ec469119d024645681770121026e01287a3034e026c01287a2813700043d0406388de233a012c09d004a365404e8025015a018c069809b112a0ba409e40d3805605e43e388de815b018c04e80250046365404d887c80c702b4031809d004a365418f810e815b02b42384063815a018c45040ad815a026e087802b013601d2056c0251b2a0272031c0ad180e366411380630b6902b660385e3004a11c408b802b0e3a05e467d409d804a02740568117021d02761d180d302f201d42f185870139034e012802b022e002403a85e30b0e034c3d389e71141034e4e480d300ea178c2c385ff1b32089c031878881a7000c03a85e30b0e05e404e817900ea178c0628b1c804b09dc01240b987920012049c64b0009009605c809319760092049cd930fb6364c1e980d300ea03bc06e40259b26034c03a85eb0b5603742cc85c70012124c27d849d028a05bc1ac8ab31216249c0518281115a0b2c6648093084a10c401282d708761f9c3ed81830556175c5e540ef8b0e089c2ff89e700c62032069c0dd0b0e140446780ad06920f9c13580d3053e259c2a682a10182107c0a689c281bb178c3018075119e02b41a4846907ce034c69b84c1083633941f6897d06561622069c009002e14e40928d6306722b1464540b9821e00ac0bc80750bc6161c2e384390912)))) (q (q (ReplayFast.packedGroup 6 0xfa4259800b00422ef40468030801700041f4802b0966002c1f280d508ce0bec0b28c910a9602a4475402180560de41f28021006302ec194402f88ce0002015c373005e0fa41f28033003a06cc1948c05005500be0008ce90a0e13dc05a400b80160004016836f006200bc28d81e5005a0fa400f4031805a0fa465f801f00020dbc017c4670409002e1b6800b07d20dcc0178328805b0dd41bc8b6d001600b40b485fb0a3612bc11b402d800200441bc8b6d005a13d40b287d705f500b60088165005a04b4097402d86f2002c5b684d100a100462398000801700042398001111a004400583790062119c17d400b8002119c446800b005900d65d1807914d900b65fc83e9005900c601c8037006205942578ae4805b000c016402f80020b9c67480df09ee02741238506803f0004236800108ce007a015c0010d960174015401f8006007c00784cf0996014419480130042231c1be402b800200ec015402d800200ec00e805d0057234c067802591321d1c4e5898c80471c0c3a9857b0ea900861b68c9102c9007e00084cb0006141c003801d02561ab41ae84d3099e042400f8329049e004c03d8c9102ca316406380db00ba1cd200fc00100760dc401b803102ca07e429e8c910546152c073400d81f627f43224003800600041f2800d08ce11b413788c719d2132c26980070d5a031c0958035161607e401580e68007322c2598165099e001c04b84a908fd00060008002802f016c02f400987ea0092001c02100063654004400380aa007c001809b030a005c04380090bfe16145d38227050a13ac38c80f9004613a42c483ed07ee024a010c017010e01c402a801d1396018a00bc01d00122f3400b8009007a008404080028043118c0108001800211bc0234025800e0282010c11b001200f40898003084e002401e80d9179a005c00e80ef1776000a004c02500ca00bc0108251007e0024016403f818a007401080ef04a20094017806500e5008601f8021004900fe0008025005e044c035801d01de0194044402b9b4202aa012c06500ea0094128836b01590096056808700ea0194012858b0b0a163c2e58ba70be2015400080030a1a145400b8117003e026c0c283170879009601280c50b2d00960158025008201140008003018a10fa015c07500ca00fc0154075815a01940b48003010611a4048406580ca2bb406c406580aa01d408681c5003a143c0478169000602b4031828501a6041c032882b022216940be818302ae07a460d4065850a089c11a81071ace161430181b9133224bc032811a811f00bc0434075815a01c408b808f00e90026004828c811f0e1404740b581be0e02057cd1706e902a6067876c813f019c529409d813e12ca012c0a907ce0124001801d004a01d402a808700c602744f38d67050a16140dc8ba7133228bc08d405f80be0012055c41d1ab2015a054c01d15b101fe046807f010a0cda053ca0700f22c3a035c021014e00ec069400980d605fc004402187ce0082053c3e50042030c01d80708113005c04440a1806602e204ec18300050266003803306ed025e19786a88103026c031850901d501f603c8212802b0c2400a4079861a005203bc31300290136026801480df0e8400a4069860a0052033c315002901761ca801480af0eb4206404f875a042a002c3cf000901261f1800480670f84002402788da01a200fc01d00c5005e00f801709fa0374427810e802f01c400b80dd021e027402a804f0b0a188200fc01f0235005e065810f002e018a00fc0cb0a26000403e8002803b012400e846d031a11cc00a805d00ce00cc17c801f00de1db40ad81c0803f012400f849300ae1274493801d08e6019c17c84f314c611b40c68015004e00cc2578121159604c404c8323078a02fc0938d17026d012600e8473004e365423682e300ce01244fb81648093009c6ca801d05da09f4239846d006612a42578171014e2f5c57289830dc23284094401f803a11cc00a846d00ba009c0338033003e012449a8d9511321db403b82270b16172c03c88250f760834026833e80f3323441380b50f79012600e8473019d007e1ce8033003a11b4239836504a2005444c828d070e262200ec01d003e000c033811b01b20154179809a803b009c086801d02d2000c02b84fb00aa318c5318049050206e45e5859b179e279c01240658362023a02ec05d010e009c04b805680bb0174032826300ad0196013805d1b2a11cc00a88d1070e234a02ec473002a13cc236803300ae12740fd81a10536124c65d8a63124e038402e88f11782346c1cc405d80ae07ec02e846d08c201943bf876303d617fa032c05703f60174236803300ca01dc30e87ea80cb11b4239805703f6017423080150fce1bdc2e6858f0bfe0e3443f405d80ce236a013c057004e127427d849310c6298c493827f00da0eec098402780ce32ec0548c6300ae0174036807911ee2a3c24980a914c632ec02b805d00da01e404c803318c623dc2a280810156246c013847d04a6019204cc4cf15fd009e02b80a914c602ac06b805d00da02040ec8079197600cc63188f70a8a005424e81dd014e12bc249813502d2071448d8d1908fa02840328723048a009c2b681970cee2864261830303de0262055c0a918c6015c5318493015611fc55c8065020209140c340ab80ba01b4040805700f2) (ReplayFast.packedGroup 5 0xa608e806c804b033c49f4013819e29fc0098029004e009402a402994fe004c01581b31692019c5124013806201941f4801306ea0594269802901ca116c046803b00a5004e53f8031019e24fc0d98065006a00a422888cd0586116c042808d0076011400980e70f8202ca015c02b0366002c01a802f0979011604a804f017a08c46ce4043812601b408e8bac808301b4058811d020500b60d9802714c201e45ce4015889200b400882f902d2063402e803f002a03dc03c8b32802b00b4008816900ba00fc22482f9031a012c00a88ea807f07c4023402d8892004402d848d005a017c00884e7007e01541428055009a05a40e280410cba306c4b4820b0222010c0dc8179030619cc3a4404180aa05a407988310b4a168c2cc8ba7062e162402a81c5044e030c02181830e9201041d78048807f122c022802d00be00440b481c5089201a403180730896066408880f501d2297401f8a0c80e701cc07b8079167101ce51e803f02bd01a609a8cb708a6224413e805513961c02031c28500a9017e008805c805b004402e802c80b70bf44b9807e805b00b40b488ae805b122c008844900be11fc5158c87005a016c4518d95003d016e041805a80bf133c008802d80be0b5c041802d1261017e02d88a300160ddc06086370f05016e06286370f39012e514844b1465010e4208d671036045410781510085011611e8030802b093c00a403f8496005201ac9ad004e00d201cc061010100c601f80148057015403a8476802b004401c802b002a00c40a68380802b00540178a8f02d20d1c1a6806907b2107200ac02f008a004400a403980b6018c025403180ca016a015c07302d200bc02d80150996019402284a9151e01a4460853d005632444638ce906be017c005888d1896038c0c886c9006202e405380390ada08fc03c87a703122e4a025c011095e011400ac04b002a0ff404f404b8096019c528406980d2294c03b8b8a80d301a403c8a5081130224033801514b9022652f80791735021e043806900ee292a043ca4900f22e0a01ac03500ce0054535402787de0fdc4ac4001804e000201dc03b15ed020601d85ae80f700ec230407580761c9a039cbb3000101c601d8be880d700ec13f406589ee0002031c4f50001017e01d82a480b7141c00040558076234a028c00b000e02bc04c40478f6206143b44045968203dc52a400998620022014c00b005100fe01d8264807b0004239805d126100ee01d80008073281c529840b0706250a01bc03700d201dc52e403794b601e45cc4031949e01e403b8b8717f22e12015c14b0001002e0008473000211b4005402196ca01e451b400b8056)) (q (ReplayFast.packedGroup 3 0x1b40358059003d000601880650012134c0a9835d000a36540098c2100020ccc02b400182d2063425784a9005e022c0a780e713c2068c00780010bde021c01b88eb00f6125c154856900c20a1400a87e08027002c20e805d0049001e0058005006200240678065012a001c269835d0786149c0a98109083a022c0a3889912b2009401680e7050a009c0b4802f1b2a32c403d8020800f002c1ba837706d20102002c0310066001c0158099002600140148a78802700cc003888d06ea005c03282c50d76006c0284009819e29fc4ac88990026001c0198375001200ac0388089050a017402a402b8066001c44680430131) (q (ReplayFast.packedGroup 2 0x3040078d9500322f140018899043605a42c6802f0abe0034011400f801600041ba800905ee0ddc002803100ca12bc41085f3001e03240b4802f0952004c1998057029e308404588c70146068c00a851100fa250c01f804b1471005601c80ec801f019405240018062019400484d302a6002c0008169095e) (ReplayFast.packedGroup 1 0x1007a00440374001803a00440028009019e002c003800106ea0ddc44682d705ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18071 : (runProg 6 (evenMask 217) (s18071,get4 s18071 0) p18071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h44 h64 h68 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18071 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5258 u38 38) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1169 71),(R Z6750 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2441,Z3881⟩,⟨⟨(R u71 Z324 71),(R Z5515 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,Z6919,Z1553,Z1553⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4371 u93 93)⟩,⟨⟨Z632,(R (R Z5656 u38 38) u102 102),Z632,Z632⟩,⟨Z1818,Z7204,Z1818,Z1818⟩,Z3071,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z877,(R Z5790 u107 107),Z877,Z877⟩,⟨(R u44 Z2196 44),(R Z7690 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3547,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5290,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1228 120),(R (R Z6786 u68 68) u80 80),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R (R Z2505 u80 80) u108 108) u128 128),Z4084⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5541 u38 38) u93 93) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1602 u93 93),(R Z6994 u28 28),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u117 Z2865 117),Z4431⟩,⟨⟨Z687,Z5681,Z687,Z687⟩,⟨(R u117 Z1911 117),Z7320,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z3232 u64 64),(R Z4977 u93 93)⟩,⟨⟨(R Z964 u84 84),Z5856,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z7800,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3610,(R (R (R Z5141 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5431,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1363 u28 28),(R Z6811 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u116 Z2589 116),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z440,(R Z5580 u93 93),Z440,Z440⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z7068 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u57 Z2947 57),(R (R Z4515 u38 38) u102 102)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2023 71),(R (R Z7448 u28 28) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3339,Z5015⟩,⟨⟨(R u117 Z1062 117),Z6430,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2332,Z3756,(R Z5177 u84 84)⟩⟩,⟨⟨⟨Z247,Z5471,Z247,Z247⟩,⟨Z1393,(R Z6853 u68 68),Z1393,Z1393⟩,Z2665,(R Z4220 u107 107)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5608 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1758,(R Z7129 u28 28),Z1758,Z1758⟩,(R u57 Z3020 57),(R Z4594 u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R Z5745 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2128 121),Z7539,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3458,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R Z1125 u118 118),(R Z6724 u68 68),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u126 Z2380 126),Z3858,(R Z5230 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5262 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1175 71),(R Z6755 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2450 u107 107),(R Z4052 u84 84)⟩,⟨⟨(R u71 Z329 71),(R (R Z5523 u93 93) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1562,Z6927,Z1562,Z1562⟩,(R u62 Z2790 62),(R Z4383 u93 93)⟩,⟨⟨(R Z650 u93 93),(R (R Z5662 u38 38) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u44 Z1823 44),Z7241,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨Z909,(R Z5796 u107 107),Z909,Z909⟩,⟨(R u44 Z2245 44),(R Z7740 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3566,(R (R (R Z5116 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5296,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),(R Z6793 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 (R u117 Z2538 117) 121),Z4096⟩,⟨⟨(R u71 Z370 71),(R Z5549 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1614,Z7039,Z1614,Z1614⟩,(R u120 (R u116 Z2910 116) 120),Z4446⟩,⟨⟨(R Z700 u80 80),Z5687,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u7 Z1987 7),(R Z7354 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3254,Z4985⟩,⟨⟨Z969,(R Z5998 u68 68),Z969,Z969⟩,(R u44 (R u12 Z2261 12) 44),Z3618,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1372,(R Z6831 u68 68),Z1372,Z1372⟩,Z2613,(R Z4167 u84 84)⟩,⟨⟨Z473,Z5591,Z473,Z473⟩,⟨(R u65 Z1695 65),(R Z7073 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2955 121),(R (R Z4526 u38 38) u102 102)⟩,⟨⟨(R u71 Z746 71),(R (R Z5725 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u120 Z2073 120),(R Z7480 u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3372,(R Z5023 u107 107)⟩,⟨⟨Z1079,Z6610,Z1079,Z1079⟩,(R Z2342 u125 125),Z3778,(R Z5208 u93 93)⟩⟩,⟨⟨⟨Z287,(R Z5476 u107 107),Z287,Z287⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6864 u68 68),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u120 (R u116 Z2698 116) 120),Z4227⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R Z5620 u107 107),(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨Z1762,(R Z7173 u80 80),Z1762,Z1762⟩,(R u57 Z3030 57),(R Z4602 u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5754 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z2151 44),Z7581,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3500,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u7 Z1132 7),(R (R Z6733 u68 68) u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2393 126),Z3862,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5275,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1203,(R (R Z6764 u68 68) u80 80),Z1203,Z1203⟩,(R u44 Z2455 44),(R Z4068 u93 93)⟩,⟨⟨(R u71 Z333 71),(R Z5531 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1585,(R Z6939 u80 80),Z1585,Z1585⟩,(R u120 (R u117 Z2852 117) 120),(R Z4391 u93 93)⟩,⟨⟨Z654,Z5670,Z654,Z654⟩,⟨Z1831,Z7265,Z1831,Z1831⟩,(R u62 Z3182 62),Z4959⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5810 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z7749 u28 28),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3572,(R Z5126 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5305,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R Z6798 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 (R u117 Z2551 117) 121),Z4119⟩,⟨⟨(R u65 Z418 65),(R (R Z5554 u93 93) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1633,(R Z7043 u28 28),Z1633,Z1633⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),Z4467⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5708 u38 38) u102 102) u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u71 Z2010 71),(R (R Z7401 u28 28) u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3258 u125 125) u128 128),Z4996⟩,⟨⟨Z982,Z6114,Z982,Z982⟩,Z2318,Z3645,(R (R Z5159 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5454 u38 38) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1376,(R (R Z6840 u28 28) u68 68),Z1376,Z1376⟩,(R u116 Z2642 116),Z4196⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5598 u38 38) u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),Z7082,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2962 121),(R (R Z4547 u38 38) u102 102)⟩,⟨⟨(R u12 Z764 12),(R (R Z5731 u38 38) u102 102),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z2083,Z7505,Z2083,Z2083⟩,Z3384,Z5035⟩,⟨⟨(R Z1101 u30 30),(R Z6715 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2348,Z3789,Z5216⟩⟩,⟨⟨⟨(R Z297 u102 102),Z5489,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1469 u30 30),(R Z6886 u80 80),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u116 Z2706 116),(R Z4316 u93 93)⟩,⟨⟨(R u12 Z557 12),Z5632,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1773,(R Z7189 u80 80),Z1773,Z1773⟩,(R u57 Z3034 57),Z4623⟩,⟨⟨(R u65 Z851 65),Z5762,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2171,(R Z7592 u28 28),Z2171,Z2171⟩,Z3509,(R Z5071 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6738 u28 28) u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2404,Z3873,Z5246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5283 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u120 Z1217 120),(R (R Z6782 u68 68) u80 80),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2482,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1597,Z6976,Z1597,Z1597⟩,(R u120 Z2856 120),(R Z4399 u93 93)⟩,⟨⟨(R Z676 u30 30),(R Z5674 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u116 Z1847 116),(R Z7298 u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u126 Z3206 126),(R Z4966 u93 93)⟩,⟨⟨Z938,Z5830,Z938,Z938⟩,⟨(R u44 Z2253 44),Z7769,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3591,(R Z5136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5422 u93 93) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6805 u68 68),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R (R Z2582 u52 52) u58 58),(R Z4139 u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z5570 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1654 u128 128),Z7055,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z2942 57),Z4490⟩,⟨⟨(R u7 Z714 7),(R (R Z5712 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2018 71),(R Z7416 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3263 u125 125),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z1023,(R (R Z6310 u28 28) u80 80),Z1023,Z1023⟩,Z2322,Z3713,(R Z5170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5462 u38 38) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1388,(R (R Z6847 u28 28) u68 68),Z1388,Z1388⟩,(R u116 Z2647 116),(R (R Z4212 u38 38) u102 102)⟩,⟨⟨(R u12 Z503 12),(R (R Z5602 u38 38) u102 102),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1726,Z7096,Z1726,Z1726⟩,(R u126 (R u121 Z2996 121) 126),(R Z4556 u107 107)⟩,⟨⟨Z774,(R (R Z5737 u38 38) u102 102),Z774,Z774⟩,⟨(R u121 Z2115 121),(R Z7524 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3447,Z5041⟩,⟨⟨Z1107,(R Z6719 u68 68),Z1107,Z1107⟩,(R u62 Z2360 62),Z3833,(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5508,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1541 126),Z6903,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u117 Z2758 117),Z4332⟩,⟨⟨Z599,Z5652,Z599,Z599⟩,⟨Z1814,(R Z7195 u80 80),Z1814,Z1814⟩,(R u121 Z3055 121),(R Z4904 u84 84)⟩,⟨⟨Z864,Z5774,Z864,Z864⟩,⟨(R Z2186 u108 108),(R Z7633 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3528,(R (R (R Z5091 u38 38) u84 84) u102 102)⟩,⟨⟨(R u71 Z1161 71),(R Z6743 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2430,Z3877,Z5250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1171 71),(R Z6751 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2443,Z3882⟩,⟨⟨(R u71 Z325 71),(R Z5516 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1554,Z6924,Z1554,Z1554⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4375 u93 93)⟩,⟨⟨(R Z646 u93 93),(R (R Z5657 u38 38) u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1819,(R Z7205 u28 28),Z1819,Z1819⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4914 u84 84)⟩,⟨⟨(R u26 Z879 26),(R Z5791 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u44 Z2198 44),Z7705,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3548,(R (R (R Z5106 u84 84) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5291,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1229 u84 84),(R (R Z6788 u68 68) u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z4087 u107 107)⟩,⟨⟨(R u7 Z343 7),(R (R Z5542 u93 93) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1603 u93 93),Z7009,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u117 Z2866 117),(R Z4435 u107 107)⟩,⟨⟨Z695,Z5682,Z695,Z695⟩,⟨(R u117 Z1914 117),Z7336,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z3233 u64 64),(R Z4978 u93 93)⟩,⟨⟨(R Z966 u84 84),(R Z5958 u68 68),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7824,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3614,(R (R (R Z5142 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5432 u38 38) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1364 u28 28),(R Z6813 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u116 Z2590 116),(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z5586 u93 93),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u65 Z1689 65),(R Z7069 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4516 u38 38) u102 102)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z2055 u56 56),(R (R Z7452 u28 28) u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3341,Z5019⟩,⟨⟨(R Z1070 u93 93),(R Z6542 u28 28),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2334,Z3763,(R Z5181 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5473 u107 107),Z268,Z268⟩,⟨Z1427,(R Z6856 u68 68),Z1427,Z1427⟩,(R u120 (R u116 Z2693 116) 120),Z4221⟩,⟨⟨(R Z545 u107 107),Z5610,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1759 u102 102),(R Z7130 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z3021 57),(R Z4595 u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R Z5746 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2131 u107 107),Z7547,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3472,(R Z5060 u84 84)⟩,⟨⟨(R Z1126 u118 118),(R Z6730 u68 68),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u126 Z2384 126),Z3859,(R Z5233 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5266 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1182,(R Z6756 u68 68),Z1182,Z1182⟩,(R Z2452 u107 107),Z4056⟩,⟨⟨(R u71 Z330 71),(R Z5524 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1566,(R Z6932 u80 80),Z1566,Z1566⟩,Z2825,(R Z4384 u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z5663 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1825,(R Z7248 u28 28),Z1825,Z1825⟩,(R u62 (R u57 Z3130 57) 62),(R Z4952 u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5800 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z7741 u28 28),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3568,(R Z5119 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5297,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1253 57),(R Z6794 u68 68),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u121 Z2542 121),Z4097⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z5551 u93 93) u107 107),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7040,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2911 116) 120),Z4450⟩,⟨⟨(R Z701 u80 80),Z5691,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u7 Z1996 7),(R Z7355 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3255,Z4989⟩,⟨⟨Z971,(R Z6002 u68 68),Z971,Z971⟩,(R u44 (R u12 Z2262 12) 44),Z3619,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5443 u38 38) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1373,(R Z6832 u68 68),Z1373,Z1373⟩,Z2632,(R Z4170 u84 84)⟩,⟨⟨Z484,Z5592,Z484,Z484⟩,⟨(R u65 Z1698 65),(R Z7074 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2956 121),(R (R Z4528 u38 38) u102 102)⟩,⟨⟨(R u71 Z748 71),(R (R Z5726 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u120 Z2075 120),(R Z7491 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3373,Z5029⟩,⟨⟨Z1082,Z6634,Z1082,Z1082⟩,(R Z2344 u125 125),Z3780,Z5209⟩⟩,⟨⟨⟨Z290,Z5482,Z290,Z290⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6866 u68 68),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u116 Z2700 116),Z4228⟩,⟨⟨(R u12 Z551 12),(R Z5623 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1763 u102 102),(R Z7178 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z3031 57),(R Z4614 u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5755 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2161 u58 58),(R Z7588 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3501,(R Z5065 u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z6734 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2396 u102 102),Z3864,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5277 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1205 u56 56),(R (R Z6769 u28 28) u68 68),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u44 Z2461 44),Z4071⟩,⟨⟨Z334,(R (R (R Z5532 u38 38) u93 93) u102 102),Z334,Z334⟩,⟨Z1586,(R Z6941 u80 80),Z1586,Z1586⟩,(R u120 (R u117 Z2853 117) 120),(R Z4392 u93 93)⟩,⟨⟨Z657,Z5671,Z657,Z657⟩,⟨(R u44 Z1833 44),Z7273,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u62 Z3191 62),Z4960⟩,⟨⟨(R Z915 u90 90),Z5817,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u44 Z2250 44),(R Z7751 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3575,(R (R (R Z5127 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5306,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6799 u68 68),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2560,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z421 65),(R Z5559 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1634,Z7044,Z1634,Z1634⟩,(R u57 Z2938 57),(R (R Z4470 u38 38) u102 102)⟩,⟨⟨(R u7 Z707 7),(R (R Z5709 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2012 71),(R Z7404 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6130 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2319,Z3649,(R (R Z5160 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5456 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1378,(R (R Z6841 u28 28) u68 68),Z1378,Z1378⟩,(R u116 Z2643 116),(R Z4199 u93 93)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5599 u38 38) u102 102) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),Z7084,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2963 121),(R (R Z4548 u38 38) u102 102)⟩,⟨⟨(R u12 Z770 12),(R (R Z5732 u38 38) u102 102),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u57 Z2086 57),(R Z7512 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386,Z5036⟩,⟨⟨Z1103,(R (R Z6716 u68 68) u80 80),Z1103,Z1103⟩,(R u62 Z2351 62),Z3823,Z5217⟩⟩,⟨⟨⟨(R Z298 u102 102),Z5494,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1470 u30 30),Z6887,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u120 (R u116 Z2709 116) 120),Z4318⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z5636,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨Z1788,(R Z7191 u80 80),Z1788,Z1788⟩,(R u121 Z3045 121),Z4647⟩,⟨⟨(R u65 Z853 65),Z5766,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2180,Z7605,Z2180,Z2180⟩,Z3512,(R Z5072 u84 84)⟩,⟨⟨(R u7 Z1145 7),(R Z6739 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2407,Z3874,(R (R Z5247 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5284 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1222,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1222,Z1222⟩,(R (R Z2501 u108 108) u128 128),(R (R Z4080 u38 38) u102 102)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1598,(R Z6982 u28 28),Z1598,Z1598⟩,(R u120 Z2859 120),(R Z4419 u93 93)⟩,⟨⟨(R Z677 u30 30),(R Z5678 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u116 Z1856 116),(R Z7299 u80 80),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u126 Z3209 126),(R Z4967 u93 93)⟩,⟨⟨Z940,Z5838,Z940,Z940⟩,⟨(R u44 Z2254 44),Z7777,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3593,(R (R (R Z5138 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5425 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z6808 u28 28) u68 68),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R Z2584 u52 52) u58 58),(R Z4142 u84 84)⟩,⟨⟨(R u65 Z428 65),(R Z5571 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1655 u80 80) u128 128),Z7060,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u57 Z2943 57),Z4494⟩,⟨⟨(R u7 Z716 7),(R (R Z5715 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2019 71),(R (R Z7444 u28 28) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3318,(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R Z1046 u53 53),(R Z6362 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2323,Z3733,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5463 u38 38) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1390,(R Z6848 u68 68),Z1390,Z1390⟩,(R u116 Z2649 116),Z4215⟩,⟨⟨(R Z540 u76 76),(R (R Z5603 u38 38) u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1746,Z7104,Z1746,Z1746⟩,(R u126 (R u121 Z2997 121) 126),Z4559⟩,⟨⟨(R u12 Z777 12),(R (R Z5738 u38 38) u102 102),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u121 Z2117 121),(R Z7526 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3451,Z5042⟩,⟨⟨Z1108,(R Z6720 u68 68),Z1108,Z1108⟩,(R u62 Z2364 62),Z3835,(R (R (R Z5224 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5509 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1542 126),Z6905,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u117 Z2761 117),(R Z4334 u107 107)⟩,⟨⟨Z609,(R (R Z5653 u38 38) u102 102),Z609,Z609⟩,⟨(R Z1815 u107 107),(R Z7201 u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z3057 121),(R Z4908 u84 84)⟩,⟨⟨(R u26 Z866 26),Z5777,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z2187,(R Z7643 u28 28),Z2187,Z2187⟩,Z3530,(R Z5096 u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z6745 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2431,Z3878,Z5253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5260 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1172 71),(R Z6753 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2448 u107 107),Z3883⟩,⟨⟨(R u71 Z326 71),(R Z5519 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1557,Z6925,Z1557,Z1557⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z4379 u38 38) u93 93) u102 102)⟩,⟨⟨Z647,(R (R Z5658 u38 38) u102 102),Z647,Z647⟩,⟨(R u44 Z1820 44),Z7216,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u116 Z3106 116),(R Z4915 u84 84)⟩,⟨⟨(R u26 Z882 26),(R Z5794 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u44 Z2243 44),(R Z7733 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3563,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5292,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z6790 u68 68) u80 80),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2507,(R Z4088 u107 107)⟩,⟨⟨(R u71 Z363 71),(R Z5543 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1604,Z7037,Z1604,Z1604⟩,Z2868,Z4439⟩,⟨⟨Z696,Z5685,Z696,Z696⟩,⟨(R Z1919 u102 102),Z7337,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z3234 u64 64),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R Z967 u84 84),(R Z5962 u68 68),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u44 Z2259 44),Z3615,(R (R (R Z5146 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5437,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1368,(R Z6818 u68 68),Z1368,Z1368⟩,(R u116 Z2602 116),(R Z4162 u84 84)⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z5587 u38 38) u102 102),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u65 Z1692 65),(R Z7071 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2949 121),(R (R Z4523 u38 38) u102 102)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u120 Z2062 120),(R Z7461 u80 80),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3351,(R Z5021 u107 107)⟩,⟨⟨Z1076,(R Z6550 u28 28),Z1076,Z1076⟩,Z2336,Z3775,(R Z5182 u84 84)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5474 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6858 u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u116 Z2694 116),Z4223⟩,⟨⟨(R u12 Z547 12),(R Z5617 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1760 u102 102),Z7145,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z3022 57),(R Z4596 u107 107)⟩,⟨⟨(R u1 Z828 1),(R (R Z5752 u38 38) u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2136,Z7549,Z2136,Z2136⟩,Z3489,(R Z5061 u84 84)⟩,⟨⟨(R Z1127 u118 118),(R Z6731 u68 68),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u126 Z2386 126),Z3860,(R Z5234 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5267 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1193,(R Z6757 u68 68),Z1193,Z1193⟩,(R Z2453 u107 107),Z4064⟩,⟨⟨(R u71 Z331 71),(R Z5525 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1579,(R Z6933 u80 80),Z1579,Z1579⟩,Z2842,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨Z652,Z5665,Z652,Z652⟩,⟨(R u44 Z1827 44),(R Z7249 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u62 (R u57 Z3131 57) 62),Z4953⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5801 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u44 Z2247 44),(R Z7743 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3569,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5301,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1254 57),(R Z6795 u68 68),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u121 (R u117 Z2544 117) 121),Z4100⟩,⟨⟨(R u1 Z398 1),(R (R Z5552 u93 93) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7041,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 Z2914 120),Z4462⟩,⟨⟨(R Z702 u80 80),Z5692,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u7 Z1997 7),(R Z7398 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3256,Z4990⟩,⟨⟨Z973,(R Z6062 u28 28),Z973,Z973⟩,Z2295,Z3620,(R (R Z5157 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5446,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1374,(R Z6838 u68 68),Z1374,Z1374⟩,(R Z2635 u52 52),(R Z4182 u84 84)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5596,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R Z7075 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2957 121),(R (R Z4532 u38 38) u102 102)⟩,⟨⟨(R u71 Z749 71),(R (R Z5727 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u120 Z2076 120),Z7494,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3375,Z5030⟩,⟨⟨Z1088,Z6686,Z1088,Z1088⟩,(R Z2345 u125 125),Z3783,(R (R Z5211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z5486,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6875 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u120 (R u116 Z2703 116) 120),Z4230⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z5625,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R Z1764 u102 102),Z7179,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u57 Z3032 57),(R Z4619 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5759 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2167,(R Z7589 u28 28),Z2167,Z2167⟩,Z3503,(R Z5066 u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z6735 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2401,Z3866,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5279 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1210,(R (R Z6779 u68 68) u80 80),Z1210,Z1210⟩,Z2463,Z4074⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1588,(R Z6949 u28 28),Z1588,Z1588⟩,(R u120 (R u117 Z2854 117) 120),(R Z4393 u93 93)⟩,⟨⟨Z663,(R Z5672 u107 107),Z663,Z663⟩,⟨(R u44 Z1836 44),(R Z7293 u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z4964⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5823,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z7753 u28 28),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3579,(R (R Z5129 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5419 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6801 u68 68),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,Z2579,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R u65 Z422 65),(R Z5560 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,Z7046,Z1637,Z1637⟩,(R u57 Z2939 57),(R Z4478 u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R Z5710 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2013 71),(R Z7412 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z5003 u38 38) u102 102) u107 107)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6182,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2320,Z3689,(R (R Z5163 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5457 u38 38) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1379,(R (R Z6843 u28 28) u68 68),Z1379,Z1379⟩,(R u116 Z2645 116),Z4203⟩,⟨⟨(R Z491 u90 90),(R (R Z5600 u38 38) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1706,(R Z7085 u28 28),Z1706,Z1706⟩,(R (R u121 Z2964 121) u125 125),(R Z4554 u107 107)⟩,⟨⟨(R u12 Z771 12),(R (R Z5733 u38 38) u102 102),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u57 Z2089 57),Z7515,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443,Z5037⟩,⟨⟨Z1104,(R Z6717 u68 68),Z1104,Z1104⟩,(R u62 Z2354 62),Z3824,Z5221⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5498,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1471 u30 30),Z6888,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u116 (R Z2716 u84 84) 116),Z4322⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z5645,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨Z1790,(R (R Z7192 u28 28) u80 80),Z1790,Z1790⟩,(R u121 Z3046 121),Z4649⟩,⟨⟨(R u65 Z854 65),Z5768,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2183 u108 108),Z7607,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3519,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨(R u7 Z1148 7),(R Z6740 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2412,Z3875,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5286,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 Z1223 120),(R (R Z6784 u68 68) u80 80),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),Z4082⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1600 u93 93),(R Z6992 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u120 Z2860 120),Z4422⟩,⟨⟨Z684,(R Z5679 u107 107),Z684,Z684⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z7300 u80 80),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R (R Z4968 u38 38) u93 93) u102 102)⟩,⟨⟨Z943,Z5845,Z943,Z943⟩,⟨(R u44 (R u12 Z2255 12) 44),Z7779,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3595,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5426 u93 93),Z88,Z88⟩,⟨Z1341,(R Z6809 u68 68),Z1341,Z1341⟩,(R Z2585 u58 58),(R (R (R Z4146 u38 38) u84 84) u102 102)⟩,⟨⟨(R u65 Z430 65),(R Z5576 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1656 u80 80) u128 128),Z7061,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u57 Z2944 57),Z4506⟩,⟨⟨(R u7 Z719 7),(R (R Z5716 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2021 71),(R (R Z7445 u28 28) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326,(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u117 Z1053 117),(R Z6363 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2325,Z3739,(R Z5173 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5464 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1391,(R Z6849 u68 68),Z1391,Z1391⟩,Z2655,Z4216⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5606 u38 38) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1752,(R Z7118 u28 28),Z1752,Z1752⟩,Z3018,(R Z4590 u107 107)⟩,⟨⟨Z782,(R (R Z5741 u38 38) u102 102),Z782,Z782⟩,⟨(R u121 Z2119 121),(R Z7528 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3454,Z5049⟩,⟨⟨Z1110,(R (R Z6721 u28 28) u68 68),Z1110,Z1110⟩,(R u62 Z2367 62),Z3837,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1546 126),Z6906,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u117 Z2764 117),(R Z4336 u107 107)⟩,⟨⟨Z621,(R (R (R Z5654 u38 38) u102 102) u107 107),Z621,Z621⟩,⟨(R Z1816 u107 107),Z7202,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z3059 121),(R (R (R Z4910 u38 38) u84 84) u102 102)⟩,⟨⟨(R u26 Z873 26),Z5782,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z2188 u108 108),(R Z7688 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3545,(R Z5101 u84 84)⟩,⟨⟨(R u71 Z1165 71),(R Z6748 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2435,Z3879,Z5256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5261 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1174 71),(R (R Z6754 u28 28) u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2449 u107 107),Z3886⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1560,Z6926,Z1560,Z1560⟩,(R (R u117 Z2771 117) u125 125),(R (R (R Z4380 u38 38) u93 93) u102 102)⟩,⟨⟨(R Z649 u93 93),(R (R Z5661 u38 38) u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1822,Z7227,Z1822,Z1822⟩,(R (R Z3120 u108 108) u128 128),(R Z4919 u84 84)⟩,⟨⟨Z887,(R Z5795 u107 107),Z887,Z887⟩,⟨(R u44 Z2244 44),(R Z7734 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3564,(R (R Z5114 u84 84) u93 93)⟩⟩,⟨⟨⟨Z35,Z5293,Z35,Z35⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z6792 u68 68) u80 80),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u57 Z2509 57),Z4091⟩,⟨⟨(R u71 Z364 71),(R Z5545 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1605 u93 93),(R Z7038 u80 80),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2869,Z4443⟩,⟨⟨(R Z699 u80 80),Z5686,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u7 Z1986 7),Z7342,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3235 u64 64),(R Z4982 u107 107)⟩,⟨⟨(R Z968 u84 84),(R (R Z5990 u28 28) u68 68),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u44 (R u12 Z2260 12) 44),Z3616,(R (R (R Z5147 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5438,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1370,(R (R Z6829 u28 28) u68 68),Z1370,Z1370⟩,(R Z2611 u118 118),(R Z4163 u84 84)⟩,⟨⟨(R u26 Z459 26),(R Z5589 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u65 Z1694 65),(R (R Z7072 u28 28) u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2951 121),(R (R Z4524 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u120 Z2064 120),(R Z7469 u80 80),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3353,(R Z5022 u107 107)⟩,⟨⟨Z1077,(R Z6566 u28 28),Z1077,Z1077⟩,Z2339,Z3776,(R Z5185 u84 84)⟩⟩,⟨⟨⟨Z285,(R Z5475 u107 107),Z285,Z285⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6860 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u120 (R u116 Z2697 116) 120),Z4224⟩,⟨⟨(R u12 Z548 12),(R Z5618 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1761 u102 102),Z7153,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z3029 57),(R Z4599 u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5753 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2143,(R Z7578 u28 28),Z2143,Z2143⟩,Z3498,(R (R (R Z5062 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z1128 u118 118),(R Z6732 u68 68),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u126 Z2390 126),Z3861,(R (R Z5236 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5268 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1199,(R Z6763 u68 68),Z1199,Z1199⟩,Z2454,(R Z4067 u93 93)⟩,⟨⟨(R u71 Z332 71),(R Z5526 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1584,(R Z6938 u80 80),Z1584,Z1584⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4388 u93 93) u107 107)⟩,⟨⟨Z653,Z5666,Z653,Z653⟩,⟨(R u44 Z1829 44),(R Z7250 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u62 Z3181 62),(R Z4957 u107 107)⟩,⟨⟨(R Z913 u84 84),(R Z5802 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u44 Z2248 44),(R Z7747 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3570,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5302,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1276 121),(R (R Z6796 u28 28) u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 (R u117 Z2550 117) 121),Z4104⟩,⟨⟨(R u65 Z415 65),(R (R Z5553 u93 93) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7042,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2923 116) 120),Z4466⟩,⟨⟨Z703,Z5696,Z703,Z703⟩,⟨(R u71 Z2007 71),(R Z7400 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3257,(R (R Z4991 u38 38) u102 102)⟩,⟨⟨Z976,Z6082,Z976,Z976⟩,Z2308,Z3642,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨Z164,Z5453,Z164,Z164⟩,⟨Z1375,(R (R Z6839 u28 28) u68 68),Z1375,Z1375⟩,(R Z2637 u52 52),(R Z4187 u84 84)⟩,⟨⟨(R Z488 u76 76),Z5597,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1701 65),(R Z7077 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2961 121),(R (R Z4535 u38 38) u102 102)⟩,⟨⟨(R u71 Z751 71),(R (R Z5730 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2078 u102 102),(R Z7502 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3382,Z5034⟩,⟨⟨(R Z1097 u30 30),(R Z6713 u68 68),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R Z2346 u125 125),Z3784,(R Z5213 u107 107)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z5488,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1461,Z6884,Z1461,Z1461⟩,(R u120 (R u116 Z2704 116) 120),Z4251⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z5626,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1771,(R Z7188 u80 80),Z1771,Z1771⟩,(R u57 Z3033 57),(R Z4620 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5760 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2169,(R Z7590 u28 28),Z2169,Z2169⟩,Z3505,(R Z5068 u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z6737 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2402,Z3868,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5280 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u120 Z1212 120),(R (R Z6780 u68 68) u80 80),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u44 Z2472 44),Z4076⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1589,(R Z6972 u28 28),Z1589,Z1589⟩,(R u120 (R u117 Z2855 117) 120),(R Z4395 u93 93)⟩,⟨⟨(R Z675 u30 30),(R Z5673 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1845,(R Z7294 u80 80),Z1845,Z1845⟩,(R u126 Z3205 126),Z4965⟩,⟨⟨Z926,Z5826,Z926,Z926⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z7762 u28 28),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3589,(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6803 u68 68),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R (R Z2581 u52 52) u58 58),(R Z4138 u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z5566 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1643,Z7054,Z1643,Z1643⟩,(R u57 Z2941 57),Z4486⟩,⟨⟨(R u7 Z713 7),(R (R Z5711 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2016 71),(R (R Z7413 u28 28) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z6194 u28 28),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2321,Z3708,(R Z5166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5459 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1386,(R (R Z6845 u28 28) u68 68),Z1386,Z1386⟩,(R u116 Z2646 116),Z4206⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5601 u38 38) u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1712,Z7092,Z1712,Z1712⟩,(R u126 (R u121 Z2992 121) 126),(R Z4555 u107 107)⟩,⟨⟨Z772,(R (R Z5736 u38 38) u102 102),Z772,Z772⟩,⟨(R u57 Z2095 57),(R Z7522 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3446,Z5040⟩,⟨⟨Z1105,(R Z6718 u68 68),Z1105,Z1105⟩,(R u62 Z2358 62),Z3830,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5502,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1472 u30 30),Z6894,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u117 Z2757 117),(R (R Z4328 u38 38) u102 102)⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z5646,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R Z1813 u107 107),(R Z7193 u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z3048 121),Z4666⟩,⟨⟨(R u65 Z856 65),Z5772,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2185 u108 108),Z7613,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3522,(R Z5089 u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z6741 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2413,Z3876,(R Z5249 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5287,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1224 120),(R (R Z6785 u68 68) u80 80),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2504 u80 80) u128 128),Z4083⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1601 u93 93),(R Z6993 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u117 Z2862 117),(R (R Z4427 u38 38) u102 102)⟩,⟨⟨Z686,Z5680,Z686,Z686⟩,⟨(R u117 Z1909 117),(R Z7302 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3211,(R Z4973 u93 93)⟩,⟨⟨Z954,Z5846,Z954,Z954⟩,⟨(R u44 Z2256 44),Z7798,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3596,(R (R (R Z5140 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5429 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1358,(R Z6810 u68 68),Z1358,Z1358⟩,(R (R Z2586 u52 52) u58 58),(R Z4151 u84 84)⟩,⟨⟨(R u65 Z431 65),(R Z5579 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1657 u80 80) u128 128),Z7063,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u57 Z2946 57),Z4510⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2022 71),(R (R Z7446 u28 28) u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3333,(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u117 Z1056 117),(R Z6410 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2326,Z3741,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5467,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1392,(R Z6851 u68 68),Z1392,Z1392⟩,Z2659,(R Z4219 u107 107)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5607 u38 38) u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1753,(R Z7128 u28 28),Z1753,Z1753⟩,(R u57 Z3019 57),(R Z4592 u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5742 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2126 121),(R Z7530 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3456,(R Z5058 u84 84)⟩,⟨⟨(R Z1124 u118 118),(R Z6723 u68 68),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u126 Z2377 126),Z3854,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5512 u93 93) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6918,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4340⟩,⟨⟨Z629,(R (R Z5655 u38 38) u102 102),Z629,Z629⟩,⟨(R Z1817 u107 107),Z7203,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z3069 u107 107),(R Z4911 u84 84)⟩,⟨⟨(R u26 Z875 26),(R Z5789 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u44 Z2194 44),(R Z7689 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3546,(R (R Z5102 u84 84) u93 93)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6749 u68 68) u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2437,Z3880,Z5257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18071 ok18071)
