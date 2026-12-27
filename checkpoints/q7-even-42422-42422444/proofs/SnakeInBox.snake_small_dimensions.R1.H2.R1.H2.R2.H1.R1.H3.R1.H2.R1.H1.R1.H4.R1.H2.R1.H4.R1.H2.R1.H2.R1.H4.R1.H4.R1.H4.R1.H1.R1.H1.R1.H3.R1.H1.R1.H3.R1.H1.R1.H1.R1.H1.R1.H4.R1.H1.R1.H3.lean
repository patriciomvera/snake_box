import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s30162 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495694347) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 9150566947541339553850) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173398221003) (lf 5903624713299868942348) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 140203907735759) (lf 936857586492899398) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112711552868493) (lf 1053958868151468056) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 1026932871938179148) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7674521155976508391444) (lf 14295916691) (lf 14295916691)) (lf 136905708208312)) (node (node (lf 14161240211) (lf 9371900838335818137628) (lf 14161240211) (lf 14161240211)) (node (lf 34088216215574) (lf 1053968763756265568) (lf 34088216215574) (lf 34088216215574)) (node (lf 51683154018330) (lf 7674728322658879438870) (lf 51683154018330) (lf 51683154018330)) (lf 3309863)) (node (node (lf 17594132365324) (lf 7822284277342989189172) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161584323) (lf 7674539163777948139528) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 891800694129475616) (lf 61029942616135) (lf 61029942616135)) (lf 981870486713761803))) (node (node (node (lf 1597575) (lf 1026906483658555416) (lf 1597575) (lf 1597575)) (node (lf 3154436131) (lf 7822338327135587500096) (lf 3154436131) (lf 3154436131)) (node (lf 112713566560397) (lf 7674521151578461880332) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 8781532989073698357310) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647215) (lf 139646433230872) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 8486484175180238897236) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 7969714097152671875092) (lf 14295916741) (lf 14295916741)) (lf 140203706269886)) (node (node (lf 954848892909928580) (lf 8855464061865049227292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276699) (lf 9150666049822886068324) (lf 105015911276699) (lf 105015911276699)) (node (lf 1745053) (lf 7305631313796454940698) (lf 1745053) (lf 1745053)) (lf 3260743)) (node (node (lf 4228112411) (lf 9371864822732938641460) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 7674593206973476683784) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 909828290939273254) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1053941277911760948))) (node (node (node (lf 10000375941) (lf 981883680853491736) (lf 10000375941) (lf 10000375941)) (node (lf 58826892337187) (lf 8486484164185122619456) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731143) (lf 7453205258689818394636) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 891820485338775620) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 810733701276532764) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 8634112170965712289876) (lf 11879686289) (lf 11879686289)) (node (lf 14967005383) (lf 7969876226739257507860) (lf 14967005383) (lf 14967005383)) (lf 3244301)) (node (node (lf 18143619751945) (lf 8486313016404165951532) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251527134608856825886) (lf 5903588682303826657288) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144036915530023070) (lf 891797395594592282) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3285391)) (node (node (lf 1318945) (lf 1026919677798645812) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 972878683709308936) (lf 5436399685) (lf 5436399685)) (node (lf 60480320979018) (lf 8191291208715307974694) (lf 60480320979018) (lf 60480320979018)) (lf 954875276826345483))) (node (node (node (lf 1677795333) (lf 1026926274868150296) (lf 1677795333) (lf 1677795333)) (node (lf 1417261) (lf 8855491103254022799424) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 7231979437793722482700) (lf 7583965261) (lf 7583965261)) (node (lf 1040503) (lf 936859780147445834) (lf 1040503) (lf 1040503))) (node (node (lf 14027071633) (lf 8486367050803601473564) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 8486529214475047567450) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 7674566193072293806102) (lf 53332287332377) (lf 53332287332377)) (lf 3277079)) (node (node (lf 102815008776339) (lf 1026915279752134700) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738289045536) (lf 7969660047360073564168) (lf 35738289045536) (lf 35738289045536)) (node (lf 15369789635) (lf 972878685319921696) (lf 15369789635) (lf 15369789635)) (lf 119855827861528)) (node (node (lf 106113677893777) (lf 9371999930721760002100) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047159889) (lf 7969885227341442498568) (lf 7047159889) (lf 7047159889)) (node (lf 69826572574827) (lf 7969876242132420296752) (lf 69826572574827) (lf 69826572574827)) (lf 1117009264881107028)))) (node (node (node (node (lf 155659) (lf 1144039658134208519) (lf 155659) (lf 155659)) (node (lf 1876131) (lf 1144016568389992506) (lf 1876131) (lf 1876131)) (node (lf 44535388921925) (lf 828743704692031500) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485263) (lf 936859785516154954) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 774704907479523460) (lf 119853210615832) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449468967) (lf 1144026463994642508) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 828747003763834900) (lf 14698569923) (lf 14698569923)) (lf 69826438225983)) (node (node (lf 46731190542357) (lf 8634058096983858167836) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 1080992560946430048) (lf 12953526453) (lf 12953526453)) (node (lf 14698569931) (lf 8191246163922941165590) (lf 14698569931) (lf 14698569931)) (lf 3260715)) (node (node (lf 10537361549) (lf 8633941016587685855284) (lf 10537361549) (lf 10537361549)) (node (lf 15235342531) (lf 828750301493461000) (lf 15235342531) (lf 15235342531)) (node (lf 4353927054535982596134) (lf 972865487422292000) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1116978477548142603))) (node (node (node (lf 873787397950718084) (lf 1116978477548142616) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1450151) (lf 8633995066380284166208) (lf 1450151) (lf 1450151)) (node (lf 14027432077) (lf 7231817308207136849932) (lf 14027432077) (lf 14027432077)) (node (lf 62129789796400) (lf 8781541996272953114686) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1433745) (lf 1080990361923141656) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 9371927890719907987540) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 7674611227969055965204) (lf 119311307415701) (lf 119311307415701)) (lf 3227907)) (node (node (lf 954862087519248516) (lf 9150620974244193681436) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 104466155454618) (lf 9150639029324633423974) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034767) (lf 7453250302382673575962) (lf 53332690034767) (lf 53332690034767)) (lf 3195211)) (node (node (lf 6375858207) (lf 8486457135990288580660) (lf 6375858207) (lf 6375858207)) (node (lf 954875284410613892) (lf 6494019600652427411464) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274597) (lf 101166210678822) (lf 7047274597) (lf 7047274597)) (lf 1144013269854748683))) (node (node (node (lf 13221666949) (lf 1053941275965161496) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 9371927879724791709760) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 828753600296828940) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 8191291225207982391364) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 8855247889082935050268) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 8855491114249139077204) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966907031) (lf 7969885233938512265236) (lf 14966907031) (lf 14966907031)) (lf 3211535)) (node (node (lf 396334361072549908) (lf 7084387488397454164012) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 140200551866543) (lf 7674476113383164837896) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332287299617) (lf 7305658338692754096160) (lf 53332287299617) (lf 53332287299617)) (lf 3187075)) (node (node (lf 53330676293663) (lf 1116991671688233012) (lf 53330676293663) (lf 53330676293663)) (node (lf 5973352519) (lf 7674701293364533772296) (lf 5973352519) (lf 5973352519)) (node (lf 495454789460115498) (lf 101166479114282) (lf 495454789460115498) (lf 495454789460115498)) (lf 1117004866834595916))) (node (node (node (lf 221195) (lf 1116998268757737496) (lf 221195) (lf 221195)) (node (lf 3020242956) (lf 9372062987713613070400) (lf 3020242956) (lf 3020242956)) (node (lf 101553901350691461298487312) (lf 7453376395475658784780) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2040055) (lf 8781650092559614853200) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 9371810766343270563868) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 9371972930014716657754) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 7305658333195195957270) (lf 8120967257) (lf 8120967257)) (lf 3244315)) (node (node (lf 981886983952629915) (lf 8855464070661142249516) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115691323553) (lf 6124994647185017716744) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 7305766425083811184672) (lf 15504007331) (lf 15504007331)) (lf 125353386082328)) (node (node (lf 864779649745649808) (lf 7822284280641524072506) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1663051) (lf 7674755336560062316552) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 936845486496284720) (lf 69826438324303) (lf 69826438324303)) (lf 1026940568519524363)))) (node (node (node (node (lf 548899) (lf 1144040757645852683) (lf 548899) (lf 548899)) (node (lf 1876141) (lf 9150611983537613340730) (lf 1876141) (lf 1876141)) (node (lf 43985633099844) (lf 7453151215494289850380) (lf 43985633099844) (lf 43985633099844)) (node (lf 9372026984762366017742) (lf 114361558171728) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 918828892453707908) (lf 1080983764853276696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819243183) (lf 8855473095452583051340) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 7969687075554907602964) (lf 48933972254741) (lf 48933972254741)) (lf 69826371108926)) (node (node (lf 83418980732527781374738436) (lf 1026906483659112476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261812) (lf 1144050653250650208) (lf 136352328261812) (lf 136352328261812)) (node (lf 122610245066907) (lf 8191291199919214952470) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 10537312397) (lf 7822338320538517733428) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 7674566185375712411656) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 828755801064947750) (lf 135805726941383) (lf 135805726941383)) (lf 864790093561856052))) (node (node (node (lf 4630585349) (lf 981879282806915096) (lf 4630585349) (lf 4630585349)) (node (lf 12416508041) (lf 954868680561950784) (lf 12416508041) (lf 12416508041)) (node (lf 5436465227) (lf 7969687071156861091852) (lf 5436465227) (lf 5436465227)) (node (lf 16175186128) (lf 8191291221909447508030) (lf 16175186128) (lf 16175186128))) (node (node (lf 1695879) (lf 1117024657037197336) (lf 1695879) (lf 1695879)) (node (lf 11216124835161333678096) (lf 1080980466318442580) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564352199) (lf 972878684514615316) (lf 14564352199) (lf 14564352199)) (lf 3350935)) (node (node (lf 10671546515) (lf 9150666010240467468316) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 9372063008604333998182) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 936849887898239002) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3342673)) (node (node (lf 14966595743) (lf 9371900851529957670964) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276964839556) (lf 765686710423339016) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528037642341) (lf 8781505954281794551846) (lf 66528037642341) (lf 66528037642341)) (lf 1144016568389681163))) (node (node (node (lf 188423) (lf 864793387331960856) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 1116998268757999680) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 7453250294686092181516) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1071964470836527172) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 837755299040804892) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 9372026969911710318676) (lf 132504104607889) (lf 132504104607889)) (node (lf 999917878626533526) (lf 8191291198819703324692) (lf 999917878626533526) (lf 999917878626533526)) (lf 3326223)) (node (node (lf 85231410240267290920763402) (lf 9371810775139363586092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019871287689374) (lf 5903624711100845686792) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 436900846807679008) (lf 7674611234566125731872) (lf 436900846807679008) (lf 436900846807679008)) (lf 85770966892568)) (node (node (lf 35736342732817) (lf 8855464075059188760628) (lf 35736342732817) (lf 35736342732817)) (node (lf 5973270537) (lf 7453367386077380771848) (lf 5973270537) (lf 5973270537)) (node (lf 129207851638955) (lf 7674737340853250474026) (lf 129207851638955) (lf 129207851638955)) (lf 116554675683335))) (node (node (node (lf 42333143965709) (lf 112156629106712) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234445) (lf 8486457149184428113996) (lf 11611234445) (lf 11611234445)) (node (lf 114912791199888) (lf 7969903243938975268876) (lf 114912791199888) (lf 114912791199888)) (lf 2039929)) (node (node (lf 10134659219) (lf 9150503880653881835548) (lf 10134659219) (lf 10134659219)) (node (lf 12416622771) (lf 9371999951612480929882) (lf 12416622771) (lf 12416622771)) (node (lf 16711885013) (lf 882806692101259286) (lf 16711885013) (lf 16711885013)) (lf 3178785)) (node (node (lf 18143888236565) (lf 9150666019036560490540) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624206496) (lf 7305586267904576503816) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 855771897110446112) (lf 1876069) (lf 1876069)) (lf 128649974185995)) (node (node (lf 2886000675) (lf 8633941019886220738618) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 8191291192222633558024) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361574202983892762670) (lf 972881985465417790) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1144034160575987723)))) (node (node (node (node (lf 1335429) (lf 918820090991050776) (lf 1335429) (lf 1335429)) (node (lf 12148121733) (lf 9371981919621785370682) (lf 12148121733) (lf 12148121733)) (node (lf 114912724082885) (lf 666609717644263436) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762097385646) (lf 7453367415764194721854) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 385035) (lf 126450683084824) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 9150666036628746534988) (lf 16040452267) (lf 16040452267)) (node (lf 46734747664404) (lf 7231844334202947633172) (lf 46734747664404) (lf 46734747664404)) (lf 140203773386943)) (node (node (lf 99516339626117) (lf 1116978477548699676) (lf 99516339626117) (lf 99516339626117)) (node (lf 34088820293658) (lf 9371981942711529554020) (lf 34088820293658) (lf 34088820293658)) (node (lf 1794261) (lf 1071939182069088278) (lf 1794261) (lf 1794261)) (lf 3309887)) (node (node (lf 2214846487) (lf 8486421107193269551156) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 6494001586253917896712) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 7305703377987562766374) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 981883680853491719))) (node (node (node (lf 9463472261) (lf 1144008871808172056) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 9150539929242110165056) (lf 12416589961) (lf 12416589961)) (node (lf 5302214727) (lf 828750301761896460) (lf 5302214727) (lf 5302214727)) (node (lf 16174940336) (lf 1071961172301643838) (lf 16174940336) (lf 16174940336))) (node (node (lf 927837191354318982) (lf 7084360458003596869660) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12953460911) (lf 8634103163766457532500) (lf 12953460911) (lf 12953460911)) (node (lf 14967054487) (lf 855765300040679444) (lf 14967054487) (lf 14967054487)) (lf 3260681)) (node (node (lf 48929945346069) (lf 7822230229749414133804) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523358271) (lf 9372063014101892137072) (lf 8523358271) (lf 8523358271)) (node (lf 14967070879) (lf 7674728324857902694426) (lf 14967070879) (lf 14967070879)) (lf 3342687)) (node (node (lf 12819095703) (lf 8634058110177997701172) (lf 12819095703) (lf 12819095703)) (node (lf 13893165251) (lf 855785093397463048) (lf 13893165251) (lf 13893165251)) (node (lf 13282196226605860044900) (lf 882796793409601574) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 105559559241739))) (node (node (node (lf 1237127) (lf 918839882200645656) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 9150611986836148224064) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1712209) (lf 882806691430170636) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 936857581124190278) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 7822284264148849655836) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 1053962166686449754) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568218308758) (lf 1071938082557460500) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3277077)) (node (node (lf 102815008792731) (lf 8634031084182186917932) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 7010429355525432049672) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 882806692772347936) (lf 7181475939) (lf 7181475939)) (lf 112159246352408)) (node (node (lf 53330676293649) (lf 8855473082258443518004) (lf 53330676293649) (lf 53330676293649)) (node (lf 5436383241) (lf 882780300735184904) (lf 5436383241) (lf 5436383241)) (node (lf 129207784521898) (lf 936849889374634032) (lf 129207784521898) (lf 129207784521898)) (lf 1035944471588290644))) (node (node (node (lf 81000834017446539126980612) (lf 981901273039798296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 9371900864724097204300) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 936825695286984716) (lf 1728595) (lf 1728595)) (lf 8121024600)) (node (node (lf 10403111059) (lf 8486457122796149047324) (lf 10403111059) (lf 10403111059)) (node (lf 101167217918100) (lf 1053967664244621408) (lf 101167217918100) (lf 101167217918100)) (node (lf 52232909840411) (lf 7674701301061115166742) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 144131132739452940) (lf 8412553066105004310580) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 5033730115) (lf 675614717875765256) (lf 5033730115) (lf 5033730115)) (node (lf 6980149316) (lf 8191237162221244547104) (lf 6980149316) (lf 6980149316)) (lf 136347495104523)) (node (node (lf 1859747) (lf 8634031091878768312378) (lf 1859747) (lf 1859747)) (node (lf 129206509461699) (lf 999873891047030792) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090799) (lf 891820490707484740) (lf 132507192090799) (lf 132507192090799)) (lf 126450683084811))))) (node (node (node (node (node (lf 155653) (lf 139647037456480) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1026922976333529146) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173263995074) (lf 6124985642184786214924) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 140203907735727) (lf 972886383511928902) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293049477) (lf 1080980466318344216) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 1035940071327137868) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 7969669061156398088212) (lf 1794259) (lf 1794259)) (lf 136905708208312)) (node (node (lf 7748434236364146507923) (lf 981870487116922908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64875347197990) (lf 1080990361923141728) (lf 64875347197990) (lf 64875347197990)) (node (lf 50033282596890) (lf 882787997316579350) (lf 50033282596890) (lf 50033282596890)) (lf 3326247)) (node (node (lf 88521223397517) (lf 8043645206227906461748) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 693629116385280008) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 7674755349754201849888) (lf 61029942616103) (lf 61029942616103)) (lf 85770967449628))) (node (node (node (lf 1335443) (lf 1035913683047514136) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 8043699256020504772672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980237) (lf 6272586616372495335436) (lf 13758980237) (lf 13758980237)) (node (lf 62129856716849) (lf 7674737351848366751806) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 1080989262411497496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 8634058127770183745620) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 8191075026037589147668) (lf 117112149942421) (lf 117112149942421)) (lf 1148553160883421374)) (node (node (lf 954862087519248530) (lf 9150611967044938924060) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015911211163) (lf 9372026978707803340900) (lf 105015911211163) (lf 105015911211163)) (node (lf 1679517) (lf 7969714100451206758426) (lf 1679517) (lf 1679517)) (lf 3293511)) (node (node (lf 6375596059) (lf 8043735278220454035508) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 7969741112153366380552) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 936849888703545382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1080962874132037643))) (node (node (node (lf 1155205) (lf 98962489376792) (lf 1155205) (lf 1155205)) (node (lf 58827831877675) (lf 8634058116775067467840) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 7969714092754625363980) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7674755369545411149892) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 8412526031313100505116) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 8855473099850629562452) (lf 16174686381) (lf 16174686381)) (node (lf 14967005335) (lf 8191237155624174780436) (lf 14967005335) (lf 14967005335)) (lf 3260685)) (node (node (lf 48930482233365) (lf 8633886968994110799916) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117051) (lf 7231754255613330292744) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690018385) (lf 8191291202118238208026) (lf 53332690018385) (lf 53332690018385)) (lf 3309935)) (node (node (lf 35736342749213) (lf 1035926877187604532) (lf 35736342749213) (lf 35736342749213)) (node (lf 5973270597) (lf 101164197412872) (lf 5973270597) (lf 5973270597)) (node (lf 60480320978986) (lf 936839988938145830) (lf 60480320978986) (lf 60480320978986)) (lf 981896874993221643))) (node (node (node (lf 9739988966106397196292) (lf 1035933474257109016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 9150639008433912496192) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 7453340366678639755276) (lf 62128917192781) (lf 62128917192781)) (node (lf 974951) (lf 8191327260602071187536) (lf 974951) (lf 974951))) (node (node (lf 14027202705) (lf 8633941003393546321948) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 8634103167064992415834) (lf 12550824099) (lf 12550824099)) (node (lf 8120901717) (lf 7969714098252183502870) (lf 8120901717) (lf 8120901717)) (lf 3293463)) (node (node (lf 120409073868947) (lf 1035922479141093420) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362469408) (lf 8191020976244990836744) (lf 4362469408) (lf 4362469408)) (node (lf 15369789603) (lf 999900283084193824) (lf 15369789603) (lf 15369789603)) (lf 119852807421963)) (node (node (lf 864779649745649808) (lf 9150666023434607001652) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5973352457) (lf 8191246156226359771144) (lf 5973352457) (lf 5973352457)) (node (lf 69826572574823) (lf 882802290967740464) (lf 69826572574823) (lf 69826572574823)) (lf 1117009263874179083)))) (node (node (node (node (lf 286731) (lf 1144039658134208523) (lf 286731) (lf 286731)) (node (lf 15369412771) (lf 8486529196882861523002) (lf 15369412771) (lf 15369412771)) (node (lf 44535388921869) (lf 7010429357724455305228) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 111063023288394) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918820095555379332) (lf 1026940568519524376) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449600047) (lf 8634103159368411021388) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 7010456383720266088468) (lf 14698569875) (lf 14698569875)) (lf 69826908110942)) (node (node (lf 46732801155093) (lf 8855419025868775440412) (lf 46732801155093) (lf 46732801155093)) (node (lf 136902151184565) (lf 1117021358502264928) (lf 136902151184565) (lf 136902151184565)) (node (lf 14698569883) (lf 891795196571336726) (lf 14698569883) (lf 14698569883)) (lf 3309867)) (node (node (lf 88521223348365) (lf 8855301945472603127860) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 7010483398720960593928) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 999887085186564128) (lf 131407143526599) (lf 131407143526599)) (lf 954857684640038923))) (node (node (node (lf 1089541) (lf 1144000075715018776) (lf 1089541) (lf 1089541)) (node (lf 1515687) (lf 9150503900445091135552) (lf 1515687) (lf 1515687)) (node (lf 13758931085) (lf 7305604284502109274124) (lf 13758931085) (lf 13758931085)) (node (lf 62129789599792) (lf 7969903271426765963326) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1695889) (lf 1117019159478976536) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 1026937269984690260) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295802005) (lf 855785094202769428) (lf 14295802005) (lf 14295802005)) (lf 3252619)) (node (node (lf 1237015) (lf 8855491083462813499420) (lf 1237015) (lf 1237015)) (node (lf 104466155389082) (lf 9371999958209550696550) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701915) (lf 7674611231267590848538) (lf 69825498701915) (lf 69825498701915)) (lf 3260747)) (node (node (lf 10805829787) (lf 8634031088580233429044) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878448541828) (lf 7305676339897124077576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642343) (lf 1071957877524906022) (lf 66528037642343) (lf 66528037642343)) (lf 954865381221548043))) (node (node (node (lf 1613957) (lf 1080962874132037656) (lf 1613957) (lf 1613957)) (node (lf 102816082665643) (lf 1026926274868412480) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 7305658327697637818380) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 936856481612562500) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 9150395794262824747036) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 9150639019429028773972) (lf 12953460881) (lf 12953460881)) (node (lf 16577716375) (lf 891794097059708948) (lf 16577716375) (lf 16577716375)) (lf 3244303)) (node (node (lf 396334361072533512) (lf 9150422824656682041388) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 140200551866527) (lf 7969624018563054534664) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332622901328) (lf 7674593220167616217120) (lf 53332622901328) (lf 53332622901328)) (lf 3219847)) (node (node (lf 18143888220177) (lf 1144013269855109172) (lf 18143888220177) (lf 18143888220177)) (node (lf 7047094343) (lf 7969849198544423469064) (lf 7047094343) (lf 7047094343)) (node (lf 131407411962059) (lf 7231979454286396899370) (lf 131407411962059) (lf 131407411962059)) (lf 1144026464598868044))) (node (node (node (lf 352267) (lf 1144019866924613656) (lf 352267) (lf 352267)) (node (lf 3221594124) (lf 8043735291414593568844) (lf 3221594124) (lf 3221594124)) (node (lf 132505178595533) (lf 7674737324360576057356) (lf 132505178595533) (lf 132505178595533)) (lf 17114783975)) (node (node (lf 1812111379) (lf 8412634117704157593628) (lf 1812111379) (lf 1812111379)) (node (lf 434226) (lf 9150621008329054142554) (lf 434226) (lf 434226)) (node (lf 6510288921) (lf 7305703369191469744150) (lf 6510288921) (lf 6510288921)) (lf 3277083)) (node (node (lf 981886983818403986) (lf 9150611975841031946284) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288670369) (lf 6493929528659879837704) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 7674701306558673305632) (lf 15772442819) (lf 15772442819)) (lf 126452897726488)) (node (node (lf 105563922088080) (lf 864793389479493690) (lf 105563922088080) (lf 105563922088080)) (node (lf 58829979623499) (lf 7969903241739952013320) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 891817192172601406) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1035947767908483083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144046255204073483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482885) (lf 9371972912422530613306) (lf 1482885) (lf 1482885)) (node (lf 43985633099788) (lf 7674512144379207122956) (lf 43985633099788) (lf 43985633099788)) (node (lf 9372026984762366017710) (lf 118759604682840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 139275) (lf 1117012562409111576) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 9371981929517390020684) (lf 16040468655) (lf 16040468655)) (node (lf 48384216547396) (lf 6493974571253223391252) (lf 48384216547396) (lf 48384216547396)) (lf 140204310388959)) (node (node (lf 83418980840614172431630340) (lf 1035913683048071196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 8634112179761805312100) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 936831192845123606) (lf 122610245001371) (lf 122610245001371)) (lf 3260721)) (node (node (lf 720662262378037388) (lf 8043699249423435006004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704884293) (lf 7969714090555602108424) (lf 5704884293) (lf 5704884293)) (node (lf 135805726941351) (lf 7010528451209908797478) (lf 135805726941351) (lf 135805726941351)) (lf 864790088797028363))) (node (node (node (lf 1409392645) (lf 94564442800152) (lf 1409392645) (lf 1409392645)) (node (lf 1515697) (lf 8412670166292385923136) (lf 1515697) (lf 1515697)) (node (lf 5436465223) (lf 8191048000041778364428) (lf 5436465223) (lf 5436465223)) (node (lf 16175186096) (lf 936853183077679166) (lf 16175186096) (lf 16175186096))) (node (node (lf 1433759) (lf 1144050653250650136) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 1117009263874277460) (lf 11879702701) (lf 11879702701)) (node (lf 14564352151) (lf 7305766418486741418004) (lf 14564352151) (lf 14564352151)) (lf 3178761)) (node (node (lf 86871553228934) (lf 9372026939125384740892) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592315) (lf 9150666053121420951658) (lf 4362592315) (lf 4362592315)) (node (lf 12913288357382577569822) (lf 972878684917268506) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162463)) (node (node (lf 10671579287) (lf 981883681256456244) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 7231916385199915925512) (lf 1630279) (lf 1630279)) (node (lf 7584161893) (lf 7305793449980110340134) (lf 7584161893) (lf 7584161893)) (lf 954868683179196480))) (node (node (node (lf 319495) (lf 102261024309272) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 1144019866924875840) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 8191120057635816423436) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 7674755370644922777670) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 8633913981795782049820) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 9372062998708729348180) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568621060246) (lf 936830093333495828) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3178773)) (node (node (lf 85232590831888008332066826) (lf 9150503889449974857772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9371810785588751483038) (lf 6124985639985762959368) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332220182560) (lf 828759099197227040) (lf 53332220182560) (lf 53332220182560)) (lf 98965106622488)) (node (node (lf 53330676293661) (lf 9150611980239078457396) (lf 53330676293661) (lf 53330676293661)) (node (lf 7047012361) (lf 7674728314962298044424) (lf 7047012361) (lf 7047012361)) (node (lf 130857656139978) (lf 7674755355251759988778) (lf 130857656139978) (lf 130857656139978)) (lf 116557293027412))) (node (node (node (lf 42334217805837) (lf 1026932871938015256) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686285) (lf 8634031101774372962380) (lf 11879686285) (lf 11879686285)) (node (lf 1080978823360118928) (lf 8191264172823892541452) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 66528373178456)) (node (node (lf 10403094675) (lf 9371864809538799108124) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 9150666044325327929434) (lf 101716973740181) (lf 101716973740181)) (node (lf 16644776148) (lf 936849887629803542) (lf 16644776148) (lf 16644776148)) (lf 3211553)) (node (node (lf 18143888236557) (lf 9372062976718496792620) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 7674521149379438624776) (lf 106115221553312) (lf 106115221553312)) (node (lf 57181383442500) (lf 7305793446681575456800) (lf 57181383442500) (lf 57181383442500)) (lf 131950455947288)) (node (node (lf 1368227) (lf 9150449853951027707962) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 936823496263729160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 999903583229689918) (lf 132507192090855) (lf 132507192090855)) (lf 125353386082400)))) (node (node (node (node (lf 1597573) (lf 954848888546885656) (lf 1597573) (lf 1597573)) (node (lf 15369412741) (lf 9150639005135377612858) (lf 15369412741) (lf 15369412741)) (node (lf 14027432139) (lf 8781316788803793485836) (lf 14027432139) (lf 14027432139)) (node (lf 9372022478413690945710) (lf 7674728344649111994430) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 647179) (lf 128649974775832) (lf 647179) (lf 647179)) (node (lf 12819226791) (lf 9372062994310682837068) (lf 12819226791) (lf 12819226791)) (node (lf 48384216432660) (lf 7305631310497920057364) (lf 48384216432660) (lf 48384216432660)) (lf 140204243271902)) (node (node (lf 117110136348821) (lf 1144000075715575836) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088820228122) (lf 8855491123045232099428) (lf 34088820228122) (lf 34088820228122)) (node (lf 1794253) (lf 828750302701420570) (lf 1794253) (lf 1794253)) (lf 3350935)) (node (node (lf 4228128799) (lf 8633995059783214399540) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 828753600028393480) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 855785095410728998) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981883680853491723))) (node (node (node (lf 10000343173) (lf 864790088797028376) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275464) (lf 9371900858127027437632) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 7010483400919983849484) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7453376426261984362564) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 7527082315773431414812) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 8855464092651374805076) (lf 16174686383) (lf 16174686383)) (node (lf 16577667271) (lf 7305793440084505690132) (lf 16577667271) (lf 16577667271)) (lf 3293449)) (node (node (lf 18143619768329) (lf 8043591158634331406380) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956063) (lf 5460866824533992112136) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612319) (lf 7969876230037792391194) (lf 140202699612319) (lf 140202699612319)) (lf 3228009)) (node (node (lf 14966579351) (lf 8855419039062914973748) (lf 14966579351) (lf 14966579351)) (node (lf 15503777987) (lf 882806691161735176) (lf 15503777987) (lf 15503777987)) (node (lf 1925227) (lf 7674737338654227218470) (lf 1925227) (lf 1925227)) (lf 1035933476472012864))) (node (node (node (lf 1368199) (lf 954868679756480536) (lf 1368199) (lf 1368199)) (node (lf 1053944579064430763) (lf 9371972915721065496640) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6510223439) (lf 909828289194442764) (lf 6510223439) (lf 6510223439)) (node (lf 8121147495) (lf 8191327255104513048646) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 8043645193033766928412) (lf 11879456905) (lf 11879456905)) (node (lf 483379) (lf 1080983764853325914) (lf 483379) (lf 483379)) (node (lf 1777753) (lf 6493974572352735019030) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 102814874558611) (lf 9150539918246993887276) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 7231790284410349322248) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 891813892027105312) (lf 7181492323) (lf 7181492323)) (lf 112155286503435)) (node (node (lf 87045020344130017658339344) (lf 9150620987438333214772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047159877) (lf 8781532959386884407304) (lf 7047159877) (lf 7047159877)) (node (lf 1071985919098699946) (lf 101166881767472) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1035944469373550603))) (node (node (node (lf 81000834017453136196747268) (lf 116554675683352) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288719399) (lf 981896875395989580) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 6493929535256949604372) (lf 6107603027) (lf 6107603027)) (lf 136905775325369)) (node (node (lf 12013723795) (lf 8634031075386093895708) (lf 12013723795) (lf 12013723795)) (node (lf 4228276263) (lf 1080989262411497568) (lf 4228276263) (lf 4228276263)) (node (lf 50033349713947) (lf 855766399552307222) (lf 50033349713947) (lf 50033349713947)) (lf 3211559)) (node (node (lf 17594132414484) (lf 8633913994989921583156) (lf 17594132414484) (lf 17594132414484)) (node (lf 5033746499) (lf 5903651732698609958920) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 882793494874718240) (lf 15369789637) (lf 15369789637)) (lf 139647037456408)) (node (node (lf 11476983971) (lf 9150539925943575281722) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 1071931485487693832) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735783) (lf 909834889216999492) (lf 140203907735783) (lf 140203907735783)) (lf 128649974775819))))) (node (node (node (node (node (lf 286725) (lf 139646433230859) (lf 286725) (lf 286725)) (node (lf 1417379) (lf 1053944574500405306) (lf 1417379) (lf 1417379)) (node (lf 1053962173398212802) (lf 6272559594774731063308) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140203773485287) (lf 108864000032838) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 112711552835717) (lf 1117009263874179096) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 1053954470105055308) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 8191029990041315360788) (lf 1728707) (lf 1728707)) (lf 16711876792)) (node (node (lf 1220629) (lf 8412697168098940895260) (lf 1220629) (lf 1220629)) (node (lf 64875347197974) (lf 1117019159478976608) (lf 64875347197974) (lf 64875347197974)) (node (lf 14967070923) (lf 7674737329858134196246) (lf 14967070923) (lf 14967070923)) (lf 3162411)) (node (node (lf 10805813403) (lf 864790090944610356) (lf 10805813403) (lf 10805813403)) (node (lf 13624729795) (lf 6125039683181291503624) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 8191291205416773091360) (lf 57731273252903) (lf 57731273252903)) (lf 1035913685262712860))) (node (node (node (lf 1597587) (lf 1053928081825431576) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 8412634137495366893632) (lf 15503581351) (lf 15503581351)) (node (lf 14027432133) (lf 828747003226963980) (lf 14027432133) (lf 14027432133)) (node (lf 62129454063665) (lf 7969885257028256448574) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187975) (lf 1117018059967332376) (lf 1187975) (lf 1187975)) (node (lf 62126769446959) (lf 8855419056655101018196) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564368581) (lf 720657311219318804) (lf 14564368581) (lf 14564368581)) (lf 3162371)) (node (node (lf 954862087049461892) (lf 9371972895929856196636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 102816351084699) (lf 9372063007504822370404) (lf 102816351084699) (lf 102816351084699)) (node (lf 119860996178076) (lf 720660609754202138) (lf 119860996178076) (lf 119860996178076)) (lf 3342663)) (node (node (lf 4228112407) (lf 954862083492184116) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 747672311913824264) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 972878685722574886) (lf 62129454243941) (lf 62129454243941)) (lf 1116991671687872519))) (node (node (node (lf 13221601413) (lf 1026919677798285336) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 8855419045659984740416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 8191075021639542636556) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 909834883848290372) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 8486313007608072929308) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 9150621005030519259220) (lf 106114751766673) (lf 106114751766673)) (node (lf 14161600663) (lf 882786897804951572) (lf 14161600663) (lf 14161600663)) (lf 3293453)) (node (node (lf 48929945329673) (lf 8855247897879028072492) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200686117039) (lf 7305541231908302716936) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018337) (lf 936833391868379162) (lf 53332690018337) (lf 53332690018337)) (lf 3342703)) (node (node (lf 53328528793629) (lf 1053941275965521972) (lf 53328528793629) (lf 53328528793629)) (node (lf 7047012421) (lf 7231979435594699227144) (lf 7047012421) (lf 7047012421)) (node (lf 60480320782378) (lf 7305703380186586021930) (lf 60480320782378) (lf 60480320782378)) (lf 112156629106699))) (node (node (node (lf 79174032212100) (lf 1053947873035026456) (lf 79174032212100) (lf 79174032212100)) (node (lf 3221594154) (lf 9371999937318829768768) (lf 3221594154) (lf 3221594154)) (node (lf 7584096337) (lf 7305793435686459179020) (lf 7584096337) (lf 7584096337)) (node (lf 17114800375) (lf 972891875701358672) (lf 17114800375) (lf 17114800375))) (node (node (lf 7674638256168252833928) (lf 8855301932278463594524) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 8855464095949909688410) (lf 12550824083) (lf 12550824083)) (node (lf 5973385241) (lf 720658410730946582) (lf 5973385241) (lf 5973385241)) (lf 3162395)) (node (node (lf 837756402579759250) (lf 1116987273641721900) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691389105) (lf 666607518621007880) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 101165808025632) (lf 15772475619) (lf 15772475619)) (lf 9060483096)) (node (node (lf 88521290514576) (lf 9372026952319524274228) (lf 88521290514576) (lf 88521290514576)) (node (lf 7047094281) (lf 891787499989942280) (lf 7047094281) (lf 7047094281)) (node (lf 69826572574767) (lf 7674737344151785357360) (lf 69826572574767) (lf 69826572574767)) (lf 1144030862041055243)))) (node (node (node (node (lf 548875) (lf 1053968763756265483) (lf 548875) (lf 548875)) (node (lf 1482925) (lf 8634103149472806371386) (lf 1482925) (lf 1482925)) (node (lf 42336231399437) (lf 7231790286609372577804) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 972891881070067792) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918828891648401540) (lf 1035947767908483096) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702699) (lf 9150611993433217990732) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 7231817312605183361044) (lf 1744981) (lf 1744981)) (lf 69826908110910)) (node (node (lf 46732801187861) (lf 9150566931048665137180) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 1144042956669141088) (lf 16711622837) (lf 16711622837)) (node (lf 14698504347) (lf 7674755344256643710998) (lf 14698504347) (lf 14698504347)) (lf 3178801)) (node (node (lf 10805813397) (lf 9150449850652492824628) (lf 10805813397) (lf 10805813397)) (node (lf 15235375299) (lf 7231844327605877866504) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 8781650066171335786528) (lf 131407143526567) (lf 131407143526567)) (lf 1144008871808172039))) (node (node (node (lf 872488965) (lf 810742494416699416) (lf 872488965) (lf 872488965)) (node (lf 1368201) (lf 9371864829330008408128) (lf 1368201) (lf 1368201)) (node (lf 936861435992506508) (lf 7453178237092054122508) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129386946608) (lf 909831585313407038) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1302663) (lf 1117021358502264856) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 1035944469373648980) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 972894631594852500) (lf 891813891221798932) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260675)) (node (node (lf 2080579607) (lf 9150638988642703196188) (lf 2080579607) (lf 2080579607)) (node (lf 102816283967642) (lf 9150666050922397696102) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825498701903) (lf 7674638252865355120666) (lf 69825498701903) (lf 69825498701903)) (lf 3342667)) (node (node (lf 10805829783) (lf 8855392017465150701620) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276495052932) (lf 7453250292487068925960) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584161895) (lf 7305766428382346068006) (lf 7584161895) (lf 7584161895)) (lf 981886979388424203))) (node (node (node (lf 1105927) (lf 1116991671687872536) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 1053947873035288640) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 7453232280287582666764) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 972885278631592004) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 9371756723147742019612) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 9371999948313946046548) (lf 16174817457) (lf 16174817457)) (node (lf 16577519767) (lf 7674755343157132083220) (lf 16577519767) (lf 16577519767)) (lf 3260687)) (node (node (lf 1269787) (lf 9371783753541599313964) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 5534689829625983565832) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332622901280) (lf 747685506053357600) (lf 53332622901280) (lf 53332622901280)) (lf 9059893259)) (node (node (lf 35736342732825) (lf 8486529193584326639668) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436399625) (lf 855758702970912776) (lf 5436399625) (lf 5436399625)) (node (lf 131407411962027) (lf 855777394668585002) (lf 131407411962027) (lf 131407411962027)) (lf 1144026463994478603))) (node (node (node (lf 614411) (lf 954875276826345496) (lf 614411) (lf 614411)) (node (lf 11879686315) (lf 954875277631717452) (lf 11879686315) (lf 11879686315)) (node (lf 132505178579089) (lf 891789699013197836) (lf 132505178579089) (lf 132505178579089)) (lf 2089207)) (node (node (lf 1812127763) (lf 8486421093999130017820) (lf 1812127763) (lf 1812127763)) (node (lf 3557179412) (lf 8855491117547673960538) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769369) (lf 792716004769005590) (lf 66526963769369) (lf 66526963769369)) (lf 3293467)) (node (node (lf 981886983952621714) (lf 8855473077860397006892) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115624272048) (lf 828744803935240200) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772442787) (lf 7969849211738563002400) (lf 15772442787) (lf 15772442787)) (lf 126450682494987)) (node (node (lf 105563922071696) (lf 8412580091001303466042) (lf 105563922071696) (lf 105563922071696)) (node (lf 99739700883462732043010058) (lf 909801898499457032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332567638062) (lf 909831590682116158) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 1117012562409111563)))) (node (node (node (node (lf 1106053) (lf 810733698323546136) (lf 1106053) (lf 1106053)) (node (lf 1876149) (lf 8855473085556978401338) (lf 1876149) (lf 1876149)) (node (lf 42336164282380) (lf 7969660049559096819724) (lf 42336164282380) (lf 42336164282380)) (node (lf 8855513644349823500462) (lf 130854232637544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647185) (lf 1144034160575987736) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 9150639015030982262860) (lf 11745452199) (lf 11745452199)) (node (lf 48384216547348) (lf 828750302298767380) (lf 48384216547348) (lf 48384216547348)) (lf 140204310388927)) (node (node (lf 99516339626131) (lf 1053928081825988636) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 8855473108646722584676) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 972859989864153110) (lf 120410684874907) (lf 120410684874907)) (lf 3309873)) (node (node (lf 1302559) (lf 918833286473154612) (lf 1302559) (lf 1302559)) (node (lf 6778626117) (lf 8191075019440519381000) (lf 6778626117) (lf 6778626117)) (node (lf 131407143297191) (lf 828759099599880230) (lf 131407143297191) (lf 131407143297191)) (lf 918833289090400308))) (node (node (node (lf 4630618117) (lf 1026915279751708696) (lf 4630618117) (lf 4630618117)) (node (lf 1450121) (lf 8486457142587358347328) (lf 1450121) (lf 1450121)) (node (lf 6376005711) (lf 693631315408535564) (lf 6376005711) (lf 6376005711)) (node (lf 132507124760752) (lf 8191327250706466537534) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695903) (lf 8412490002516081475612) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 1144030862041153620) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967054535) (lf 7674701299961603538964) (lf 14967054535) (lf 14967054535)) (lf 3211529)) (node (node (lf 18143619768341) (lf 9372062967922403770396) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956091) (lf 9372026982006338224234) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070927) (lf 7674701303260138422298) (lf 14967070927) (lf 14967070927)) (lf 3277151)) (node (node (lf 12819095707) (lf 8412697181293080428596) (lf 12819095707) (lf 12819095707)) (node (lf 6912860231) (lf 7305703361494888349704) (lf 6912860231) (lf 6912860231)) (node (lf 8121032805) (lf 7674728331454972461094) (lf 8121032805) (lf 8121032805)) (lf 954868679756480523))) (node (node (node (lf 581639) (lf 1116994970222805016) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 8634103152771341254720) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 8781415867995595816972) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 7969930297422576746566) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879456909) (lf 9150422815860589019164) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1026940568519573594) (lf 1466419) (lf 1466419)) (node (lf 1108004269683425430) (lf 972858890352525332) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195157)) (node (node (lf 85232590957989897477251082) (lf 8412670155297269645356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1144019871287591070) (lf 6493920521460625080328) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859683) (lf 7305703374689027883040) (lf 1859683) (lf 1859683)) (lf 105562176487448)) (node (node (lf 35736342700049) (lf 9371972909123995729972) (lf 35736342700049) (lf 35736342700049)) (node (lf 5973352517) (lf 7969876220142187741192) (lf 5973352517) (lf 5973352517)) (node (lf 130857656139946) (lf 8191291210914331230250) (lf 130857656139946) (lf 130857656139946)) (lf 116554675683339))) (node (node (node (lf 80999653353768227677749252) (lf 1080976068271767576) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470540) (lf 8855392030659290234956) (lf 96768634470540) (lf 96768634470540)) (node (lf 131955422773392) (lf 909804097522712588) (lf 131955422773392) (lf 131955422773392)) (lf 8121139304)) (node (node (lf 12013707411) (lf 8043735265026314502172) (lf 12013707411) (lf 12013707411)) (node (lf 12148170901) (lf 9372063002007264231514) (lf 12148170901) (lf 12148170901)) (node (lf 1794139) (lf 972878684648833046) (lf 1794139) (lf 1794139)) (lf 3244321)) (node (node (lf 15944730714125) (lf 7084387492795500675124) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 7969669054559328321544) (lf 1597507) (lf 1597507)) (node (lf 6980149346) (lf 7674728328156437577760) (lf 6980149346) (lf 6980149346)) (lf 136347495104519)) (node (node (lf 1400995) (lf 7822338323837052616762) (lf 1400995) (lf 1400995)) (node (lf 129206509478091) (lf 8191327221019652587528) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735787) (lf 104465953521726) (lf 140203907735787) (lf 140203907735787)) (lf 125351037239307)))) (node (node (node (node (lf 1204359) (lf 981870486713761816) (lf 1204359) (lf 1204359)) (node (lf 1026919682631024772) (lf 9150666026733141884986) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 114912724082829) (lf 7231799293808627335180) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 7969876249829001691198) (lf 1974385) (lf 1974385))) (node (node (lf 385055) (lf 131948912312344) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 981901273442500692) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 7453205263087864905748) (lf 119311307530437) (lf 119311307530437)) (lf 140204243271870)) (node (node (lf 117110136283269) (lf 8486529180390187106332) (lf 117110136283269) (lf 117110136283269)) (node (lf 32438948806682) (lf 9150639028225121796196) (lf 32438948806682) (lf 32438948806682)) (node (lf 1794205) (lf 7010483408616565243930) (lf 1794205) (lf 1794205)) (lf 3211591)) (node (node (lf 6375612447) (lf 8855355988668131672116) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 7231871349203642138632) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 882806693175001126) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 98965106982964))) (node (node (node (lf 1122437) (lf 918833285130780696) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 981890278326222912) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 7231844329804901122060) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7674737355146901635140) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 7822230220953321111580) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 9150611997831264501844) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564253847) (lf 7453367392674450538516) (lf 14564253847) (lf 14564253847)) (lf 3178765)) (node (node (lf 48930482233367) (lf 810742497369554988) (lf 48930482233367) (lf 48930482233367)) (node (lf 8523341883) (lf 5534653800828964536328) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 882790196339834906) (lf 17114587343) (lf 17114587343)) (lf 3244399)) (node (node (lf 14966841503) (lf 9150566944242804670516) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 891813890416492552) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801099) (lf 891803992664358950) (lf 61030076801099) (lf 61030076801099)) (lf 1035933474257109003))) (node (node (node (lf 1630343) (lf 981890277923356696) (lf 1630343) (lf 1630343)) (node (lf 1053944578930204834) (lf 9150620994035402981440) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7583965263) (lf 936849886958714892) (lf 7583965263) (lf 7583965263)) (node (lf 991351) (lf 972886378143219782) (lf 991351) (lf 991351))) (node (node (lf 14026940553) (lf 864776896805077020) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 1117012562409160794) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 828750302432985110) (lf 6510288981) (lf 6510288981)) (lf 3211543)) (node (node (lf 120407060603027) (lf 9371900847131911159852) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362584112) (lf 7305577260705321746440) (lf 4362584112) (lf 4362584112)) (node (lf 15504023779) (lf 909828290536620064) (lf 15504023779) (lf 15504023779)) (lf 116557292929048)) (node (node (lf 87046200935750735069642768) (lf 8855491096656953032756) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973254153) (lf 7453376393276635529224) (lf 5973254153) (lf 5973254153)) (node (lf 1957999) (lf 7231979457584931782704) (lf 1957999) (lf 1957999)) (lf 1053958868151468039))) (node (node (node (lf 95117487743109) (lf 1026937269984591896) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 8412697194487219961932) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 828744804740546580) (lf 1745107) (lf 1745107)) (lf 16712122584)) (node (node (lf 14161207443) (lf 8855392004271011168284) (lf 14161207443) (lf 14161207443)) (node (lf 4228177943) (lf 1117018059967332448) (lf 4228177943) (lf 4228177943)) (node (lf 51683154083914) (lf 7305793441184017317910) (lf 51683154083914) (lf 51683154083914)) (lf 3227943)) (node (node (lf 17594132414476) (lf 9150422829054728552500) (lf 17594132414476) (lf 17594132414476)) (node (lf 13356277955) (lf 7231817306008113594376) (lf 13356277955) (lf 13356277955)) (node (lf 15369781444) (lf 7674737335355692335136) (lf 15369781444) (lf 15369781444)) (lf 139646432641035)) (node (node (lf 12013854883) (lf 9371900854828492554298) (lf 12013854883) (lf 12013854883)) (node (lf 981897982156300482) (lf 5534689831825006821388) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507192058063) (lf 936856486981271620) (lf 132507192058063) (lf 132507192058063)) (lf 131948912312331))))) (node (node (node (node (node (lf 548869) (lf 1080989262411497483) (lf 548869) (lf 548869)) (node (lf 1482915) (lf 1116994970223116346) (lf 1482915) (lf 1482915)) (node (lf 1679437) (lf 6493920523659648335884) (lf 1679437) (lf 1679437)) (node (lf 131407411994831) (lf 1071965575314260038) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112711552966797) (lf 1144030862041055256) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 1117004865827766348) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 675621314945531924) (lf 1728659) (lf 1728659)) (lf 2089087)) (node (node (lf 29139004497941) (lf 8486484144393913319452) (lf 29139004497941) (lf 29139004497941)) (node (lf 64875347099670) (lf 1144040757645852768) (lf 64875347099670) (lf 64875347099670)) (node (lf 14967070875) (lf 7969885235038023893014) (lf 14967070875) (lf 14967070875)) (lf 3195179)) (node (node (lf 10537361557) (lf 8412580087702768582708) (lf 10537361557) (lf 10537361557)) (node (lf 14161600707) (lf 6493974564656153624584) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 936836690403262496) (lf 61029808136231) (lf 61029808136231)) (lf 1035913683047514123))) (node (node (node (lf 1597603) (lf 1080949679992307736) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 8486421113790339317824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 7010456379322219577356) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129789796432) (lf 891817186803892286) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1302673) (lf 1144039658134208536) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 9150566961834990714964) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368533) (lf 828753600833699860) (lf 14564368533) (lf 14564368533)) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 8634112140179386712092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104466155454634) (lf 8855491124144743727206) (lf 104466155454634) (lf 104466155454634)) (node (lf 1826911) (lf 828753601236353050) (lf 1826911) (lf 1826911)) (lf 3162443)) (node (node (lf 6375596055) (lf 8412670159695316156468) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839618) (lf 8781397851398063046664) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500755045) (lf 999900283486847014) (lf 66527500755045) (lf 66527500755045)) (lf 1116991671687872523))) (node (node (node (lf 1220741) (lf 1035926877187244056) (lf 1220741) (lf 1220741)) (node (lf 90068884478223274941366282) (lf 9150566950839874437184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 720652913172807692) (lf 14027448519) (lf 14027448519)) (node (lf 64877763379250) (lf 7969930296323065118788) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3288473609) (lf 8633886960198017777692) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 9371981933915436531796) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577716423) (lf 7674737328758622568468) (lf 16577716423) (lf 16577716423)) (lf 3162383)) (node (node (lf 48930482233353) (lf 9150395803058917769260) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200686117023) (lf 7453115184498247565320) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332689952801) (lf 828753601639006240) (lf 53332689952801) (lf 53332689952801)) (lf 3252619)) (node (node (lf 35736342749209) (lf 1080962874132398132) (lf 35736342749209) (lf 35736342749209)) (node (lf 4765294601) (lf 7305766411889671651336) (lf 4765294601) (lf 4765294601)) (node (lf 58830449360938) (lf 936849888971980842) (lf 58830449360938) (lf 58830449360938)) (lf 1035940071326973963))) (node (node (node (lf 106507) (lf 1080969471201902616) (lf 106507) (lf 106507)) (node (lf 26391299309580) (lf 9150666030031676768320) (lf 26391299309580) (lf 26391299309580)) (node (lf 62128917192721) (lf 7969876222341210996748) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 999913473465630800) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 9150449837458353291292) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 9150612001129799385178) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526426865689) (lf 828753600967917590) (lf 66526426865689) (lf 66526426865689)) (lf 3195163)) (node (node (lf 981871590655615122) (lf 8486529189186280128556) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691389089) (lf 5903633718300100444168) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 7231979448788838760480) (lf 15504007363) (lf 15504007363)) (lf 6442647563)) (node (node (lf 105563922088092) (lf 9372062981116543303732) (lf 105563922088092) (lf 105563922088092)) (node (lf 7047159817) (lf 8781541966586139164680) (lf 7047159817) (lf 7047159817)) (node (lf 69826438324327) (lf 8191291214212866113584) (lf 69826438324327) (lf 69826438324327)) (lf 119853210615819)))) (node (node (node (node (lf 286739) (lf 1080990361923141643) (lf 286739) (lf 286739)) (node (lf 1417349) (lf 8855464078357723643962) (lf 1417349) (lf 1417349)) (node (lf 44535388872717) (lf 7305577262904345001996) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 999913478834339920) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828892453732493) (lf 1053962166686400536) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702695) (lf 9371972922318135263308) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 7305604288900155785236) (lf 46734814781461) (lf 46734814781461)) (lf 69826907979838)) (node (node (lf 83417800140907063963435012) (lf 9371927859933582409756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711688377) (lf 1117024657037197408) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 7969930271034297679894) (lf 122610245066955) (lf 122610245066955)) (lf 3211569)) (node (node (lf 10805813389) (lf 9371810779537410097204) (lf 10805813389) (lf 10805813389)) (node (lf 8338874188302428700867) (lf 7305631303900850290696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 1071944679627227168) (lf 127008828350631) (lf 127008828350631)) (lf 837768490630152203))) (node (node (node (lf 1409359877) (lf 837764092583575576) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 8043735284817523802176) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 7674539165976971395084) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 7969930293024530235454) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433735) (lf 1144042956669141016) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 1053958868151566420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14967054547) (lf 936849887495585812) (lf 14967054547) (lf 14967054547)) (lf 3318163)) (node (node (lf 10256524826167014998022) (lf 9371999917527620468764) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855786745484361882) (lf 9372026979807314968678) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913153249393756454942) (lf 855785094605422618) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244369)) (node (node (lf 12819112095) (lf 9150539922645040398388) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 7674611221371986198536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121032807) (lf 855775195645329446) (lf 8121032807) (lf 8121032807)) (lf 1035930175722176523))) (node (node (node (lf 73735) (lf 1144013269854748696) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 1080969471202164800) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 7010528436916257636364) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 999906876395864132) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 7084387479601361141788) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 9150666041026793046100) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568621060294) (lf 7969930269934786052116) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3293455)) (node (node (lf 50031738724379) (lf 9150449846254446313516) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019871287689390) (lf 5682263782215928414216) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332622835744) (lf 7305676353091263610912) (lf 53332622835744) (lf 53332622835744)) (lf 9060483083)) (node (node (lf 53328528777241) (lf 8634103146174271488052) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047159879) (lf 7305793433487435923464) (lf 7047159879) (lf 7047159879)) (node (lf 131407411765419) (lf 8781505956480817807402) (lf 131407411765419) (lf 131407411765419)) (lf 981901273039798283))) (node (node (node (lf 1155085) (lf 981896874993221656) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 8412670172889455689804) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955422773452) (lf 7674755338759085572108) (lf 131955422773452) (lf 131955422773452)) (lf 2023655)) (node (node (lf 5570224147) (lf 8633995046589074866204) (lf 5570224147) (lf 5570224147)) (node (lf 434196) (lf 9150639022727563657306) (lf 434196) (lf 434196)) (node (lf 8120901657) (lf 855785094336987158) (lf 8120901657) (lf 8120901657)) (lf 3326235)) (node (node (lf 1286173) (lf 9150620983040286703660) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 7231799291609604079624) (lf 106115624272032) (lf 106115624272032)) (node (lf 8634112179769926238370) (lf 8191210140623480274976) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 128651921014808)) (node (node (lf 1335331) (lf 8486367067296275890234) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 7969930263337716285448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 936853188446388286) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1144034160575987719)))) (node (node (node (node (lf 1204357) (lf 864776894657298456) (lf 1204357) (lf 1204357)) (node (lf 1876101) (lf 9150620990736868098106) (lf 1876101) (lf 1876101)) (node (lf 43985633050636) (lf 8191020978444014092300) (lf 43985633050636) (lf 43985633050636)) (node (lf 9372026984762365821102) (lf 7305793463174249873470) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 253963) (lf 125351037239320) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 9371999943915899535436) (lf 12819226795) (lf 12819226795)) (node (lf 396363501956268052) (lf 7010483405318030360596) (lf 396363501956268052) (lf 396363501956268052)) (lf 140204310257855)) (node (node (lf 117110136283283) (lf 1080949679992864796) (lf 117110136283283) (lf 117110136283283)) (node (lf 34088820293674) (lf 9150621013826612281444) (lf 34088820293674) (lf 34088820293674)) (node (lf 999919527894007962) (lf 999881587628425238) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162431)) (node (node (lf 2214846491) (lf 8412634130898297126964) (lf 2214846491) (lf 2214846491)) (node (lf 6778691653) (lf 720650714149552136) (lf 6778691653) (lf 6778691653)) (node (lf 135805189808295) (lf 7231916401692590342182) (lf 135805189808295) (lf 135805189808295)) (lf 954862082686615563))) (node (node (node (lf 4630683653) (lf 1116987273641295896) (lf 4630683653) (lf 4630683653)) (node (lf 1515657) (lf 8634031095177303195712) (lf 1515657) (lf 1515657)) (node (lf 7449747535) (lf 8781343810401557757964) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 972881980096708670) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695919) (lf 9150359765465805717532) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 8486529211176512684116) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577716441) (lf 7969849205141493235732) (lf 16577716441) (lf 16577716441)) (lf 3227913)) (node (node (lf 13745439023113) (lf 7527082324569524437036) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592303) (lf 9372063010803357253738) (lf 4362592303) (lf 4362592303)) (node (lf 17114587355) (lf 7305793443383040573466) (lf 17114587355) (lf 17114587355)) (lf 3318163)) (node (node (lf 14966579355) (lf 8486484157588052852788) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 792708308187611144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121098345) (lf 7969876236634862157862) (lf 8121098345) (lf 8121098345)) (lf 981890277923356683))) (node (node (node (lf 1122439) (lf 1144016568389681176) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 8855464081656258527296) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040845519) (lf 7453277316283856453644) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 8191291226307494019142) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 9371783744745506291740) (lf 14026940557) (lf 14026940557)) (node (lf 434227) (lf 1035947767908532314) (lf 434227) (lf 434227)) (node (lf 1108007568620961942) (lf 8781650059574266019860) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3227925)) (node (node (lf 85232590957989897410068490) (lf 8486457131592242069548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019321196232862) (lf 828743704423596040) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6913040483) (lf 855785095008075808) (lf 6913040483) (lf 6913040483)) (lf 105557411430411)) (node (node (lf 53330676293657) (lf 8634112153373526245428) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047094341) (lf 8191237149027105013768) (lf 7047094341) (lf 7047094341)) (node (lf 130857655943338) (lf 936842187961401386) (lf 130857655943338) (lf 130857655943338)) (lf 1026937269984591883))) (node (node (node (lf 81000833945388945089052676) (lf 1117004865827602456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 9150539935839179931724) (lf 1433647) (lf 1433647)) (node (lf 131955422757008) (lf 8781559983183671934988) (lf 131955422757008) (lf 131955422757008)) (lf 8121139288)) (node (node (lf 14161191059) (lf 8412670146501176623132) (lf 14161191059) (lf 14161191059)) (node (lf 12416622741) (lf 1035953265466703968) (lf 12416622741) (lf 12416622741)) (node (lf 52232909905947) (lf 101165136936982) (lf 52232909905947) (lf 52232909905947)) (lf 3277089)) (node (node (lf 18143888187405) (lf 837768493180338228) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8191029983444245594120) (lf 4765294659) (lf 4765294659)) (node (lf 6778798148) (lf 7969876233336327274528) (lf 6778798148) (lf 6778798148)) (lf 136348502523928)) (node (node (lf 1466531) (lf 9150503897146556252218) (lf 1466531) (lf 1466531)) (node (lf 129206375243971) (lf 972852293282758664) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090831) (lf 1071961177267748926) (lf 132507192090831) (lf 132507192090831)) (lf 126452897726560)))) (node (node (node (node (lf 1335431) (lf 85768349646872) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 9372062984415078187066) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 7453160222693544607756) (lf 13758980293) (lf 13758980293)) (node (lf 62129856913489) (lf 882809987549134910) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647199) (lf 136347495694360) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 8412697198885266473044) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 7674566191972782178324) (lf 119311307530389) (lf 119311307530389)) (lf 140204243140798)) (node (node (lf 810733704834072708) (lf 8634103132980131954716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015911276715) (lf 9371999957110039068772) (lf 105015911276715) (lf 105015911276715)) (node (lf 1745101) (lf 7231844337501482516506) (lf 1745101) (lf 1745101)) (lf 3227975)) (node (node (lf 2080595991) (lf 9150503893848021368884) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 7305658325498614562824) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 891813892429758502) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1026919677798285323))) (node (node (node (lf 13221568645) (lf 954862082686615576) (lf 13221568645) (lf 13221568645)) (node (lf 25841543503907) (lf 8412697187890150195264) (lf 25841543503907) (lf 25841543503907)) (node (lf 6375989319) (lf 7305631306099873546252) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7969885260326791331908) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 8043591149838238384156) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 9371972926716181774420) (lf 12953460909) (lf 12953460909)) (node (lf 16577667223) (lf 7674728321559367811092) (lf 16577667223) (lf 16577667223)) (lf 3195149)) (node (node (lf 48929945346057) (lf 8412526040109193527340) (lf 48929945346057) (lf 48929945346057)) (node (lf 8523341871) (lf 5682227753418909384712) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 7674737332057157451802) (lf 17114587295) (lf 17114587295)) (lf 3260783)) (node (node (lf 8191210140627843104918) (lf 9371927873127721943092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177349128326) (lf 936849886690279432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 7674755353052736733222) (lf 61030076604459) (lf 61030076604459)) (lf 1144019866924613643))) (node (node (node (lf 1122313) (lf 105559559241752) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 9371981922920320254016) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510223437) (lf 101164465848332) (lf 6510223437) (lf 6510223437)) (node (lf 8523800679) (lf 999907975907491910) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 8412580074508629049372) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 1144034160576036954) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 7305631311597431685142) (lf 66526963769429) (lf 66526963769429)) (lf 3227927)) (node (node (lf 120409073885339) (lf 9150566939844758159404) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362584096) (lf 7674512142180183867400) (lf 4362584096) (lf 4362584096)) (node (lf 15772459235) (lf 936849888300892192) (lf 15772459235) (lf 15772459235)) (lf 116553869885451)) (node (node (lf 87046201075363972919787536) (lf 9150639001836842729524) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7046995977) (lf 7674737322161552801800) (lf 7046995977) (lf 7046995977)) (node (lf 62129856929895) (lf 7305766433879904206896) (lf 62129856929895) (lf 62129856929895)) (lf 1080980466318344203))) (node (node (node (lf 95118293082253) (lf 1035944469373550616) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 9150566957436944203852) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 7305586274501646270484) (lf 14295916739) (lf 14295916739)) (lf 16712122552)) (node (node (lf 12013756563) (lf 9150539909450900865052) (lf 12013756563) (lf 12013756563)) (node (lf 7986470951) (lf 1144039658134208608) (lf 7986470951) (lf 7986470951)) (node (lf 51683154083866) (lf 7453367393773962166294) (lf 51683154083866) (lf 51683154083866)) (lf 3260711)) (node (node (lf 15944663597068) (lf 7527136372163099492404) (lf 15944663597068) (lf 15944663597068)) (node (lf 13624713411) (lf 7305604282303086018568) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7969885240535582031904) (lf 1892455) (lf 1892455)) (lf 810733698323546123)) (node (node (lf 15235080355) (lf 8634058113476532584506) (lf 15235080355) (lf 15235080355)) (node (lf 1053955576194228418) (lf 5682263784414951669772) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 132507192058031) (lf 107764488405060) (lf 132507192058031) (lf 132507192058031)) (lf 136348502524000))))))
set_option maxRecDepth 524288 in
private def p30162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf41d64fb380c63ec635986db0e853ebe36f812e9f1f0e0c1c086549ed303842384f5d88c21042792c56100513c6623d8f158726124a123c279048d3c0e0338f149d63019c792495180a63c0a01dc03b1d35091603582448e9709f47ae474988863da23a3c43b1e311d1602e8f8e8e8706644a8474187c63ac2031c04f00c50546034815080f3019c03c407b80ce01ea0a9c06902a5055e034815680eb019c03a43ef80da0fba1dbc055076d05560348154825f014409743ed80da0fb21f8c06d07e101de03380768e77118c208424980d609221f9c06d07e51aa63a386a88e731d1c39d46d78e8e1b5a363c7490d8d1a963a486a48e4f1d24393471b8e361d1239bc71b0e711cd639b87428def1d0439a46ad8e821bda353c74b0d4d004e35680128d531aa400946a78d4e004a352c6a500253ca6062804f1e513eb60278197018e050401781711e513eae14b85f50686097a7d0c1971f4107fe33481fe844f016c11343bf80ba0efa099c05902653ea6333867c9f4f00fc74e4e6f80b639ba382c29f1e7d091e38282469f4b198c3234f299e52018a7d1c1ad1e1301647844fa180d203ac0b881509f3f15ac0144f9d8a3e022a796c0c71e593e6e02c81ad02653d7e0788f5e80cb00e402b80d100c93e6624185168e1317d435046eb8e121baa38cc7370e311cb638d872c8dcb1d243724f97836e3e327cac1ad01711c1e38382489d1700fc7454f938cc2191a77cc2990c35028e05186231df1088e02982229f23197c34546cd8d9a028a7c7c0e3088e02e27c6c0e31f17112405c4f259e4a01e2467c339119d3e2622a80b89f0f0ae405c4f85857602e27c1c0db01711b663a086d89f031b9c38e4f7f81ae023a7bec0d701113dee0718f769ef31c74394c74b0e513dde14680b885930b2405c4f7581be07927b9c04501153dc602d828f01713dbe02180909edb11b405c4f6b8532097a368c6d101453da634485329ecf01140444951809e04ec09746c78d8e028a4a4c949067a254277ccef905613d9616683709ec713e42994f039e06088a7b0c0471ebf0bdc08f4f5d86b60ac27adc6df0dd13c3600980a31e1a1a9a385c7370e153d66149861a9eaf07d413a4f5581e23cea392c71b0e493c9679280a28d931b240514f0f862a028c78781509ea70a4c3184f299e6e076a122c31504891cc603582448e131d0438446c58e161cdc362427381aa09cc79446b18d621cc20fdc1fb052a097a7a8cf51020e042c47d4f519102043441246cf8d9e028a7a7c2d905d91c5e06b86388e0b1c1438b82aa9e9b0b6418e4f4b86720d727a4c1f504b93d1e0da83569e8b169c33a4f4385b60cf418c46d58daa1d2c35a4f4188f6191a79fc44b01713cf622b85409e3f034478f4f3b80b206e4099470781463c343834f398e921c1237ec7470df93cde37a86b78e8e1ada796c0531e593cd609d81da9e670b641754f3181c207aa797c0b506ad3cb601780628d7f1d2c35f4efb9df60ab2795c0d71e53010c0444f278e961c1a78ec0531e393c9636387490d793c8e06b84271e4301140464f1f80720222358c0a30d621b42365c6cb01451c7e3a3871e9e3b07c41114f1b8486285278cc37b076d3c5e14b825e9e2b01d415586bf0e961c3a38ac44501711b7e3a386de8d5f1abc38a46db8e921b6a785c0511e153c4e3a086ea8df31d2437c46e78e961b9a788c0a31e1f1b9c786c74b0d911cae37587410e551bc637881dc9e1703b4355c0a30d961aac36f812e9e1303c409946f383b6043c3798f078e961b52380c6af0e013c162ac85c09e071c0405186af0d9d3c0614b825a9dff03e40b64efd85563bee0518ef98e1a1d243634ef7814e02a41ab4ef58cb21a32779c65f0d190d4632c8674869f0d44059834e9de317ec34e4eef8b6e19ca0ffc4f10d0107f60fe81ff0ca93bb6232854a9dd7196c2d786729dd3053c0bd4ee78cb21a3a772c0e103d13b8e0fc80289dc311ec27f4edf8cc21a3a76ec1d706bd3b6e0e9835e9db311643184ed78cca1a7276ac10101fe1952769c32906560b8c12c4ed19d961952767c3711d9b0b4415e80b89d97008c012856e9d93080c14c825888ef0a5c12b446f88de02ac23b4ec78cc20ce41814ec5802e00941d44ec383ee07d41964ec186520cb40fa8ebf852e096275ec34306513aee26484c10205135e1c284d69d7311341c284049d6f3adc5f783cb17c13ade7588bf3079e2f7a75ac2ad0df21c5e3a4870c855f09f415783410e1a1d2438b4eb3815602d40f24eb187c20f245f24ead9d5a1352757c05d0cde0efa370c7410dc13ab60d8866d0a813aae058802883f307dc0fc86549d53113c2024ea78cd219f2752c05701c20192751c6310c720a4c750c45701713a7e324864f09a53a7606c8e9b80ae0192399c7490e6507b6078812083cf07b405381e69d3319943404e9781be0b4a74ac2930c31135e22683fc89a3135c32584d09d2706c40f24e8986fe3a22748c4471d1f01741be83be9d1b06c422485409d17015c06e80649d131064743c44507f9082e10d820b00513a1632e8e8389da19da740c3eb09f939fe14c825a9cfb07ec12b4e7b87d6171273cc3eb0a0539de08081668903197433b447f88fe12040144e758cee18fc1754e73855218b2738c2db06660c5a737c1fb052a089a736c2a904c939ae2308465150d) (ReplayFast.packedGroup 6 0x44ee32a913988a2172c89bc38d07fd44d689a887d1042042c47b487d820e043443e5135908a230c08489a6a26701cc0c051318cca19f2897c5fb225b19ac34d512b8cb619ca894c5b106a1125e1cb84970c8215da893c397224b15642b95123872a16d42b951218aea18ec33a511fa22a19042e0511d8cb219ca247c641091e15da88dc30f0cfd44662ae857ca22f155c2b950718afa012c83851158a5613f2889c55b0b81444619c835ea21f2e6c6ce83c71b3d44366c88da10b7e36aa885c5270a9d44266e48c5f04c6376a883c6630ab6191a778c66b1de14416198869ca2070b6c19e90cea20319a433f4c2188c2189a60ed1011842102460e51018816103468050ff8cce19fa87ec4630a9543ee1cc8492a1f30b3431c50f78bba1a3287ac5f30c65322664a8c8902e63022879c10d05d943c62ee869ca1df197433a50ed85ae041c17650eb85ae0bb2874c5590ae9439e26f9046a1cb138485350e388f613840858494a1c3090c18e50d38ab6347612185c2992f0b6c867431985b60c62645c4830a6e145a61dcc8b21a6325c0ba8c3a9917322c68e50df83e21a9218cc14f0631437629584fea1b70ccc1af50d989be120286bc5b10ce543562fa86369917322c0bb8c26a1a705c40b98c0a988705d462144fb89f6155432350d18bce3bca867c243062d080610082030ca9433632a82030659432e03582790d9d432621c837b076e3de41f9447381c611ca863c43d06f6161c1db50c587fe146c20250c380da10ec36350c1850e06a436550bf8a8614c285ec0d504de023285dc1b50646059285cc0df210542de06f81b1017142d6146826d216707d412b50b1835e0a441b4834ca15f196c33a50ad8b5619d284fc059213d42ae26c8479092542a62ac8576a14f11ec24a50a58816102460650a385520d72850cc15027e2ff284fc05d09a1427622a869a860f03840698c1286030c0431f8306a13712d41c4869b0b160efa84cc02d081601da84bc4b50b311b1613186c4a12703ac8495095826e41f2849c1371f5d424602381248d8b01d43628730a11f1654113508d852e02e2845c5d51d7142260638062a10f03a40768bfea10b03fc0b65083835e02e2355c0510d554206131907f83e21cc283ec0e902ea3ebe0cf8faf0dd20542642c04b00510206162808104e90ec622683b098ff320c64284b518fd41ee0da8323052e0d3283cc32308ed1fe603984168fd7170c198823d064d1ebe31d868a8f0f155c2ba476d861e1a12094c0f302c9048e0948017024505f603387af0f0e01a40be87f9039e1db23d7c51d0fd61ebc3fc50778722126a83ac29706a90ec61c283be874f0e9c00d83b0a0e7035c046507186fe0ea2837c2d705d541b6295854ca0d70e6420a431b866a0c6a834c4e90ced419e1668632a0cb11f4256506385ae0ce418250618c9e15f402583810751417e128832ca0bb16c433a505b8bc2171282cc55f0ba5415e26f904c90230b5417647af8f5e204482ac06900da414e2958500a0a301a40369030a09f191418e504d8cb219da825c2cd06e5412614b8352a08f125431e8676a08b075c2a94f258ac63c92164c2b70591410e30180b8a0830aa413347af8f5e1fe2406c10d02fd1f1e336869e8f7b09442ea47af8f8e2034336806900da01ac2e285c70bba190434e85030f5e1fac3de851d206e1e1a81fc5370d3d1ebe034806b06620c6c1a187ae8fb7094419347c780d201b43e387db0f0d1f1e3e390370f79203e2fa86308f8f19b481f87af06861a7c34e85270bea203c3e3806900da14023edc5210a3a1f6c81887eaa07f19b4034806d00d60c6c198869f0d3a149c2fa8501101e1f1e3f590390a361f1a81ec1f504b140e60368067207140ee15f836ca073118c209503780d2019c81ac1d302f940ce2ac85c6a06311ec2814f47852e0c8c7a3502f8cda1a8a391c0530e461c7c38086cb0016088a816c0d301713e2e0d880e11f1540ae0bb8074a05315942e950278072022a812c2930c5e112c30a5023836603e40b250218a2239da80fc66d0d3940760d981329e530d6c0cd8f28a03718bc23a4f9f8ada3e7a80cc58b0b22195280bc56f0ca9405614882d2a0270e241c386549e1f01ac1418f0e8e0f01ac14183150e0d40467c783a8a01f111c1df500d8c021a6a805c1ad03d53d7e0238f5ea01306ec09950078c121a6a802c55f0af9400e1b2834ca00317d42eb4fd7850207c403580530d9e1c2c7eb4f9580b23e527ffc5570aed3ff605b84709ff713d40ab4ff9837a0d327fbc315034205427fac291037a3e32750c1bd1d413fce2fb80b88e0b06e402c87049fe33e3c1d64fef84f6160c31085ea9d430a7c7504fed8abe176279bcf3703b93fae0d780d903d53fa605480a706993f9e634858518e93f962138fe3888e11c27f0c2d9062d3f7e1be83a89fbb009c1d54fdb85b60c6275ac27b0b06188475a82228de31b1c3784fcd9f9a0d327ecc5d90abe15b410e4fd784923f56189834c8dd7054437582489fa707e410e4e8f88aa3a3a7e8c0d91f9f00f474d4fcd853e1a6a7e5c1af06ce07aa7e4c66d0d353f1e0cf80ed025d3f1614f8f889f871b840974fc18d320a7c1aa4fbf80723a6a7dec33106bd1b9607681970d7a1b0c37286ad02a2076c189835906993eee35b80629f73065c0b8802f1e513ede1be83aa9f6b)) (q (ReplayFast.packedGroup 6 0x15c3f98be1179e0f6c40147f38f6602c4052805d0fe638fc1ec8e550a3e11c23f9c3e710051ece3f085510ffe45bc8ba87b30fe611642a887ff00ba015c3e984e322a645da3d9c7e10aa21ffc5a787d309c613cc2a887ff00ba39743d985af0fed2d3e3f0916f0aa21ffc8ba87f389520e7c3f985b510071f842a887ff169e0d4440151758162029402e80570042005423883a9095245e48ba917317bd45e605880a508e2008400a83a90952017402b9177a2e62f828bac05d00ae1d028b9d17307c60f9472e51739caa0f9c72c517187ca332a8b7d16f0fc2017466585510ffe16bc8b8516f816202948b783cd078e0f4c6699169198945be2a8916ea2e316d43fb91510fe545be02b916f079e2d928b7c05716c245bc3b98b5e8fc31f243f0854aa2df02c4052847122b3147c27947e18aa202c4056805d00b2136c27484dd0fc213445a785190a811eee2ee805d00b616042ce876b03ae419c3dd4bdb97f60f145ed4f798eee19dc77586790cae1dac2da91589cb7193c32484d496c7007400a8b6298ff19bc63f47b38162029402e8e5b1caa11d47bc866f0f6545a621284709e17154425384f28b430dec21c80b1015a15fc7bc854109ea3c2c1db459d8b4219242ce5165815a02940f55163a2c60f7c1e38e04a2c737e41e98dfe9a430f1c6fe47c980ba015c8b187c9177a0f947024ca3994634840ba8c3e994705dc0b88c2a8f931f241ec83e322c6154402e805922ca45a48b68ca322a633f409d8d72a2db02b4052818d03c945a68b287c907ca458c02e805922d204dc6855169a2c61f241f2805d1995459e02e805919be04dc64d51518cde45428b2c7c907ca0f8c2a886790eed1f2622f855122ca13a426e87c90a3e1f828b2c05d22c6015c02d8b9f00b22dc405680a522ca2e3c0f5836705fa2f1a8b2c55100ba458c02b8be109e601645b8845f17ca0f5c5e7915316ba04d43bb87590b6a0e7c3b45163879a0f2c1e4855100ae2fdc279805707960f241e68bf7078212945ec515f8a4213ca8a9c4a909e53de633591649e173de41f64d8b86f60fb26bfc19f1e15345e056801d0a46059a5bdc47b09252d3e3368c7e96831d845a88b3b02e62d3a3b0c761168205d45bd476182ee05c459f47539a962ef22a8cd091d4e15443a984f1015a02940f5801d002a1d843aa876f026a1dcc092830d0ef7017402b8bbd07962f0a3b9c05d00ae2d941e58b5c8edf017402c805716f20f2c5b8476180ba01641f283cd1a1604ec6c0475580ba015c5cb83cb171d1d4e3aa8ea72202154468b866908b21dcc8b286310bea1dbc3b584f10a6e1d743b0847b061a1d4c16b91068eab19a43aa877a9a9b0b1c1b94d4b879a0f646fc4d1780ba015c68b8e5f07ca2f8a68bc3cd07962fe2684c6692235341e085849a9947017402c83cd1a0e04ec6bf47738eca11943b945518cd2154433e47b3816202b402e80590f66150263fc05d00b211f426a4b538cbe178c34547b3890613523cecbc1027a2db22a8c5510f3a2d4c3d94c7d826a2db25cacb950276050463e4b95992a04dc66e47858a461e125b4cb73026a2d7a5a9c0b1015a15042788b5316d2146c010801507522e548b3805d00b204ec8b14b9580ba015c5f98bdf16ef0f145e94b698162029428d847096a702b425b80a5223607aa5a6c13719e51ece27886690cfe1e7402b80b1014a007400a8b530f662fc45a6847116c7148c09047b3803a00545b487b316c52da602e80591a2e0f4c6844b63826e04ec6514b4d80b2015c5bb8b4d17292d4e05680a5061e07aa5a6c13516c51ece18681248f3b44042a8877b0cf61d5688d87550f230ce476f455189b6454c6a58c7f22aa199488d830d09b6017402d8057003a00543c881d70f3a2d4c27881250f66362c5a6810b0aa22d8c34c85a096a7016c02c8057003a00545b4813516a613c409247918cca455488d8d4b18fe0c3402d8057003a00543c88d4d0f7613c409287b322be362e02e8057003a005409287b302162d742c28b649a9b4554186866522361e446a58c7f00ba016c02b801d002a168427881250f66042c5b18b530d322d3602c8057003a005409287b302162d3417e8b589a97199405680a5223607ac63f8057172a01745c78b9700b62e142c2805916ce136c17e8b8b0d3216842a84c7f803a00548aa830d09e2049405680a50cca446c0f584db00b245a42a88d4b22a604ec0a08c8707a631fa6a5c0b1014a017402d80591a9611c48b68ce51b02362c6a685871b1e1a6417e8d70a2db01741e983df084a35ca6a5c05d00b6352c6be85851b0d45ae07486aaa2d302c40528059004200548a89165075a11d48a99167190304ec0a08c80a2cf35d41ef8d868aa31fdc3b587bb03ae15428b2c05d00b617ec2d046d58daa018a8b1cd0522c30f4c689515f82162d4a8aec52122b7148c1d45159a2a21da28abc34306e11ece3ae87d303ae1eca8aac6650cfd454e2a58764a2a3017402d914f8aba167a8a6c27b12a1452e1448222a293006c010802708fe12b28a3ceab077d451622a83be9a9735241e68d4aa287181c2b285988ddb02ac05486990c351b161bf83fc8a2303ac0ba8152848b14440b64151862a098c12281510006003c36242458dda3c4c38586c3048a001403a514189f2055a362c2790d8944fe02881a70d9d44f6242838d0ca9) (ReplayFast.packedGroup 6 0x1aec05880a51c0a0f948b48e008f07008400a84191d1214641d446bb855a1aec3dd878306ce45923c1c78300ba016c5ce8dbd05fa389a5cec05d00b60f946dd82fd1c451e0e02e80590f052dbe15483628f7702c405680a50f760792372d19307b20f7c72c46bb80ba1b946ad86bb0466355235dc5a100ba01643728cdf00b6352408282ad22ce02b400e8f2d04f61acc79c82fd1ad22dbc0b786bb187e328c85d81651a9e0c4c84046bb8b420ab4372805d16de05bc02c8cdf020a459c02d8d491e5a0bf435d86af04f6031c0528015011209841af82aa96df017402c8cdf01d204148b3805b1a923cb435a8f070d7e031c0178111091a2dbc6be8b9d1ae60f7c6c04b9d80ba008400a83a9080e109c03b8c3e96df01741f28d808f0734141f28d0a8ee703a45b746e58dca117415683e50f061684062802f0ee6017402c8d0a8dcb1b9415685a100b201746828b5b81d205043e4c0c5005e3eca3c1c6e5055a16840a080a500ba00540b7817702e21e0c6358d3f01120984139801d015a0594189805900ba341402d8dbb1bca1f2479682fd0d66388c79c90bb20fe37423c1c5a102de0ab41f2878302ee01745ad8c6c96df3ec47964b63894a0ea25adc0a5002a022c056801d0a36059a3e4c05d003a09ec14382811bbe42ec6e2478382e201746a0477383323cda3a7c45d0f051b9615685a10282031401780b1015a029402e801d08e2101c3a787730a46146c212816719461b941ef87c90d821f4c63647c9828203140178fba8dcb02bc056805d00b2319467e8d370fa61b9417e8e168ee702c4052842908e11d3e05880a508e20ab402e85a100b61d3c62584271b660f7c6de474f80b2017402d8ce901d202c40528471080e00bc3e986c10dbe1d0a156c05700ba01645b885a1177a1dcc5c7819901d204d409786df0dea1b8c35786dd16b62f7c066845d03ba05bc0bb82ad168911762a387c8855b033402b805d00b22dc40cc80e9026a04bc37186af0dc2016c5cf80a5009a0054044826116c62eac156826f08ca11745da874f04f61b325b1c0cd00ae017402c8b71033203a409a812f0dbe1bd436e8f2700b62e7c056801d00d60a040f886ab0e62116c18981dd02ca05c45bf4b5b80ae01745c780b1014a11c423a861d0a462d6c0198037168a109c5e74b5b880e1afc02b805d00b22dc4074805b173e01343e98b45084e2f3c20e82ad17ba2eac1bc87f6855b029400a808904c2016c02e8057173e09bc5da827b01960ab23e9c1770fa51fde03581f10d4d1f4e05f80768f77148c2384773a2ca015c02e805916e20d9c5e3805b05fa2e7a2d0c0b1014a017402b85a123121dcc3e9919d08e21eec5b18b5c8f7702c4052847500ba016c02c8057087e468c5ad8b9d16de2f648b681a70b0a2e348d28bb30c5e16745ed87bb0fed46962c2827b01961c8c1db800d002245328d1c0b1014a11c402b83c516c62d928cdc05d00ae466a8cec7730fa646728d0c05d00ae2e345c883c1171d467602e8057233e46745e7519f96ee2f641e08bf2a33b2f7c1eb8be4a3371ecc5de519980ba016c337859e975309ec5d4517180b2015c5b783c116e52dde1e58b769e170f045ec4ba985022ea25a7cb6f078a2de23e9cb4f22e20f7c3e9918900ba3c2c6654b4fa2e20f7c1ec87d3169d3cde09d8f3700c546563598062a2e31f4c3b9805d22e2464e71e83e51c8145c602e87730fa6462465d8f0b816202942388b63894e2d8a3e9c7d307a60f1c3b98059198a3c2c09d8d029e1745b46bd47d38b421dcc1e383cd07a61f4c0d3843f22e2392c3a6805d00b601346dc91871bc618bc2ce8f0b1ca145c63b983c7079a0f4c05880a508ea392a3e9c0591a051dce8c480b1014a008400a91710fa60ea42548773079a0f4c2388cd28ee7015c0108015075212a405880a50ee611c45af47d38fa646248c9919522e246641e9842519a5466602b842516bd46568b88057079a0f2c5b246b18d6211a28b8c05d00ae1ffc8ca8cc722e22d728cbc6d10a5f1cdc29751958fa646248c9c01d002a12a417b8124a323090c738518f80ba0164327864909b132b62f183391de51ffe05880a522d11f4e8c4805d094a463c3ff87d31959463e02b84a50fa62d5a3ffc021002a462425283a9084a0f343ff518d8ca6462e32684d8a313168484fc527213d461e063827b230b1b1c35586b30006018a8c1c3cf07b62f3a8c0c3cd199d45fe1e68e0ca2fb0f8c700515380ba015c8bb9152a2eb45d471f83e71c8145d61ee9174a2f70f1c1e983d11c9945e60f88950a2ef0f441e983cd1cc93c761408f1ca2df0bf46de51539d6e2fdc02e80571d6e0f245f947d3804200543e94f0b8b0e1daa5facbe507862f625a4cbf517c1200e5f4840d16911ffe1e98e108fc3357c1e68d5a8fa72d8c1d445a18b423c2c8b747b397860f145dd45a18b421f842a887ff18fe1fdc2d788028b431ecc3f085510ffe015c3e984e322a616845facbd5078a2fda2d0c7e10aa21ffc3e984e300ae454c5fa87b300ba008400a83a90b423adc33c45a1880e015c05880a508ea10645f5805b00ae2e8c5fb85a10b0a1fda8a9c7e10aa21ffc3e984e30f661fce1e986788f671f842a887ff00ba015c3d987f30fa6138c8a98be11c7e45d61ef8e5ca2a7154427947f3a2de129c3f94b4f80ba39623f9c7b300ba))) (q (q (ReplayFast.packedGroup 6 0x11ec86e5153883618e28a8c4510c6d452e81985c5141e177c50551418bbe2b1a88fd03316462c642ef85c4a17f40cc85f50f388ca2cd27f0cfe111a5435e8198b2520b62c82860c10d092942fe2e289d50bc2274285dc5b1223942e62f18ef2a15706ac05c509fa0662bec82d8afea1372c3457c8b0b22522c2284bd0330b8e2aac488908f8c8643ca844c5dd0c652bde2d78af6a103042c086881ea0ff043417745c98bce156c2e4502b866a0d7a813c4df1f773eec24a5021a0662afc82d8aba94af40cc52d905b14ad407626f90d69f830e5c8544fbb8c82171a7dcc1cf10c13ece086849a9f6311942a94faf83a605ea7bcc1d710293d9e14c86329eb71a8434f866b0fed3ce6332869e9e6f074c5334f29938240cc4e24f0f934e40cc4d54f0386620dc2764c4950c8b19141764eb78532185a73ec5c70c86156418e89789ca3279c4f1905b13bd382e26f84e1109937960e9855282a309f40a84ddf8976426a6e8c1a11e1d1c1e0d087069b8b0304781424780d6091a3aec4510eb936ce2d390ae9ad30e547ff4d5580a643026a7c435217d352606e803a8f0711643c14b7787a62dda69bd17b22e9348e2f0911e9a2f068c8a04d15852242e2681c0ed1f5d3406019902a99fb05047dc474b81961d2a3a4c1a90e911d1e02a87468e9b06dc3a64759836e1d6202dc0d500b51f4e01987d299e316943c34ce9853a423a66fc1bd1f8131fe07c901c98db06c47724c6585ba0c9a122c1b70489312e0db9020988717347644c3f852a39f2618c04304392fae320850297b701a40358f4c9747115c14c80b8970b156c2e34b6d8c9a0c9a5b3d0970cf92d8e2d88678969f0c3c8aa4b4d8cce446a5a5c3430d392cf60a0802f1e511ffe16e83288fef114414c85cf0c291fce22b81bd0d3215023ecc66d090614dc26747c9808e049a3ddc39921511ece40d84e310510ed61da8c431a451e162d985ad0b6e2c5a3c1c3cd0dc91dde3bb8eb68ef70cb41368ec08e831ddc5f9874117ed1dde8bb9172848b0404122477381a2409a3b7c6551f1e1dae2b480288ed3137c3394765865a0d5a3aec5cf21891d3e080851502d91d3622785130a811af62b583f70ba5184e01790888c2319bc2cc45a183720d5222ec1f3044d0ab630880b70c2508867ad815680b709bc7b3404d8b0e452a00ac059055a013400a805b07a20f4c68a405b80b2015c5ba83cf16f1005602c8057009a0ab400a805b16ce1eec22e405b87a6016411087bb19c9005602682ad002a0f1c1e683d300b601642d084251a05168602c8d1280b70f4c1e68059016202942388d12802b013415680b1014a008400a85a108e22d8c02d45a18b42013402c80570d7a2cf40bb82ad0a461d3c5b98425169d1af602b804d00b20ab422e805700b22f6c5a7445d8ede2dca110c059079a458202dc05922e20f1c1e68d00809b0ab422e83c7079a0f4c1108e4b0f76168422e81370e9a0ab41e983c70442013407480b1014a016c23a84710a3e13cc2a88d7b1b72069c21f80c50ee61aac6f182890c5e394222ec221009a1684156845d026a1af23a8c18301151af605880ad014a1af427985210a3e079423891a08d7b02c4052805709e215448cf852708b211c48c791990d791176110804d0b421d44279855108ba149c8c74751815a029402b801d002a148428f851903ca1d440b3808b0ec1117602b84f123321d743b5857d0ed20e5c2d48bd8883b136c33c422188ba013415685a10442107409b84a5004200541d683a922a21af602d80570d7a1d942c28ba10f762e123b2c7d902121e1235ec05717e61eec5cb441d809a107427886bd009a107433d839109b6017402c875d0aa2149c855475586ca18e220ec04d09b63de2110c04d09b6168409a8f790b4204d40e0804d0d7a017402c8021002a19ec2a8852709e213641d484831a2e1fdc20e822088bb16843aa813508b91d5602682ad094a0f340108015075202b4052852303ca1d523acc51302cd1c9e0cc87b2883b168407487c8876b05dc0b88c30809b427c1da804d0b4204dc2a88776876b0ab402683d10fe501362d0804d0272017402c84d10a4e1d942a884e90eed088608280570ec2064c3a8404d8b4203a415680570e4e1dec5c98199009a10cc1da843917de1dac0978beb18fe1b743c1875d0d7e2f541c980370eb21f4c20e8b4a809b1c9c02b85a10ef62e4c02d8ba3055a02c4052804d0ffe2fdc1e28bd50f062f6c5f58b4b06f6088420384708fff015c5c98bef08bb11743b247b381961aaa3bdc2ad0f76454a393c057055a168409a8b930e4e2f541e087bb17dd1c9e02b85a1026a2e4c05680a5004200548ae81e48d7b168435e8057055a01643938b6d078e0f3467887ff16991c9e2d086bd026e466c02b86bd0b4204dc3ff877a8d7b015c39386bd0ef71dec5df46bd80ae1c9c15687ff0f650886019806701d206643e980bf0d821af435482210d8d2f6e05880a517b51c9e15680b1014a01741e683d30e4e02f48b18e1118be2f6e21384708fef008400a842b16c51c9e2d0802f00c60ab41e983cd0b4200bc05880af014a017402d8059009a007c35986b50e4e1afc8b18da919ee38440748471080e10642138e0b18be10e41bd83ef00f21fdc2dd826104b237225d5c199173b03a409746bb834e04ba156c05d055a1aec8b182ad00ba) (ReplayFast.packedGroup 6 0x28a41cc849a945323bc5148a85072e459a7ddc483049608f428d90bf0a3a0fa47dd912989b6133c268864d0b4214341944fbb874e048c0f3913522523eec52a891f15f20e4c8b3c1d3193144a60f388eb144a2a040e98c9919360f146524f15a2ce3c5458e9129123d3c562e386411e29459e54688eb225304348234d79847a146c85f851d07d235e42848669099e136c894515d88be1042894cf0f2252271446389891336452e0e9845f0aa544a68198997226a43ce1c9849a9af30fa428d823d08463c3c85f8d790b8a171c81985dd0aaa156c30889cca1af0ce44f050bf870a11341ff442393a640cc4ef433b8676108c7f0509b96da1a7a82dd09b20b542ee29583391dcd427e2ee8f04a13706d40dc918b0659416e193832b0c9a06cc26c501d86aa0c9a7f0c2c304e90216042827497b72f6c3d5480d80d2019c4064c359fc21f923eec06700d230dc61587dd02fa160461a4fe1a0a21fc2595c0a716553ee633686549ecf074c0e688969eb7073c2a94f4f9f72237a73ec4e909de225a728c0b506a9335e0e988249657059c055802508092c06274848095d302d4099433b8a460cea571c023004a097c05b840488cf02cc05a8466957706d41a940b1804202c2506c48500512816267864f0c2127fe0a690309267198419c868c921f16c487748d3a2c62722058c0b1080917268b189c08677146c19d823d07d239442e488d312662c0448749f98cde133a487d033121e2b8c82d8beb029e284a499c8d31b1a07ec75c823d07d22c04819890f17d617142e385df0aaa2cac8a5814f1239243e55d8921121e283a469c23d07d2234c580903315ca416c57448d39b1a07ec75c823d07d22c048198ae50b8a171c2ef855516562b822e4c51b067624cc11e89ff0b9227e449788d3067a3f824fcc23d160239f44fc8cd7141917266c685c9047a3f84198902e8b93172411e8e7d13f2286c23d810d092a137c50249ff8a360cec4ff89329cfb053c7a64e519b1a18cc318828d088a119a4ffc9ff12122a8c0868f4e9b1b114414c846697d72fac2e349338a360cec5808932965719ac2d14b0183ea097c05b8af1880a25ee1c68af092f30a347b34933847a0fa47878933206639f44bc89b5029e230a499c97b1372231c487c14f206117263328f390d360a5c228846784be009c202433b8496457428d833b08ce2c0411e83e9126617244878b2b0b8e18ec5614b2b959a2b2632c8ac38b6e19d2487cacb20b62b4a2e4c90f1d7208f41f48ac915a2172480e8ac292673634125915d0a360cec2338b01121e08f41f48e5112662cac2e385550c82138c7ad4b2b99863ae4847901d1655423e32d90aca04f16ac8954933998641fc4994e51847a0fa4728902120b6171c8478934a04341fc496501d8aba1842728caf3126211ec086849509ca22c26c6c51b22ba119c580823d07d236344d589b120b626b26c6c3e9047a457419d851b08ce2c047288d8d203a171c31d84e31ddd407666189e49eb7124c794c3910af936361f4823d160239446bcc9e11987138c8264c45836603e40b34b018cda2c0259ac91521b224b2580c69b08a21fdc202855d0716459a578c37f0af92bb686c89aa94af0d0c7ad44678676457428d83e914ae08f42334ae3a066416c492490f88a2185a233cb0108ce408484f8ae315da243c69190331249243e82d890e95db043481390d695c740cc8798b2288cf119c5648acd159644a455c4467a136119c571892f125a2bb448f4ae3821a2cd426f90a715e242ec5714b35966e458c577446788ce2cd2580d0bf13c2277c4e789dd138a26ac576c6592039298676d88f694af3d6c7e484510d2a10141c5838d22cd24ae08689268fbb157488f45e58aae16942b94467a2c62bb219dcb0108a2111421780b50156146c8b4915d1d720fa42038423083e330c108823d0676408484f903314ae45ec5918a6112490cee0f4824b047a0984794917312562b245578aa311f628dc3ee852b03a636146c68d79188a119c2f28623006a3ac419d83609257092c11e8f2922e607a44958af9122a2b6466bc397021a11ec24c492b9256335c8b18a4314c3074c26e8fb0925724ac5308b1b22e22bb28b9caf1125e2b3423d810d092a136c8b94f299e523c3c8cf89e099872c0405a80ab1985467e8b189b8a2f7416c81990f3a2c62b927d2c47b19b3155c16b8fa499af242448f852b08ca0e5c7244cc3857e0c3c0f283729613468c5644b018a361014012801b024e0dfc1c6916922ba3adc75c823d07d2106c684857d223e335c8bd8cc316022be45578915161a2c242d985e3021a3362661d101046e079c7a890f31986467c2328cd2a23f199c2cc4cd7a17e447c84f90332042416c5728b15124214ac2f3810d19ad330e58d8ac915da468466151a58cd219528d1c5e315814686495810d159143ce8798a65125e074c64f519f96ee1b945ae519d8bc2179c561519b821a042c4155193871600943349189826613628bdc9dd13c2275c4dc89c50bc614ac2328e68a2d3199434d8451080a0e2c1c69168a2ef00a41729175890e19528b9c669099e194c73b91728eef199480647418eee1d028b9c355065145c629581d3072e35e28b6c10d0216205a8b4c66522cf195418f869ea2cb14ac3c8516388f644528b0c4db099d45761619152998714ac1cb8cc2a1bb)) (q (ReplayFast.packedGroup 6 0x25761a1909a80df146c0374959a22624724abc4db226125562ee881092830b3c31c48119e0a204249fc65920d121f643e90ea9177116445d4927859a0db248fc1d306c523ee7a9863891f33d6431c45158a2a279a462c6511d81230e16780b891770d8c15086388a2b43644e5449189c6120220ac2cf1f0909ae0e981cd10850746332869a80df41bc1358ed900de44bc1f489ab134e26a46d98491135d01be037906f0a3a0fa445d88c716da230a037c06f04d641fc1f481d1225e0fa420a912f0a2a2db4408c9cd13a6156c3aac6650d3617742e04515933e265c248c665213e1a6a20ac4151fc226646d98996882b24fc6d9894084d71474248826b120222f447d90bf07d21f4447c841511ee25ec1ff844508a2204220ac3e911f61f4447c90bf1e0a17742ce821f20ce257446c426b9db201bc248826b12b229cc03983e915720e5420a426b9db2124428a806f07d2231449387d112aa09ac3aa87d51e091d561f48abd14de2adc03986670a1a104c33f832b08b21d52135c3e90fa225544ab8f050bba29c40398413123e09aa538d0bf14e229dc88f9021226d255e85f8abd156e28cc810912892ab42fc1f4895512b6255c78286670bba18c47738598918b41bc462495d85ae3b1a493ca7912ba2afc0398f05082609ac2ee891f88b20a8431a48c59322269c38bc5592245124628e90bf0e2e124447788c51db2247a462c399118a24b42bb86410aae124c49388eb89b63ea2462c5790b4e15dc49386411582124a248ced90a3a1c5c46290bf07d2124446283e91ea223ac3dd892512461f445a6891c91d723ac47982ef0ab2123c7c9c2d71f253d4685f83e91ea21eec49288df12461f44810891d22530ffc333838d0b32425e2ee89329ea342fc1f488f111d623cc8108f050fa20ffc2ee88ed071a447a248c51d09221eec49287d11cea2b0448e449191d60bbc73a84912151231685f83e9119a231c7a8897b07fe111422888110fa223127a8cf51118d40ce326911a9ea322ec3dd88c28e2f01bc38b907f1ea13f86039839308293d461f48ed903a13c561668b849023167411486348e2f1c5c28a810d0a1a20441964ee7871a24aa38bc7171db325ec81947d18ab6179c2e047178a2a42fc1f487170a1a0cac19683310c9a194476c87d116db0e645b64ed993aa274c8688661139a43dc88f4b6d9e0a177476c8410945319fc4bcc22f0c651c5e28a90bf07d21434195832d0662193432887170f761f4238bc9d50cb243444e687170d191f562ee90668fa3268489d8f050e2f17742cc451580de40841ff8027084725e412c426980e609a20e8c943139e266c1cc81c380e610520c0c043011501be28d851d084645cc037850d065606040e1877707fe008416480b90e2e09d20e1d1731ea20d520c0c0a7016a0ffc00d808b1fc101be0c0851d084601bc84d8a29066241bc4c088bd1db62692037c1810a36147421191730a2a42fc7a8806f159a0744565406f8a3614740c084231ea245cc28a90bf00de24040e888fe80df146c28e818108463d4478a81c3147201bc55941c38a3a45cc28a90bf038628ec0e8c65916da19da0e1c51d0c3a0fa410881c280df074403741c38386074616a82ea83870984193833106ba01bc1af8ab50fa21f5484b8aab1dce070c0e882791e0a110c77d4f15930226c44d287d983a644420c0c51b0a3a42fc0c08f15225243ac086892d0fb21202894d12913bd454626f8eeaa0b717747e44f158a3a060478a912f042241bc8a888ca9e2b146c108907f22d2436478a4b6d89b62db20c0c51b0a3a108c7a8818096db416c267835516d906061088180a2e702a405b82b707fe09d400d808a9ea30b1c8b345158ca61454196463b8bce24ca037c1d3065a0c9c0a68331206a0d8403782a104e9060628d90bf0a3a060431d8af9122a2a144e283991ea118ee31d8afd22e31eec543463ba2e224444608e7509b636cc31d8912a2e341fc78ac9c10f7626520c0c51b0a3a0fa40c08f15163a2cdc4ef8a95125a298c08683990822126c2a187909e2b137c78a8e75118d3c5626f8f15209a27820c0c4230a36147486c818112461eec4784181830229648aec7bb145506060e99169021a3ebc0c0814d00de0cac13a833122b945a64e987bb133d459e13a8639041e458606b808aa2bb0a841b05151918636cc462513b932e2664873c5e71e09108e28d90e7084544a686c89c4a1cf0b0c5c283ff071a41c2819c3ff204311147ddc4510c613c5608690e69e1f25ec1ff4b85888a4542211d06f08452b0626d863a94530d0c34f850d0a13193475e4423884608f428d83e90a1124ae22283fe8c77120c4fc4509858e3c3c284903313360e6420885c588b218e2284c2c7139e42242e24423847a146c85f851d07d218ec284912f084628a4819892b159636cc560492ba066408489787d92066411c6d9892a8fb3136c3ec4a29a25e108c5148ab9090619b48b08f14945328a45c28ab694532e1483f891c8847108c51490331af336cc4eb45098cca3ce434d831f0a1244ea514c9cf170a273231dc23d0a3642fc1f48483145218ec8198a73155e0e548ae463b95722e1455b85c70b8a19bc2aa863b0bba133c88f84db0cee2af2514c4831af2092c11e851b217e14741f48fbb225228a27a8c10d0c8b191424c4a29a0660e9c09181e71ea2) (q (ReplayFast.packedGroup 6 0x13744ff87cb0a923ca45bd420b8aba19bc8cc8655090a082a00fc523003d02be295814d1dc1007e0578d0920de23ac00f899491d702bc684906f11d6007c4c948eb815e342483788eb134245944bf48eb9a12007a057cd0920de1484475801f85ba086c760815902b63aac105801f015d3aae2428eaa815f00a48d180af06aa3192755c6691d5619527acc30d0cfd23ae89d89cb138a26944d9839307d62dec4758f58a27747e420389ff227626aa8fcc98308be411c42051f790f247d622f904690df0b5c176810b10dd1d561f58e790a0219042938754a3e7178449951f18cce446433f804b0aba0ea41be822b0b3d28de5519165146d41d61969075065140ce1548628854f40cc76042a3854e0a8c36651ef85ae0bb40858888a3db0a3419351eb8a3a475a8f4c44f07fd479e293854a918b40c40a688c523cb0e445bd51e38bba1a6a89dc991217626c2284c509227547860fa9150a3bf13fc8eec5270d3d476e0eb8362a3ab47544ca51d78a4641bc29091b923ae267c4d78f19137947663369112a3af41bc29091b90901475678c89b29d9f05640c28ecea3a70f5c2a551d189c63c628e7c99111ee26928e6ca8723762b7473c8b0aa39711ec73c51c987d62faa8e3c3931445471633b863d092510461f584108ac72b7c2b184e316f5158e1c98a888a93158c2b08548a38713948da51c189d22ab28dfc4e91569463e16b865d06053aae0ad815902be158c2b08eab231e15228dec4e9146146ee56e847b156546e68db89c909ba26ba8dbc4e909c626928dac89f09ba22128d9d169064d468e8d18548a363056c76051af880246b6227845103a146ae2db85ad13b546a62f091a78cc21a2a8c7c541231d468e0578258a3430dbc8cfc23306e1462e2db89c6a2f713c48985173a2d20ca26b7c47d1f7115268b4802902b626a22a1c5431c6215246b745438a8a150c6b54e359ada38bc2a38e34a2d30b8c172802895d33ae42008ae909b1458e2849112a2a70d0c1b75151851a096289dc3431da60cac89bc2990d3944a61938c430ca9444e1a1869ea1cf0e7c1bf83fea1770fac6bc509f85c6158c32a505b845619fa82bc5b70cf1411e27590448fd7156c2f387eb1de53c5611e8f14a06b07841b848c5918a15f26bcc52b20a644540a686410c7a171c347823d1af1408632182ea9fc30ca419682970b413e965bd8aee923f0aa448f4f51855218aa75fc4f1166d295e2db85b51635257652b895c966b14ac3474b2b88be1fe2563c4451e1d2b061cf857c8edf19bc3b74ab789d219e2538c4f11f5129be523833915e9298602080d5011128165738b2515fa459452c49d583ae15324d4c32d1d7e0ca247bc45f0a9501be47b8a710a3e01ba4aac3e107b60f3c71e49098ca20c9a47bc51900dd21f622f8412902316d4877463b8b6a19d228ac10702f50e360399034867719bc32a40b180920eaa037c51500de41bc4d5406f80de27545028f510676281448485230a2a01bc75c83e9204210141c680b1223e1774782887d11ed02c681080b107d22b042ee863b1e72180c1a588108c773c1455f8a330c762ada19dc515121201bc4d38eb907d24084202838d0676427c88f433b8a2a2424502806f067640844d3867107d226a45308955165529861f490e71361281603784011212266605a895988063ae48c9490992123d44484806f14dd242628a806f12b2242451c89d50a2a44bc51a865d1e8a28ca484c06f13aa256428a806f12120cec48483e9133217742288603080a009c12c852321363c141988a61155526668108b2a92b301bc4ea851500de0fa459a855912b228ec51c86590fa228d42e085dd00de3ae4502495993320fa475c8ac712b13e461728326958f2b1c7824d7986620caa563c5dd0cba2816337867709b628124acc9591b662b1c85d8aac966b01bc28a8a9f157e2af451990bb155526665538ad322ca2aca4accaa921ce2a822e4c3950ae5145603789d50a2a01bc05885c91e721ddc1a4834b080220467f080b88b9301bc28a912f102225644cc85c916523e9457745c980de14544088f91225e256475c85c9080a0e2c291866d099e136c823810d166926668978b1d15f245445894959939e35e44ef4811902201bc4ea48118a2a44bc1f48f9113321994291869b0bba25644084fe1859e454a408c6650d361774338912f07d220424ccc99900de14547c8833b0b9244bc1f48b2b0bba148c4accf0520fe2562595c405004e02c4350869b06920d2c32682590172148c595832c933314541f48999138243644e94f918a2a01bc484c4010b9319b4806451580de14542e483e91fc23e444844fe1925e3e462918a70921324548b189088a2b14540378a7108363ae4318863911f6114430d84050cce0e3433f822f0b3d3e1602583ac8a2b01bc4ea85149eb31f444e14f538bce3e424ffc39309ba2dea469c7bb0a4629fa28ac06f07d214548378f5311a611ec32c9163138215642e38647047a0b544ff4f539366415c4de4515a0de14522e4c5c900de41fc1f489b913c2458c4e24f51859a454a78ac14d06553b9e01182588b9341fc2e44ed981a602225b6c109109d17260378a710b920fa478285dd1583106c31845c980de0fa42e44a71a04210024ffc9ff065929be78a84008b9317244eac97b204210122e4c9b50b9227524ccd05b1e09) (ReplayFast.packedGroup 6 0x81c10980288b7b2c0405745498b6a19e2105c355053e0a6c2ce40af803e0c2c0578abd163a2bf41538b250a3a2b9c23d820b13a635e43d785bd1f2502be18585490ffe231415380af05aa0c2c46982eb0616277c2ac86610a3a3d044de48d385aa0bac4f340af8ffe231418582a70a3a234c7e08aef015e14ac51b832891a741bc4f348c585ba0c2c46988c51d82053429191cc91a71ffc55f88c5054e0c2c78a88d315de082e295820b1dbd234e18582a70ffe2afc4628f1505ba234c0578ec091a70c2c3ff88c511a53c5657a82dd1e2a0c2417c4abf86160a9c3ff8fc1166e298c19c8abe9e2b041487288b28fff0c2c526830b15660a9c56988c5154e2b2c3ff814d0a4629dc1f59052950b198459a47ff8a561ffc51bc3311dbd231616e815f1d810a9e153801f146e23142488aaa946f2c04462c2a70616007c55e801f0616231483789d2918b231400f830b163a2bf452c851d15ce28dc3ff814d2396148c5464a3786620d7c0eb88a4854f2044153830b0a932acc18585230a910a9e51b90d9061628dc1538fc11509330e2fd912f0c663fd43184a85a0de277a153c8c5150a16d41534c658a4e3b8254ec5dd11d52a1654e8c65047a1ffc0a6830b0a3a19b45428aef08f6477a57cc53d0d352a761858331153a2afe531835f03ae22b254ec331153a0d7c0eb87bb0a4621da54ec52322b928de5808a36950b19b487888ea946f0c2c51b8a4da0de26ba51bc51d154e2b2c3368a3706861a7463285dd198528de16e8a4d08f228dc53cc33122521a7251bca371471293656582dd1d82053473c852314ed28de1af81d711091d562ee85c28a9345c4585430b86161d5400f85490a422aaa2a4c30b0eaa007c2918a8115f2147456a91cb029a152483789c086171d5451b830b20de2712185c30b146e1d5444d8a4d0f2a2c342918a850a3a2b6453c8521155d29e623d839916f612640a1911094db41bc4d24a378a4614743aa8521146e29b43dd8871072e13945bd4a6d94e629b251bca7b0f762a723aacd090ea926e6293868e92731374776430b8cd20c2c33f47558eaa007c28e8523137228dc49c9165151e27fc2908abe946f295452d8a25217628fa4dcc5230a3a3c544dc8a79219a42ec3348991234628da866d0cd20de266a866c52b0cd243a4854867d09b6474a53cc7551e2a29e483789e094f31d542918a73152e42a48d4839714f126e628e8f15137214742918f15219a44ec8cc91a98cd2468e278867ca3331eec8fb513ba0de264a866ca2314e6290a7c4c11b05f13ca60eb91109e2b19a47ac44ff8c7a13fa755c4630aa51ebe29587af1d553b26270810b1d9126e683789b89d9f0cc48514eab8a561a4486e85c306623c52740c52b2351330e11e88ea936f43344d447558a461d524d3c30f03fd265e23285b30c4d23de232904691d715642e1486f80ba3e223aac66510de1424889814d02be149c462852111d641bc3aa48eb9dc241bc26e88f7132523161a18c6503ea23aa437c8c510de1e5400f906f0a42269a3c3c5a90f0d23164378795118a41bc29089aa918b1e544db899714e623125b3c51d1081265e837899694e70e5485449b794e626dc462c8c5155b13ac0eb8a7d8a9a149c7de8f3894e741bc4bf89b788be0e54208486f8f2a21ba4cbc51d1305264626e8873872e2dea437c01f0a3a21bc43989911273222c8fa8a7c90e727fc4cb90e310e521be49c886f13721374447810b092d21be3dd886f132526464c1885d1287042c875493988f624e41cc84dd092524e623d88c509c20e5c24948c5a0de20f23cac30d22a9152616e8ec089ef134c26a84530a81007e28e8523003d0a9e26f8678803f007c27b821523d619942a482a70686444c76b8457002a3b3a2a4c01f042a47ac89884db20de14842a489c51366265446289a48a93007c10a91eb2262136c83785210a92266c4d58f191371152610a91eb003e13dc83785210a921e5245dc0b508e11e564c8898108be411c41f4549a262136c2a48983108241140eb88ba8a9344c449c84db0f2a2dec1c8857d042e152249cd13109b623161f588c491d70d0c63287eb04b113de290801f20de08548f584f7134a210c27291d489ef342427b4755907e13ac8e744f789ee266c4a189dd1312118c7a885dd2262074426d91e689ef23ac4d189ad1322118c1f5898112720aa439d8a730c5a0f6c3aa84f70a9523ae33288eb132624ec4dd898308c63d442ee85df03a226dc49bc55d16cd23ae47589ff12fe24dc154836303ae20f2539cf511d0227562ee852703a123ae4ff899c8fd70a6480f47d1890a3ee23e5c4e113a9158e26d91e48437113c200420b8416437200fc523003d082e0a683310ffd007e00f91d705ba148410d8563155e2ad43f58ec1155a056c10545638436007c2b187d10f962c2c8e88a848fa3330c56e45638ac62c423e5c01f23ae0b7410d8ec1029a472c6618a868437148400f91d705ba3b040ad821b0fa223ac3e5852b14e62b2c22f84e90a9523ae5808aa68fa32c0456947cb85ba1f2c49f8a768f9714ac1f5845f0fa2152c274820b1589086e00f91d70f96137410d848115dd086e23d821b09260e442be80150a911f2e00f87cb11d62c0457a48eb803e475c3e584dd05ba3b040ad820b23ae0b743f5848115d51f2e00f91d705ba086c760814d21ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4a660258029073a4a2a94bc06b00d2308a051c27f01454a5601283aaa527009c01282e71f1d402e09a8c0891c309e415848239226208c0eb88e09c6b036480545438a8638d2006c00d252300444a8482b9056294c43581cf11d120ae415891b039a2282415c1d703a620aa947c443086e152a946c29d08b94a2e025821ca513159c1dd859ea50f19b434d8537250b113c1fe5283866242e28f2c57d240210648f252818aca166a468c8d111b949f601f8e9a91a323444898d09123236cc488821520de2302468cb4d12320d4446885b7122d28de24384d491a32d3448c865924fa005416686390c6617742f985ff146e244410482590d1a0cc493f833d11a149fe19583710356490a51bcb4d146d49f615f8211122249f451bca37123149f600a8b4d061e244c1b68373066206bc85c89170c7218cc14f92429dfb033c21a8efca4f70b1c1b852798096338a53ed13109b629f293bc05922e603e401452758b0e160c702424b84a6092c00f527383560592938c1a71739044e36e8f07022549be075819702a549b612d82570406174a63dc141027631ea935c55f0ba949a62fa8632a4cf118c2a752658bea1752931cda505fa37c28eec33123b949862b287bc86c7033c1b1525f87d2174a92ec5cf07fd03be07780e90929496e1e38e4aa4b3120c29b84d8a4af04dc09a8b96a4ab0b6c1998302a4a717d482c5251858e18ca927c7bd04a224225d5c135175536362e78d8c9a0302fc68049378cce24da926c6ff0d72018c0028222856b0b1415a80b8a49701945ab524980923b1409052478cca1a6c14f8f388c1f19ac307869c9987330c778524580920ea2921c0e11e7d02be34e8299015e0cac07f816686c30aa41b050438c02410a920c47b0212125291fc293216d48f61a38345017123e647c8630955f138c2748aaea457011402481928c2f02a40558616a41b175461f85a2804308542918020969334dc5a451cd84721d028d0c3bd0bfa1842849c64b0c9a040a010c211004132c6068808c972715841ce857c82a303040a84b6b828204d45b540218a4232c48f2802122322e4c9154c838dce1ad25c9c021059a32c48f29119247a14745c9920d0cba47322c9c5930ca92e4e2408b928edf111423840219962424c28e8ec520c2085c1d4802712f60b9c90990110cae48f46418ec50752009c17380210ede4682906d1a1190719dc64151a1a09a4732849c2cd23f202a405381e106ae0dc2658c521003e157c10b857d20e217646588f23217a18e2658c01f0abe41c482c85f70afa085c906801f0bb246841d4837d00423b1491c84f31cde0c4465891f90c7234ce06e823a99630c4c0b782cf046a3ddc0ac8193036206b490a8cf519622f048498d32a47b41bc8dc51a19d8a0b348fc81e123423d1c91c8192a47706ac0b652398092049290bd21714d148de0d78192a46b42d412f80a9016e0a64919c4710c69487e014815b22e54876242838e98fb22ec2a04b95934a2dec4d94b57972a2e2463e8b56a3d717cc2ea51758cde45d28e9cc3f21e147368e691eb243a487c19a91d2a46315043a6922f837a0ca2916c28d05261752912c28d04ad2e4e5c992249177029c45d522ba3f248a68fd8632a3d727ec8f58b7b1401489e025857ca44b2b4c5bd8af4a4430b7417c51e58abe41c49094d77836a05b2671c37f0051320e569922116212dd65ba8ca116c204ec6414b93a3ca2a6a5bacb9316ea05046714b93826a04dc5c94d3b9aee2f546f08cc11f5a34ea910ca9b13fe2bd28e9d2210a56474c347863f0cbe433c594522388d618da910c95312be27fc4ad5207a40e251a90fc9c91e66281a1c5c38b07f948764de8f331401433632986512199486e14f861aa433114c1df5205a40a25ca831c66120c5485e1998a1ea42b136c26852138abe41642ec81f524011f863f08b88a423403c8a28634a41f121c0814b85970a1002906c5f320b147e631c91f90c65470e19c91c2a4170df416f52098152029c1a9520792fa090c4ef5205966e090c50f520387960f945de44b7895e12dc0fc52018bb217e412b51ff822a00a216fc2df05c200a28fec0b5077d12ce25f84b30ca947ee05480ab0c3547e62258470a3ef1124238518780a6461a8e1c33d13e546d68e191b509d62aca544ca8907d62b7a8ebca1b0bce285a8e6d1cd14a146fe8eb84e3237d47ae4fd839313ed47961c98ad2a3c746f451c84dd14a146f627191bca3af2b4c26e8b1090af0ccc42b49e9867a27a28e9c9fb140227dc4ff8a06a3a3291c2958a50a39f03d407b865483d702ac05a81eaa39b28ac52389ff1471468e07d84d48e0f07c4383462d88c218b289dc45f227546664c2898312fe27fc4c05171867a25d28aec1bd06a944ee1c984dd1c8d44de03f8274a1e319bc2cd50e586fa133e26a9009099d27662d385b113b1436605480a706a943361c79168a1773f3c11d4fc18b522cb27c9c65d0ce53d06184904a9e2b0a441aa48d38672428a2dec34b02b20ca2185c3490c061a72057c349226e0c9a00fc52111a602bc00f85bd06162bf42718aaa9dbf156c2e14ae984362ba26bccecd06e52afe1dd85988ed719bc32a82a78ace1daa057c0af054e28de32c863a854f148446980af0b7a0a9c55a84e71141234e24080ae918b149c8f147ff9dba22ca057c521015d16f629085bc8f5f) (ReplayFast.packedGroup 6 0x3f2c6078c1507920c1a685c19718fe2ffa682c04d181d1cfe1458437077e132425e857f182e305434481a90bde353c37b873e8c3f187c3108c13180e0a443a24cbf8b0e0ddc22083b6991302e4821900d089218da63ecc7d17aa0f347234c7d87820f1c5f74c6da36a31ae27184ef09d221ea623c47d259130966128c8893df27bc1998a189427296c1998a1293db0ce419e89ec929b0ce44f74949897612c432a486b92920ce4199894c90af215c4354b739ac22e2409f8cdc96b3470c90b49eb867a27aa55ac0c51e69221e5b688869477133432a4941a14a32fa47dc8fb199a103460948fb881e102460841278092049a468c19f1f85230e33385f325011cae19681b5064d14e62a8802d0cd219f48d484b71476250431985dd0a72234447d8c6d096a12bc26d867f08b2149c55a82750b9a094432a8cdf0e5608dc461472b905624cc39548c385e20b9c971801704220eb44614ab58cd219fc1868551005a19a433e91a9128218cc29c85f9156a12dc46888fb18da12d433f84db08b2149c091823716b24a2c62388c382462dcc5b6872b0a9e230a5b9cca519320f7c5a84b598aa200b4334867f0cfa46a425c89410c6612bc29c85f9156a08dc47d8123096e28ec4688c6d096a136c22c85270abe401410b91e50caa4a6c7ec8313064a311c5ac8b7316da326c1e98b5096db466c5b688cc988f20ac5b9c72b0a96230a5accb97194a3494623909519c92ad62a8915c9477035c21491f69283154401684490c5e038c8fb851b083615042e985d70ca215b491782c3244914e62a8802d0cd219f42578449002a14e4319925101c63b3415e91f70836174c2eb8651245e49b229cc669089217e431789410a72141c28d8f6906e20d5c518850513f928c632885cd0ec927f632a831f0bb1250674687f306e123462a8802d235219a433e84db08b2149c468854b1569234633e84db0a96234247dc4490a3a148c63e48d18f2228c2461c8c31182210c084833916b1230e84082ee8e57152c42f88d10212126c1c88397200a292a0b2c0ff02c9131e4fe8333147505562fc8632805b18e4395802d01b649f2016c63902aa00b42638c6b07a60f2c46181bd179208a417e8ba0918718c431c85f711f6005446144c7898e0554016894107a60f2c5b94941898e05540168941079a2de2263c63902aa12e42634c6b802a18c431c8155005a25041e68c6b179a0b3c7504c6b82aa00b44a083cd178618e40aa802d12820f3411782fd1749250600a86311c2225047518ea1037638cc689863905fa08bc6e1472b82aa00b43958b77168a392c1e38bf2968b0f34785472b8c72055401682390e5638441e08dfe8e570f141e58dfc898f47343424155896a131c33e402d802a18c42fb88fb0c72230c0168639037606f46858e271c0a08bc8b7402d8c72055401646e587ae39520aac0db1d3608e401f8df907ae3802016c741005a2f7c1eb8bcf0aa218e431888fb0bee2f7c00a90b702aa2e3a35bd071074d05562dd84a5253608a45ee8b9f08621adc27a851d0a36141c1d38b7f1fda065c0258273216a0ea45a2831306ea05cc1f9872b02a91ade2a087f303762f1c17e8b70805b005431885f711f618e485b85510dca0f946be84a5045236ec01685410fe606ec71182fd1a0900b694d80c509ea147428d85071d8a0e9c69f8fed032e012c13990b518d60c4c016817302aa1ba435b806302820484663529b883e141494d45518bea4b0c0e885270aa14b9623e833aa0b719441964ca18666433a1dac3b519413e06161863299470f4c3724be78b0a2f9a647cca3191d167e2ae866720b6167a3a3c7471f02345a2ccc66b0aca1662341c6690d054b8e013802505cd0936971824d23654b8e014816322e54b8606a808aa5bf16cc61052dd8a6e3f2296dd2db135d27664ec89cd0b56274296dc399133d246e44d889891a3234448d52d9884e3dca96bc1a5173949e60fa9278a5ab14f480652d39232043455952d1957a137457e4aab89c613a455544e789be139c44c52cf91fe042c46552cd89be139c44e52cb8c0618ca051c0cf01454b268a284d8a58f198419e868ca58b15942ea52c38bea4b0631892a70c654ae61848926a2c706c40d59162a56b159430285d491374ad444b92b7113a226c487889e91374adc44e92b5112e16cc95c889b256a225c892913109e20e5c43d52b9a5724af62b2822b25594ae695c92bca57f0d0c1b652bda2aa227a95dc20104b144162ee9104a5734ad444b92b7121e22722ccc6050b313f7600c8fdca23f44c425a911ea56f005466152b5842a41bc42152b38722105a958c0d903c924de49b81d0a47f115c91f52af8cda14fc34f522f836e48ba956c66b0c0a166a953c1d11fea3b5a658c039196141ce0219072a5430cf416d83168eb3094419583270ca203fc3ac85d8a3d715948f54c25a54e4a8461252ab8be640a2954c29924854a9e0bb8c24a54b37ac2c28d9a94bf42e445949ef94be0cf44f752a38a5613fc3454d1fa47a1a7a61ecd1f02ea05c461e4d1f985205dc68f4c8f991e303a650cc15192205cc6504c8f993605cc6474c25987205c461252a182ea346a3cec79d028e04ec67a529fa39e047a94ec20104ad4a6e22786c4a52b13d40b34cb387060eaa63dc20108ed2d665ac8cb307a632e25b5c01725292d5663d8b6b16a9)) (q (ReplayFast.packedGroup 6 0x10bc034809d00a61b4439686cf0e6a16ec82c833b09f2305c2298449181e304c2c3837b0bd611841f7433b885e009400b83f307e20de420383ab18190bfe21780e70046115422b8451181e305c60884f91a2e0dec96442fb9a2a300c02980f917fe01a407d809d01ce008c19881a10e924c0c37f8f1305f610bc22a845708a21b446078c1718221cb427c8d1706f60c5497b83f285f71bfc7898749260603e45ff83311a2a300c07e80fb00460bec2bf9019181e0cec17f8c048677068404e80e7004a07c418a916f1e3a055c21c86fb09ea304479384050b76092217fd2ff0b9a0cea17dc01d000a02e437f8f130e924c0c07c8bff03420cc468a8c0301fa03ec073802500464c1498482fb18224c1c97f8ea9180a13d428242fb804a1d24984930301f22ffc0d08d15180603ec07e801d000a02e498286ff1e260cc407380230e0e4bfc30d8c050d260c5432a815705fe0bec27d470780a616ec26586550b9a1c1a984c749260603e45ff8069013a068468a8c0300a6009407d80fd003a001405c93050da21cb437f8f130662039c0118c172612304427c8d17062a301497f85cd0b7619541f9837b099a303a984cbff218a4c1e02985bb0b9e1c1e3838c04a60b4c1460b843f0876303c60892f5a5ea28ea982c4c9181e10cc609930508723042982d30908da44e426586548dff1d2498180f917fe068468a8c0300a601a407e80fb013a00943669307182e1bfc21987138992303a37fc02501f603f43a480f917fe0684034809d1a2a300c02993030d9a0074002842f01724c1c60b87130dfe0cc40118c13060e3e346008c0706b60ac430e9305181e10e460893090afe3c7460285cf25fd4c2630a86190b961a4c32a5307887e303c982d01922894c0e00e80050176065405c844b18251d2607c8bff1a2a300c00e800518364c0c05d81950172304c2238449088a303c60b8c1109f21d2297bc5bb25fe30123a4d0c725ee1d22981cc1b01f22ffc0d08d151806014c034809d26064c0436686cb0dee1c7c9828c0f0b0e4a4694883b6a60b03e45ff81a1004a132425e8c17182a1a246a7900f18254c0e337857f183603e45ff81a10662345460180fd01f6027401186550aca4bfc602916f260303ec07c84430882305c75d8c0ea5ff0ca412f4d1581fa03ec01182271a2a303c978c58f0b2e1952964c3f325030c4c9404d15a5e24b2459d459387a62cea2c6cd17182114be6078289889602b204ecdf9013902862c68592813b009400b801d18060a1c13d82811816301c602930122d20c8c3bd8c03050230141438c0b26020c8c012801d002e45a41448c1b0046173404e8c17090e45dc2658102813b300c1408c050512306c2e78c11050e302c980832317fe0c4c13d8c0725fe007468a8c011ef6304c050809d01ce151c27c8d170a5e1bba980cc0304f6301c002827725fe0a1c605801d01720a04602802308ee0b141a652ff98060a2460d8455181e00740568f7b8512306c002844b1ef54bf634a85cd0ca94be634d86490ba54bd6228914d8b9643127f7c3cd181d3cfe1498f3e800b3fbc59d80051826029c74d803f181a0f5c60c4fef800a304c1f28c18832b032406692f8815b3ad46094005800a4252015c6e10e85001660c8df9180600140628c01035a06bc97e4005a32a37e4601800525ea00ac60582fd097a2ff2015c1af0372300409d8bfc800b4c04608806d1bf2300c97f8c17260606540568fef18360f9c60a930507be018c606802b000a0df4748866f096215fc2c5865512a245348b48281180e42d460253059bf2300c0298195016a029c35990c304f6406c6035303a5fe305c21d8c1126030f7c606841911754bfe6fc8c03037606f497ed2eb17f93fee12f840506263fea97dc0cb018e4be66008fd11675429613f90a4a5ef1bdc39052f5982a42840a381ad18014bce2208443181e12d460b519587a6303a117c22f1811429631082b09fdf013c144858312a21b1c00291948e7f017405c908d04ee0a6c1488c051806301c0f8873f04461c0c38d83e51fde304c2df90a518213e5606f8f94a5e308c460452efa0260efa7e2c3df077e0df4606473f8b0a160c6078fc51835141618a8156819f306c3118437019e15fc13b80b70e7e2ff402881a505fa300c14a858f180a432c39a85eb0bde16fc3448c11182e1414845473f87761cfa976cc0325d70bf46054aaf98361104221843d181e305c60884b5182a4b1425a90bf1d72147c29b8fa9237e17a45578b0b09ba2b2a974c13b25cf04cc5fe52c987a63062801d00318114b0e25a8c14a50316ec12f527d8b063062007c00f04453e0e02b8f829ef709ec1408c071ef63012642cf8f1909485e25c8c14a39b161460c51b5a2f20c1a8cdc585044545e61e683c116763e9c606516f80d645e28aecc0520f62ffa75ac3cd2129096e310858304f642dc0358069001630145ff8eb504460c8c14b82610e06096c38d85bb0bd542de13d805312a21b3c77d81ef03e21cd41308c050bd641e423b85bb063e26a2852c44d00ba18842c1827b211a301478e87030e3617ac2dd90bf083230341ef90959676420611b8c08a01b2ff47ecc4c9182d3cd617e8bfc9e17342c6044df9845630226ddc4b9182a0f3c60c4d25853e1a64518921a9a17342c6008f9b01f603e45ff81a30342305c6058ebb0972) (ReplayFast.packedGroup 6 0x67c27d86cf0d5e1cd41128c0b045e301c31090a5067217ba112c04d17fa014404a832f05f6300c19d8bff033e02740348c190b2a306c11285970b1e15fc0128017003a008c002861f22ee132a27dc32f05f6300c112801d000a02ec0ca80b9088e304a265c3570d0e1a6c2f784530e3602e405d86d0867703fc08092f085f7420459d804d17fa0cec0d38c17096a0bea19dc025003a005c0268bfd05fa302c04e832f0afe02541f9800518120cec6038365069a45a43a28c13032a45bc602907b241d0cee0268bfd18120bf4605908116760cbc2bf809d01ce4bec19d8367180204ec7e1924c86770cbc265858b0b22027404a857f009a2ff417e8c0b07e6009400b801d0046001419d44cba5f602540268bfd05fa302c60d825b18310fce1488297180e301497d916e812b4254197804d17fa009400b801d0046001404a90a102764bcc6048c01183633a42c8858b18060bf4605829f06ce0cee8bb834c812b025404f832f0afe01345fe809d01ce04bc370924d1806165460d8c1925e60cea197c025077e01345fe809d01ce005c01180b7015610bc229844d088e089c60b8c111826300c0d3806d032a0bf46058c090d563a6c7e58b3b0276300217dcc1507ce30620e5cc17096a03f61f18c14815b08bc601404d813a039c01280f901f603f45ff8069015a0bec0268c1b05260a7c14c829d180e302c6028c0325f60c5402981cb181e132460b92f51822345c21d8f10839702b40268c1b053a300c14c8c0503e202740e591cd0445072e056804d18360a74601805301f22ffc14f8c0b0532301418a81f10526301c97d82fb016e01a404e80e7004a1bec37e8f270dce1b2c1248157087216ec0e5404d815a0134603828d051e301460183f30df60cbc2bf8f1c865f0fcc37d80ad009a301c1478c03051a30140f88d05015a0134603828f180603e45ff829118160a34602831501f60cbc2ee8ebb205e305c60c86890b0628621f9c0f917fe02b40268c070522302c1468c05062a0a3c60181f105f602dc04e80e7004a3c9c373824902ae16ec2df81cb89ea1014608404d8396303c0268c03015a02dc0128225077d072e0268c0303962cec02780f917fe02b414d8c0b052a301497d82fb015201a404e80e7000a11043678dd10d5e05bc1f9835906b6078c60043f3a5f6429460c41cb809a08b4601404da5f6072c60b8443212a0bec02980f917fe01a404e86cb0e3e1b3c3808379181e161c008c01100990de660c84bd06770f9c60a41cba602014c97d82fb015a03e45ff8069013a1b3c35787010676302c0e58b3b1fa230043a5862118310cee14b8c0503e2013438942fb81f22ffc0d18197182e30047e88b3b0397132460783d1242d02b607c8bff06f2303c05681a31fb102b600e8005015a02e419d8c01060e072c60d8f95180e188c21b80bb05f6302c68a8c0301f22ffc03484cb216d0cee0e58c1b260203e45ff819709960cec60881cb1836007400280ad017202ec68a8c0300a601a404e80e7004a008c36686cf1e261cd41f9916f0be230142dd8ffa8997072c60d8d1524fa300a1f9c0f917fe065c68a8c030396306c343927d1a2a300c02980f917fe01a404e801d000a02b405c80bb0d9a3c4c1bc8c0f0676304417d8c0b01fa03ec073802522de30141ab831302ae13d420285d114750de60e58c1b003a001405680b90176345460180f917fe01a404e8587088246d460081970e464a42008c011076d0cee0e58c1b003a001405680b901763454601805301f22ffc034809d01ce008c21e83790d0e0cec6078587236a30040cb86cd0d9e36ec8b78f130e6a305c6028d17250217c219dc3790d0e072c60d843d003a001405680b901763454601805301f22ffc03480fb013a3aec60b81a306750de60e58c1b087a007400280ad017202ec17d8c0b1a2a300c02980f917fe01a407d809d01ce0fcc6078ebb06ae305c18981a31e22345a0e5c00505f6302c07c80fd01f60de427d81cb146219520e5c379015a141430c861d000a03e407d80fd05f6302c27d81cb1822007405c80bb17fe0274073835706aa0c4c1ac8ecd180e0ac438786e71a2e132c60b4505800a03e407d80fd05f6302c27d81cb18220de480c83f3181d072e2e585cf0396195227dc379015a0bec60580fd01f6009490d9019181e0fcc8628c1087e7007400280ad017202ec17d8c0b1a2a300c07c8bff013a039c21c83f31b76305a1f9c05300d2068c3668f1306ae0c4c68b4379803a001405680b901760bec6058d151806014c07c8bff00d203f407d809d004a1a1c34a86990caa305c0d1914d182210ec19dc4f905ff1b3437b853283971a543b240ad9a2a300c0e582ff180a07c421780f917fe01a404e80ad181e114c22a8c171836068c93e8950815b02b40e582ff180a10bc05582fb1816345460180f917fe027422387050892303c60d8c170b0e068c8b741cb85f6302c68a80f901fa00140ca930318261124222851703962cec06380c5180e30041b48f3083972ffc0ca8c13088a30442248c1709f2111c60d8fd1032616747e88c01180606546098447181e161c48381cb11190bfe785801705fe11342228c0f182602ac1e68e9b16750bfe07c8bff00d202742178d151806014c3668f130da21cb417f80e70046304419d825f0626345c60b84531b76303a19dcc111836))) (q (q (ReplayFast.packedGroup 6 0x3f5c605422f813e078c607805d009a37e4601827b21022cec97d8005088e08bc60c80b90532301411c916f0afe0f7c7488c0c847308bc0f18c0f00ba111c00280b9053e302c118c1a503524032117cdf903c6303c60d822f1816300c8408b3b05fa0de45fe422f83c6303c223809f21022cec00282258e7e306204fc1e3181e01740268df91806420459d92fb000a10bc04e809f1e6a4284605908d180a0894609822f0462306c7488c0d0062018c3598c190df2160c78e4225844a305c6fc8c03013a3cd460581e3181e017421b8ea1183508c600281e3181e0174117842f1bf2300c04e8f3518164234557422f844a305c6fc8c03013a3cd460581e3181e017475042259bf2300c04e8f351816078c607805d000a10d4221843b1826306c608829f0e29027e21781e3181e017400292f31836027c60b84350876304c6088715076217fc23a409f83c6027a096c00d000a04b49734195832a304a110d15923ed078e60c90810b2502b60568c08832b306484083e5167502b668581a717f90136603804d183102569748c00809b02b402680050b06161460d8c0f052621ba026d0811676013402e9194809b013460d9081000a078c1108c030b3a06547bb80b9180a0254148806b1e3a302c37e908116760f9c60a84b525e6355460b422183c6420459d80051ee20ef48ca41e3a1022cec0ca919521023f1459d4195a1022cec00280b707a6303c3a28194809b420459d8005009a06561f28c1282bb0df41eb8c0c813f12d46074095812a2cea04ec00d000a04ca04ac0c518024bec603819518260014604836b1e6101360718f3e8023300459d8011003b37e460140118022001417e8c0b0d320d5c189801d210e2ffc04f87f309ea08843a1401d8a0e1fca008c29d053e4bb2006c025012a303c0088bff01fe0404006842f088210fc21c8c1b182e304428984050b961954349874c801b00445ff804d17fa0274073801d000a078c60b822f001a306c14484570172057460983071f2e03746008c07167604ec393415d845e078c60b822502ba300c04a8c0f009a2ff404e82311802066419d4231812a45e4607400d812a303c0ae8c030b0e078c60b822f044a01345fe809d003a00340cc8c011fa23e2c59d83cd182508be0ae8c03012a303c0268bfd045e08c460d858705fa302c14b8c051d6a3c7460987030e4a431c65f8c111d123032118c15d065d08be0ae8c03009a2ff411782fb183508be0088bff03c6305c2898c1109ea05746018095181e01345fe858705fa432460585bf052e30120aec22f052a3014035809d051e301c97d804d17fa014414d8c0b034a1b2c36f80e702ba30043558743201608c459d415d9fa22cec117829b053a02a40f18c1700222ffc04a8c0f1d260f340ae8c13203e3a32117c22f03c6305c112804d17fa00740028c131f16112460080b90332037459d813b03c6305c0088bff012a303c0268bfd013a039c355806d078e304460685131d11089600e80050176065405c84491825078e0f182251805078e0f18c0107e6301c04a8c0f0996306c2c3804d17fa027460484fb018a08e227dc1a70019078e1f98c0709f601345fe800503c60bf48018c0a89f7013427d8bfc83c700445ff815b03c513ee14892ea83c70fcc60380df009a2ff400282fd181630241b281e289970fcc603804d17fa00445ff800505260a2426582fd1802302c1b480df069a056c0f1428980222ffc012802300d601b460282891821132e1f98c0705264c0c0268bfd034e027407386ab0276402c11cc23916750fce97d804d17fa069c04a8c0f013a0cee8e6800c851311442e7825f02c61012006c723001a0eda008c095181e01345fe8051013a01a40cf82251806132c603828925f615fc0088c17087e1b4439292908023004460d83f318161a6419d801d000a01340a68025002e0d5c8b4920e8997004460d804d17fa01a404a8c0f013a007400282932606132c05c8f8301be038c59d8c01182604ec2198d7e8997004460d80950a5d0a260088c1b012a303c1448c0725f601345fe819f013a01a402884fb0da21cdc3648f27044a300c60482fd18160cec0088c1b029a424c0128017003a00142828c170b1a30142658225180607c40268bfd033e027401280050d0e14cc29884f509f2304420283fd0b760924189834d06ce30042a3841b182516360268bfd000a053484980111836301c19d822518060bf46058505182e007405c92fb033e0274034805109f61b4439b86c90dce039c012858d0d0e14cc27a84f91822173c202458d800a47ec1ab85cf06261632282c01d004a005c01186991a4a45dc1ab44fb809a2ff41128c0305fa302c19d80111836053404a8c0f004a005c00e8005085e10fc21c80b9182e304434c86ed0b9e132e1ab91690ec90fce1128c03009a3cd219dc01118360894197cc03009a2ff417dc29f25d500461128c03009a2ff40cf8095181e02742c3844100220bf41f98c0a8023025460782251806161c0268bfd01ce007400280110176065497d80b91826301c17e8449088a302c6048c1718220d947ea8746802302546078441044a300c2c3804d17fa067c0348051013a1b3c36887010e4a0042117c0951d6a303a112cc19012a303c60482310b2502560268bfd00a20274197857f012a0bec60185951836306419d8bff00d2) (ReplayFast.packedGroup 6 0x342474189de8bdb27144c481d70bd9187e2d98e728be316b45a689d68bdf178c31345eda1ae0d7a2e3c44b0019170689589d68b2f136c2a981d71091164e1cf9118805700ac72a4591887a39bc193402d805a23e22c6c58d165a179c599458d8bc2178c594453396622ce42ef8b368a63112c80d452f8c0a40a2294c5650ad2097a289c0fb05cd141622589272096038400644fb8bb2174c14c861889cf4b8c80944cb89aa03c42674125809212a476281248883351c673813b173510f614d8226886f06d41aa4433839a3ba2202c5dd25b90cee1a1833b22250fce1988fda87db15141af4379a04215d21b7c397072a29d208fc1070216236200cc0ad0ade3b2c00c811e86cb48f4957904286770dbc1b6923f0d39017602e920a865f2f4c2058bd0860f307467f42fb8032008c090429580923fc2047c0d3011d0a46335869e851f3f3434f428983720a6c1a640f781ee283212dcef924360c9a0e2c0f302cd010602091608117034c020808a80e3146428f8071038a0a2412d83eb09e22bd212dc51f00e20a2412d84a5094e146426d84f1162222cc22f828f05223acc2008f69199a390c083839513ce08545924291962222cc0e782950522100214acb111166073c64e8d83020e11bc7a089e6852302d40558eb908061114012801b193e35d46be816701163a6c1e38760851f2c446f28a68851313c454d41c59d7e01c612d851f00e22c3454b8289115d01c612d84a50a3e01c4147841d0b6a0714547428f8a320fac44a85190a3e2a24144c4db08be3d6a038c25b00e2147c25284db05122a3c2da841c8513147c7c981c58b5e15f42ae8a9280e3146425284db038a117c0388553039e22520e2c1c50a922bfa0e2d1191dd62c1a038c519094a147c26d845f1bca0a3c2db85af00e216d42aa86410afa0a2452d8b231632419c16688a70bfa18e48fc8b85039e3da406b8c4080e3117c14785af0b6e448c209806700e601c42a985c7038a152c2e08529050a17bc38d86d10f1a0844404428f88260a2431e86728513154c0b98e7884b724bc12d84f11269096e28f88f304b61c5c492425b89b6085446684f11cea24d2124c82b03ce358211cc2df0ca908c62fa901e845f1e1411285b50b5e2c52112c785164215c43c28fc083c7009c12b825d05321af20e5c32304890656231862682ff012c802415d8bea1a72096c2bb259503f6163863881bf17e47f940cf8ace2afa056c0250036047a052c10902162302051c0a30212042c46440a391fa041c4d6409f813e23d408389a2813f042408588be813b139c8e040959262041c4f1404d99e632bc09b8bbe805731f41ec8be0803b416465985d280231e745b9400f84a21762006c29f2105001e42b8339067a2142002c4350186102c27c81530dde3c4c39686c307da001c03b4003836a48da000c01d000201340528f7b032900060268001000602541834003800242040028c1118020044607809d17fa2cec6fc8c0300061acc36d86f9076215fc0078742800b02745fe9081087a10ec0064003980237e4601809d17fa420459d813b013e013407280010022303c05d8063000a000c6068e910afe00ac926409f800201340718c13012b00446079081167610d40e54011813a2ff402690810866110421f8307001b306c0088c168003007404e8bfd009a02948408b3b001a000409d8c01060e0f6460680950e02027c035806d180a49e4608409fa1022cec026809d17fa04ec6008307214202ec89f8c17096a3fba04ac04d013a2ff48408b3b000204ec600830707b2303402580a301be301c04a80bb044615fc096809f1832303c12d815d228a306a051d08116760f64606804d014a00340f78029079a0df46074001812a02745fe804d0176420459d804f01460d6400086b30d72033c3568c0103322ad4363803180d205fa000c04d0176420459d8063015a000401840cf86ce3022051c095014600c4056c04d013a2ff40cc8c01060e069c60b9081167645e41f192c3181d00c60188c07013a2ff48409187167500c604a8c0906ca00c4051c06b00d24572018c09d17fa013406f8c01033202ec8408b3b009e4612002d081167600c40024095981602745fe82fd0039001602680bb21022cec006800507b2018c1838094813f013405d833a809b078c607804d013e114c0568c16813f028c605804d013e078c607805d21022cec00280cf17fa069c60b8ea1044a306a067c22f1826078c6079081167612f407e40a3809a078c1188c0e809b08bc6099081167601341ec8c0c809b078c607837d014630141178c1303c6303c02e804d000a08e41df908d0172302c14c80ce8473420459d804f009a4bec6fc8c0304f6078c607844d1822114c60b90c30e1a08bc60984551836188c1588359016e001411c8c0b04921a1c1aa4249809a37e4601827b25f6420459d804f013e078c607844d182201b4368871b0e6e08bc60984551836188c77d826108a6305c05b80a3180a353c2f68c150b7612c425d92ba847301346fc8c0304f64bec8408b3b009e078c607844d1822114c60b90c30e1a08bc60984551836188c15883590e9607ac60040a3845e304c04f81e3181e01346fc8c0304f6420459d92fb009e001403581f122de432c2bf870b0e6a0f64606837d076245141df8c11183602dc2df8623014609242f68359066a)) (q (ReplayFast.packedGroup 6 0x14cc71c47838ba6176414c929c83431e0c0d08be488d711ac7b647a19c7238b42df8dcc8df3427c8bb46c7a39e128c363436586ca48f480f46f394ae2c742d98b328dcb0f1437246e99c9a39741e08e648db3019c0368c2c8a1f143c227838a8daf2bf45928b21163a348c573448b8caa1226245848900511b56533833314390c1e60e8307183e103c68646d3801e11443de418b8316320c03146b584a209d2359c45124b91aa60b1848b02051a9674f90f08c2706d4190816488ef029c05a847485131e843c688d684531fac74f41758906134a0a8c22f1c25043e70a92751b51031e910834e80eb028c413810d109501666eb8c7904c637a202bc34f22d241d2021ccaf00ae488403a90231a62016417c82e10086376413990b5045231746e38da3006605d40f88053018e0dd43d740c781d601a435486e91fee031a021c2f905c201d402180c79e7637ba021c2f905c232bc02b922100ea408c698820d008631740ba81511b8e42cc059813280eb01d4106804281271a7491f869e80eb08340638cf3244201d46ec82291b4642c4480407599e6488403a81f5187e11dc483407598ba32bc063805724420ba46e3807502ea34c493980ff05f101d613180c1195e00cc67980e900ea1b0436b810f1fa20132021c0570086024c04440c7995e33cc6af805724420ba417c86530c9a031c62e80430126083404440c7833204d4074803302ee02fc08786f3018e1b5c360807504c224941ae40c7833603a4379835b1bb20bf41148da28127015c0698d5f195e03445df8141005e03546ec80bb24420ba40498cf3204634c40758171032e043c37986d906b20d6c35c8def1e5a0a246d1409381a603446af8caf16b62efa02bc0571fa2024a02bc0570d6608346578d5f00c6031c5df4063805e03140a0806280af05bc9108caf05d2015c6af8613177e00bc062814100c61ad4783810f01d203ac679892f1a61184e10680c7924e148c65840578df2084c10682f905c24884657809300ae3e6c1168235124e33cc6d18e111bb232c40c1805101d209ec3d781e31a620dd46e3806903e21a948cd803711e9024e17c82e102de488465782e9177e013c01780c719e60134074810f0da61b6435c80630c26024c00a8dd9216a08a46e38da312a21eba063cc7f05f20b8465788f3244201646578d3101d601a4017804f05f20b840fb816f05d2043c36986d5017a031c62e8dd9008608a485a80291b46371c4a8c37521bd1b5665782e9005e05bc69880eb0daa043a493cc5d05f20b84326865302de488465782e912a2249c0c98f9b19e5254662e9221195e0ba40b782f90ca619344938cf3125f14740d94927846a376449281351fa2357a492c0e9018200cc08786d70d8201d41318dc7187e31ec483cda312030bf46f748f59c0201746fe48f3828204cc0d68d5e8b1b038c23a45338b1a14ca474c65f166920664ff881891b3138492048cf919e13ac27289a4919f210c26e883e919b06dc0b448c78216429a457c66d06fa1c6c1df4887835e4aba437c1d71dba47742a64431818610c2432cfbd0d3d215e22883fc90a3053c7a1431986660c62424c29f06a520265b688871202041c4d847eba432396a3d0c78d119d1e76102820f00511e36199833d11d1027e04f8879021a2102218c40b08623ac228ac14f0a291e1649185b312611d4642686870ea11d4e7748aa68ea34134427474b8e964b3c0848107135d1d2e4428829021a213204ac09511611d2632890f0882f0e4c22f84dd0936154c0bb84168e8f329492b8ce48e8732ac6ab813519dd17462e886548e7f267c08388f08e6f0a1c1418d908e6b227443381d3104d1cb65878f3712611c967378227053a49aa391c9ed14251c7e2fa92dc8e3714f484e41fb8ca21934329820103f63dac2cd471788ca118453d45c781c2171a038c52100e106861e58b4482a306840a847138872362a298c0e30a61033e33780ce8e1f1594956470b8cde4a220c5c17124dd022e0c5808a8e0f19b496a470380ce4a5a0d9c1b31dfd1c0606b92d8815f0d2405746ff83ea48d237dc44f24611bde1c291928ddf0d143f546ed888e3da236dc45d04751b460698f728d9f034c3a846c7808e3b8a357c01b004a04cc0538e9a884301141bf842107551ab60da908c8c470a642e7903c805700ac63e83d107920f0c5e9402b8056188c1ee83d517bd188e71e83e3179d00ae0158e3e8bdb1d4c70045978b2e073c0eb88e28b2f335c43245498bda1ab42a489dd0b2e188c4ef46ad8b2e43bc4ef4549938a165c4ef8aed138a15244c48521118e074c2cb89df138a13a47d84693869e37d22cbc9c50d26266c22f8ea7138a15242cb89888d27148c334867f0cfa15240f388491312271446381d30d2613c44d581230212329424d83df046e2d42349c9570bd917062328627118a152a2a4c6930d5a231c291854913ba27144cd848113be17042f686af03a217740ca46af933627142a489dd08c6479a2f6c5ed13c11ab64e2854913ba21242f8c1cf1f610216192808522d117b633085ec8b8315242f889dc8a931a4c2a44505a4a2141407e4549909227142a488c7039e0b342e285528a931ab434985c10a92273a2e0c6710f42008466186230b811ab668489de8d27271427588488ce7199c115914e8c471e842d78cc313ad17b642485ed138a) (q (ReplayFast.packedGroup 6 0x178458c48a7914e0ce44304b0d961a1a6a157c35b055d37b602381929a5f06e434f4cab8a7e3f224f7cd2f1bda2ee46f98d571956062e27c818a82c30b94243813102c2040a4a6c94d13dd2dce3838365014e07845b94e459c52059a716d2af180a407a714c34b255d385604e85a715551aa617286a89bf30b34691c23b08ba0a7431941298c2606d409482f89313084c10389889947009424284ce98fb194c17084ce9313262416f82f8989706f40dc84d0970b0b745c284371d812e1616e903d064d2a0e319836d1a4618e2323c2db0c8d258e45d8c06922719743388df887db0fb482640a1970a148448980a104222c0457b49138b5e0284625848107b60f84274891312c61fe45414c4b8a3e2e125e7c2c718f92e1605085af013a12025bbc12d044d280e069827493f308148fc43ed8f220ce41f64961836e312a050c0a10b6e17f624084ef09d222721e7c3cf178d02864b082110141081606b82748143258410680a08257328c5bb8bcf07ae2f7a050c9f912c217f47c08961041e0814095847d0cde0b0c95b86710622028401285670776133c28f8a029583480c5df83d31c01280e28c8b85094a0e3a050c47d0cde2db405090192176029c86c824d24ee3cf468f418181ae06024fcc5b5090213a44e08f33140517f64b080fd24a217f4163812b0a324adc560851f23f222ec7b480d70a8249ec102820f04ea0c7c23f901913f2136c8268070958304ac290896124a217fc07e82c702560814107825f04ea035c7ce4a8187d6090c0398c5092c3258410a8961025612041f083e709b644641d28b930aba2b0495b866f08fa1be428c92e503f20b9c07d84f7014e22ec8fc823504662efa4b0ce290b6a19744b08e2d0cee0f6c27489111c2a2a024b0cb0112c138b628f812a9c5314840954df998da19da095cdf9042a38a409585b720de26b270ac7f907c212026d8c123000104ae6fc82151b62385495b84db0ce2478c8df91b905ae04aa6d8cdf9042a4adc6d88e2989c637e488c8391238938566fc91190096419c87c85fd084a3da41d4904b04561c2a6fdd293075137e62da8aab0901330e1618cc29bb3440c507412b867204aa6ebc41515613746149823a9b9b49ac7f6860907f92ac6235863889db4b3455884ed1105371e104821700511d8664783d307961d845af4dbb983615f26d8d04d1cea26c244cc823039a074c44c4849836a21226c5d1e900dd360e45d8ee49aff060413a4d798052306c6bac39b0af935562b082289a9f3b2c8e74af78b6a2bda692c5411e7a11243184d238b8e0dca68fc47d09b1345e93685d69a2b14748118f989a1b029c05585409a17047408b80289a0b428c4b04cff8b6e2bea67ac4850ed533be1098ec1244203cc0904ce5839a4442671c56525c9335e19e8a84999b17cc8334cc3a11224ca352c5dd21e104ae330868f0a4e0c0c182868d043e04ac2ee86a48c0f181c8a1844d20510e2e2fa838b02b932fe332812d0c7211b460e49ab8cda40fa1c5c38b135532ce17284ce98b3045c5a3c47d0ed50ace15982c101711a8e33586050d45200e0ac82b486d314f405c409386d2024a207ccb3081e102c2048c58881f37ec2078c5a865f0cbc4018409081e2d1a659cc5d1c1210346fe4c9d9aee4abc0b64c8982364882642d2930755320e0dc84d898fb0d0c81a83658e0e0d9260bc2cb182d312e625816705ca44a2363c71f0a49005600a86c6974700545d14c7b802a42aa235c01508d5122e00a848a8913005424446f9802a1be2049c01501251e7600a879c80af005402b45c7802a171a356c0150d590cee00a833a810b00540424505802a141220ac015082903de00a80f6854f0054153476b802a1daa11cc0150471037e00a80de86cb00541b24715802a1c52616c0151909003600a800c983b0054644424d802a093260dc0151e49306600a9176982f00547c34c15802a347a609c015254d304600a92c0981f005494c4c0d802a4aa2605c01523650ad600a82b49813005491e4c07802a490a602c0152085300e00a923e9803005493f4bff802a487a5fec01521992f8600a8ce285bf005416f4b73802a35e25b6c01522d12d6e00a9172968b00547bb4b3b802a4232164c01505912ce600a902c965b00547c54b2b802a3a82586c0151fe92c1e00a8f9695db00547c64abf802a3b3255ac0151d4502e600a80b880530054014447f802a11fa557c5f504a22aba432c52710c92abe4d5869a952f15ac3e84a9393ba1ef2544d0bf0a2d275687e89d5032929d6260929c94b7097c7b582970d39295e2b2920c87170a5c936838b18f526ae80089ab24c928ee00a85f50c6249a497c85d31fea19240ae464b858649a2287c46f1c950e2e325838b0a1e401a518c1b9051d286626d8b7a942718240e84a0d873217924f6ce4f1c8a13e469e49e18ca2337c2ea490984a2242400749dfa45a035416949dd802a3e7a4ebc60524c11ebe00a87ae939f005410387af0ad6122a4e2c3490c161a724d5c56b250926962fa90669337181489646438a6e134a148c66b05221a6c19885dd062e190c2e14989802a04648ff432f865e2d0a4abc4f507f9254671c8db10b0a38a2497c10b0c89249e9318cf4924b194c17c49078bbe189a480c655064a4a7247ac2cd045d23ce2d98b0e91af0e5459541a183422fcc92d8e588fd7) (ReplayFast.packedGroup 6 0x40240538fcf0ec2017425e84ac8ec30d3c0f386d717c227bc36b83910e460a243b085788daf0d3c5a08289166d13365f3856b004a11fc0f382f50a32323432a8669045e133443184cf1f9e037405480ab04ae186436b908b14363a82431c34f03ce001c6b8882b0e6a42e444c8862899b04cc25f84cd014e11dc7e7874094c311bc2798c6d10e238ba4cbc1330a82347a2edc5410ca2193468f8385077618642ed45cb8cda182457c44898a6e4b742448f9907f6172c16f8fb892d333c457e4839966643a45904833953609a449a48318c9a194c0de8c82905f0fdc2ec46d78ad6176a2c7c5df1be5163667888a489ab24d477291331535133e5e18d65027633da265c931159e2bcc45888d9161d0c264288f050dad0a562a68b04831b20bc419883119ae20e2006c309001a08d47e88372822b404c26a400d842a003207bc0250cde35d2006c0f70612045414a8b7306da0dcc0f0818d1d7e0034319418d831a4882216ce0507b90a5607b8309085a440408ccc6d09e6148c61e4115859a10b414a80f706120be408c8115131233d48808e12852b10b414a42b9857225a214ac2e10c9a0c2414a442d8a4203da1decab907262a2a14ac67f05290ae65918dd916350a56326865318da13cc2678bf51e4a2f0207bc30922020c2407b8a83059a03de14a80f706123cba07bc0f706120eec15c8f4305f10ae607b82950612011c17a82071936163c11d429581ee265c1848bf5052a0be413982e11e4a10b41c287ae852b265c56080f7052a0ec415c82bf14c208541098fb5085a11dc3a2429581ee0ef42c6866f1582085426582951b0d132e07b8ac11e4a361a07bc9971582132c28d83091e820b3495c8207042603dc75982f881ef13cc7968fa301ee1fcc9118eac89972b042658309042a384e11784f318da384a759c2e10c9a194c26744cb8cde2b0418482070426132c75982f8899719bc07b84f309953ace32982e1099d2b0628f899786124404759846f1e6e2b04184820704262f9c1be8eb3132d34de0958d370e812b061848eb308de2b027a1c2e10f5d3cfe25485ec9e6f08541d38d869e6b13cc6368c3c9e5f081c0d04eb3859a3aca796cfa309e61342792c21300b93c6e85f91eb07613ace18483731d663da431c4e059c0a0eb26c3c4f307b92ba65748025080534de2549248800b03ac0024cbd86fa3aba5f6c4f917d9321e6c383cd1b011d1e3a381410276321a64cc94902552eee3a08fdf07bb0f745e083e707b60f845e94b49969234dc8c18bba966f326459b83c707b2388a64cce1b178a0f3470b4c8f877e04aa3d9c7b309ca13bc47f4c8d8aca326a61ec46f19792d066478b41078e30f40008c9902e6323265ec3a71781326e8ba8cf5005125061d8914520b1044e09b80e902262e7247dc8fb128232f264ccc99078e326a785c4ad07c73edc3a043dd97820f8c1ee83d517e50f8e5ec83e31c95393601283ac978339345e083d707b22fda5e0cbef07be39925dec5210a460e9a5bcd25716f12cde5e383c11791286e109837f17cd265e237899690eb2ef45e0487190ea2274230887090a32cdc4968a1b10a22bba77ccf0b1735381e45885b311492f9e16f8ef890eb117c2328874924b2494256413f9b4a04fc6734299874e0eb41bf86bd004a15ac2ec829904ae04849104ba7974e160c2c28e06974f367c2c08daa973f2f9c5cf8581174d3c467358a99159e44ec5874e038ca217525e0ce0322fe2f02785cd9f079a368a75dc9dd0ba939367268e4707ca2f523b7c0490759106e20d876e97cf160c5f34dbd878e36f26cccebb1abd24ae20d892a9b2f365c1e38d989c0b0df43a04dff804a006c0904d4b815202cc0f24d2185ba122a136c26d23c12fd6223858c834308ec21e836c825704ac0d04a0b8b5a16cc4b38b192206282a5ddcd3717e9265e4cb8d2107ca0f5c5dd4d2197860f646ff4ac1958238122f6c5ed1a9634845df4bbd9e162efc1e48bbc9e170f448be4eff873e11ba702cbc31c220f34702449f85ba488424f8efb8ca2159c2b48ef99a160be2775cf1b12d93b964598b11039e24d2771c24312b53b3622f8a989a97352c1e08bba9d7f02dc7974ebb87b235620f6c2f9008e07b24cbce11177e0f7c6fe449f893e1952462c997118a24e2320c397092619042b94eb98cce3d62490c921029e2b9248dc91b11410a7614e869c9d6b0cf485c4643890619b43214eb1865a1cac0e24ea9804e1e72751c23d2541377e2ae92e491cb07344724d758776133e27984ce80df3aa4037411fa2da047c42d4b1f96362c4c6568b1e91073b2c7dc40a39a9e048203ac0750146220a1b4c53f06d1245e66a8bf702823622135c26b1d45239647281d7122d237e46f8f671e9e292a6aac71b1bbd24462ae8d548e3719b438d48d18ac235d236cc0690db1068e0c684a7024503b607688d0815f02cc05740058346001246fc8df1042075c4884ea39ef22302750cdff1c0a0f047084e9f89e63a7a74dc11d168d397e395901c9c9f393c72f83c717f13a4e7138bcd078e387a1d7cf8f00920eba436c397072a21b2251c6551f1e128c92249f5872e0e544fa4c5985ba316491047d18ace1f42746c0a106a13a0e1dd8c7c9cf3337c894489b89d213bc44d4e5d814243ba72ac0a10cf1302680f853d181122d65b788b48b4f2bec2d38b029be7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4e1dd80c684c7160c2c08dac818f08540088bbd011a00440068521042a031c2b38610818f11bc1a7822d018e0aec70b83d71c45031e71382df1c65023600885230022262400883d5102e1154013838919d214840638299011a19fc326866705f247ec30d803b1ba10236106800d1cba2d640138f6b06fa006c22a834f0042185c70c8dcb077647ec30d8fe3011a0a4c70d8c611bba102c13189528533083441340c787aa004406382991d720ab214cc389102e115414c40c7842a00441ea8521004e33a41c3801b001a11542798c6d08e61abc7e88151018e0bd480c4817870a26221eac0110a460f522daca11164a16d44b5448f8936123c24947878ad6078c41743d5a2020f523c1ca090666294a30cc0a9015618621eac0110f060f543c347eb8ad6209a1eac52100420e9c5a4830907a91e1e00887830a4211bc1ea8215074d1e0e8af80108ec314840f6474995564b42379cad122822b3236bc68b12664742239cbbb08e608ea1eac6d712aa0f5472583c91c811ba636b91e3237e25541ea92150672337c70f46d78dae1ba2372c5f30bfe2e1236bc6e51c8e0f2c71f43d587aa0f0c72c461f979a38cc1e68e2689c708bc3f544978e46131c27184968c2f185c30f8abc8a8739745ac854289c72d6427184c68d0715e485486f2898f131c19c89e8845b1c8c4a681210459150e5088b1d05b6150a340c6170c6b1e1c8548b288c3f0e4c1cb8a8c8c2f0e541cb8a768bdb16dc87745b5a2062c722a1ca11219e25aa27dc4b515110ee61dc84fa89ab20cc4b944cf9162297c45544cd8a2e24ac7dd90c4893f385433a4433839e0734528442d913e074c43442df8782387a15dc3cb078a386a0ffc1ff1c0d092670e8bcb07be38da116c5570ae635a41cb89f5066628820ffc5b70b6a228a02ec3c71ab5004610680108057193474140118056004402e82dd19dd0176008802b00ba003472e868518da0d3c6f891c30491063632090e9110101760f68011801a00ac72e81e700ba07fc16e92211d822e1408285db029a02a47e7818d0d0a0044414889f1f5e21a20c6c00d05ba2e140548fcf0576081c0c68591047507fe11681ff05f2249410986530c9a0b8487282de83ff045c1168685005600340f381ff1a92147c21988bb026600420ffc11d022e0414006805d045a1a141a7802b1cba079c10382f508fe147c21981ff085a00446f78fcf046a18d46fa91fb07c20f2c80c8e248867397442a82db093d07fe1a781e7201207fc28c842d0a86281c44f8add14a210cc48c422d801a017401581e7040e084c5f38025094e0be428f82d50c9a024433f849f045a22ec0998b57061303747e7422d801a084c10a8207045a079c1848b56893f3974003883710aa433c4564309804a31fc25c84bd0ec108b67e78235045a18d438591fa80bb00ac006805d05ba48845c28117016620820c6c66f093d01760158207042a084c5f3802500ba3f3c11680dd0c2e063428f83090e922d1a184c6830611063602e8fcf040e084c5f3802b0c2e03741168215031a0be428f874909e20c2672e822f1c2239ac41c418d814e02ac72e82f509520634337864909e212ec90e85330a320fa4184418d804a404c28c899680bb081c1098be7004a11fc015805d031a0be4256864d21c90636109800d03ce0bd40c6801109aa19a4266418d804a003409980b3102e33d436d405d840e084c5f38025042a00340f3805d099e147c5ab80910a320632267c00d042a081c109805d005617b433784ce8bdb0bd40068215040e084c02e847f005617b4267c4f103ce133411784ce8bdb3bec32a405d894e017226ac681099b001c72e8837105222c444f886903a60d82216c86b23861352015c20d00550a661dd84fa83db4404279402ba20200aa090c94d0b521c8a07bc3bf228a0ec405b8d1680af47ac2b285f323a500ae10a8213005613cc07b81ed18da081c14c800d02420b7c01482f9191a03cc216805723fa312a216c42d1a92403c5a4442d899a10b2090c0250ad6048417c92210c9a209c1c28c7c83db07b4329864d0ca20b7416f8c7d070a1e0a07bc2150056084c1038c6d09e603dc0a840c798da13cc91080c70bda001c53045ed96ae1336116892681ef03dc16f8c8c81ef31b4279848501ee0542015c4cd00563f3c11a83f781ba18e20b5c8a509d2225a015c213040e2f9c015851f0a324884006802505ba187c2b588bb02d625241be83dc871f36645c4416b804a187c45d922f0bb63cfc268402b899a081c1098be70ad6009400681e70a3205ac015882714360fe41fb838501220e3c17c86d70c9a22ec4cb438f840e15ac413838507ee0034109847f05ea32341c780a9059e1b6a1c7c34f0bda001c1c74827a402174a1c7c56b071e2cdc1fc84708bdb15ac008894909520e3c2f683f907ee11c2015c56b004a079c09980b3014e02d412b8089105e176478d8471143600ac36b82f509651336006820704262f9c0128215099a0b744138fcf014e2082413c00d040e085410984cd05ba31645f38591004a08ec40b88218a32187a40bc0b3014e0b4a30fc16720e9176e63f8f55065113365f3802503ce133417c851f0122017428c818d16ae3f3c05480a70156095c2ed418d800e0d3c0f3816b031a30ec40b8827104221c430f405d97ce147c048846f05f2009423f813318fe) (ReplayFast.packedGroup 6 0x15d20b5c05702d62d6425083bd1ad20b7a0b5c65d0c7605ac33b41e38a36078a15cc51909e5096e219847303ae24620f1c011061a078c28f8c6c83c7096c0f1851f05710b7e45583e316610ae60068011061a281408c8b5903ce0d3c2798d6d08e622642d4800d02320044186834f05be0ae212dc011061a147c25d41e380e2015c08cc20d042a096c2908011061a31b42408011061a003420e842d0bba078c08c8397091d046658b8b2502323bca12dc41d001a10b412d821507a9096e16e825b016e0c1a1eac41d07aa12042748af709de0d44450416b89de05aa1eac07107aa10b400682dd0bf2397c2e68255047a1774008830d099e084c23f86550cae146436b84d4899f147c1ea418d96ea063444243d5801a0b7421685dd00220f5418681e718da13cc267823716ea12ec459893310d1133e17b8010897731b424044a1950e23c476d8a2a84073ac410181c5935209640e2447390d210cc473441d841a003416e8071085a17fc72f841d2079096605982590e5510b60088071046618ca20ec01100e217cc2b2897921e101c610a807087c72974672892887ab31fc7f043bd91be2c948888a58865f2b2c4ad89fb232228e2183d03d1cbd0a66396835e8493073445b421980e6099a0f6c8fb065e04dc183418d891e22920a8c4a907a904ee071901523da0b4a08cca5906722c92089cb212146296207bc8a5072e2212038c011046e01c2046c65d045e19d2038c011061a01c4290811880e300441868071045e0034046813b069e0a640a880f709b6147c237811309022d62089c61f097a044a07bc2990a3e11bc0f68741094203dc10c8f0a82a30bcc08e8117031a147c254846f025612ec4a490130ada451a09dc08d001a00440f3830d00e208bc16e8249041a084c1de813b07c605440d28c7f096641d409889dc87c70044186800d011a01c41178249083a0ef209dce5d1d8231fc09d43bd8426081c23f851f08de3c2a124c2dd045e04742ed8117031a12a4124813b0a3e27742378c988277079c15685331b1e2fec68c813b05d310b441442499cba147c4ee846f129234da0c6c11d0a3e11bc1f181ec811b003400881e7061a01c41178c6d09e602346c48bf705ba237c2678cd5028205445b1873480e3004411b818d0a4201c20d2c74716f22d92089ce33179a32e467d813710e101c60068011061a063403881a502260924106834f1cba2d640f385430a3211cc25283bd0b661cb2124c2f119c50696089846f03da1d045b5837d0f5d044e28f818c80e3063416e8071041a338c00f407185ba06342468011061a0034174824909b619bc23e92e519c615a42b38e5d1a161ebc00b820d1d8231fc0b1858f0a3e11bc1d58f6f15d201c42c8839511f60c1c19784e3005e06940894591950e28ac8b28a7e8b1f2c8446f8fb115f9138e72e868311be0d7c52c424985ba063428f81ed16d61ebc00d8cf483db11bc1ee418d80220c340068c6d09e630f40c68523011b31b4279808d069e079c0f68249179635b41ea8141196d0636008830d18da13cc61e800d05ba148c17b8207041a084c64681e709e631b472e8ec118fe2dd40ff818d1149133e63684f3187a148c1ea851b178211dc0e29074892f3c4430b8e4688e73974428836f224a0e5409043f99d260fe45e283d31c2d0fe61ef83c5178d0f566ff876e877b359c1ef8b8a8773292c6828afa85330ab472e834f053107b614484c703da125a1c3c723072e131a1b7ca8d164225ac52c82f5855218b215dca11048625aa15cc4f318da38da14ccb5909c507b6084800681ef0ec407b83890771048609089f682a3133c459833910d101765c4805d1ab102361a7800703fe38da008c08d05ba004464489892442176c106801f0ad605442e9851d0df60e140f684d0852702dc728422d890a46920f1ca3912662b4a0a8c011011a322415c80110a46023400882dd041a007c0068c891312085491085db09e631b40a885f70dca0e9c0f190d91f9e11c41ee41e3811a081c16e85910022322463684f32442176c49341518a460e9c23786e9070e40640a8408d802202344c441219456254c063d19115290236106800d0022031c1498021011a048472e8b59069e08b41c880cf0b6a0aec0f18fff05310aee71c85a90532285a149c67f057219347c4422d804e09740068e5d069e148410a82b916b216d411680cf03c60a4c1cb82990b52387a15cc1ed0d0904861068120853325bc594910316610a4e5658ac50bce2b4a116ce211b9e0e5c15d41e3a3ae287a090c01b004a009c35e87eb1d760fe412b9225015248ca063c08d001a031c35e822d041a23440f1839102420dbc14985790b6616a4593896d142a440c5974121929a0484391429385320ae20f1c08d018e004417a822d001a0d3c46886bd041a078c15c82991bed078e29086bd041a078c006834f077a0a4c1cb8e1f1b9616a42d98eeb164d0ef6006836f869e37da17ac0110a42031c468822d001a0b7e39184c7129a0e5c090c121222d0aee5658ee313f50a662c78b1f14a90a4e379919d161108b604680ce818f0a4c063837d042a0044290800d102e009c0468299045a08341a7825d05760b7c15c85ad14162c4a16fc46f0b6616a4548836f1606117c70d42bb9c3e38e43d083bd072e2c24379422d801a08b214cc0c70712004440b808d0ba5)) (q (ReplayFast.packedGroup 6 0x1a040ba41c5822a00440e2820d0609071608a9155013a031c10a8129874e11bc63684f3092d031e29080a3822a004408a80c7042604a410a9221038a19b4051866d0426081c16e89cf02c612220e2c519025304540088115018e081c910821305ba08340e28a9717ce1492063c115002208343368115001a0ae418280c70a6e120c34f81291f3242fc51884d884b3084c05140c7857202741828795042a003412c80c7129e239c51588d714a1031e31a839512a6031c4fb42b9822a0aec10a809d001a455426a82b88577045404e800d0a32085415c84f11d310ae6117836f057229746b48a2a85730ae46b48a99150e23dc43b42b9942e24a418c8aea852b0ccc5084259951a2c74508892315ce09640a791c882eb05d452c425985762c720bacb1d142246444b541198bb2174c30590b2822b083408a41178a32135208ac0710cda0c3408a82dd023214dc2418117136e31fc15c8174822f045416e811900e20c3429b866d04b2176c08b84f302e9096616e807109063ee42b68a9709da084c63f84888407080c6b782fb0389046617b811505ba01c4103821502c2046411b821500e20c340bd8f348233045410a820705ba01c40b0817b0231058612c801f1d820bcc0b3411980e2003408a82dd08fa3ee41198237042614844ee8f6f03ce058408c80e588de039208cc66d015e172c05c4115842a0464038866d061a0a5418282e105e20bcc3d7848509e60452179c48711050a56186809d0232085400682f308660a540eb8b0512d22c3a219c35f09761b52179c4a114cd0a56458858d115504662908071001a085408c8295060a0b84292866d0a6e120c179828f0d3e13640da84fa876b31b427983b50b350a5618682150232027400684730b1d048626184ca82330bdc006809d061a08540388519086616c408e82e10cda107423e81e71ede081c11b82f11f7215bc08a8f8f2026136c08c8b4111cd04662b4866d0232219408c82950b5204822d8c30d013a08540388519001a10cc23e82f11f721554117857488e711cc2d3c4c312621b5476d8b0e88e7239c51c810908e5168e25c828e8b3723fc48689230f6621ca21ecc8116d10a76113843d05390c1e7438630823b28ec183811d0b231924932458f916221dc4558885141a2292276c6a90f5d10ce2768a58824304842e48d690ab22ca2170c66d086610b41708882885b4024216456990d2227c414914b10ed150e7ee8f8f0add14ce73f8f010d3913b6573892306322842271c4f318da2dd226ac4f305e50f8e1f18868899f239c4348a4714722364528447388e6253a261c4c30493428c124835e898712ec08c83e28943128452c44bb86be2dbc199894a88e7239c51584732265128652e8a2b141a28e224fc29708ff17542eb856b07f910ce24384c3085b3cec34f441d82d206d40db869e87c70ccc42a4249849220da04ec20d01390f565aa8c93170e04dc66d409d842a027416f8070877b072403843b98bc640ca193c0710cd618142b2838b1312168c1c2852e813b0c9c038866b1cba18142b2809d0b360e2e61f92b4864f19c404642f38a6e19b43218d2f051d04762fa92690c6248940138e86822f11f4179811702390c162fa866d0e3e0c12183c5f5060b0e2c34d42df9cba07262fa870719561054934409d85ba01c404e81c9040e084c16f8a9717cd0b7e038823106960d242fa863108d60b743638a9713110726038817b0139047608e89dd1f7105ee1199268813b01c40bd809d0392262204ec17b0a4201c495e8213040e003416e817b013a13b4240409d860e0b7c6d9809d16c50b7e16f833106090c1e8de8480860b2a5c5ff42df860a3b741dc417b80e20b740bd82df06620ca491080f30f5e072616e8a9682f70b7416f8331065231fc00681e700e205ec0e48307046e4af419381a51d0a169a193cdb311510c1e16e8331064e095424083d509d907264518e8515f505ee16e82df06620ca41938255047a243c0e48c7f001a079c03888df02f608dc95e8e6d106a259c2d581a482f704140a6817b1169072600681c910ce3a1452741c9801a31fc18381e700e216c41de8237034a07221dec307077a0b741eaca971a150ef68de8b62860f292c742886085bf0034183800d05bd0c1e18383bd121e23941af43bd91be0d7a183c30506be243c39a43059146428c41a42df83923a1432e83b920ba293a0e4c867121e2182038c21500e104660eb81cd123101c6008830d023201c472e82df060a07241069204860b0034008830d023201c472e8b59060a2c2c5038c97041a2592182c20d05be0034008830d023201c472e8b591dba004418680711cba0c144569103106d0c1616f800d00220c3408c80711cba2d641ea42df801a0044186811900e2397453182df041a253a16fcb59192e27ca09ec13d06bd078e277885280e3083403841c99ce2287a038c011061a003408c807101db03b40b5c783067227aa076c0071d0a2d62038c16b00220c341838011061a078c006811902d601c402b80ed1622281c5288afd160a155c330868d05be4952076c3bd07aa1ffc16d866106be1a341ae81d703b20724947827f0ef21dd4366830501da3f6a1eacedd10a90ef65348661166a147452343078a4231b20f1c16b023201c402b865d0902148424f416b80220c34006811900e2078c0b542df8b06) (ReplayFast.packedGroup 6 0x8fc15182648207193c32881028d5312a491c45a5938e16944e044cba14620b224ec4cb13a50eb624e83ac8d0709ac53e46318c621a0c1e983cb17211a0e6be83e5171d1a06802853a8ce719c429091b88caf12d4339464189c221ba31dc30f0a0918de1878635859a2a0a181c6610605173e8c08cc881bf168c4bd85cf08060ff405580b501bd173e28685ce8c63321c5cb45cf8b9e25ec327855f23d213322e7c51920e1144e0fb85128b472b1c2af9005088a1b142bcc5190d6d11e602a806d08721b2a183c6650972168c79c425388f2094c29183070042157c51d852120e10c1e23c85230022094c0fa853b2516006c01e8521060d123e8a2900f0c610c1e2798307015602d406f8fe316910c1e279851d060e4aac1df8b4888f3007c7a443078b9e0c1a129c25302aa007c291852104af40140bf83a906fa3b1429c8ea720c24404119867b0c72136445d813284a7094c0aac1f504ae42d40aa8f4884a718d4008853b008e00f4025801b002e007c12985210a4614742a8853911763a1c955900f02664404119830f23f20d540708b4909b619ec26c8479091e06941ea83f90af20d6c2fbc5f7078a0f7c5c74579a33215e45258a3f21c628ca2bcc5a9144e43ec51a448f87f2229c4368579091e16a443f46358c7218be11991008a7707d4008821c851b17d451d9269101e038c222862f051a49943248b0d02b90a361468b450a761c241a590b28c5f28ec407844524d2038c2fa8e8708fe009c1468b4504ae0d2c11842f386860bcc17c462da0be1944007461f88fa0e741d286f88b4706e42d1461586424212308ca8f06722892307c1af03623ce22fcc8a10672217a2fbcd7307a62e322f8c62f1825176e00b8e4c8b6b44f41fe45b181523ff22d3cc9f172204dc670459b8b52208a2c8c023002e08720bac17503a1163e05691488b1b280c6bf45759242283a2b7c209042e35e22b4c92d021a2b2a2b3c95b021a22da27dc56b02b61e72276c27b1b89138e45b8107106d13560a789bc899f259441b81cf116d132e4f185a513b5130e2d4864089832a6c1cc8ad2897739ac7668b0e8943011c10e4497848625d2245c0b3016a186a244c5f521aa057434d81bd08d5037e06f863088e7056c19642f385e61ad2194cc7f02660b9419444339c4e161c6d744298bea08c465580a306990ef61a182f8876b00940b3438b9fba4a2a1b7c3e9047a1762197c3391de90c9e08e80a0863342bc4e1430d8ff22512182c56b105d0bee0088fd2857b0c7c4f0409f82de027a08eca3b24d217d416382bd05a218c438a83470d3a1c243268b070a763af408e42f984a21d6484d42f384a22424195924f08a2200a178c0dd23f10b86971913c85bb30847ae85dd24bd0aee2f390d2857314dc8ec42998bea49aa14ac343233e454a139cdeb1bde0f345dc4215890e19b48d18fb8842719bc60c420da03204aa103cc1b0915080e302926a8403224c1f58876838b0ec48a285d6831b112c22486a082c309442c88aae824307e480b411b8c16182405c41178486433c88285c28227080452d40c7868a183a051c0a9056e0a5c6bf8275085218da04ec0e308e101c680280a080571bbc859401180e21e54106801100560b7403887d101460274015898905ba00443d792bd2361028e008802b05ba01c43e8853701460cb47cc875d0a364a1a051c07100560b742418fb90a6e00443358c7f02c6028c74d8e9e813b01c404e820d018d03de5598399150d031e01582dd002219ac10185650c0a195430884c113350276008802b05ba01c43e8866b013a003491082370456081c106821504261ebc95e8ec11936121c63f80c703ce3a7c73c859d096a31b427180f70319031e008802b05ba084c1038c9b0aaa083404e821524420034119823703ce045c06381130aea0e4483284db11e60f5c0ff8f5b0f09045e0159221002208cc2fd8632822715dc063cb2112d6229452c82a907a9028e0158213040e0044690856709d900ae0088eb900e2003408b820d0242041404e811300e2004400680c701460c9c4c487d10056136c19790a71402291c4af919115dd028e04e80a3018f00340088071256e0274090811b018d04860898011024205844c482f909e600aa0b0c121013a0834051c00d002201c495b80a2824308340388011013a003495b81608227083404e800d002201c495b81c5042a4af40898121065d09662d98640838b083404e800d02c314840634121872e1a0a089c96b052a044a08ac38b0e1d004603887950242004403881150cda38a4383830b1bad04560088523041a027410a800d00e20484008811502c2146c0e284ce82c30b7400882070a360582124c4831f71071609082dd00e22a5c3d784870cda0274090800d05ba29e41248298824300442918071041a0484008851b038a0ef408a866d042a09620e2c00d013a04840e28215022a079c336841d076a3c7c09682730db50a5614a8a588243083409041c5841a004404e800d05ee085410982330cda146c0e2851f0c7210740f38f7d0769071628f80a282430454008809d001a146c05141158a3e0042063c5a711ce21a45288a6709d617c2051cc6d0242239c4348a392482291a008c1150022028c08a80c705ba08344c48a97003d031e08a8011041a04548aa80c682eb491c30a40c7801a02740e28215018e))) (q (q (ReplayFast.packedGroup 6 0x5bc0628d271fee1fcc6cd40c582de004c6a3801d194e060c6018c491b2a00cc0608076817f367c06d8da106f610e46738049009e0dd41db40898026351c0d880d103d1018e1918f1680b7036c6d08d9f19ce0124027837b08720edc00e8ca701d204fc06886bb25ae369c6cd8b2b06e9013e00e8ca701d2036c6d0837b087204fc068871d0e421ca437083ef0d763f1c96b85bb1b4e349c6cd8b2b221a072c7a383230d2e044a024cce701b636840248da3009e36742068c49221e004c6a380391d49013e6cf80131a8e1b0c0274049880e036c6d080131a8e034420584091892367402286d11e421b3c0b78d2700920324027cfa7173501260cf801d194e03a46cf80131a8e036c6d080490dba1b7c373847902a609dc27c8da703622ce422b8dab04fe0a146ca826f1b2101260cf801d194e04fc5ce40138262004c6d180bf1892018c6ce80d10092101c7b980db1b420df429083da8093004c05f8c490092013c0328b9a809301240098da30a8e033406d8da108760674036801d194e04fc02d86c90de23c9c0b781711a4e04c400980631b3a368c06680db1b42012421d819d00da0074653813f06fa02248b58ce68113034400980bf1892018c6ce80450112098407c8c45204600a41268313064607bc3988d9080b7004c05f8c4900c6367402280d104ee016c6738131018a36ac13f81571b2904c600980bf1892019477c40c586fa3a3c22a866f0b1602e426282390caa04c45b681f705cd016e00980bf1892018c6ce80491b46151c066819d027e03146ca81770dbe1bd40ee81df02de016c39b835c82ef00745d58ca682af004c05f8c4900c6367402282851b2210ac85e40c5803a329c02480131b46151c06680db1b4210ec062846903321cba062c01d194e03a402480131b46151c066819d027e0a940ef86f50dbe1aea031c0130d5e368a009c15700c6367402480db1b4200746538013189210343e986c10dbe05dc1d48d9e8027004c0bb8d9e8027055c00980db1b42012421d819d00da034425e83a919ce1b8402886cd018a3efc5cd417780c6107a0abc06307863672009c01319ce055c6ca827700c636742988dab0516366c0dc874502ee367a0abc0d104fa09fc6cd87051b55004e06d8da1003a329c5d581571736004c62482351b2a09e42138d9104e2094c78f442781a209fc6d5844b08e9055e37086b90a21018e00e8ca7086a339c5d586e10d72055c0318b9a82af10d4673844101b6368406880131892109c791846f08e20b0c22581568883012421a8ce7003a329c07480db1b4210ec0ce806d027e1aac0628e8b173510d67458b9b1b520dfe1f383d31b4a12f46cf40498092369435b8b9b086a02fc1bf44358092369435b8b9b086a3a2c6ce443580920f0a20fcd9d02ef0f146d440499b4e034425a8d9f0c4a012205fc01d194e05dc05f437f80ca312206dc6a906fe36743658b9a817f02fc06d8da4817f03443128da317360f646ce80c31df202fc25a8da11b4e426436086df07530074653813f097a10d21bfc0bf0daa368c20c844086eb2e9c6d441998dbe2eaa05fc41f017d0446033801d194e04fc06880e9034e1aac5ce82770dba31ec35f87d31a8d02fe1d8837f089a43142b2857909ad004e0cc801d194e03a40288177006601b409f80d117561b7436f86e10d7e3c1c37a87d30222101c206848d1b3a00fc1d491f706ea369c05f80128a2300740318ca6888311140688470886b49c4673442f89f214421f8c2350c710f6e203840b0752011462443c39b4a0f6c6d441579b5609fc6ca412788ae02e200ec0d100762e6c00e80f58d96367200ec0d10c4a007436340498d862e6a00ec049003a3ed41be83a9080e0f0c6938435024e008c07380f501e2339c0ab855d22e9055e0cf837d027e0ec41df92191d1e25046d080b7085e369c7e384f90dba1b9c394815707e20c4c12f910c824f00440934435803a01241be915a8787007402480f306fa0ea429180110f9100761e18da5003a036e06d8da2878700746d184a91b3a03441ec803b17350076068851f003a3f8c6a4910e83470f0c6d2401d8a3e03447f184a9009222ec2d884710e2a112c00e8da90d0a16745d380a103b504fe2208d470d522e6c0d18da5027e051421a41a38d522e6c2208d4701a21d840f281ad19ce04dc65381e7001a068a357c3d71b5111062208b9b0d530344312c235217511060e0805f028e11046d284bd00be07040a38da50282329c22080f100221aa488744359f46329a0fdc4f50d8903463578da301a2369406dc3e11b5103463578da301561b946d483e507ae2e6c6ce80db01a203641be84b51b2a31246a383bf097a12c46d386250a8e06746738051086a09f413f82791b3636ac6c89019063e07ea21ac6af1b4610d403380bb0d62465c203840b09ea135c6d041fb84fa09e46cd8d911dee18140fd46e58d5e1b5e6d186d59b3e0f2c6d446cb87be36a2363cb9b1b3e1b0e1e98da88d6f0f9c6d446af81c634ca30cc87b03a6206a2e7c66503a23fe434e43059fd22cea151c51907f909962e78b60810b15842be40818fb6094492789090eb20c14326832b0102114460a8e95010908fe128924f12121d644ae84510c323a546bf41db83b600444ed892921da22aa0edc521158a00444ed8943115502fe361843b00da02fc68086cd03b6) (ReplayFast.packedGroup 6 0x152412b89c30386078c08789c9127a2d3416d8ca1130909a6538804884af043c4e485490ab624f40e181e304860aec2e189cb0bba30420e1c1c3021e272400f8637029726140248ea709b601ec09181e704d602940a5849b04a70f7c65241c3821e46a44e4410f84a609a40e182571386196c13c826f138617d414c86bd1cde25040bd810e84f309a412b89c30cb619d40e18257138616ac14689c684df42b44e342698142095c18c425384ae270c32d82528387095c4e1865b0386094e7a289c08387070c802825284af095c40889c084af095c8c590ee818b18143358b4b0189095e95b91190387070c129ce8d1395070e1c8893d0abe094c46082570386265212bc3910ce20e7c8dc851b1729094e4e586710042271c32c86731ddd070e134836f0385093628d8994848324cc4e54239a5c62a5a042c3bf115e02120f1c01112ee078c024894310a5078e8d48a070902078c8d48a0684670b1c4fc80fc84072df41e28b7e806f00cc01b8b4284031d2c408913483ef047c45c41df9b0235ec1e38b9683bb046c54941d9937a43b448640f5820e2462037c51b00dd036e008807a811341bc03dc0d100f6036c044807b03b203d206dcb4f109902f646780d101b62d3405e40db908e01ec04480f501b6409c42640db81a22d3c03d40d181a20222066c24100f5022603d808904822112044c0db00f6022442592b7108e0334857884c81b70334426807b0112212c05082110519033603d8089109615448d480cc8113077c42691a90112077c426883d169a20ec41f807b108627fc420851d040502260ef884d00f64554187883b107a211c2d6820080f70ab48d4807b108a20fc0ee883d0732036c42583a708c216cc287407b80f6022441d80db1096213c19c82110995022626d883f10861db4705407b83ba20f442780db109602f403d8089105a07dc4238b4d05ea20ea0fbc84f01b6212c0ee883d011220b42f190331a1220ea03dc0bd01b6212c2d68847169a01ea0eec83f1086036c425884f127214ac13c40db909e036c0ee830d054a2114066866911a244042af817f042208cc10486330c7230648f241dd81b620f40ee823904de07dc423423984ae03320eec0db107e20f44268811108a210c11c839308be20543fc81dc8473213401088111089036e42780db2352213206dc2852099033641f884301b6213c11c80cd04a620f206dc83f1086036c41e824d0a3a080c5a7883a84730a2c422828304710a2e2a4828b108219a441f91190cfe15f42b08237091e04ac22c851b107a0e4c0ee87f90a3a2052145c843107e14ac4ff883d0506211488c8f53108d033641f828b0722146c066430d81b60ab6427828b0ea10a0e408884d01b60a0c427423984722112152c81105062132145c4db050a3a9c426428589d2210a141c8430cd2446c41d8339150a09e628d8840847320f42b8823904df2114408884d04de29c441f426f907a210c129c253082e2052129c8430a3a09364ff8840848320444268b4f10222134332867d10222134278807a840311847398201105908e66b4884684071a0c4214201908e08440fbcd69108902260fb85b3011107de23085ef108e08444228395224a15242b282dc83cb16fc2a441df908613a482b41dd842220b20ecd0570a3e46da0e5c57d0ac2371a0d7c13516e106ae1e983df1c75068e1e98cba833f24b448683eb11e1066610088ac830730ec0c1892d121a23c41f58e2a8307060c1f383d11c4d060e1e78bcc821f2e9c087417783ea108a0abc74b1b61054e032803b032504fe0ec83630aa5031630280c7133619ac0624111822212444d64131872201c2088c111026244844e8413184221484464851f133a25140398f6f0222271c22f846f18f1044628f85211192271c4ce881113a201c41c8845f04220c3207cc0710cf103d642580db81b6213495b88470b5e2adc42140db8cca446c068c51f00f701ec41d40cd96f62102062c20314ea295a05fc415197d0226108884480f7210c41f88cf011201ec41e4089907e210c04480be80f7105c03d88148113233c42180890a3621048368a7d109d022641f8843017e022475340bf9c1602f6240884c8113075c41f826b09b601ec291883c80f70e4c5bd8b6680ef009c00d821c80b7276424e4055810609d2027c1af256101260088a6c807330247e4401d83b62d649528df480271aa45cd80f50d522e6c01c80131a8e036c6d0801d194e03446d480491b46111c0278ce71fca312405e83e71b4a12d43768da7080e10ec0d383a902221b7469386e7085d013e6d486a906fe2e6a024cda90d520f945cd40399b3e00e436b86c71d1636743b081a28073004c6a38039035a03440f240398d8e012400e8ca719ce03a406d8da11b3e0dec21c80550026351c036805b0dba1ca435f871307de13d42dd80391b4e13e4693804f02de060c624803300ee030403d86a71b2a09840f7824122a23642027c0131a8e06ac0b380171d3900e66cf80db1b420dec21c8ce70092013c1db805b0dba1ca41f785bb0e2613d437187190d7e1b9c2bf86c70026351c06881b1017e2e8c6c880c5011203246cd80391a4e059c7c888cc80730a0c1ac857f0026351c00e8ca7027e067c18a907d0682312434380391db2141415640c988ae1a6490d40c58026351c0d880d11746364400e8ca701d2)) (q (ReplayFast.packedGroup 6 0x359401ac25b1022237a013c20f02e6060402782a50a32147c1fe852f077e004401c82c50cda009c01a82751b9a1dcc642812a809f004411c4027831605cc01c851f0a32009c15283fd0a5e0b14138804f034205ec1b380e4809f08dc027418b82e6004428f82a5030219b4118901f255e1a7c2378605056a0dc42c6837f0b9a35bc108820f25c63214647418182e6060429083bc8303147c290817304a2275c8bd828b0a320584237818103162a5c3958211038a059c1178b6b1d41062e0b9861305f106060b9851903020944336905f0c5a0cac26b82bd1a3d06061288c4520be0cac172834b026505ce8bd80199cba0062079ce7d1ca900662908018806b11bc163820506c9006610780190a3e19b4008847d057e00d48ab91d9068609a48b192b10a6e086c80f821100fa03cc75e8b5b02e60df42528ca282e72ff425a858e81e719b40b38325004a0dbc5b5820c80fb302c1da832a806b006401a82bf0a3e0d6433680110d0e11f413081130a3208dc108841d15d2321403e8d7f04ea060411580ab017608cc09583dd0976139c1df84b5097a129c2bf80f302e6062c14082ab1bd20f540ff418b9baa35446548d2b175e062c6e941738e221c3437e87331e3a37546a88d2b1ba6067421d8f6281e7370c6da83df174100d600c851f0cda11f419d81130a321074574803500fa12ec237837325c234c470483b702e6317203ec8871eea163201ac2c70b1a353200cc66d08fa0a2c0f3825b003231fc28f83b70e0e00d428c80f3083a2ba4714830b03320b2460e83f716ad00d628c8e451939006612d81e7051619b4008847d0a32346c00c8047192a147c01a8ae9033235740cf8107078500d600c851904b6079c145866d08fa147c57483b71aba1c1c714830b033e0b2460e807d1849006628c825b03ce0a2c336801108fa0064328929f006a0b9428f8ae903323574714819f0266492c612403580220a2c00c851904b6079c68d8c95006a01941dc83c3020e0f8c1a043c389aa25f21dcc28b1052239c46a8b57066603ec79d8d56806b309447390db11a9006623e8fb90a3219b400883b90a3e096c0f3828b15d235740cf82110a8600640908c25202600d21dcd2b70516079c12d851f076f11bc25d8d5e83330a2c0f38e5d0332096c6ae424f802243b44e94027804e15b412783b682e705cc0cf43b78baa215c2ec436386c623c201ac06500b900be01a802f00010ba6175810e84b7096c17443ad8a6e345492c43a98ca632ca1b6c2cb206900e6152866d182a00e43058368809f0db402783728733138c4a341278362049a1c0d0eb021d0dfe0d892b086f7120c73b437581f645d21b7c023002e3b2c60c436390ee267c53f851513ed0d061af88688633004412643118c1e3cc2186ced7093e173a17ac71b25dd0b7630c885a8577012c17d42ad9b2e2e62152c0ab0c1200e2146d1ad07fd0a2e0088310850b004404442838a561a4213cc4eb09ca01220efc5f703bd01be0378d8a84df16ec746403787020eb2017c02f006d09a607091f684af008c754424d8222278a120c1b50c2905764b088cc829749ac11e8e6c821f0574052c0a50296271c31d810e847f12941d3414b829605764e4881104dd0206040823e82970574120851f0092148c460851b1366052c4e186670cfa136c920807a829718744e5814b0a920294087857f049a4a0c040424d9d6a078a120cb4f014905760878279132a052c2a4815d0b920e542aa82dc8297043c0a5827882bb15c430e80a50b4a2d344e1414b902227242b8861d0b66052c4ca846108de0e540ae83a71c9505764d380a4829716cc0ae40a584ae270405288111391028e05189c3029617cc7c0810e8297029472e89c8814b029429180a3138629c40a540a58146270c7d484db132a090412680490726126c0528842849b028c53889c28483028c4e1851d04d2028c4e18fa909b64752051c0a304ae16a44e040a38146272c4c28241195a271a120c9850146272c661810e814709bc087824d138e090433282830a46028c2a4815d8a3e449c02440a38e0e17d40ae8cab01460b242444283849a271c087864b0a92156c4ca82570b92270213cc21113810936126826f9382095e108810e849b09346b48994849b17941cb851f0091090685789c8821f09bc08789c9049a0904898424d84de261412682568483136c12689c70482270c2d68985127a070c08789c909e2012413c89c1200a0e4414183b913950a0e12689c7130a24f45bd89b3080a40ca13cc2410986270a137c10f13920c3c0879101139109360e1824d021e2724137862f200a18e420c85a284df043c4e4826f130a070c126855f0aa2272c84b85d284df043c31b89c8849b09044e189c10b52155c08789c90ae60e5c8d480488483090408789c9038618144cd8565223d09060e1810f1392090412686671452230a126c24d130a095e4e5893d11a6271a120c24d0bba09044c2424d821e2d344e441c38386271c49e8549021e27241378667169a26148f989cb049a1774767869c849b043c4e4826f0a9224f40e189c7049a27045a689850ab2095a126c1c3138e043c4e4826f169a26142a4893d23e6272c89889372352136c2ee90331ea20f5c230824d172909be08789c9138619a488d89850386271c2a485df0ab624f412bcd1d03c6007c1358b6e8387) (q (ReplayFast.packedGroup 6 0x2124631866900021364243816d247622ec6208c6f0a8e0582000c06d00ce1b640d98c1f18e602c40c38185077e00046208025026a05b445d8c6f0a8e1d9a058c06d00ce165417e8c4c81171474001805d010e1b6401d806d00ce01ac62880b7016a05b4011825f1426148c033806d00d6314405b86d9016a05b4011825f0202421455d8c63011617348d2408b80da019c6398c770d1220143df87cd23ea1df2043c03b0006147404380b7016a46b4228835301d2030c04583f50161021e01d80030a3a0174043852301621c0a074c03b000607441a7805d00760744001851d0342201407487f0810f19a401d80030a3a36340e880872092030c842874f0ba2022a061c03b03a2000c02e806900ce30cc61b8c270d121efc19987b0810f000c28e8d8d0a4600ec001851d09ae1b142da80b100760744001805d00d2019c3ee8c2900d2019c2908831070e309a01dc51d00ba01a40338087014e06dc0d886d90a46064c26b8c2b0076106c59f83cd185d021e28e800300ba148c043844f04364a140278540810f19a4036806700d6314436c816d210a09140118655010e150452d85cd0619021e033806d00d6314405b845708a614a463b8c6902fa160463a40038a46147402e8151000619948d691af0b6a094404383210e05000e0a881830a3a017406180030526100478a86b48187017428e81510332021c06141a180ce01ac62a8c530d12313a043c6b504a2493c3818451010d0666034806700d6086c3a682511845054602e80670306000428e806900da01ac62886d90646094463181a102a207ac6208521186a07a463981990ec63b843af41e980d201b4033806b0d1231dc2258c6f0a8e1f9c5f587fa82a30174033806d0db201ac628832318c60564128851d0a8205446398521059230d40c28c5718820d6c3db852b0f71068636c806d00ce01ac79c8ed70bba061462081990ec61d6c73d8770833301b403381350286307c25c8c70830701740c181870db10546033806d00d6314475b854118ee31cc34481511025060e28e805d030602d4227895904a21b4c27d87028307100435a82510e06021e0ac82b280bb147404380110a4201a4035805d20a21eb47a6879a80bb01a4035805d0f55021e0c1818900fe020c043806900da01ac0c5851d235e06620c5d05f04a20b94195834b03b9060e043806900da148428e8c350422060c3e290530f85060e0c58182833309c4694418b80d201b40c587e7206201220c5c06d00ce415483587ce830701a43fa87e921ba1f5a0c0d0310fc904e609c880482a305444024161900a1ee4034806b0636078a0a8d0390f9904e6034806b01d21edc3f8831b0f5903a6034806d00d6414c281904f0f61030e4cc8400816306cc26b8669231a13642da80b50e9d022e2338ae302d901e6084807a8083022c02080790ef2010404580790fda41443f180110116010403c87a70a4243b43c44079802202c4828807900da01a428090530a4e1db427886690fca444c5ed40b18eda136c3cd876309e21f3c08590f321da1f0c29187808117010440087e70eda13c482880488083342402040798eda13c43cb405d9e9a1e5a028c06d00ce3f9c6264041808214743c440418082011600887a68083203428c87e2807f17d4383871f046232ac23f8161060900d63a988fe806740dc3bf4005800a14840f34005851600142908034801f23c451581d3150d00160028521001e357c0198d5b07920f046b081511ab100ce6af80331ab20f5c6b2403386fa02c2007c005001e356c7f180dd1712011c7db8d5907be3592007c0051a920ecc255805c800b14640b9852100820a2c0f38035192a003c61c80051ab600cc6ae803f008a12946ac4045987210341e08d5f117616c41aa81671aae3094308881111e100fe01a828b03ce008c00b802516d62f9c6ac840d0782357c45d85b106aa355c30888110e7e21da019c521008200d40f3828b001e00146ad8519006600945b58e871ab20f046af40338a42010428c803503ce0a2c00780051ab600cc6ac83c11abe106c06e805c80673f745f08e89007e1f82002c52103ce05cc13084bd096a001428c84d6800b33746b181a7192a03a461c80671aba10ec0028fe30176038c86c80dd1aa6355c5ab827d0d5500166ae8cdd1ac6069c64a8051187200cc0028d5f018610c4205827700f21b0436f8b9d008a10dc3a14045867e0cdc5164041a0ca0104022808b09a101168328b6b0a42146423e800f00820114099408b86fa012c1d54045816a22ec362804518fe00d40d6828b000b309464a8d5f1ac630e468d80051ab901162688cbd09a50106007852102e601040dd81b1036e06f41458c25006a32546b08c391a36355c66e81390f1a41f2020c1730a3234348fb847d20ca4a6c5b5800f0a42059c0f485411e7a0a4c229804509ee396c32685d320ea39745ac8041046e060a022d06516d64022020cc25033e23c448c845f1c11003e2908773001e022c020828b008a00d41c74045895202c41be8874801f0a2c29081730ee6079c0078035071e017406b8fe2801f079c3b98b6b1fba1c040228f73084200a405390d907060df40998b5704e61f8400385f904b620ac007826f0b2d05ee21e85a682e714840b9817b0c0a14642cc90290a3e135a0bdc18102e6009c214917b042208bc072c28b03ce) (ReplayFast.packedGroup 6 0x26c5bd895e8137060472e80b90cda126c7d98041003e14740648fa48083002400881811cba15a42b3855b01362dec46a8041121902e600881811cba15244a3898d16f626f48c8897d0083010405c40c985ae156c883809b08f6280205cc66d090626ac28e92dd1916180c0da8613069a427c0b18217040d0026004866d256e04b45c991a901720b3c31c80dd05161b6a05cc7071c5a0da405c81b9188e1a6a048c17b034a18c41f283cb035e2d72018c3d3078a2f5a017c23505e20fc2004c66d00120e7c29083a501220604008847d0e0e01448d490e70a66146495b88af0412303c2bd82150caa136c16a8e5505d600c2004c519223214840c0805103060d94168851f005e18e406e8008805f419c300851f005e3da487c402fa0ca13c4290817d0302419c3008af1207a01441b2851f05a202ec0c1841d22320d641b883730192085c04281cb046e08ac04880e703be2d0401780a1099e23540cf892d048606ac5d6402f9c9e06740c28187005e34f45ec8de31f5a3312017c02f02a1061e6658be519fa35020a8c053078e10fc1bb8bb1175207c40a841859b7236f45d24009a23600246fc41838c9215f20c0c55f0afa2694929897b0bea0a642af866d046232ac9438297069a0e8c12a8c1882fb0d14301901e82f303f46039250815f07e415d84a10959014633691d90a120d0c15c801f015e14fc0b38ee700a105a60088a4c82c325c42e08964800300048cb415180023c320a5c0011df905260008726827f0004366413d96ae0a1209cc145194904be2318f510bba052a04cd2c503b5017633280990cfa13c402e41178cca0bd202ec68700b904060da81b71e7103a61648cbe816311c48fb877681331a1c058405d8116199433e84db00ba012443c886f145d0176045866500ba19f404c80e9020244bc2fd90ff096a25e42ce41018cca2b5c3208a4081d3022c332867d09b6130a04cc08b0cca01740748551013103a604591270b524adc44640c3811622443328adb01622914898864109e22a92058cb4f0115017602e8011137602c45528397125e224202ec05d0162030c02488f710f1030e0618397011624bc074888881f30e5c32240e98b66199426e85c0818701741ac801101a2139412c405d80ba291400889bb0eda136c0588aa5072e341c448405d8162030c02e8a2f072e16cc045885d09ca3ecc46d85231446275451e405d816215c402e808b0cca23141cb876d09b602c42b88fb31206148c187871708de0e9c6fe40c38116199400889a3118a043a058c4f12262022a056d16322ad026e16c811681332b645218aa30c82223a04bc603056e18ca040c54f038218ac150915680670d0c01989d70101022e04b8af50116120204bc895000219a400889bf01161fbc88d8a4915be075c75384f11552042c0a491db1dba04fc82287cb034e09f422d82fe811722542758ade80e301c41be8eaf1831021e79d80fb096501f607d8f9a80e712f470040718d0240f2037cba517ca161c5fd4069821e0b5c174406783ae012202eca9f10222a9c5a68cf1154101460b48167002e01f201dcc6d0aa500ce1a182f304a2426c927807f065606dc08d4013933e232c039894680130824108825d05ee3dbc08280ad0012004c20184db01f20bbc018c549133e232c4de897d1502251a009c2f7015a3d7c004857d0aba08a2005c36703cd002617b84ab0245000600085ed0066000401883590ce2197433a803b067224cc2ee80090afe160c028926b1cde0a2c00940098062000424080330b76002c004809b012e02642f5873d0dbe1bf41118301027a04ba028c0010cba19d46d98583231e01ba01dc0010cba19d401d85af02f900ee000803b0bf90116837811080774adc837803a806301140348001006220444034031802201a4018906f0f4500c60338031000243e4833821100ba02840388ccd1d123a44791817d251a0142037c0110f3d01a60008ac30cba0002033c001102201140348067100e197403787fd02fa157433b8209042e15f426f8213073a1f7a037c00100db1974035c5af0ce9019e0008067211e05f2033c00100d200c440882b9090619bc03582110aba085c37c88d10e1608ac000806d00ce197433a80a10a3a0fec0488c5a80d70004564880a80d30044034806b20de1e3c16d831c80bb43bc0004045800200c432e8045014216bc666817c808b19d4000404192f601ba019ce5d000100c63dc800109d21204000c00100821d5c008879300ce011408380308003011400090370ecd0006008800100ba00cc087405d808a07340348067020e05e2022c001002241bc3bf403b80221ea2001c25120be1f6c286833121ee175a000c00120de0112000c0410006147401d866500021f9c29087cf0c821d8a000c0010006148c290806d00ce01ac828878b0f82099c8208413054217143ef403b8a3a000c01d805d20a21484024405d8006147401d806900da148482a818080771f9c3f88f290ec5008e08580488007000c28e87b68007148482887b4800301b4033806b00ba1474001803b010e314436c80011e7207449238d770482008c08092fd04bd0006045805d010e1b64033806d00d63144001800118c64824356400180da021c033805d000231dc28e8003007631cc34481388003148c045851d0006017404386d9036600ec036806718e6))))) (q (q (q (ReplayFast.packedGroup 6 0x41bc0088d09137626f432e8811136a043c03689a30a4a1da403f80a080db004408782111276009c04588bf0a3e264c274845f0ff204c488e406b902201ac008906f130d01ae32e806b00da204404d865d20d22bfa04dd0ef1cba01b404d86050cd6244c2b292b502e635bc08a831f0d39026e4088b19039219c4117406d8cba19d48378e5d102201b4008809b1e960a8487a89cc81373d2c19c809b1022004403683391cba19c458a824d0aca0b5c181821f0d4a0cba04dc6211de9024e2169258811b0cd429584fd166a0a0c1f4863f0bba0c5c81481e480ff157c2be842521f101668768284807b0b7c0088c6b20ae00f2028c0590d6a0b04107805080b301fc04180518316056c0ac81dc807b39d40884039858600d689b8c1c8067455c016c02d006605cc0284033969e009c1a181c1002226ac8ec8527006631b42a6810f123201248dd90c0806700b40288b4f004e2f3c1088128805b00b45a68285005a19ac302869d0686024c4cd80c7165a435429381c1004e004401c81e1011a00440e0803325ba0d8a019d0d5013600440e092dd24ce00f2016c02d061e009c1b58367038200443368039046226ac34f80a901b2078406980e10a4e00d4019805921d6023204dd0ed12610236126810f24ce267a02cc02700220d9c4d5866d0d3e407c14281db020a02543a5847d02ba44a4195865100fa1fdc0278059133e004c0f6846325650166082810719e223c4491861f03d9013e07a810e806b0a140e08011006a00f656e81e3021e145448c4035802207041b1828500b2013c3a5803d09c200d44fd404f802219b40b9847d009e4a746e680ae80b300441b1866d09b612bc01e8173009e4a7425d8dcd044a01640b0403d8e963aac50e89311dd22bca016c03d005a0824392808d047500b601682bf20760d1436d803d81b200e2016c02722aa076c08e85bb00220d64016808d257e376c04d823b196200f462f821d0a7603040f78dc92212091a04dc1f3187e30c4884896b19e225c2046c2cb007100b608e9155045d00ae0088dfa804f009c1088e5d004e00ac291866d005a02341a191130d3a057475e82e50add02360138209004e00ac0468787090e371a046c02b0f0e009c062855f0cda19c4008865505ce144c4a0851f09e628da015ce5d005a009c046802b0cda00442af811905c23732046c66d0686444c34e808d003e271414a81e1024d0236013866d06861a74889802d0022057475e85091d860b942928c0f2009009e01385231602204432e8675064e33fa013c0270ce2023404d80fd058e494404b9269015a02e493d834715621bfc8b340b98136025c4438178815b0d0c6009157015a303204dc027013602e433888f4817320447c986710022136c3a4866d08fa02ba04dc0270cba19d433880a124d208ba013c81101360d0c013811501e5009e335802d01360d0c20e8811004e226c3388011024613cc1008cd5192216dc95b8574813719ac408869d0c0a03ca043c36d023500b601682b925ba26ac1a3809b0a36021a04dc66d0a3a322c1d681651aaa0922043c66d00220b8422883ff22721acc3028249038a144c92c402d80220ae496e86430a6e345428d91390a260922003c011042200b40048b4f0aa2001c89884db0cca4b5429b80b9010e02fc05e809b0386231c51e409b8136260c4ff897e817f00b45a78211001202fa043c02d169e08440048087017f02fc0644087805a199496a8b4f042200240038537017202f442e885913fe217a016c147010e037c00385350a3600b20a3c00701be14e4245862f0c65037e0038fa90cae43fa043cd25000d00b6003802d0a720216238809d245101be5cf806e80e305444a840078c5e18e418480071d4e18e4104863319d201c446892110aba252416a912f04760c3c2ff84bd042e136c22c856f04262ac407f834f037e070417580110aa6043a038c2170c720824319844b042216c48fc808700e23fb406f9119010a47ea06fc4f11fbd01c62258155188601c2043c6231e35001e04380df010e18e420c8006810f167c04380078c6618e4753859f1a460c3c80281470afa19442aa864f042205dc008867b0bba13c426c817f08da060c00f83070e0a0fe400384c702d621ac0ef81d7030a299419e89f0830b170c4a18496830731fc7958f5f065a0c1c38283f916820a220bfc57d0ac24014327859f1a463a9c33d84d918fe133427886330c720c3c0a382110022136c22c844b0b6222ec839861b051e3c2400f817f030602f40c28b41013622e20c2cb4111b9060e0649045009105fe0ef8b4105ba207440c881e810f3a9c31c82090422348c043855f02fe484c33d8c19004a234411688bb026704cc8c641479e620c4424540879d4e18e4319844b0422051c2d8861b009615ec3328f3900124044043918c828f109431c4139922e051c09c417d935609241908c8a82f703f445d817882c7157c12890711fd90546131843281d31c1c07440e78b5243a2064c01120de260205ec01120de029455680bc817f00440248aad011102e633292b70ade021424380bf014714fc64192ae8137042c87191c7093501060c08e5d03b6060472e809b00820e442be864925aa41bc00880a30a92251c4c6919112fa38a400f88cb082a17146f2409b8012060472e8168808302e43368fb30302126c72e80410a3a) (ReplayFast.packedGroup 6 0x574041866d01e6001405692b702c2198c2ad847b0c8d020e035801120de030407a82db0b76057495b81610ab6002404c866d000a14dc0418d690239020e00880f50a4602fc0b590e080d7084404c92b701ce058202ad2b71cde4994324856d053900e695b820916ed00163aa869a8007000c28f800300c20844002400380d603e4198806100060d2c1a4866d007e02bc1088039001d000e03580f9066201540b191eb02c202642ab800302b615da001c09923d6058432f85570aee1a3407b85dd11d21ef4000865100050156030801100d603e419880af0422003c02a8161010605340af80010136472c08c80d30bce4a8a041c0af065a0b5486882eb018d0156030833100d602bc108800f0a3a03e4030833100d602bc108800f017a0004041814d0482052402a82a10136472c1ae811a8137012404d80d081070184198806b015e084400780f901fa0cb40a880831bd902f61728472801f026400787bb017905460308b6d077620c41054149854e095c64d406b8022148c198806a81f30b0c07c40bd817a012207cc251015e08f41088149013101ae28d800100c2084428f809902a2043c024806b01f1054604c8991017b032476d80bc801f003c1af811a82932a7431940fd858603f2093c127023a3b2408c40fd8c72171c319406181fa0b1c1088359050a13cc636814902de148c0a883a700c2063c0c8818900ca34ea030c2c71bc218d41ac826118ce08dc1158bd51b6e01842764149801a18d407e8c6d09e608440a4812302f233041d38f8506fa109411b826482f300340a48099072e43ac07940fd82f205ec14b823d042202640fa80fd24a2147c2ee8fab11760d5c12888eb015d05ee28f823282f3148493d817b1a9605e20bdd27b0166147c0bd406b80d64b4a04cc06b013101b6035806c82d301ac0b4404f80d6013a009c06b002505de0358398801f01ac007416b80d60f0a0b2c06b04b50076035801c82af01ac0ab416180d6076a0aec06b240d056e03584c082b301ac96d40f780d603da0aac06b097505460358616829301ac3a5409580d602520a3c06b0f4904c603585b8825301ac528412780d629da08ec06b133d046e0358a2a823301ac543411180d623c2086c06b1231040e035898c81eb01ac4be40f380d626ba077c06b12c9037e035897281b301ac58740d380d62a6a068c06b15a5033603589f6818f01ac4f340c580d6239a061c06b126903060358946817f01ac46540bd80d623fa05cc06b159d02be008906f0a9102061a191130d3a149c2ee8080808b01ac4f38045049902b629b800081533e6400040a58a320002031c27500c6064a04cc0990152029449140a9849e0a12052cafd151a148428e8abd13fe0002050cb35013f1474000409b8a5613fc59a40998022274c29189230a3e41fc55e408b8206306a025c55f0ca900de025803705f500c60d281df00620f7c0a081a28063022c01884f9040500c60188be281172f441e28bdc80ff2df427c8bd080d7120400884ef011101a628d800080af082410882170abe4aac02b897b042500f62fa869a804f07cc392400180d2000401e885d004e01fc51e84eb00d613c406480111306042c83b900480d300f4000802700d6001c5228069148228f42d68465120e290a03fcea7004d01a60138fa9004e01ac03484f10a4647c2035c03d000228fc035803d000203241cb885d002224bc4c1403d804e19a488d80268003004401e835901a200f401380a509d600044da8007137601762329044808b17842a44001807a011403f803d004e017404583390cc200443cc835f0d1e3d2c34681d5038e09fc000407f804e01740458339007a3b74022c011019900f601e80690a4201fa01ec099011600f4013866500d2148c290804514f500f604c8069080e47d4290803c813301a42918521004e01fc045805d0cca222c00391311112030c26d91f10b8216b4446407f85ae0ce403f8f2910f2418c763835d06be1e4413d852d0a8a03bc0a4407fa3de0122022c64114d500f60248a7b11120e4c497402780d2009c01e808a804f01a402286870042026456a8069008a1a1c03f8027004202641f68a3e8003110c0004099902201fa01ec07f0a4200f2013c027013601fc4088ae10b5e0262013c07f004e022c746807f21de01fc04d8811199a16dc572409b813602642db807e813701fc013806900422b6c24084df0a422a9204cc09b00ff41bc00889bc80db17742f1809880d71484034c01100fe01a4003806b00da22fc08789b503a60174888808a80db01fc034800700da017448290ed111501b6035808b00da0284481406d80d2004487591a9013d01ae036885d00da236c00890ed130501a60368069147a2c045234069802201a403f80a900d624340e98011137a01b4108835f05de0434553800914dd02a60358011137a2434054907f154d02a60358ae700fe24340368edb066229bc778851f03b635a453f406b80d601fc72e8181127e022a035c06d00d50286794881c80ff0284008810f00fe43b444440a180fe01140368011015202844c140a980da0284875810710b902860e98edb06620ce404580c31e7211948854045802202840228af2814341bc00885ed137901fe485806d11b6240c2329047103901b60088d0900fe009c0458ac900d9026e0138351011501fe0ec828480db)) (q (ReplayFast.packedGroup 6 0x157464240158a3e01c401e866f0022321401e91a10a3e01c433780050c3a15fc2b8839d042204c445d85b11ed211c404e8dc700ae3d2439c835701760374388801506ea04f4115813d050a0a2c1ea83590562238413d827d1b2501c601e866f08fa01c41ce855d0df101c623e8005007a2dac7db82a70ed6468445d80a500c204ca036c9572556016685480ae807b46a401e8eff00d500f6290803d235201ac00280c308b20e441cf821101a61fe406f403da35201b4035839f1dfe0844035802d00220e4402c803d018205dc875405980d600b4008811d00b2044201ec02d02c2197c22c87f9018a419c16685dd007a3c0c346406d86720d6434391a902c23a44035839f0b6222ec1aa8209044e01c4225853108e20374145823a80d705842d4809880c711144ab403186f20472004c10f001200c40318319000a031c03490dd0a3e03ca031c10f017e016c48f80c0806302fc087805b01820e3408e4009806201a402d80c1017e043c0e9800916de0932018c05b0182043c0a6803101ea0474009806b00c608f4820831900130014004406b821e010400083e910f9018e087805b002604740a6887d07d20fac2a4905b0bb100c605f810f03a6016c06080312056031a018c313021e074c0028031049a04741b082a904320c541c6405b80d6018c052811d00060014126810f001e03d4079866d015a1a6c34f85dd066206547ed814d00da152402d860d00ee1eec04c40779e1e02a202dc003000a016a036c0031336000c002824d0d3617740ca805b8422016a031c00300d605cc031406b801e03d400180bf0a3e01a4079866d029e3b8429383f30d3d018e27a852480c313d42a0405f89ea100a02ac4f502d9000628b8000808b057c00040418906000201fc05f027100f62d88962807300140ba4019800a23e2007c0392372000c0878005049a003c23280bf000619b40878005049a37940408102801f148c0078003000a084404c810f007a006408e80af000209342318159082100f6001810f023a05cc28e80f3082e02fa01cc003001e006201bc11d000a093402d8195021d003e0018005049a275c0b0821119e20262001c039049a00f42ee8037001e000c9274037818e00e41268061020603d4087803700020cd428e8edb017d00de19a8b350c7a00da01ec039049a018402081028073084404c8039015e16cc8744039807a031c01f803901ea015401f803d0072011201fc51b007d0156751806c808b03d496380c6808324cc063403f821e00040638e810a5602bc5a98161007e17748d3403f818e498466b80f4807b031c108809904c2051c0b085b30cbe155c2f185ef0b1242e45a98629050e06a4499814a8073047430e821101324b7c2ee9261008900de046865f02c100d62958068806300c4126810f2356147c3368034806300c41308114806b46e42e04031849a03d405780310bba177c02281610cd61a741988c96806309840ae80af049a03d4018810f006a3b7c0b082910a4e46e4776403591d6026423286270b2646aa018c0c7015e440c07a402d800a0082007c02d042202bc00280610206031c33083390062000428c851b001d00c600280c7166a043a016c51d000200140308103021e00268b280c6800b001433680090c720c2c16783690d361a7c1a58c04801300c400492b71cde015400f866d053a020c1718039005a0cb4285803c8063025c00492b708b900267148008805b0d2c0598ed3036e426a004c0090cda0c2a004d2b708d600b401b800904c2084401f91f90c6602ec07080d701ba177413a823d00c600c40b08041015d00c695b86650cfa19fc79c84b5006208fc03b806b0a0e00f2018c6650cfa3ce425a83130d0e18745de81df07f212e404482ad00620bf401a408983360aba031d1f901ae09d411e8f570c66177406e80e104224adc34a800320f60c7c33e867f022e01ac04980770a42018c6a7809a80ef022403b409396d630b2044c1df01123b7c48e40898b3643a2035c16f00d60e9c5a08d4f1ec101ae25384a5168100fe95b8aed204a17c400186a0806f49a451d80e30e2900b61a1802d22ae063455f4009807e11ac00f8f7f1b06002405880ab00d600dc03bc8ef122a238c8fa882480d7001c00f92b7006e01ac48e8a7311d901ae0038011003e4adc1c58077077e001c00886650b2219fc7b081df085a237c2d481a5011100de00386650cfe19f4008801f256e00dc000806b0b22024a035c3bf07620e240be40378cca004427a8036807b059c73b80ff1da100de01b80770b223d841df816716810026008801f256e05840578041001200f48dc816909ba41fc086404181ce026201fc46b01ba30148fb8fc8807b4adc0038040806b33b41e98cea80632edc5d983c51769001600286650cfe08dc95b8005000e1994008867d017a0c1c383803f006a12bc147860f01a200f4243848500d63274862809b00023e140188284807f139c1df40358e0e001406880bd00d6199405180f7059203a4292803f022604b401a40f7800a199405e80110cfa0c1c26c92b7000e154425b80770242164417340d1a352001205ecb4f0009026e0089090810707f414e406ba56e0014332806b0a36026c00892dd01060eb204dc66500220b84146408389ce4512035c551000b00140e480ae800b004495b81610b76156c035906f01ea) (ReplayFast.packedGroup 6 0x44007802d0076003400d807b001600f601e88b9039e042464f403d80220034016807b09c209ac2a9400f80760044006868700f600fc04f86870a56003c01e403f80460a4a01ec02319a2344409a81371b0a3fac5f8403b801a036c275801102460414006809f006f429c0188a84806b008c19c91708063008c19c80c8805f38cc1e283d31c363e9c5e4402d917a009e0248027005a00444d8880921d500b601180c903a600a653e8008804f008c3ec80c8804b00f401283cb004d00965f18bdd09f22dfa011cd0900110086295809e803b008c0874017802e0074010802507be009e0368b80804b390c27c8d3880430f941eb807e803b00741f283d717ad00765f883df1c91005e01e89ed07b2005a00dd10100110066064806705b900565bd809e801341bc008802500b60022009cb7b00d1003e0de8060801b004408740098022003400487d5001a001406386610d161a34198800d00123d940068005018e000c08780350026023c0ab400d801a02fc08781cf05090036087824d1f62000c01b4009817e03040818009000a093448f810e8007147c8d480150132000c2d9803b2352005404c800f001a0162007c099072a0044837811c801b00548d4800300d615942f992ab2342033c1514003a352003c0b98019001a000c00a8379013100668d485210041003e00c91a9001e0a2c008801a801f00548d48019000a18d4072800f00390066008851f002a46a404c846f02aa0e2c00c91a9002a00c404c401b8a3e006a010c01501c900760768692803746a400a809900360e54018401b813244940579117199a0582004c0c70cc2002200cc3951c95005e6a28e6709f2398200ac019046e46a400c828b001a0a14010851f002a0554237801720ca14841d2839d0412006c04a804f09d639945f785ad026e00a40b08d0f01f6377a00dcb5f199e0f9c66940178042147c00a846f2352055400c828b001a0a1426d8017087a006c2a98380803746a400c828b0042147c00a8155050a11bc00b843d09b600342908553009d005e8d480210a3e00540aa846f08fa12fc25c84bd002e2d7c66983d3198d005e63f8285002e2fcc72c83c7094a392a00bc0a5002e0f141e98bd317020e74036895700be450c228802700de058200bcbdf1cae34fc1ef814109f238f46be8e531f3601f40258016803346a414280210a3e00540aa846f1c2232bc00c804d177e05141e980731c1900667e8806523520a14010851f002a05542378043195e38446af8135028633cc7068c7f097212f46988193014a383c7008095009e015c27c83c50e75005600280210a3e46a45c9801520ca44642be90050032194432480b7015602d4247845d23f209b400d8d1f18fe1dec3b282cd0516007200dc2211569005625280210a3e46a400a4019800a021400c4015805a006c1458014803700bc14280a51726001483390f9089622ec00d8f6900c6018401f81a518fe00f200ac1e702ca35946b0801507c20a2c0f381651abd008601080f10956011c6dd4021894e12ac488857c8013031c081802113720022036cbe909f22fc2012c00f0a460044012811d1e660332012c011004a148404f80891e3205a2012c00f03c63ccc0874017804a005c808805f014900ee8378318801f148414281691286003a010c3390205003e04f85230022043c00780c70a560084126811d21fa00448dc403789ba03ca010c00f00420264008810f01e6027c23d852302b2382c24940339a26340c6a2400f813e003c0028521003e00dc1f480770ca2176411e8033010e01b419280810cda194c4fe82d50a460224038800502de11bc0aa803b010632c42a9854b09f234b45c08d35167a0d6c24a80c8811313740b4403b838200ea041c0110cda064c082869f0a4e152c17691b8810300142e9860b0bba01c415089df1d2e148c0c98083020a40141c88155093218ac05c4033801e007c1f486510ba6182433691130a4600cc29f8c1680ef020403b80890a4600ca044c00f010208f40088005011a02248378102811339b483780c0810f03640778e6d0251020601b83e9001e1484038806d02c2004400f8fed0bae02642ee8523010101de01b83e9001e1484038806d002219b400f8005049601dc09d82d31d2e035429180890326021c82c83af050a0a2c2078126810f17742e680868113003c290801f04aa01c4336814d20f2477a043c0830946401203bc5bd0cda003c00f8343010e2d2a01bc077001e1484038806d002219b400f800509fa149c8898503029a0cb416a86510baa177429182eb018209340878103023a04bc01b407780da39bc007852100e2007c00284fd0a4e01dc04480250ad6174c04981cb02c20e6c747846f02aa398472985851b7d024e2ee852100e201b429180828113148c044408da0de0932044c521001e01c427e85270cda007c12a806d0d3617742e68083244e3062041c16100220264040ccd9006d01de336806d000a1fdc34d406d8a4219b4007801f256a14bc1f4809f00e213f4293806d0d460c7c89e406d801e027c00f852f0cda148c036407188f605a2036c60712ad003e8378011001d015e08e8107022100f65fc8bed1705006e8d48015802a147c2374015802a0e9404c83a10036005c01e83911176015c03680a480af19bc23e8449088e462200ac011007a147c3378071002a))) (q (q (ReplayFast.packedGroup 5 0x18c26c400f8006006402784db008e003c0218049004e21bc40d400f809e158c00b400d8032013c26d814d00be0dec0078527015a3b84006400f98fe011c035800f09b1006e02780690032005c1c884db16f6003200cc003009e008c25c84b50a4e011c00b8019013e007c915816f0022136c291846f024a00ac189801b012221c4019854b00cd008e00180170032027c00f922b008e148c76290111fbe10b48c6401f802e07041c8804f09b62dec00180430052012200cc01900be011c056804500a50066001805f002e011c00c85cb003e016402a83a703f627140288fed0abe4184480401f8006011c2ed855f1da90066291800300be005c1d38ec500aa084400f4017802e11bc2918003009e005c2378069004611d406e805b0022136c091806d00de00640068397007244d402b825316a100e680291190071006600180110246013c25a84b903be00641cb8057042e022c2be406f8006013c00b847708de01a4011847501ba016c023814d18fe01641bd8ed51aaa077c26c8c65003101b6001804f002e116426d806d009200642a9406d9432013a006c003009200647d8800c802f006c00b4063809e1c6c0314017809e04ac38d84b1096a35544a4806b002e018e1c283b100c6431200bc017000101ae3e380470642017c02940678d0e246c2d6889c80cb000c1cb8042803708dc00d40638b3212d44cd4061806a0ce44f240399f92112c01c405980be148c94a40238a7a112c7e4400990120ce402c800900f2010a00cc0230031002601181f6800f001c004405f8202002202dc0230622002201cc03900110166011811e80af008c46f405380460a3a027d1310011013633e8008809719a400440478cca0022021c023019100fe011897e807b008c45c403b8046079a01ac023131500be0118986804b008c4c7400f9aaa2522006c02711f9002e0068011001600c401285530a960704295809f001d0096270807a80170094005803b002232d467c807b003604dc11b8bc8804b008c005803b0022009471a81ad00f60ca401a8cb51792051471784bd005e388a012c03d001600ec008800d004200fc0188035013e11ec03d84e118fe0ca401b9115014e06ec1f48d851cc6050425e8153004900fe65a8d6b1c6212e4717814300f500f601181e7001f008c008802d0076003401e807a801700ec006800b18fe0024011801b0d0e43647e5834f0626168414f829b04ee0a4c0dc8b3b1e2a003c334803f097213241d4802320e900fe004804100021bdc1968e032189003e343852b00c2350c6c28cd11bce37046ea8e69032e032c0b88fa101d6014c0f886eb1e2617a409f400b8046) (ReplayFast.packedGroup 3 0x347d840178006005c005800f0216010c76e801c802f000c005800f021600c2005c0010016018400b810f0002002c00d84e11f61005e001810f0002002c00d84e1001e00240eb809f004a043c2958eed0069002e001810f0002007c0eb8035004a1194330800b166a005a00fc00f003e000c13c810f1f6201d200fc00304f2043c0008fb113ca1984050401b800600c44d840199dba043a007c01121d6003c00c8003021e09e402e4019800643ac000800f00860094272810f08ca002c01b801780d211ba007c011000243ac08789e51e5200d2006c4db009900060018047002e003400d8ec5085a003c05680410002)) (q (ReplayFast.packedGroup 2 0x26001800700f6043c0eb88cf005a00ec0918009194a126c1eb85528013000c003807b021e075c000800500120d7a003c10f000e00bc03280030016010c03d84e108be004c01f400b8006010c03d84e11eb6005401e4007800e000614280110006003c0058017003a000c007810b0086075c025800115a2) (q (ReplayFast.packedGroup 1 0x41bc00180070002001403d810f119e002400585231342117c822400b8012043c010800b000e01ec3e5810e8017000c003807b000200144d880310031) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30162 : (runProg 6 (evenMask 217) (s30162,get4 s30162 0) p30162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h61 h64 h69 h76 h82 h84 h91 h94 h100 h107 h110 h112 h116
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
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
  have good : Claims4 f s30162 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4667 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z5564,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u69 69),Z6886,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2859,(R Z7749 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z289,(R Z4864 u76 76),Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5732 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z7048,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),Z5020,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),(R Z5843 u112 112),(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7267,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3505⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5342,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),Z6774,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z7472 u116 116),Z2619,Z2619⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4745 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z928 27),Z5598,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1957,Z6912,Z1957,Z1957⟩,⟨Z2885,Z7775,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4888 u76 76) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5763,Z1182,Z1182⟩,⟨(R u110 Z2167 110),Z7078,(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z488 u76 76),Z5044,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1485,Z5860,Z1485,Z1485⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7300,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3647⟩,⟨⟨(R u7 Z719 7),Z5372,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z6813,Z1756,Z1756⟩,⟨(R Z2664 u116 116),(R Z7591 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4791 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,Z5627,Z1030,Z1030⟩,⟨(R u7 Z1996 7),Z6940,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z7801 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4945 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z5779,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2226 107),Z7148,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3375⟩,⟨⟨Z557,Z5203,Z557,Z557⟩,⟨Z1577,Z6716,Z1577,Z1577⟩,⟨(R Z2451 u112 112),(R Z7381 u116 116),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3823⟩,⟨⟨Z758,(R Z5397 u112 112),Z758,Z758⟩,⟨(R u36 Z1819 36),(R Z6844 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7624,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4515⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4832 u76 76),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1076,Z5647,Z1076,Z1076⟩,⟨(R u36 Z2042 36),Z7001,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7835 u116 116),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4986,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),Z5823,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z7197,Z2255,Z2255⟩,Z3427⟩,⟨⟨Z637,(R Z5292 u112 112),Z637,Z637⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6744,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z7449 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4018 u76 76)⟩,⟨⟨Z798,Z5414,Z798,Z798⟩,⟨(R u36 Z1835 36),Z6865,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2827,Z7708,Z2827,Z2827⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 (R u82 Z894 82) 84),(R Z5571 u112 112),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1925,(R Z6891 u28 28),Z1925,Z1925⟩,⟨Z2865,(R Z7754 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4876 u76 76) u112 112),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1148 7),(R Z5737 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z7058 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3231⟩,⟨⟨Z453,Z5032,Z453,Z453⟩,⟨(R u84 Z1431 84),(R Z5847 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u110 Z2326 110),Z7275,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3522⟩,⟨⟨(R u110 Z687 110),Z5348,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u65 Z1701 65),(R Z6783 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u179 179),(R Z7484 u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4115⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4749 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 (R u82 Z997 82) 84),Z5604,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u110 Z1965 110),Z6924,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7781,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4895 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,Z5767,Z1197,Z1197⟩,⟨Z2177,Z7113,Z2177,Z2177⟩,Z3321⟩,⟨⟨(R Z492 u76 76),Z5049,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5864,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2403,Z7337,Z2403,Z2403⟩,Z3663⟩,⟨⟨(R u7 Z725 7),Z5377,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u100 100),Z6818,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u36 Z2669 36),(R (R Z7595 u28 28) u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4311⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4795 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,Z5631,Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z6961 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z7809,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4949,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,Z5783,Z1224,Z1224⟩,⟨(R u107 Z2233 107),Z7154,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3384⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5222,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1594,Z6726,Z1594,Z1594⟩,⟨Z2472,Z7416,Z2472,Z2472⟩,Z3866⟩,⟨⟨Z768,(R Z5401 u112 112),Z768,Z768⟩,⟨(R u36 Z1823 36),Z6851,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2745 u61 61) u181 181),(R (R Z7650 u28 28) u116 116),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩,Z4546⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4836 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),Z5652,(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z2054,Z7016,Z2054,Z2054⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7847,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4990,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z5827,Z1288,Z1288⟩,⟨(R u36 Z2259 36),Z7220,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3445⟩,⟨⟨(R Z649 u69 69),Z5300,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1640,Z6751,Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z7454,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z808 u112 112),Z5511,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1871,Z6869,Z1871,Z1871⟩,⟨Z2839,(R Z7725 u116 116),Z2839,Z2839⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 (R u82 Z903 82) 84),Z5575,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6895,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2872,(R (R Z7761 u28 28) u116 116),Z2872,Z2872⟩⟩,⟨⟨(R Z298 u69 69),(R Z4880 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1163 71),Z5744,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z7064,Z2151,Z2151⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z462,(R Z5036 u112 112),Z462,Z462⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5852 u112 112),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2334,Z7284,Z2334,Z2334⟩,Z3547⟩,⟨⟨(R u110 Z696 110),Z5363,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1712,Z6788,Z1712,Z1712⟩,⟨Z2656,(R Z7568 u28 28),Z2656,Z2656⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4776 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),(R Z5610 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1981 7),Z6928,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7788,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4901 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),(R Z5771 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2217 107),(R Z7133 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3328⟩,⟨⟨(R u107 Z532 107),Z5054,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1553,Z5868,Z1553,Z1553⟩,⟨(R Z2426 u43 43),(R Z7357 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3696⟩,⟨⟨(R u71 Z740 71),Z5381,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u100 100),(R Z6827 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2677,Z7604,Z2677,Z2677⟩,Z4419⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4813 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R Z5636 u112 112),Z1058,Z1058⟩,⟨(R u71 Z2019 71),Z6976,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7817 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4972 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,Z5787,Z1228,Z1228⟩,⟨(R u107 Z2237 107),Z7164,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3390⟩,⟨⟨Z620,Z5246,Z620,Z620⟩,⟨(R Z1602 u91 91),Z6733,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2479 u64 64) u176 176),Z7429,(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,(R Z3974 u76 76)⟩,⟨⟨Z772,Z5405,Z772,Z772⟩,⟨(R u36 Z1827 36),Z6857,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2764,Z7668,Z2764,Z2764⟩,(R Z4561 u112 112)⟩⟩,⟨⟨⟨Z262,(R (R Z4852 u76 76) u112 112),Z262,Z262⟩,⟨(R u82 Z1108 82),Z5712,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7023,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3071⟩,⟨⟨(R u65 Z415 65),Z5010,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u82 Z1316 82),Z5834,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u107 Z2271 107),(R Z7249 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3469⟩,⟨⟨Z653,Z5310,Z653,Z653⟩,⟨(R (R Z1656 u94 94) u128 128),Z6757,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2560,(R Z7459 u116 116),Z2560,Z2560⟩,(R Z4035 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5517,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z6875,Z1895,Z1895⟩,⟨Z2851,(R Z7737 u28 28),Z2851,Z2851⟩,Z4647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4740 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z907 82),Z5580,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1951,(R Z6899 u116 116),Z1951,Z1951⟩,⟨Z2876,Z7770,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4884 u76 76) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z5750,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7074,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3257⟩,⟨⟨Z483,(R Z5040 u112 112),Z483,Z483⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5856,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7292 u116 116),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3611⟩,⟨⟨(R u7 Z710 7),Z5368,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z6807,Z1729,Z1729⟩,⟨(R Z2660 u116 116),Z7581,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4281⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4783 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),Z5615,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1990 7),(R Z6936 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7796 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4939,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1213 84),Z5775,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2222 107),(R Z7143 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3355⟩,⟨⟨Z550,Z5198,Z550,Z550⟩,⟨(R u27 Z1560 27),Z5872,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u107 Z2440 107),Z7372,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3757⟩,⟨⟨(R u71 Z748 71),Z5393,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1802 107),(R Z6839 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2688 u20 20),(R Z7610 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4827 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u69 69),Z5641,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2030,(R Z6993 u28 28),Z2030,Z2030⟩,⟨(R u57 Z3019 57),(R Z7825 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4981,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R Z5819 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2241 107),(R Z7172 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3417⟩,⟨⟨Z628,Z5273,Z628,Z628⟩,⟨Z1606,Z6739,Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R Z7445 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4006 u76 76)⟩,⟨⟨Z778,Z5409,Z778,Z778⟩,⟨(R u36 Z1831 36),(R Z6861 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7692 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4570⟩⟩,⟨⟨⟨Z270,(R Z4860 u76 76),Z270,Z270⟩,⟨(R u7 Z1132 7),Z5716,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z7029 u116 116),Z2083,Z2083⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z424 65),Z5016,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5839 u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2310,Z7260,Z2310,Z2310⟩,Z3498⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5334,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u1 Z1666 1),(R Z6762 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),Z7465,(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178)⟩,(R Z4043 u76 76)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5547,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1909,(R Z6881 u116 116),Z1909,Z1909⟩,⟨Z2855,(R Z7741 u28 28),Z2855,Z2855⟩,(R Z4655 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4670 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5566 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u69 69),Z6888,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2860,(R Z7750 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z290,(R Z4865 u76 76),Z290,Z290⟩,⟨(R u7 Z1143 7),(R Z5733 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7049,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨Z436,(R Z5029 u112 112),Z436,Z436⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),(R Z5844 u112 112),(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7270 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨Z680,Z5344,Z680,Z680⟩,⟨(R u65 Z1695 65),(R Z6777 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z7474,Z2620,Z2620⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4746 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z5600,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u110 Z1959 110),Z6920,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2888,Z7777,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),(R Z4891 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,Z5764,Z1184,Z1184⟩,⟨Z2171,Z7079,Z2171,Z2171⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z489 u76 76),Z5045,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1487,Z5861,Z1487,Z1487⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7303,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3649⟩,⟨⟨(R u7 Z720 7),Z5374,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z6814,Z1757,Z1757⟩,⟨Z2665,(R Z7592 u28 28),Z2665,Z2665⟩,Z4303⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4792 u76 76) u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1032,Z5628,Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z6942,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7803,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4946,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),Z5780,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2228 107),Z7149,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3376⟩,⟨⟨Z559,Z5204,Z559,Z559⟩,⟨Z1583,Z6723,Z1583,Z1583⟩,⟨Z2459,Z7389,Z2459,Z2459⟩,Z3824⟩,⟨⟨Z761,(R Z5398 u112 112),Z761,Z761⟩,⟨(R u36 Z1820 36),(R (R Z6846 u28 28) u116 116),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7625 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4523⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4833 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,Z5648,Z1079,Z1079⟩,⟨Z2044,Z7003,Z2044,Z2044⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7843,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4987,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),Z5824,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2256 36),Z7198,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3428⟩,⟨⟨Z644,(R Z5293 u112 112),Z644,Z644⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6745,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z7450 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4019 u76 76)⟩,⟨⟨(R Z805 u76 76),Z5415,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z1836 36),Z6866,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2830,(R Z7710 u116 116),Z2830,Z2830⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z899 82),Z5572,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1928,Z6892,Z1928,Z1928⟩,⟨Z2866,(R (R Z7757 u28 28) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R Z295 u69 69),(R Z4877 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1149 7),Z5739,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z7059,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z456,Z5033,Z456,Z456⟩,⟨Z1433,(R Z5848 u112 112),Z1433,Z1433⟩,⟨(R u110 Z2328 110),(R Z7276 u116 116),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3524⟩,⟨⟨Z689,Z5349,Z689,Z689⟩,⟨(R u65 Z1703 65),Z6784,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z7486 u116 116),Z2651,Z2651⟩,Z4215⟩⟩,⟨⟨⟨Z35,(R Z4750 u76 76),Z35,Z35⟩,⟨(R u84 (R u82 Z998 82) 84),Z5606,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u110 Z1968 110),Z6925,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7783,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4896 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R Z5768 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u110 Z2180 110),(R Z7128 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3322⟩,⟨⟨Z493,Z5051,Z493,Z493⟩,⟨(R (R Z1497 u94 94) u125 125),Z5865,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2404,Z7338,Z2404,Z2404⟩,Z3666⟩,⟨⟨(R u71 Z733 71),Z5378,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1761 u100 100),Z6822,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2671,(R Z7596 u28 28),Z2671,Z2671⟩,Z4383⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4796 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1051,(R Z5632 u112 112),Z1051,Z1051⟩,⟨(R u71 Z2013 71),Z6964,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R Z7810 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4950,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),Z5784,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2234 107),(R Z7156 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3385⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5233,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1595,Z6727,Z1595,Z1595⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7418,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3868⟩,⟨⟨Z769,(R Z5402 u112 112),Z769,Z769⟩,⟨(R u36 Z1824 36),Z6852,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2757,Z7652,Z2757,Z2757⟩,Z4550⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4837 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),Z5709,(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z2059,Z7017,Z2059,Z2059⟩,(R u121 Z3055 121)⟩,⟨⟨(R u1 Z392 1),Z5006,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),Z5830,(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2260 36),Z7241,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3446⟩,⟨⟨(R Z650 u69 69),Z5301,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1649,Z6753,Z1649,Z1649⟩,⟨(R u121 Z2550 121),Z7456,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4030 u76 76)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5514 u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1879,Z6870,Z1879,Z1879⟩,⟨Z2848,(R Z7734 u28 28),Z2848,Z2848⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z5576,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6896,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2873,(R (R Z7764 u28 28) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z302 7),(R Z4881 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),Z5746,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7071,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3254⟩,⟨⟨Z464,(R Z5037 u112 112),Z464,Z464⟩,⟨Z1447,Z5853,Z1447,Z1447⟩,⟨Z2336,(R Z7285 u116 116),Z2336,Z2336⟩,Z3548⟩,⟨⟨(R Z699 u94 94),Z5365,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1723 36),Z6789,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2657,Z7569,Z2657,Z2657⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4777 u76 76) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z5611,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u7 Z1984 7),Z6929,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7789 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4903 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),(R Z5772 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2219 107),Z7138,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3351⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5055,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u27 Z1554 27),Z5869,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2427 u43 43),(R Z7358 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3750⟩,⟨⟨(R u71 Z742 71),(R Z5390 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z6831,Z1765,Z1765⟩,⟨(R u36 Z2678 36),Z7605,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4819 u76 76) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R Z5637 u112 112),Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z6979,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z7818,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4975,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,Z5788,Z1232,Z1232⟩,⟨(R u107 Z2238 107),(R Z7165 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3412⟩,⟨⟨Z621,Z5266,Z621,Z621⟩,⟨Z1603,Z6735,Z1603,Z1603⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7434 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z3986 u76 76)⟩,⟨⟨Z774,Z5406,Z774,Z774⟩,⟨(R u36 Z1828 36),Z6858,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7673,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨Z267,(R Z4853 u76 76),Z267,Z267⟩,⟨(R u82 Z1114 82),Z5713,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2080 u112 112),Z7024,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z418 65),Z5011,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z5835,Z1317,Z1317⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z7252 u28 28),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3470⟩,⟨⟨Z654,Z5312,Z654,Z654⟩,⟨(R (R Z1658 u94 94) u128 128),Z6759,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7461,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5519,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1897,(R Z6876 u116 116),Z1897,Z1897⟩,⟨Z2852,(R Z7738 u28 28),Z2852,Z2852⟩,(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4741 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z910 82),Z5582,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u110 Z1952 110),Z6900,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2877,Z7771,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4885 u76 76) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),Z5752,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7075,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z485,(R Z5041 u112 112),Z485,Z485⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5857,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7297 u28 28),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3613⟩,⟨⟨(R u7 Z713 7),Z5369,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R Z6808 u28 28),Z1744,Z1744⟩,⟨(R Z2661 u116 116),(R Z7588 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4786 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5616,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6937,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7797,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4941,Z334,Z334⟩,⟨(R u84 Z1215 84),Z5776,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2223 107),Z7145,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3357⟩,⟨⟨Z551,Z5200,Z551,Z551⟩,⟨Z1563,Z6713,Z1563,Z1563⟩,⟨Z2443,Z7373,Z2443,Z2443⟩,Z3795⟩,⟨⟨(R u71 Z749 71),Z5394,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1805 107),(R Z6840 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2719,Z7613,Z2719,Z2719⟩,Z4450⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4828 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u69 69),Z5642,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u36 Z2035 36),(R Z6995 u28 28),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3020 57),Z7827,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4983,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5820 u112 112),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2242,Z7191,Z2242,Z2242⟩,Z3422⟩,⟨⟨Z631,Z5275,Z631,Z631⟩,⟨Z1614,Z6740,Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R Z7446 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4007 u76 76)⟩,⟨⟨Z779,Z5410,Z779,Z779⟩,⟨(R u36 Z1832 36),Z6862,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2771 u125 125),(R (R Z7695 u28 28) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4571⟩⟩,⟨⟨⟨Z272,(R (R Z4861 u76 76) u112 112),Z272,Z272⟩,⟨(R u7 Z1135 7),(R Z5725 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z7042,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3107⟩,⟨⟨(R u65 Z427 65),Z5017,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1352 27),(R Z5840 u112 112),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2313,(R Z7263 u116 116),Z2313,Z2313⟩,Z3500⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5336,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),Z6764,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u82 Z2596 82),(R Z7466 u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5549,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,(R Z6883 u116 116),Z1914,Z1914⟩,⟨Z2856,(R Z7742 u28 28),Z2856,Z2856⟩,(R Z4659 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4671 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 (R u82 Z891 82) 84),(R Z5568 u112 112),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨(R Z1923 u69 69),Z6889,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2862,(R (R Z7752 u28 28) u116 116),Z2862,Z2862⟩⟩,⟨⟨Z292,(R Z4866 u76 76),Z292,Z292⟩,⟨(R u7 Z1145 7),(R Z5734 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7050,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨Z440,Z5030,Z440,Z440⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),(R Z5845 u112 112),(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R u110 Z2323 110),Z7273,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3517⟩,⟨⟨(R u110 Z682 110),(R Z5345 u112 112),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u65 Z1698 65),Z6780,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7480,Z2623,Z2623⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4747 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z5602,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u110 Z1961 110),(R Z6922 u28 28),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2897,Z7778,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z319 71),(R Z4892 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1191,Z5765,Z1191,Z1191⟩,⟨(R u110 Z2173 110),(R Z7080 u116 116),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3317⟩,⟨⟨(R Z490 u76 76),Z5046,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1490,Z5862,Z1490,Z1490⟩,⟨(R (R u110 Z2396 110) u112 112),(R Z7305 u116 116),(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3651⟩,⟨⟨(R u7 Z722 7),(R Z5375 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z6816 u116 116),Z1758,Z1758⟩,⟨Z2667,(R Z7593 u28 28),Z2667,Z2667⟩,Z4305⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4793 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z5629,Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z6943,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z7806 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4947,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,Z5781,Z1222,Z1222⟩,⟨(R u107 Z2230 107),(R Z7150 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3378⟩,⟨⟨Z561,Z5205,Z561,Z561⟩,⟨Z1588,Z6724,Z1588,Z1588⟩,⟨Z2461,(R Z7390 u116 116),Z2461,Z2461⟩,Z3825⟩,⟨⟨Z762,(R Z5399 u112 112),Z762,Z762⟩,⟨(R u36 Z1821 36),Z6848,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7636,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4527 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4834 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),Z5649,(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u36 Z2047 36),Z7009,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3045 121),(R Z7844 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z386,Z4988,Z386,Z386⟩,⟨(R u121 Z1280 121),Z5825,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2257 36),(R Z7200 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3441⟩,⟨⟨(R Z646 u69 69),(R Z5296 u112 112),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1637,(R Z6746 u116 116),Z1637,Z1637⟩,⟨(R u121 Z2544 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5416,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u36 Z1837 36),(R Z6867 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2834,Z7713,Z2834,Z2834⟩,Z4587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4695,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 (R u82 Z901 82) 84),Z5573,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1931,Z6893,Z1931,Z1931⟩,⟨Z2868,(R Z7759 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z296 u69 69),(R Z4878 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1158 71),Z5741,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z7060,Z2136,Z2136⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z459,Z5034,Z459,Z459⟩,⟨(R u84 Z1435 84),(R Z5849 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u110 Z2330 110),Z7278,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3545⟩,⟨⟨(R u110 Z691 110),Z5350,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u65 Z1704 65),Z6785,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z7487,Z2652,Z2652⟩,Z4249⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4768 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 (R u82 Z999 82) 84),Z5607,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R Z1973 u118 118),Z6926,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7785 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4899 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R Z5769 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2186 u122 122),(R Z7130 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3323⟩,⟨⟨(R u27 Z499 27),Z5052,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5866,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2409,Z7348,Z2409,Z2409⟩,Z3670⟩,⟨⟨(R u71 Z736 71),Z5379,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u100 100),Z6823,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2672 36),Z7598,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4391⟩⟩,⟨⟨⟨Z88,(R Z4797 u76 76),Z88,Z88⟩,⟨Z1054,(R Z5634 u112 112),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z6965,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R Z7813 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4951,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),Z5785,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2235 107),Z7158,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3386⟩,⟨⟨Z599,Z5234,Z599,Z599⟩,⟨(R Z1600 u91 91),Z6731,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7421 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z3895 u76 76)⟩,⟨⟨Z770,Z5403,Z770,Z770⟩,⟨(R u36 Z1825 36),(R Z6854 u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2758,(R Z7658 u116 116),Z2758,Z2758⟩,Z4551⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4849 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1103 82),(R Z5710 u112 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2072,(R Z7020 u116 116),Z2072,Z2072⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u1 Z398 1),Z5007,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5832,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2261,(R Z7246 u116 116),Z2261,Z2261⟩,Z3447⟩,⟨⟨(R Z651 u69 69),Z5304,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6754 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z7457,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4031 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5515,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1893,(R Z6872 u116 116),Z1893,Z1893⟩,⟨Z2849,(R Z7735 u28 28),Z2849,Z2849⟩,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4735 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 (R u82 Z905 82) 84),Z5578,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6897,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2874,(R (R Z7768 u28 28) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z306 7),(R Z4882 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5748,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7072 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3255⟩,⟨⟨Z472,(R Z5038 u112 112),Z472,Z472⟩,⟨Z1461,Z5854,Z1461,Z1461⟩,⟨Z2339,(R Z7288 u116 116),Z2339,Z2339⟩,Z3550⟩,⟨⟨Z705,(R Z5366 u112 112),Z705,Z705⟩,⟨(R u36 Z1724 36),Z6790,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2658,(R Z7578 u28 28),Z2658,Z2658⟩,Z4270⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4778 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z5612,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u7 Z1986 7),(R Z6930 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7791,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z331 71),Z4931,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z5773 u112 112),Z1210,Z1210⟩,⟨(R u107 Z2220 107),Z7140,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3352⟩,⟨⟨Z547,Z5056,Z547,Z547⟩,⟨Z1557,Z5870,Z1557,Z1557⟩,⟨(R u107 Z2438 107),Z7365,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3754⟩,⟨⟨(R u71 Z745 71),Z5391,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1771 36),Z6832,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2680 36),Z7607,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4824 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,Z5639,Z1067,Z1067⟩,⟨(R u71 Z2022 71),Z6981,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7823,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4977,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5817 u112 112),Z1235,Z1235⟩,⟨(R u107 Z2239 107),(R Z7168 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3413⟩,⟨⟨Z623,Z5271,Z623,Z623⟩,⟨(R Z1604 u91 91),Z6737,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2507,Z7437,Z2507,Z2507⟩,(R Z3998 u76 76)⟩,⟨⟨Z775,Z5407,Z775,Z775⟩,⟨(R u36 Z1829 36),Z6859,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7679,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4563 u112 112)⟩⟩,⟨⟨⟨Z268,(R Z4856 u76 76),Z268,Z268⟩,⟨(R (R Z1126 u94 94) u118 118),Z5714,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7025 u116 116),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z421 65),Z5013,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u82 Z1322 82),Z5837,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2295,(R Z7253 u28 28),Z2295,Z2295⟩,Z3471⟩,⟨⟨Z657,Z5327,Z657,Z657⟩,⟨Z1659,Z6760,Z1659,Z1659⟩,⟨(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),Z7463,(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178)⟩,(R Z4041 u76 76)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5532,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1900,Z6878,Z1900,Z1900⟩,⟨Z2853,(R (R Z7739 u28 28) u116 116),Z2853,Z2853⟩,(R Z4651 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4743 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z915 82),Z5584,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1954,Z6909,Z1954,Z1954⟩,⟨Z2878,Z7772,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4886 u76 76) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5761 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,Z7076,Z2164,Z2164⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z486,Z5042,Z486,Z486⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5858,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7298,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3644⟩,⟨⟨(R u7 Z714 7),Z5370,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z6810,Z1746,Z1746⟩,⟨(R Z2662 u116 116),(R Z7589 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4788 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1023,(R Z5625 u112 112),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6938,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7798,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4942,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,Z5777,Z1217,Z1217⟩,⟨(R u107 Z2224 107),Z7146,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3372⟩,⟨⟨Z553,(R Z5201 u112 112),Z553,Z553⟩,⟨(R u27 Z1566 27),Z6714,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u107 Z2444 107),(R Z7375 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3821⟩,⟨⟨(R u71 Z751 71),Z5395,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1808 107),(R Z6841 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2731,(R Z7616 u116 116),Z2731,Z2731⟩,Z4451⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4830 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u69 69),Z5645,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u36 Z2036 36),(R Z6996 u28 28),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7828 u116 116),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4984 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),(R Z5821 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2253 36),(R Z7192 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3424⟩,⟨⟨Z632,Z5276,Z632,Z632⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6741,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z7447 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4010 u76 76)⟩,⟨⟨Z780,Z5412,Z780,Z780⟩,⟨(R u36 Z1833 36),Z6863,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2825,Z7697,Z2825,Z2825⟩,Z4573⟩⟩,⟨⟨⟨Z285,(R Z4862 u76 76),Z285,Z285⟩,⟨(R u7 Z1137 7),Z5726,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7043 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z428 65),Z5018,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1358 27),(R Z5841 u112 112),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7265,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3501⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5338,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1689 65),Z6771,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7469,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4047 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5550,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u69 69),Z6884,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2857,(R Z7743 u28 28),Z2857,Z2857⟩,(R Z4663 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4683,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R u82 Z892 82) 84),(R Z5570 u112 112),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1924,Z6890,Z1924,Z1924⟩,⟨Z2863,(R Z7753 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z293,(R Z4867 u76 76),Z293,Z293⟩,⟨(R u7 Z1146 7),(R Z5736 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7051 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3211⟩,⟨⟨Z452,Z5031,Z452,Z452⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),(R Z5846 u112 112),(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,⟨(R u110 Z2325 110),Z7274,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3519⟩,⟨⟨(R u110 Z685 110),Z5346,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u65 Z1700 65),Z6782,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7481 u116 116),Z2632,Z2632⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4748 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),Z5603,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1963,Z6923,Z1963,Z1963⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7780 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4893 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,Z5766,Z1196,Z1196⟩,⟨(R u110 Z2175 110),(R Z7097 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3319⟩,⟨⟨Z491,Z5047,Z491,Z491⟩,⟨(R (R Z1495 u94 94) u125 125),Z5863,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2401,(R Z7322 u28 28),Z2401,Z2401⟩,Z3661⟩,⟨⟨(R u7 Z723 7),Z5376,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u100 100),Z6817,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2668,(R Z7594 u28 28),Z2668,Z2668⟩,Z4307⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4794 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1046,Z5630,Z1046,Z1046⟩,⟨(R u71 Z2010 71),(R Z6944 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7808,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z340 7),Z4948,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,Z5782,Z1223,Z1223⟩,⟨(R u107 Z2232 107),Z7153,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3382⟩,⟨⟨Z564,Z5206,Z564,Z564⟩,⟨Z1589,Z6725,Z1589,Z1589⟩,⟨Z2463,(R Z7413 u28 28),Z2463,Z2463⟩,Z3854⟩,⟨⟨Z764,(R Z5400 u112 112),Z764,Z764⟩,⟨(R u36 Z1822 36),Z6849,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7647 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4535⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4835 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5650,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2050,Z7012,Z2050,Z2050⟩,⟨(R u121 Z3046 121),(R Z7846 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,Z4989,Z387,Z387⟩,⟨(R Z1282 u91 91),Z5826,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2258,(R Z7217 u28 28),Z2258,Z2258⟩,Z3443⟩,⟨⟨(R Z647 u69 69),Z5298,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1638,Z6749,Z1638,Z1638⟩,⟨(R u121 Z2547 121),Z7453,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5417,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u36 Z1838 36),Z6868,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2836,Z7724,Z2836,Z2836⟩,(R Z4623 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4699,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 (R u82 Z902 82) 84),Z5574,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1937,Z6894,Z1937,Z1937⟩,⟨Z2869,(R Z7760 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R Z297 u69 69),(R Z4879 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1161 71),Z5742,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z7061,Z2145,Z2145⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z461,Z5035,Z461,Z461⟩,⟨(R u84 Z1438 84),(R Z5850 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,Z7283,Z2332,Z2332⟩,Z3546⟩,⟨⟨(R u110 Z693 110),Z5351,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1706,Z6786,Z1706,Z1706⟩,⟨Z2655,(R Z7488 u116 116),Z2655,Z2655⟩,Z4259⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4770 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),Z5609,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,Z6927,Z1977,Z1977⟩,⟨Z2914,Z7787,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z328 71),(R Z4900 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1206,(R Z5770 u112 112),Z1206,Z1206⟩,⟨(R u107 Z2216 107),(R Z7132 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3326⟩,⟨⟨(R Z515 u43 43),Z5053,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1499 u125 125),Z5867,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2423 u43 43),(R Z7353 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3691⟩,⟨⟨(R u71 Z739 71),Z5380,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,Z6824,Z1763,Z1763⟩,⟨(R u36 Z2674 36),(R Z7603 u116 116),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4403⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4798 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R Z5635 u112 112),Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z6973,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z7815 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4966,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),Z5786,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2236 107),Z7163,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3388⟩,⟨⟨Z609,Z5245,Z609,Z609⟩,⟨(R Z1601 u91 91),Z6732,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7427,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z3947 u112 112)⟩,⟨⟨Z771,Z5404,Z771,Z771⟩,⟨(R u36 Z1826 36),Z6856,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2761,Z7659,Z2761,Z2761⟩,Z4559⟩⟩,⟨⟨⟨Z247,(R Z4851 u76 76),Z247,Z247⟩,⟨Z1105,Z5711,Z1105,Z1105⟩,⟨(R (R Z2077 u100 100) u112 112),Z7022,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u1 Z402 1),Z5008,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),Z5833,(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2262 36),(R Z7248 u28 28),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3449⟩,⟨⟨Z652,Z5305,Z652,Z652⟩,⟨(R (R Z1655 u94 94) u128 128),Z6756,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2556,Z7458,Z2556,Z2556⟩,(R Z4034 u76 76)⟩,⟨⟨Z811,Z5516,Z811,Z811⟩,⟨Z1894,Z6874,Z1894,Z1894⟩,⟨Z2850,(R Z7736 u28 28),Z2850,Z2850⟩,Z4645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4738 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5579,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6898,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2875,Z7769,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4883 u76 76) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),Z5749,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2160 u58 58) u170 170),Z7073,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3256⟩,⟨⟨Z476,(R Z5039 u112 112),Z476,Z476⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5855,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2347 u125 125),(R Z7290 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3606⟩,⟨⟨(R u7 Z707 7),Z5367,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1726 36),(R Z6791 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2659,Z7580,Z2659,Z2659⟩,Z4275⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4782 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5613,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u7 Z1987 7),Z6931,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7792 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4935,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,Z5774,Z1212,Z1212⟩,⟨(R u107 Z2221 107),Z7141,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3353⟩,⟨⟨Z548,Z5197,Z548,Z548⟩,⟨(R u27 Z1558 27),Z5871,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u107 Z2439 107),Z7370,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3756⟩,⟨⟨(R u71 Z746 71),Z5392,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1791 u43 43),(R Z6837 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u36 Z2683 36),Z7608,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4825 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u69 69),Z5640,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2023 71),Z6986,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z7824,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z4978,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5818 u112 112),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u107 Z2240 107),Z7171,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3415⟩,⟨⟨Z625,Z5272,Z625,Z625⟩,⟨(R Z1605 u91 91),(R Z6738 u28 28),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u57 Z2509 57),(R Z7444 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3999 u76 76)⟩,⟨⟨Z777,Z5408,Z777,Z777⟩,⟨(R u36 Z1830 36),Z6860,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7680 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4567⟩⟩,⟨⟨⟨Z269,(R Z4857 u76 76),Z269,Z269⟩,⟨Z1129,Z5715,Z1129,Z1129⟩,⟨(R (R Z2082 u100 100) u112 112),Z7026,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z422 65),Z5015,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u82 Z1328 82),(R Z5838 u112 112),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2308,(R (R Z7255 u28 28) u116 116),Z2308,Z2308⟩,Z3472⟩,⟨⟨Z663,(R Z5333 u112 112),Z663,Z663⟩,⟨(R u1 Z1663 1),Z6761,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),Z7464,(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5540,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1903,(R Z6879 u116 116),Z1903,Z1903⟩,⟨Z2854,(R Z7740 u28 28),Z2854,Z2854⟩,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4744 u76 76) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5586,Z917,Z917⟩,⟨(R u110 Z1955 110),Z6911,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2884,(R Z7774 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4887 u76 76) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5762,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,Z7077,Z2166,Z2166⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z487 u76 76),Z5043,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1484,Z5859,Z1484,Z1484⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7299,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3645⟩,⟨⟨(R u7 Z716 7),Z5371,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z6811,Z1755,Z1755⟩,⟨(R Z2663 u116 116),(R Z7590 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4789 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1024,Z5626,Z1024,Z1024⟩,⟨(R u7 Z1995 7),Z6939,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7799,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4944,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5778,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2225 107),Z7147,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3373⟩,⟨⟨Z555,Z5202,Z555,Z555⟩,⟨(R u27 Z1571 27),Z6715,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u107 Z2446 107),Z7378,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3822⟩,⟨⟨Z754,Z5396,Z754,Z754⟩,⟨(R Z1814 u100 100),(R Z6843 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,Z7618,Z2735,Z2735⟩,Z4467⟩⟩,⟨⟨⟨Z141,(R (R Z4831 u76 76) u112 112),Z141,Z141⟩,⟨(R Z1075 u69 69),Z5646,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u36 Z2041 36),(R (R Z6999 u28 28) u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3029 57),(R Z7830 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4985,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R Z5822 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z7195,Z2254,Z2254⟩,Z3425⟩,⟨⟨Z635,Z5290,Z635,Z635⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6743,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2538 121),(R Z7448 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4011 u76 76)⟩,⟨⟨Z783,Z5413,Z783,Z783⟩,⟨(R u36 Z1834 36),Z6864,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2826,Z7698,Z2826,Z2826⟩,Z4579⟩⟩,⟨⟨⟨Z287,(R Z4863 u76 76),Z287,Z287⟩,⟨(R u7 Z1139 7),Z5730,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z7046,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u65 Z430 65),Z5019,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1359 27),(R Z5842 u112 112),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7266,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3503⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5341,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),Z6772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7470,Z2613,Z2613⟩,Z4059⟩,⟨⟨(R u65 Z853 65),Z5562,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u69 69),Z6885,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2858,(R (R Z7746 u28 28) u116 116),Z2858,Z2858⟩,(R Z4666 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30162 ok30162)
