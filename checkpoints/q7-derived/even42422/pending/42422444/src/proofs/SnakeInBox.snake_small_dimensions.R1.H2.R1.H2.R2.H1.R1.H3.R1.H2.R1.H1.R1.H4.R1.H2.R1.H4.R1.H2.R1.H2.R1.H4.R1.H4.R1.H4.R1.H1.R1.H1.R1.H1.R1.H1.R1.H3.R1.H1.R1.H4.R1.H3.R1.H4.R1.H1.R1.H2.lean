import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s16871 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8486511180285328752694) (lf 286725) (lf 286725)) (node (lf 1630279) (lf 101164465504268) (lf 1630279) (lf 1630279)) (lf 8121147495) (lf 85766739034136)) (node (node (lf 5704491029) (lf 136347495776328) (lf 5704491029) (lf 5704491029)) (node (lf 1744981) (lf 936849888703545382) (lf 1744981) (lf 1744981)) (lf 3326223) (lf 1117015860944044056)) (node (node (lf 125355869642884) (lf 16845094920) (lf 125355869642884) (lf 125355869642884)) (lf 12765570287955625000986) (lf 3391829) (lf 116559775957036)) (node (node (lf 34638307581975) (lf 1130534361642156102) (lf 34638307581975) (lf 34638307581975)) (lf 16040911047) (lf 3408255) (lf 139653278580836))) (node (node (node (lf 2483101701) (lf 8412670166292385923136) (lf 2483101701) (lf 2483101701)) (node (lf 48933703852101) (lf 882806691967041556) (lf 48933703852101) (lf 48933703852101)) (lf 206716307161176) (lf 868376)) (node (node (lf 48929945346057) (lf 9371954912317672259668) (lf 48929945346057) (lf 48929945346057)) (node (lf 9003002018649834406084) (lf 909835988728627270) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522845) (lf 136349911810076)) (node (node (lf 11544125602) (lf 138003205521430) (lf 11544125602) (lf 11544125602)) (lf 6241820701) (lf 3539291) (lf 136351656640566)) (node (node (lf 136352328261814) (lf 101166210138120) (lf 136352328261814) (lf 136352328261814)) (lf 13355929156955920744490) (lf 864776894657298443) (lf 954857684640268332))) (node (node (node (lf 9740205138888510980100) (lf 1035933474525855808) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315480645) (lf 101166881308694) (lf 7315480645) (lf 7315480645)) (lf 1810621) (lf 981890277923356696)) (node (node (lf 121506572181645) (lf 136347495776342) (lf 121506572181645) (lf 121506572181645)) (node (lf 53332287348821) (lf 936857579513495614) (lf 53332287348821) (lf 53332287348821)) (lf 3522869) (lf 981870486714122268)) (node (node (lf 103915728511117) (lf 137999715647524) (lf 103915728511117) (lf 103915728511117)) (lf 1843297) (lf 3359083) (lf 15301640264)) (node (node (lf 1581121) (lf 936856480001851400) (lf 1581121) (lf 1581121)) (lf 17114718439) (lf 15301640203) (lf 9150593961442522431532))) (node (node (node (lf 3288473613) (lf 136347495612488) (lf 3288473613) (lf 3288473613)) (node (lf 7449862223) (lf 114361557975066) (lf 7449862223) (lf 7449862223)) (lf 3318163) (lf 1026937269984591896)) (node (node (lf 12013854883) (lf 1144039658134257764) (lf 12013854883) (lf 12013854883)) (lf 66526963769417) (lf 3440961) (lf 1144000075715493916)) (node (node (lf 4228243495) (lf 1130534359763107882) (lf 4228243495) (lf 4228243495)) (lf 59930162520133) (lf 3424633) (lf 868438)) (node (node (lf 13624713411) (lf 7453151215494289850380) (lf 13624713411) (lf 13624713411)) (lf 2056439) (lf 123151745466379) (lf 9371810780636921724982)))) (node (node (node (node (lf 548899) (lf 1144014369366818870) (lf 548899) (lf 548899)) (node (lf 98531217785703672605851654) (lf 936849886958714892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523800663) (lf 1116978477548142616)) (node (node (lf 85771907383428) (lf 1008922871206690900) (lf 85771907383428) (lf 85771907383428)) (node (lf 51132995510293) (lf 7969786166841337839658) (lf 51132995510293) (lf 51132995510293)) (lf 3211543) (lf 1144050653250650136)) (node (node (lf 10847144912193109417990) (lf 1130496974353940492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1126020867820241098) (lf 3539285) (lf 126455380754476)) (node (node (lf 1396180759362191382) (lf 666609712007053320) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 9076870067985174806694) (lf 85763786211339) (lf 16643981418))) (node (node (node (lf 10000375941) (lf 981890277923536960) (lf 10000375941) (lf 10000375941)) (node (lf 12101460473106039095364) (lf 101165002637332) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16712130777) (lf 954857684640038936)) (node (node (lf 10404368996933625331722) (lf 1144030862041235540) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9003002018649834291348) (lf 1071965575314260038) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162411) (lf 774704904928591900)) (node (node (lf 26941055131661) (lf 138000118136858) (lf 26941055131661) (lf 26941055131661)) (lf 14832853149) (lf 3408225) (lf 12885606464)) (node (node (lf 21072691226) (lf 107764488110088) (lf 21072691226) (lf 21072691226)) (lf 893035) (lf 981870486713761803) (lf 1116987273641525292))) (node (node (node (lf 614411) (lf 9372062987713613070400) (lf 614411) (lf 614411)) (node (lf 12249052440094292082700) (lf 118759604551702) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 69826438225983) (lf 1144019866924613656)) (node (node (lf 1843393) (lf 9150593986731289870426) (lf 1843393) (lf 1843393)) (node (lf 53332287348809) (lf 118753564753982) (lf 53332287348809) (lf 53332287348809)) (lf 3522871) (lf 1144000075715379228)) (node (node (lf 8707709976289488486564) (lf 138001058676774) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1585320401323098192) (lf 3539307) (lf 17046683720)) (node (node (lf 106115557171377) (lf 108857959956488) (lf 106115557171377) (lf 106115557171377)) (lf 16040730801) (lf 981879282806915083) (lf 1035922479409578028))) (node (node (node (lf 5436219409) (lf 119853881704520) (lf 5436219409) (lf 5436219409)) (node (lf 1835217) (lf 7969786163542802956324) (lf 1835217) (lf 1835217)) (lf 3547567) (lf 119852807929880)) (node (node (lf 8338730055520019054755) (lf 137998104625160) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103972048106303450790821912) (lf 3227975) (lf 981870487788011548)) (node (node (lf 11215908654132681342992) (lf 16845832254) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13134568224772871192612) (lf 3539321) (lf 125358956118106)) (node (node (lf 15235375299) (lf 738667307118805004) (lf 15235375299) (lf 15235375299)) (lf 2056419) (lf 1008926169741606923) (lf 1008906378532159542)))) (node (node (node (node (lf 1597573) (lf 981890277923422272) (lf 1597573) (lf 1597573)) (node (lf 1884359) (lf 972858889278242836) (lf 1884359) (lf 1884359)) (lf 7986667575) (lf 12885426200)) (node (node (lf 954848892909928580) (lf 8265123246295321624660) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12544200348022960848916) (lf 108863999754302) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326231) (lf 10469572636)) (node (node (lf 126456052375714) (lf 16844537878) (lf 126456052375714) (lf 126456052375714)) (lf 6510321755) (lf 3490135) (lf 105565330604086)) (node (node (lf 1107986675685277862) (lf 101164465094664) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2040037) (lf 5771558923) (lf 8043600165833586163756))) (node (node (node (lf 13221666949) (lf 1116998268757917760) (lf 13221666949) (lf 13221666949)) (node (lf 14631395522) (lf 7969876226739257507860) (lf 14631395522) (lf 14631395522)) (lf 2089211) (lf 94565113888792)) (node (node (lf 1279072873654468620) (lf 1117012562409111638) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 52232641470487) (lf 972891881070067792) (lf 52232641470487) (lf 52232641470487)) (lf 3457325) (lf 864776895194464284)) (node (node (lf 11068532859376786292772) (lf 138001997414426) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 53332690034775) (lf 3375461) (lf 126456722931776)) (node (node (lf 12953559197) (lf 118759604551688) (lf 12953559197) (lf 12953559197)) (lf 892973) (lf 1144000075715018763) (lf 9150539918246993887276))) (node (node (node (lf 95118293049477) (lf 1026937269984591944) (lf 95118293049477) (lf 95118293049477)) (node (lf 5436465223) (lf 118753161887766) (lf 5436465223) (lf 5436465223)) (lf 1720444884026638398) (lf 123151745351704)) (node (node (lf 2617548835) (lf 1117012562409242714) (lf 2617548835) (lf 2617548835)) (node (lf 48934106505241) (lf 7969930297422576746566) (lf 48934106505241) (lf 48934106505241)) (lf 3473723) (lf 8412670146501176623132)) (node (node (lf 8707709976289488437388) (lf 137999850127398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123709823844560) (lf 3359091) (lf 125358553464916)) (node (node (lf 106115490054320) (lf 666609712141336588) (lf 106115490054320) (lf 106115490054320)) (lf 1712305) (lf 105558888153099) (lf 1144008871808679980))) (node (node (node (lf 1812127763) (lf 1117015860944044104) (lf 1812127763) (lf 1812127763)) (node (lf 6107619411) (lf 7969885242734605287460) (lf 6107619411) (lf 6107619411)) (lf 3293449) (lf 136347495612440)) (node (node (lf 3020201989) (lf 137999849668616) (lf 3020201989) (lf 3020201989)) (lf 16644776148) (lf 3408201) (lf 9150593952646429409308)) (node (node (lf 12886352044) (lf 138002265882686) (lf 12886352044) (lf 12886352044)) (lf 15906676933) (lf 3391869) (lf 139652607492186)) (node (node (lf 55531042054213) (lf 909804095509053452) (lf 55531042054213) (lf 55531042054213)) (lf 1859763) (lf 1026943867054456843) (lf 8265096208204882935862)))) (node (node (node (node (lf 106663500726404) (lf 1116998268757803072) (lf 106663500726404) (lf 106663500726404)) (node (lf 40136939708425) (lf 828753600833699860) (lf 40136939708425) (lf 40136939708425)) (lf 17114783975) (lf 14630469656)) (node (node (lf 10256777027746147745798) (lf 8412724220483030745172) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 117112149942421) (lf 909834889216999492) (lf 117112149942421) (lf 117112149942421)) (lf 3293467) (lf 123155772080156)) (node (node (lf 7181017131) (lf 16844832790) (lf 7181017131) (lf 7181017131)) (lf 6510321749) (lf 3391835) (lf 123157516910646)) (node (node (lf 12886417590) (lf 765702099425329160) (lf 12886417590) (lf 12886417590)) (lf 61030076801099) (lf 136347495104523) (lf 8043645201829859950636))) (node (node (node (lf 319495) (lf 9150566950839874437184) (lf 319495) (lf 319495)) (node (lf 14631395522) (lf 792723697592205334) (lf 14631395522) (lf 14631395522)) (lf 2056429) (lf 100061329932312)) (node (node (lf 12684861589) (lf 125351439925334) (lf 12684861589) (lf 12684861589)) (node (lf 103367511432038939215151126) (lf 1071975470918910040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391797) (lf 864776897476165660)) (node (node (lf 95119232770189) (lf 138004682096666) (lf 95119232770189) (lf 95119232770189)) (lf 69825364418639) (lf 3506533) (lf 14227767368)) (node (node (lf 8523358271) (lf 108856349278216) (lf 8523358271) (lf 8523358271)) (lf 1957999) (lf 14227767307) (lf 8265123224305089069100))) (node (node (node (lf 11544002701) (lf 119852807929928) (lf 11544002701) (lf 11544002701)) (node (lf 6375989323) (lf 101166210138138) (lf 6375989323) (lf 6375989323)) (lf 17114808558) (lf 139646433034264)) (node (node (lf 11476967587) (lf 9150621011627589025888) (lf 11476967587) (lf 11476967587)) (node (lf 53332287332377) (lf 972891875030270032) (lf 53332287332377) (lf 53332287332377)) (lf 3277119) (lf 9371900838335818137628)) (node (node (lf 7449485359) (lf 1130512369530224682) (lf 7449485359) (lf 7449485359)) (lf 7181492323) (lf 3539315) (lf 139652204838996)) (node (node (lf 5033746499) (lf 6493920523659648335884) (lf 5033746499) (lf 5033746499)) (lf 811091) (lf 1026937269984591883) (lf 8265006136212335362102))) (node (node (node (lf 1946361877) (lf 1144039658134208584) (lf 1946361877) (lf 1946361877)) (node (lf 14295916739) (lf 101166210334758) (lf 14295916739) (lf 14295916739)) (lf 3211535) (lf 1035947767908483096)) (node (node (lf 94569074278532) (lf 138001863180296) (lf 94569074278532) (lf 94569074278532)) (lf 52233044189259) (lf 3457357) (lf 1144000075715657756)) (node (node (lf 2523156) (lf 138004682096702) (lf 2523156) (lf 2523156)) (lf 56631493189671) (lf 3506557) (lf 139653010145376)) (node (node (lf 125358554259650) (lf 828753600296828940) (lf 125358554259650) (lf 125358554259650)) (lf 2007269) (lf 1117018059967332363) (lf 1116992771199778870))))) (node (node (node (node (node (lf 548869) (lf 9371972910223507357750) (lf 548869) (lf 548869)) (node (lf 56630687899719) (lf 882806691430170636) (lf 56630687899719) (lf 56630687899719)) (lf 8121147479) (lf 85767678558232)) (node (node (lf 83418980732527781374738436) (lf 139646433312840) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 51132995625029) (lf 972878685722574886) (lf 51132995625029) (lf 51132995625029)) (lf 3195157) (lf 125351439925272)) (node (node (lf 1368103) (lf 138004682096648) (lf 1368103) (lf 1368103)) (lf 12765570287955624935450) (lf 3424597) (lf 11543429164)) (node (node (lf 65424633159703) (lf 138002266046538) (lf 65424633159703) (lf 65424633159703)) (lf 16040911015) (lf 3441023) (lf 15435907174))) (node (node (node (lf 4630585349) (lf 954868681233039424) (lf 4630585349) (lf 4630585349)) (node (lf 44535120437257) (lf 891813891221798932) (lf 44535120437257) (lf 44535120437257)) (lf 25233924214) (lf 16643981336)) (node (node (lf 48929945329673) (lf 9150611997831264501844) (lf 48929945329673) (lf 48929945329673)) (node (lf 9003002018649834406036) (lf 936857586492899398) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162407) (lf 139648446742556)) (node (node (lf 1400994) (lf 16845094934) (lf 1400994) (lf 1400994)) (lf 761885) (lf 3277151) (lf 139650191573046)) (node (node (lf 16644571321) (lf 792726996127137800) (lf 16644571321) (lf 16644571321)) (lf 13355938164155175485482) (lf 85766739034123) (lf 94563771940908))) (node (node (node (lf 106507) (lf 9150620994035402981440) (lf 106507) (lf 106507)) (node (lf 5033730061) (lf 12348538902) (lf 5033730061) (lf 5033730061)) (lf 1126034063100707004) (lf 1008911876090232856)) (node (node (lf 990895282651824268) (lf 139646433312854) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 48934106603593) (lf 972886377069330494) (lf 48934106603593) (lf 48934106603593)) (lf 3359031) (lf 1008892084880998428)) (node (node (lf 103915460010125) (lf 1130496976098770982) (lf 103915460010125) (lf 103915460010125)) (lf 53332690018385) (lf 3391851) (lf 15435874376)) (node (node (lf 175926223028272) (lf 972885277557686280) (lf 175926223028272) (lf 175926223028272)) (lf 17047609574) (lf 15435874315) (lf 9371954890327439704108))) (node (node (node (lf 5435957261) (lf 139646433149000) (lf 5435957261) (lf 5435957261)) (node (lf 1712209) (lf 118759604551706) (lf 1712209) (lf 1712209)) (lf 3326211) (lf 1035944469373550616)) (node (node (lf 15235080355) (lf 1117019159479009382) (lf 15235080355) (lf 15235080355)) (lf 53332287234073) (lf 3522881) (lf 8265123215508996046876)) (node (node (lf 7449468967) (lf 138000520953904) (lf 7449468967) (lf 7449468967)) (lf 1603340847750594628) (lf 3449251) (lf 16643981398)) (node (node (lf 13624729795) (lf 7674512144379207122956) (lf 13624729795) (lf 13624729795)) (lf 2023651) (lf 125351037157387) (lf 954863182198407222)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372062982216054931510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 98531217821735768159698950) (lf 972878683977744396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523800631) (lf 1144000075715018776)) (node (node (lf 954848892909928580) (lf 116555346788436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12544200349672429731908) (lf 972878685991010346) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3227927) (lf 94568469331996)) (node (node (lf 127005875298467) (lf 137998105034764) (lf 127005875298467) (lf 127005875298467)) (lf 137453719216338) (lf 3359063) (lf 11543593004)) (node (node (lf 101167352135846) (lf 738667307118723080) (lf 101167352135846) (lf 101167352135846)) (lf 1892581) (lf 94560952975371) (lf 17046683754))) (node (node (node (lf 11074117765) (lf 1008911876090413120) (lf 11074117765) (lf 11074117765)) (node (lf 1663051) (lf 1071957876316946452) (lf 1663051) (lf 1663051)) (lf 16712130745) (lf 94563771711512)) (node (node (lf 1286173) (lf 9372062998708729348180) (lf 1286173) (lf 1286173)) (node (lf 52232775721031) (lf 936859785516154954) (lf 52232775721031) (lf 52232775721031)) (lf 3195179) (lf 9150359765465805717532)) (node (node (lf 59926672416811) (lf 138000520839194) (lf 59926672416811) (lf 59926672416811)) (lf 15101305045) (lf 3440993) (lf 119859653066816)) (node (node (lf 172627486654490) (lf 108863999754248) (lf 172627486654490) (lf 172627486654490)) (lf 7315742765) (lf 1008892084880637963) (lf 1144008871808401452))) (node (node (node (lf 1155085) (lf 116554004594760) (lf 1155085) (lf 1155085)) (node (lf 12249124504285399777292) (lf 12348801046) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 1720444884563640414) (lf 116553870278680)) (node (node (lf 15101075613) (lf 9371954915616207143002) (lf 15101075613) (lf 15101075613)) (node (lf 66526963769431) (lf 7674737355146901635140) (lf 66526963769431) (lf 66526963769431)) (lf 3359035) (lf 954848888681562140)) (node (node (lf 8707655931444491223180) (lf 137999849865254) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15101305049) (lf 3285391) (lf 14227783764)) (node (node (lf 12953559225) (lf 972891874627551240) (lf 12953559225) (lf 12953559225)) (lf 1941713) (lf 1116987273641295883) (lf 9150620983040286703660))) (node (node (node (lf 1543675923) (lf 1117012562409111624) (lf 1543675923) (lf 1543675923)) (node (lf 1728595) (lf 891813892295540772) (lf 1728595) (lf 1728595)) (lf 3383707) (lf 123151745466392)) (node (node (lf 1351717) (lf 16844505096) (lf 1351717) (lf 1351717)) (lf 136904298930389) (lf 3260743) (lf 9150566931048665137180)) (node (node (lf 1369121227842879504) (lf 16845832286) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1603340847750348836) (lf 3187075) (lf 126458467762266)) (node (node (lf 1613893) (lf 765688905285681164) (lf 1613893) (lf 1613893)) (lf 2056403) (lf 1026940568519524363) (lf 1026920777310076982)))) (node (node (node (node (lf 1335443) (lf 1008911876090298432) (lf 1335443) (lf 1335443)) (node (lf 15436669122) (lf 6272631656766815633428) (lf 15436669122) (lf 15436669122)) (lf 17114800375) (lf 589848)) (node (node (lf 116558702747780) (lf 981901274113589332) (lf 116558702747780) (lf 116558702747780)) (node (lf 12544200349672429617172) (lf 118759604551742) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3408153) (lf 116558702215196)) (node (node (lf 15436529831) (lf 137999849668630) (lf 15436529831) (lf 15436529831)) (lf 6241869909) (lf 3539287) (lf 12214403126)) (node (node (lf 135252279746726) (lf 101165002031112) (lf 135252279746726) (lf 135252279746726)) (lf 16644882660) (lf 119852807421963) (lf 819749697295401004))) (node (node (node (lf 13221798021) (lf 1144019866924793920) (lf 13221798021) (lf 13221798021)) (node (lf 1663170) (lf 7674755343157132083220) (lf 1663170) (lf 1663170)) (lf 2056411) (lf 1116987273641295896)) (node (node (lf 10478164980977407000588) (lf 1144034160575987798) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 52232641372183) (lf 114361558089808) (lf 52232641372183) (lf 52232641372183)) (lf 3178801) (lf 7822284264148849655836)) (node (node (lf 11068532857727317475340) (lf 138002265882650) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 69825498701915) (lf 3391845) (lf 12885770304)) (node (node (lf 12684992669) (lf 12348801032) (lf 12684992669) (lf 12684992669)) (lf 1941733) (lf 11543085067) (lf 9371900847131911159852))) (node (node (node (lf 94568470126724) (lf 116555346772040) (lf 94568470126724) (lf 94568470126724)) (node (lf 6376005711) (lf 6308741142) (lf 6376005711) (lf 6376005711)) (lf 140204511772910) (lf 125351037042712)) (node (node (lf 2886000675) (lf 1144034160576118874) (lf 2886000675) (lf 2886000675)) (node (lf 66526426882073) (lf 936857580453101638) (lf 66526426882073) (lf 66526426882073)) (lf 3506491) (lf 8486457122796149047324)) (node (node (lf 3288719403) (lf 1130500274902138922) (lf 3288719403) (lf 3288719403)) (lf 1859683) (lf 3391859) (lf 126458065109076)) (node (node (lf 1597507) (lf 666609712409772044) (lf 1597507) (lf 1597507)) (lf 130857723101360) (lf 1008911876090232843) (lf 9372062976718496792620))) (node (node (node (lf 115460667506835) (lf 1144037459110920264) (lf 115460667506835) (lf 115460667506835)) (node (lf 5839151171) (lf 891802892481642532) (lf 5839151171) (lf 5839151171)) (lf 3326217) (lf 139646433148952)) (node (node (lf 6778363941) (lf 138000118136840) (lf 6778363941) (lf 6778363941)) (lf 16644833497) (lf 3424585) (lf 1026906484061798428)) (node (node (lf 12282388643) (lf 138002668585022) (lf 12282388643) (lf 12282388643)) (lf 15369543845) (lf 3416479) (lf 125359358771296)) (node (node (lf 6778691653) (lf 6272631652368769122316) (lf 6778691653) (lf 6778691653)) (lf 1728691) (lf 123152416636939) (lf 8486457137089800208438)))) (node (node (node (node (lf 1089541) (lf 1144019866924679232) (lf 1089541) (lf 1089541)) (node (lf 48933703852103) (lf 6494019607249497178132) (lf 48933703852103) (lf 48933703852103)) (lf 17114783927) (lf 15033171992)) (node (node (lf 10256777044238822162438) (lf 8486511196778003169364) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 121510599237829) (lf 936856486981271620) (lf 121510599237829) (lf 121510599237829)) (lf 3375389) (lf 125354795368476)) (node (node (lf 90068884478223274941366282) (lf 138001997414422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 794717) (lf 3440987) (lf 125356540198966)) (node (node (lf 136352328261814) (lf 792723697592205320) (lf 136352328261814) (lf 136352328261814)) (lf 61030076604459) (lf 10469212167) (lf 8486367059599694495788))) (node (node (node (lf 581639) (lf 9371927879724791709760) (lf 581639) (lf 581639)) (node (lf 5436432453) (lf 101166075904022) (lf 5436432453) (lf 5436432453)) (lf 2056381) (lf 1144014369366392856)) (node (node (lf 12684861581) (lf 1144039658134208598) (lf 12684861581) (lf 12684861581)) (node (lf 103367511405016791359471638) (lf 130854232637534) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3424565) (lf 9371810766343270563868)) (node (node (lf 130303739125901) (lf 1130496975964553252) (lf 130303739125901) (lf 130303739125901)) (lf 12913153249393756520526) (lf 3539301) (lf 704584)) (node (node (lf 69823350956087) (lf 114354578505736) (lf 69823350956087) (lf 69823350956087)) (lf 69826438324327) (lf 704523) (lf 981879283881033772))) (node (node (node (lf 94568470126724) (lf 123151745466440) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449731147) (lf 909820588183601178) (lf 7449731147) (lf 7449731147)) (lf 3187075) (lf 116554004594712)) (node (node (lf 12013838499) (lf 1117015860944126048) (lf 12013838499) (lf 12013838499)) (lf 66526426865737) (lf 3350935) (lf 981870486714236956)) (node (node (lf 3154468903) (lf 1130514568553513002) (lf 3154468903) (lf 3154468903)) (lf 15369789635) (lf 3252619) (lf 14630469718)) (node (node (lf 5570650179) (lf 666609714825691148) (lf 5570650179) (lf 5570650179)) (lf 203417570787410) (lf 1117009263874179083) (lf 8412580088802280210486))) (node (node (node (lf 46731190542357) (lf 126450951569480) (lf 46731190542357) (lf 46731190542357)) (node (lf 14295916691) (lf 882806693175001126) (lf 14295916691) (lf 14295916691)) (lf 3244303) (lf 119853881704472)) (node (node (lf 125355869642914) (lf 138002265882632) (lf 125355869642914) (lf 125355869642914)) (lf 52232909840411) (lf 3490125) (lf 100067101294636)) (node (node (lf 20669825044) (lf 1103500669115629636) (lf 20669825044) (lf 20669825044)) (lf 61029808136231) (lf 3539325) (lf 126459138850916)) (node (node (lf 116561454579844) (lf 7969759128750899150860) (lf 116561454579844) (lf 116561454579844)) (lf 2007253) (lf 136347495776267) (lf 8265123229802647207990))))) (node (node (node (node (node (lf 286727) (lf 9150620988537844842550) (lf 286727) (lf 286727)) (node (lf 56630687948871) (lf 891813890684928012) (lf 56630687948871) (lf 56630687948871)) (lf 8121147447) (lf 1026906483658555416)) (node (node (lf 117108525670547) (lf 1144050653250650184) (lf 117108525670547) (lf 117108525670547)) (node (lf 51133264076821) (lf 101166210596902) (lf 51133264076821) (lf 51133264076821)) (lf 3277077) (lf 1144039658134208536)) (node (node (lf 10846928735012479320070) (lf 137998104707084) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12765561280206010400794) (lf 3473749) (lf 119858310889516)) (node (node (lf 1396180759832092710) (lf 1130534361910591562) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 15503777959) (lf 3506559) (lf 136354877866086))) (node (node (node (lf 2483200005) (lf 9150539929242110165056) (lf 2483200005) (lf 2483200005)) (node (lf 48933166948361) (lf 936849887495585812) (lf 48933166948361) (lf 48933166948361)) (lf 206716307161176) (lf 17046683672)) (node (node (lf 1261056275853262868) (lf 9371972926716181774420) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9002984002601856041108) (lf 972886383511928902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227943) (lf 7822194192156302082076)) (node (node (lf 1417261) (lf 138004682096662) (lf 1417261) (lf 1417261)) (lf 15101305051) (lf 3318163) (lf 12885491776)) (node (node (lf 4228210715) (lf 101166881308680) (lf 4228210715) (lf 4228210715)) (lf 1941613) (lf 954848888546885643) (lf 981879282807144492))) (node (node (node (lf 221195) (lf 1116998268758081600) (lf 221195) (lf 221195)) (node (lf 5436383245) (lf 108863999754262) (lf 5436383245) (lf 5436383245)) (lf 2089087) (lf 1026926274868150296)) (node (node (lf 1581213) (lf 1144050653250650198) (lf 1581213) (lf 1581213)) (node (lf 66526426882133) (lf 108857959956542) (lf 66526426882133) (lf 66526426882133)) (lf 3408183) (lf 1026906483658915868)) (node (node (lf 130303739076749) (lf 1130500274633703462) (lf 130303739076749) (lf 130303739076749)) (lf 12986944728738600517712) (lf 3441003) (lf 868424)) (node (node (lf 175926223028272) (lf 936857579513495560) (lf 175926223028272) (lf 175926223028272)) (lf 1958097) (lf 16643981323) (lf 1026915280154820652))) (node (node (node (lf 3288473609) (lf 1008926169741606984) (lf 3288473609) (lf 3288473609)) (node (lf 6510223433) (lf 828753601907441700) (lf 6510223433) (lf 6510223433)) (lf 3449251) (lf 1117009263874179096)) (node (node (lf 12013887651) (lf 9372063008604333998182) (lf 12013887651) (lf 12013887651)) (lf 66526963769369) (lf 3547567) (lf 8412697168098940895260)) (node (node (lf 7449600047) (lf 1130512369932877872) (lf 7449600047) (lf 7449600047)) (lf 1603340847750594596) (lf 3473785) (lf 17046683734)) (node (node (lf 14161600707) (lf 666609716973174796) (lf 14161600707) (lf 14161600707)) (lf 2023635) (lf 136347495612427) (lf 100061330079798)))) (node (node (node (node (lf 1204357) (lf 954868679756546112) (lf 1204357) (lf 1204357)) (node (lf 1630402) (lf 7969885229540465754124) (lf 1630402) (lf 1630402)) (lf 7986798679) (lf 11543085080)) (node (node (lf 116558702747794) (lf 1117009263874195540) (lf 116558702747794) (lf 116558702747794)) (node (lf 12544200349672429731860) (lf 936849889374634032) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3277079) (lf 100066027552796)) (node (node (lf 12215181474) (lf 137998105296908) (lf 12215181474) (lf 12215181474)) (lf 137453719216330) (lf 3408215) (lf 136350985551916)) (node (node (lf 1107986675685277862) (lf 765688905285599240) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16711999717) (lf 105557411430411) (lf 139654620758136))) (node (node (node (lf 13221601413) (lf 1026926274868330560) (lf 13221601413) (lf 13221601413)) (node (lf 7181393995) (lf 7453367392674450538516) (lf 7181393995) (lf 7181393995)) (lf 16711884985) (lf 1026915279751708696)) (node (node (lf 15944730714125) (lf 1026940568519524438) (lf 15944730714125) (lf 15944730714125)) (node (lf 52232775720983) (lf 972888582535184458) (lf 52232775720983) (lf 52232775720983)) (lf 3309867) (lf 7084369465202851627036)) (node (node (lf 24741897609229) (lf 16844832794) (lf 24741897609229) (lf 24741897609229)) (lf 15101304989) (lf 3490145) (lf 123158187999296)) (node (node (lf 21072527386) (lf 111063023042568) (lf 21072527386) (lf 21072527386)) (lf 893029) (lf 1026906483658555403) (lf 954857684774584364))) (node (node (node (lf 3020136461) (lf 981901273039798344) (lf 3020136461) (lf 3020136461)) (node (lf 12249124504285802430476) (lf 130854232637462) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 1720444884563640382) (lf 5771952152)) (node (node (lf 15033958556) (lf 9150612001129799385178) (lf 15033958556) (lf 15033958556)) (node (lf 53332287348761) (lf 7969885260326791331908) (lf 53332287348761) (lf 53332287348761)) (lf 3391803) (lf 8043735265026314502172)) (node (node (lf 8707709976289488486540) (lf 1130512369261789222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15101305041) (lf 3342703) (lf 119860995244116)) (node (node (lf 12953559217) (lf 114355518177288) (lf 12953559217) (lf 12953559217)) (lf 1941681) (lf 1144008871808172043) (lf 9371981911925203976236))) (node (node (node (lf 1812111379) (lf 1144034160575987784) (lf 1812111379) (lf 1812111379)) (node (lf 5839167571) (lf 936849888569327652) (lf 5839167571) (lf 5839167571)) (lf 3178761) (lf 125351037157400)) (node (node (lf 3020202019) (lf 16844537864) (lf 3020202019) (lf 3020202019)) (lf 136354476007636) (lf 3293511) (lf 9371927859933582409756)) (node (node (lf 1369129474381430800) (lf 138001863180350) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 15369789637) (lf 3219847) (lf 14630600794)) (node (node (lf 5704851525) (lf 792710503452557324) (lf 5704851525) (lf 5704851525)) (lf 2056371) (lf 1117012562409111563) (lf 1116992771199664182)))) (node (node (node (node (lf 1597587) (lf 1026926274868215872) (lf 1597587) (lf 1597587)) (node (lf 44535120453701) (lf 6493992585651732906004) (lf 44535120453701) (lf 44535120453701)) (lf 16712130791) (lf 14227767320)) (node (node (lf 47832447000599) (lf 9150566961834990714964) (lf 47832447000599) (lf 47832447000599)) (node (lf 119311307530437) (lf 130854232637502) (lf 119311307530437) (lf 119311307530437)) (lf 3162395) (lf 10469687324)) (node (node (lf 126456052375714) (lf 138000118136854) (lf 126456052375714) (lf 126456052375714)) (lf 761947) (lf 3178841) (lf 116560447045686)) (node (node (lf 135252212596902) (lf 12348211208) (lf 135252212596902) (lf 135252212596902)) (lf 61030211084363) (lf 123151744958475) (lf 864785691287486508))) (node (node (node (lf 73735) (lf 8412697187890150195264) (lf 73735) (lf 73735)) (node (lf 1786059) (lf 7969930269934786052116) (lf 1786059) (lf 1786059)) (lf 893021) (lf 864791188308672536)) (node (node (lf 1279072873654419468) (lf 123152416637014) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 65427317907479) (lf 1071971072872398928) (lf 65427317907479) (lf 65427317907479)) (lf 3309873) (lf 8043645193033766928412)) (node (node (lf 97318390292645) (lf 138002668584986) (lf 97318390292645) (lf 97318390292645)) (lf 69825498701911) (lf 3424613) (lf 136352327729216)) (node (node (lf 105565801250972) (lf 130854232637448) (lf 105565801250972) (lf 105565801250972)) (lf 1941677) (lf 12885426183) (lf 981879282807259180))) (node (node (node (lf 10470137988) (lf 1117009263874179144) (lf 10470137988) (lf 10470137988)) (node (lf 7449747535) (lf 972886377069330454) (lf 7449747535) (lf 7449747535)) (lf 140204511772910) (lf 7114129432)) (node (node (lf 6644097059) (lf 9372063002007264231514) (lf 6644097059) (lf 6644097059)) (node (lf 53332287332425) (lf 972886377472131142) (lf 53332287332425) (lf 53332287332425)) (lf 3522875) (lf 954848890023739420)) (node (node (lf 3288719399) (lf 138001058709546) (lf 3288719399) (lf 3288719399)) (lf 6913040483) (lf 3424627) (lf 14227947604)) (node (node (lf 4765294659) (lf 6124985642184786214924) (lf 4765294659) (lf 4765294659)) (lf 974947) (lf 119852807815179) (lf 864791188845625398))) (node (node (node (lf 1220629) (lf 125351439925320) (lf 1220629) (lf 1220629)) (node (lf 5839151123) (lf 972867685774458916) (lf 5839151123) (lf 5839151123)) (lf 3293453) (lf 1008926169741606936)) (node (node (lf 125905692565667) (lf 16845832200) (lf 125905692565667) (lf 125905692565667)) (lf 136354476007636) (lf 3490121) (lf 9150611967044938924060)) (node (node (lf 12282388627) (lf 138003205521470) (lf 12282388627) (lf 12282388627)) (lf 9003074083391570215076) (lf 3441021) (lf 15033253984)) (node (node (lf 125908377182403) (lf 7453223273088327909388) (lf 125908377182403) (lf 125908377182403)) (lf 9224480056518695862450) (lf 1117015860944044043) (lf 981884780365398070)))) (node (node (node (node (lf 872488965) (lf 954868679890862144) (lf 872488965) (lf 872488965)) (node (lf 44535120453641) (lf 828759098391920660) (lf 44535120453641) (lf 44535120453641)) (lf 16577781943) (lf 15301640216)) (node (node (lf 13745439023113) (lf 1008922871877861460) (lf 13745439023113) (lf 13745439023113)) (node (lf 121510599237781) (lf 972885284000301124) (lf 121510599237781) (lf 121510599237781)) (lf 3440925) (lf 126454307012636)) (node (node (lf 11544125602) (lf 138002265882646) (lf 11544125602) (lf 11544125602)) (lf 6510321693) (lf 3473755) (lf 126456051843126)) (node (node (lf 136352328261814) (lf 101166075904008) (lf 136352328261814) (lf 136352328261814)) (lf 13355938164705535475786) (lf 10469212171) (lf 864785693569187884))) (node (node (node (lf 9739988966106397196292) (lf 9150593972437638709312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315529803) (lf 101166210138134) (lf 7315529803) (lf 7315529803)) (lf 1941725) (lf 105557948629016)) (node (node (lf 14832345229) (lf 1117019159478976598) (lf 14832345229) (lf 14832345229)) (node (lf 103367511432038939215052822) (lf 891820483057057854) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3473717) (lf 954848888547246108)) (node (node (lf 103915728511141) (lf 1130500274499485732) (lf 103915728511141) (lf 103915728511141)) (lf 12913288357932669026382) (lf 3359079) (lf 14630469704)) (node (node (lf 8523341879) (lf 118753161887752) (lf 8523341879) (lf 8523341879)) (lf 61030076833871) (lf 14630469643) (lf 9150566939844758159404))) (node (node (node (lf 9961593105863934033926) (lf 125351037157448) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 6375989319) (lf 107764488110106) (lf 6375989319) (lf 6375989319)) (lf 3260675) (lf 981901273039798296)) (node (node (lf 15235063971) (lf 9372063005305799114848) (lf 15235063971) (lf 15235063971)) (lf 48933972287513) (lf 3375425) (lf 1026906483659030556)) (node (node (lf 4228243499) (lf 1130517867088445482) (lf 4228243499) (lf 4228243499)) (lf 15369789603) (lf 3375481) (lf 15301640278)) (node (node (lf 6644392003) (lf 7231790286609372577804) (lf 6644392003) (lf 6644392003)) (lf 2023669) (lf 1144030862041055243) (lf 864791191127326774))) (node (node (node (lf 1677893637) (lf 1117019159478976584) (lf 1677893637) (lf 1677893637)) (node (lf 14698569923) (lf 891813892429758502) (lf 14698569923) (lf 14698569923)) (lf 3260687) (lf 1026943867054456856)) (node (node (lf 1026915284114751620) (lf 138002668584968) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 50033349713947) (lf 3342673) (lf 105564659515436)) (node (node (lf 20669825044) (lf 1130517868967493702) (lf 20669825044) (lf 20669825044)) (lf 13208400242012121219142) (lf 3359103) (lf 15301689444)) (node (node (lf 125357547602052) (lf 828759097855049740) (lf 125357547602052) (lf 125357547602052)) (lf 2023543) (lf 10469212184) (lf 8412697182392592056374))))) (node (node (node (node (node (lf 548883) (lf 1116992771199942710) (lf 548883) (lf 548883)) (node (lf 98530627489893313900199942) (lf 909828289194442764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523800679) (lf 1035913683047514136)) (node (node (lf 117108525670533) (lf 981901273039814740) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933972254741) (lf 1071957877524906022) (lf 48933972254741) (lf 48933972254741)) (lf 3162391) (lf 139646433312792)) (node (node (lf 10847144907794593103878) (lf 1130493675819008012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12765570287405265141786) (lf 3490133) (lf 123156845821996)) (node (node (lf 1396180759832092694) (lf 138004682096734) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 131407143297191) (lf 3539327) (lf 139653412798566))) (node (node (node (lf 4630683653) (lf 9371900858127027437632) (lf 4630683653) (lf 4630683653)) (node (lf 48933703852041) (lf 972878684514615316) (lf 48933703852041) (lf 48933703852041)) (lf 25233924184) (lf 94562832187416)) (node (node (lf 6107144219) (lf 1117009263874359380) (lf 6107144219) (lf 6107144219)) (node (lf 9003002017000365523092) (lf 108863999950918) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309863) (lf 8043555121041219354652)) (node (node (lf 26941055131685) (lf 137999849668634) (lf 26941055131685) (lf 26941055131685)) (lf 14832853205) (lf 3342687) (lf 116561118134336)) (node (node (lf 21072691242) (lf 12348538888) (lf 21072691242) (lf 21072691242)) (lf 7315742821) (lf 85767678558219) (lf 94565114118188))) (node (node (node (lf 352267) (lf 1144019866924957760) (lf 352267) (lf 352267)) (node (lf 12249124504285802479684) (lf 114361557975062) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 69826975227999) (lf 1116998268757737496)) (node (node (lf 1843357) (lf 1008926170412744794) (lf 1843357) (lf 1843357)) (node (lf 48934106603545) (lf 972891874627551294) (lf 48934106603545) (lf 48934106603545)) (lf 3424567) (lf 1116978477548503068)) (node (node (lf 6936768500368374268044) (lf 134702523793446) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1585320401457348696) (lf 3457387) (lf 16643981384)) (node (node (lf 21475369022) (lf 972886377069330440) (lf 21475369022) (lf 21475369022)) (lf 1958065) (lf 94563771711499) (lf 9150611975841031946284))) (node (node (node (lf 5435957257) (lf 1026940568519524424) (lf 5435957257) (lf 5435957257)) (node (lf 12396644407632502259728) (lf 7969759141945038684196) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3514795) (lf 1144030862041055256)) (node (node (lf 15235113123) (lf 1144050653250650218) (lf 15235113123) (lf 15235113123)) (lf 66526426767385) (lf 3162439) (lf 8486484144393913319452)) (node (node (lf 1450033) (lf 138000521216048) (lf 1450033) (lf 1450033)) (lf 1603336999258325028) (lf 3506553) (lf 123159932829786)) (node (node (lf 15235342531) (lf 8781316788803793485836) (lf 15235342531) (lf 15235342531)) (lf 2023603) (lf 139646433148939) (lf 981884780365283382)))) (node (node (node (node (lf 1335429) (lf 105558888218688) (lf 1335429) (lf 1335429)) (node (lf 15436669122) (lf 101165002047508) (lf 15436669122) (lf 15436669122)) (lf 7986798647) (lf 12214255640)) (node (node (lf 116558232961156) (lf 1144030862041071700) (lf 116558232961156) (lf 116558232961156)) (node (lf 12544182333624451366932) (lf 107764488110142) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3293463) (lf 105563585773596)) (node (node (lf 15436406946) (lf 1130496974890811412) (lf 15436406946) (lf 15436406946)) (lf 1810525) (lf 3424599) (lf 139649520484396)) (node (node (lf 135252279746738) (lf 792710503452475400) (lf 135252279746738) (lf 135252279746738)) (lf 2040039) (lf 116553869885451) (lf 819749695013699628))) (node (node (node (lf 11074183301) (lf 105560230510656) (lf 11074183301) (lf 11074183301)) (node (lf 99740291233317385788735498) (lf 7674728321559367811092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1121531563521802424) (lf 1035922479140667416)) (node (node (lf 1279072873654468628) (lf 119853881704534) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 48934106488855) (lf 111063023206474) (lf 48934106488855) (lf 48934106488855)) (lf 3326251) (lf 819740898920677404)) (node (node (lf 26941055082509) (lf 138001863180314) (lf 26941055082509) (lf 26941055082509)) (lf 14832803997) (lf 3514795) (lf 125357211287616)) (node (node (lf 12953559213) (lf 114361557975048) (lf 12953559213) (lf 12953559213)) (lf 7315693613) (lf 1116978477548142603) (lf 954857686116761644))) (node (node (node (lf 80999653353768227677749252) (lf 1008922871206674504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 5436465227) (lf 108856349278230) (lf 5436465227) (lf 5436465227)) (lf 1720444884563509310) (lf 119852807815192)) (node (node (lf 1335331) (lf 9150621008329054142554) (lf 1335331) (lf 1335331)) (node (lf 66526426882121) (lf 7969930296323065118788) (lf 66526426882121) (lf 66526426882121)) (lf 3440955) (lf 8265096193911231774748)) (node (node (lf 8707709974640019669132) (lf 1130514568285077542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101272273) (lf 3482023) (lf 123159530176596)) (node (node (lf 12953526449) (lf 118753564753928) (lf 12953526449) (lf 12953526449)) (lf 15906513073) (lf 954868679756480523) (lf 1116987273641803820))) (node (node (node (lf 5570207763) (lf 1026943867054456904) (lf 5570207763) (lf 5570207763)) (node (lf 6107603027) (lf 101166076379172) (lf 6107603027) (lf 6107603027)) (lf 3211529) (lf 7114244120)) (node (node (lf 6778298403) (lf 137999715434504) (lf 6778298403) (lf 6778298403)) (lf 15034163412) (lf 3342663) (lf 8412724189696705167388)) (node (node (lf 12953460909) (lf 138001997414462) (lf 12953460909) (lf 12953460909)) (lf 15369789605) (lf 3375485) (lf 136354072559706)) (node (node (lf 6778593349) (lf 765688905285713932) (lf 6778593349) (lf 6778593349)) (lf 1859795) (lf 1144034160575987723) (lf 1144014369366540342)))) (node (node (node (node (lf 1597603) (lf 105560230395968) (lf 1597603) (lf 1597603)) (node (lf 48933166964805) (lf 828752501322055700) (lf 48933166964805) (lf 48933166964805)) (lf 16712130743) (lf 704536)) (node (node (lf 10256632912558071889926) (lf 9371927890719907987540) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 119311307530389) (lf 891820490707484740) (lf 119311307530389) (lf 119311307530389)) (lf 3195163) (lf 119857237147676)) (node (node (lf 1400875) (lf 138000520839190) (lf 1400875) (lf 1400875)) (lf 6241869853) (lf 3359067) (lf 119858981978166)) (node (node (lf 136902151184567) (lf 12348243976) (lf 136902151184567) (lf 136902151184567)) (lf 61030211084331) (lf 125351036649483) (lf 7822284272944942678060))) (node (node (node (lf 188423) (lf 981890278997311552) (lf 188423) (lf 188423)) (node (lf 14631395522) (lf 765702099425329174) (lf 14631395522) (lf 14631395522)) (lf 25502253148) (lf 100060390408216)) (node (node (lf 10537312397) (lf 1117015860944044118) (lf 10537312397) (lf 10537312397)) (node (lf 103367511432038939215151174) (lf 118759604600920) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375413) (lf 8412580074508629049372)) (node (node (lf 97318390292621) (lf 16845094938) (lf 97318390292621) (lf 97318390292621)) (lf 69825364451415) (lf 3457381) (lf 139650862661696)) (node (node (lf 4362592311) (lf 107756703432712) (lf 4362592311) (lf 4362592311)) (lf 15906676909) (lf 12885426187) (lf 1116987273641639980))) (node (node (node (lf 11543879812) (lf 1144030862041055304) (lf 11543879812) (lf 11543879812)) (node (lf 5302214727) (lf 909817289648668698) (lf 5302214727) (lf 5302214727)) (lf 17114808566) (lf 136347495497752)) (node (node (lf 11208532131) (lf 9371972933313251541088) (lf 11208532131) (lf 11208532131)) (node (lf 66526963769429) (lf 8781623065464292442182) (lf 66526963769429) (lf 66526963769429)) (lf 3244351) (lf 9150539909450900865052)) (node (node (lf 4228259887) (lf 138000118300714) (lf 4228259887) (lf 4228259887)) (lf 7181475939) (lf 3506547) (lf 136353669906516)) (node (node (lf 5570601027) (lf 6272559594774731063308) (lf 5570601027) (lf 5570601027)) (lf 974931) (lf 981901273039798283) (lf 8043645207327418089526))) (node (node (node (lf 1677893651) (lf 1117018059967332424) (lf 1677893651) (lf 1677893651)) (node (lf 14698586323) (lf 828759099599880230) (lf 14698586323) (lf 14698586323)) (lf 3162383) (lf 1026940568519524376)) (node (node (lf 125905692565637) (lf 16844832776) (lf 125905692565637) (lf 125905692565637)) (lf 1794139) (lf 3195211) (lf 9371972895929856196636)) (node (node (lf 2523172) (lf 16845094974) (lf 2523172) (lf 2523172)) (lf 1892455) (lf 3473789) (lf 136354475212896)) (node (node (lf 125908377182341) (lf 7969732107153134878732) (lf 125908377182341) (lf 125908377182341)) (lf 2040053) (lf 1144037459110920203) (lf 1008906378532274230)))) (node (node (node (node (lf 1409359877) (lf 8265096213702441074752) (lf 1409359877) (lf 1409359877)) (node (lf 48933166964745) (lf 101165002375188) (lf 48933166964745) (lf 48933166964745)) (lf 2039929) (lf 15435874328)) (node (node (lf 48929945346069) (lf 9150593983432754987092) (lf 48929945346069) (lf 48929945346069)) (node (lf 119311307415701) (lf 107764488323140) (lf 119311307415701) (lf 119311307415701)) (lf 3490077) (lf 10469851164)) (node (node (lf 1409195) (lf 138002668584982) (lf 1409195) (lf 1409195)) (lf 761941) (lf 3490139) (lf 12214681654)) (node (node (lf 16644513974) (lf 90166262005768) (lf 16644513974) (lf 16644513974)) (lf 13355938164705535279146) (lf 774704900767711243) (lf 9371810775139363586092))) (node (node (node (lf 79791760533807327459983364) (lf 9371972915721065496640) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 5436432397) (lf 792726996127137814) (lf 5436432397) (lf 5436432397)) (lf 1941693) (lf 105558888153112)) (node (node (lf 103914386137229) (lf 1144040757645852758) (lf 103914386137229) (lf 103914386137229)) (node (lf 1777753) (lf 936856480001851454) (lf 1777753) (lf 1777753)) (lf 3506485) (lf 85767678918684)) (node (node (lf 97318390243469) (lf 138001058660388) (lf 97318390243469) (lf 97318390243469)) (lf 12913288357382577635406) (lf 3457383) (lf 15033172040)) (node (node (lf 11732696719620923899950) (lf 891820483057057800) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 13503584176538181550126) (lf 15033171979) (lf 1008900881645305900))) (node (node (node (lf 1140957193) (lf 7114244168) (lf 1140957193) (lf 1140957193)) (node (lf 7449731143) (lf 108863999754266) (lf 7449731143) (lf 7449731143)) (lf 3293443) (lf 1008922871206674456)) (node (node (lf 11476983971) (lf 1117018059967381604) (lf 11476983971) (lf 11476983971)) (lf 66526426865689) (lf 3408193) (lf 85769021210652)) (node (node (lf 7449468971) (lf 138000118562858) (lf 7449468971) (lf 7449468971)) (lf 1876069) (lf 3408249) (lf 15435874390)) (node (node (lf 13356277955) (lf 7305577262904345001996) (lf 13356277955) (lf 13356277955)) (lf 2007267) (lf 119852807929867) (lf 9150449851752004452406))) (node (node (node (lf 5704458261) (lf 1144040757645852744) (lf 5704458261) (lf 5704458261)) (node (lf 14698569875) (lf 909828290939273254) (lf 14698569875) (lf 14698569875)) (lf 3293455) (lf 1035951066443415576)) (node (node (lf 125355399856260) (lf 138003205521416) (lf 125355399856260) (lf 125355399856260)) (lf 12765570287955625001034) (lf 3375445) (lf 11543314476)) (node (node (lf 1499191) (lf 138001997611078) (lf 1499191) (lf 1499191)) (lf 15504007335) (lf 3383707) (lf 136354743648356)) (node (node (lf 125358554259588) (lf 7969786150348663422988) (lf 125358554259588) (lf 125358554259588)) (lf 8523817079) (lf 774704900767711256) (lf 9371927874227233570870))))))
set_option maxRecDepth 524288 in
private def p16871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20dc1cd8956921b10cc1bd896f15f625c417d872a8933058c01a8065171511864968045167a00d406281cf168a01940aa81c312f2098459d8125023e255c5a98127121611844a041c382aa10c41e18377020e060e57c816c80372434496890d12ee20ec21983ed07c2065404b801b02aa056c0b189431689006e04b8183167a01c401a81c3020e129c29284ed041625c412c82fb0035082e2198afb047225bc0e982b304ba082a0e1c43106ee0f0c4bc837b042225ba00dc045006a11fc22f849900ba02a403280ab0036070c00584df03b607742a9c5730aa60f6a04bcb3d00e2011401a84330862252c08284a70a4a11fc247809701360284159897512de2bec4b8825905f601743ff8067066a25cc1a787fa929710cc0aa815b02c6258c4a1c95712f2048c09b801712160f2411c8973047e25c2486c83b07da0f840c08195128511d60228161006a0694053895f0246047c09b80cf024a2434082805f003a013c23a84a6928710c40dc8722924f06944af483b88660fb41f08927032a252c4a8883b129a0bec4a78239002e048c0d28942929b06dc5c7483b92a225344a583ed07c206544938045006a10cc5cd89430246047c00b81250472253c17d87d702de2514032815716751f5e21984310fae06f441d4b9b929606944934b99806a008401e401b8036007402a890a967b033c0698b3c805300a402a415382ba054c4b14b978862095c12d897f130e0e1e1c383c2929b10cc4a64b9582ca25825a5cb71021a24ea08ac43312e22bec11c896f002e074c1598b4b02292e4e1bb810e972310c41c183c2930309844c04b8f886610c40dc87fe971b01740df847d0a9613625c5c05d08ee15ac259816c920b04dc4824b898866096412e891d15f6246a5a2c9630302245a49ec93d168a254a5bfcb891271036606c8b7e971306944b04b8781b20532277c4db09dd04de09b811e970b2d5c596cb2d02ed2e0e0e781a29703254c0d2896296ff04d40904b7d814e19da04bc071012d0c06188827106620c025bdc123029d13362b984cc96f305e426084e50ad22d5a5bbc1df041912b625684758a4a11d25bac13f08c12dce2b084e096bf06e45af4b7181be048a5b7c55f16ad2db610c892e96d7108c5b4c4370abe15cc2b8446788ce141a5abc3ff084514662b98518897312e439984310f1606e40e38b5709bd12e649684310f160fb41f081bd0e3e063c0cb81cf09721e22593cb27068d15862b18560897310c43c583ff087610e44958b67084a157c2b984b9099a05dc0d680eb024e045c0a4870a96cf188417387448a0315cc2804b578ae613340d44b3d8246255a3eec1c10fb9202601c8b3d020a2d5c49447dd88621f740db81bd108d1f76218880903721f725b2c409066a113a2bec1bd0351120e2bf857d166111be241856d08dd2d86494839b12652bb657688ec929b097412c894c920f2d84483890896c710cc4ad8afb12b12d860978129127525364a78afb129912d601b805d096a026a5afc17701c606a2265c57f09952d760bb8b5b965a108a5acc2ad115d241e093890695d70f6c21b8aeb0aa111ae235844e96870f6c5a1853088c300ac029445b80c204bc0b540038946129c22d846108da13b4001804096af033c0914b55886608d25a9c047025201840024b5195f625fa5a7c26112bd12d6245855b08f512a623084b48007000c104400582b210cc0b48b3b0966001401b803b08b6245448d84a915f6046c1cd891c969b01140238928930b02dc4c244878ad6121a5a5c37704152d2659d8981130d2d1e2b68496968b036409144e78ad6139a5a1c57f0aa12d0623084a6967f16042a1c5730a850406253805d08c211fa07dc0fb001e040259ec0d302092cee0b4805d096615ac23b49858052014a4c0c43304ba09644c08afb1309043606b810c96730ffc2268b1795ce1082315c1df041d15be226846b8afa11ac264c56f086d115631582cf0c4d0f061e0845488d311a426440e3962e132a070c0e101c60fd259bc28d0a0e1094233c4670acd2c4e18d8b12966b0c741a34b33814e02ba598c3ff089d2c3e58784ca965f05e4596c55f165715cc25c4b298abe1092593c52b08cb11942b08420964b158423284e103890ade2068203056d2c8e20b83f7032e10ba590c0db003103f606c802b01f92c7e205844e963b1374261c57f09852c6e1a285010ae614a225dc4bb038e11942704b198afa2c5e2bf84b6962b05e406ec43701ba12ea589c26506892c4604a81868aab15541ed449d893a140e2b185028a2f145c2bf849a961f15fc2ae44c788ca131c0c34b0d856e13fc285c57f0a152c2e24e8b098ac612ea583c411059a025415c4b058362110a581c421068a15842b1852a96030b0c57fc26d05152bf6006801503f52bee0f1823895f3128c2b584b295ef10c457ac1af088512362a5848c95e710dc29a80dd8ac615d206dc0db01ba0fd2578c3f7082610ba577c34d08852bb647d82fb120108c60f0823095d715fc2b74ae98abe14ce2b98532826304c421b84b10a9e15da1c4c3ff07120ee4211844d15cf1574572c57f0af92b8e20182d308492b86202842484f709e413d801895bf06dc0d34add86220cc413882fe95b70b241328ada905720ac16582cf102520ae40782e110551fde56e87e505c21fda56ec2cb059e1fa256dc2030451) (ReplayFast.packedGroup 6 0x4aa01ec115007a033e00288f6807b00f4067800515da2404224843308621dc2067c005120500f608681370246033c01e83ed07c210c41e1819506ee00144788aed120223ac01c894d020e01c40c0820a826f0694095c00511e5045600288ec821b04341f683e1032a25a40e78198821b0fb41f08195078e0014219843111e223ac4818aed1202060422487fe820b152c24241018dfa06e438740d18706043a04bc4e708d9017601a805d08ee15ac236804100020402010c045004100f60ab81611289008603881810969006e0918017086608e2002c00500ca019c00d892b126a2d541e481148037034400d81a512ed006e068801b000a0194033803d0042025c5aa8433034a24644bc8971073604145ac8974820b001403380d1034a026c4b940d1803600f45b88959070a0842010c02112ca0f244be409b869e09a201ec01b16e200f404b809b034a10cc4bb891912f20acc5aa8153115d026e219843112ae24544af896105661124459409780362dc404b81a512ee0bec09b409792be0bec5aa895a807b0014033806500362dc401e809707922e0204bc1a512e500f64a983c912b9001600d8433012e00144988afb00420452002c097000a006c5b88b4d006a026c068812b00ba11e423e856d0a96125c25584f70a46057c010803d01520574082403d8866057c57d843102d205b40d2897712e20e6c08688d30012076c0ee8323088e00f408d416d834a25e20b4c4330862255c5b1891512be2584224816d11a5057e4ac81a512dd05760548071034a2462084c48100b9026e04b801b16e204240d2809a81a303440ae815f12de00844bc40d196e2255c4ac802101a104ae2198169130225fc5cb812a82d300841e4897f04a625f2084c43312de25dc57d82fb12e1026e5b182fb12bd025e00d8b71169a00d40848097013624e4494816902be01720a9c39b12e10416038891481370414084801b16e210cc4bb895712f2026c48c82b312e20e6c17d88ae8137006c5b88b4d012e00d4082810912f2255c0af805d086608e404d81e112d9041604b810900362dc45a6803501a2017423d847d0ab6152c274852302a605a400d8b71006a10cc5bf81a5020a257448a895f12b60874159823903a6081a0b4c0970212006c21981150472026c0f0892e82a70f44002411580362dc425c8b61127104361cd822e820b24544af82b308920bec19f40d182ba2e5204dc47b0ab613a40e98017006a08645c98208812f042412f825d130d0016002896300362dc40028953034a24aa01ec3b115d500862188386800b006c5c8801b16e22d3401a8433086204140688115000a096c04b400580362dc408a80050892249c49b400580362dc40028915034a2442002c01b16e22d34082803500ba11f42a584d9013606fc0bf84770ad612cc2368115087610e40028b4b021a00840a48169007a241c04e8985121d001600d8b71169a069425c81190009045600d8b7116fd026e00d8b71020a00d408a8b7f006a006c5b88105022a2d34219815301360e6c04b805d08f6156c27481a5126e24cc57d8239122224c40e981e105662db410340978866098404b409b969a24a45a7805d122a257c23c847b08fa01c42b6855b0a96125c245852302da2d8c15981b7013505b6224807105f60e641ca80a9067a0cfc18e82b505622baa0a9cb4d086610c425c87dd02fe06945a7891512be01c425a84490566234c17d8b62812f097c04b412b95f6260a08acb71169a10cc21880d1925a25e44ab897701a2246402e807108f215b424b84ab09ee04541cd82fb045e076c05488d3001207741918447023604ac575411581a2017423d855b09d210cc4b8811515f605fc4b782b3096904de5aa897082132e4400d410582a6055c4ab40d18866096412e897115f625ba04bcb511305006e00d80351222244c4918045012e2e2406889150246005c082892502c60424080806500be241448b410986ee0dec109891a820b006c488892312262e2404b8045006a10c41e18377020a04040b089188203040408340d18036248c5c48913012e244402280350862056c068892507860ddc08384a70a4a11fc02e810580ca019c48b83c9123d034600d8923122210cc2188b55123a0bec1cd88d30892246204bc0cf01a6048c48a401b87da0f8441d801b012e06040ca816d030604dc02f8181038601c40c08161006a10c40d2820b021204141bb80cf01a20f0c091893d12762584484844916ea03143f0420b8866129c25285250ab6123c26b809b037e0cd419b87d701921fea09bc18102da01c40228161006a070c09b80d1020a129c25285250ab611fc24784d700ba026c19c81be838725ac4b381cf08ea1f5a0c1c83b0036025c0c0816d02c200d403281830386261c0228161124e10cc091811f002e049411c8b3b04b6260a0e1c03502c20604032818302da01140e1844904c22e320e1cb4916fe049408f418388620f0c1bb8183021105b60b089371012128c252856b0ab612cc26b81bf089224e41e3892b00ca05b209bc431034a24f409b81cf0fae1f8405383330d5a031c3ec413792aa036449f4097925a20ec59e83ed07c206544bb801b006a025c4b48461026e25e41e38b4500ca070a09bc92d008a2cf401a843302c6098424c8b45121a041c253852508fe13b402e820b00be25c448582fb026e)) (q (ReplayFast.packedGroup 6 0x25e61da897780ae004411945b38b8203cc2d94975961605e2099c0f30265119e2338ae292e701fc404497185d6060a001c013001a03fa000c001000525be017809092db0cac15148e5881a100c20488e48a070204281496b862e2cca4adc3ff12b5259e1c0821283ff0cb40ff496587c60f7c1f483ef12c703840874961858e0b34169889e92bf0eb41b1451788020d5428b842284930c6c124493b9276108a4aec31304de0a2a4adcb1708950ad615a834892b303e4105419587ca0fcc0ca4957819e110a4aac2b30131254e0dc894092a3046456f494f9326288c10e8a24929b25344d58225152d253610f82171351252e2018424928b08745584943844e2a8a476c3af01e605f41b5c8ed06d525062418b56927f2d6c0bc48d38626234a49ec42112770c2c2ae493986ae0e9c1b2420986e6082249bcb2b02f924d610c8a9a8a830fe42a0493187fe112a497c1b9166124b65978426925724944d544bb897605e2020c5010a52002618c8346800300240008040924f0c442354925843a088c54b4923876e110a48fc07f0525052e0a58176923b26cc525809d1451246e23c858692330ca422140038006041a48bcb1d038d07560ea8217040d245620d82a6922707dc017820a8a3b10ec28e49119222181403f86d0922301e404086608a2f157c29983628163145c0584903875a240a487c3d906d22436476817892171424484c47502f5241e1ab83628fff0f5c3ff490588360a92481c1ef06c5240613b82a091ff0e7459f844a8a070c64281424d86ea10bc12648fd934229ec10c8a7c91f708ec53d48f9864201ec40442b188320ac247bc2b5068d138e20184e291eb116414548f3965605e2478c17908ea15a421248ef86ca23b61f684bc91d701e40bc454d8a9a0e1a474c3b10981234e137828c91670c9c27b483b88222c42404c26d058e0a323ffc28d0fc305e43eec4750a11160e1ba83ed06c5131e26385828fb3061c23485688a6f14dc14547d781be043a356c75103de1ce2073c3ab0232132426581a681cb039407383f481af035c087457f80ae06cc02a457b880e11322bcca25044628822bbc1c709be15d659581768907120c2ae457395d2108a2b8c35706d115b611f823b13b915ae5b48ae088df06640c142b588c20e12013c0270569020e1128287007e11bc0414563876a015a2adc03306e603fa270cb0909c115660de8ae115ce113a298c26d05820a321e4c3c90a61140e13682c116ca0a3428185828aaf0cac22140938656070a046c093001a0232293c3ad0a4d146628c8529068d155613b81c28aa30bac297454f83c6084a2a6c4630165152e23d85448a8f10cc22145418766110a29fc3f703ff06cc1da844283f307e400881fe8a7b00b40f081fa8a6f11641c2453586660c441a3452f864e09dc15143a1874e0e82296c5010a660d8c1ec828a8a4f07cc1254307866e0c1a1edc277037d06ae0dc81aa873f0eac26483db073d14960dd81868a4701d428fc4ed099e2c240bc45118ac2108a287c2c5166d141e26684ec89fb07ac0e1430386660c0a27dc045009212d4137851b0a060a3227cc3ff084912e618e84b889ef09dc11744f58a4213ce23b84ed808a011c0d644b5862612d2274cb73038d139604080b289c70b1426044db8996126a26cc045008e135e26484cb035913560b783d28743012402383a089832da421244b9808a010c05843a186ae0e8225ac26f060912ce00680f8896300b402a4209805e03fa020c209012e0102256c02d00ad12ae197844283cf079c0f283f488e7073422140dd81ba05ea1cac0130111099e113803f08e60e5413343cf879e110a253c35506d104fe015813f00ad12960ea820689470c7c1c3404f803a017c02744a181c6069a0a2c3cb0885050e0a281430885127e1c880fa8933005c0fe445d87ee110a15ac2870105041608282b482970c2c25b4147829610fc0a340538056050c05d8052861b1174186404f809e12b408d4497870e11e40e3449580560152247c4c3096d122e1c284610689121619f8b0902ed0f9e25b8176832700ac02b418b83160f9c0c940038076000a010c161004100160028aec808300d4020403f806a00fa08dc047023502a602280a8841300ec104404f8086013a103c03b040d041e01c8106813300dc04c44818ac6155223fc5630a1d11f62b184f288f7158c29a43838ae60e0a23cc4e509c511de27284d488eb1394260446389ca1282230c52f0a59117e297851e88bb14bc28844598a5e141a22bc52f09f5114e29784f4888f14bc24f443b8a9e151a21bc54f0a7d10be2a784f887db153c29b430b8afe0c2a1edc57f0a810f262bf853c8783136c2a6439989b6149a1cac4db09f90e1e2bd8436870b15e421b43838ae210da1bac577086d0cfe2ba8436867315641ed430d8aae0f6a185c55107b5002e231800a8613117c00542b588ba002a158c43107810aa62188458854f10c422942a58862115a151c3fb05450a86219830a84b310cc186422f88660c22105c3f906e9076e1fd82a883a70fec15241c387f60a820dfc3fb054d060e1fb842e8303078c106417f800a24020b6c00511fd05a600288fc82bf001447d415d800a23e20abc00511dd054e00288e8826f153c25840b7835e0522014c0b7005104362b58494819f001447a403d822a033c0d2803d16e2) (ReplayFast.packedGroup 6 0xccc41e404180fe0102606c329045d12860bb81b90941302e41c882501862062604cae911b92bb6199889510d609945764c0582ee11d42b48c04980f100c3b24c0588462d5c5da4c03880222fa576c1ed05aa2b3a446c32d08850b1e44682c705ba0b0c339488d911e199c16888568c8f191c412481d903a0b1440e82df0c7d197632e82c505be19a2163c863058e196232ec65d05a6221a418c88d18060b7416388608c8f20c416386469187220c16788c28cb70b6c173865a829710140a547a18f420b6c16287a28f431eb416787a091172bb442982cf1115207640682cf10391a2634482dd11092236446866505a22152601c657058619c2319c7b10f6e0b1c319436b86d605da600c80f0faa025431e4bff862a0cfa5fec35712052fee0798b8497f3068c0c54bf786ae0e725fac09514911c0607987008fbb1f744ae4bf3862a0c7c44a4ba584de2e925f8c32f05452ee65dc856a97df01d41514bb9857e2ee415147f585961fd25f6c0f306cb0e9c1b24b9783d62e5a241c3ff090513f619a8940829703cc1d7814b04d603cc2028177097a11d41f6856906d213f4212493d875e0e9c3e744e3863e138a465c405127914363ee8290857305e428682b89143232c4504b19862a1d9a44bc0f30e1d120620884808a730c64188889688a7114c29c451986220b3428c8adc8b6716cc58c817690530ccc4144beb87761e6a270c4e102f1124e59584928a3b14741ce400b8732002a5f4c07f16291f161d487c48a3709c4198851b06012c6e58d884b059a192a42dc66b10b60b1c3284bc7978e2b7217cc2f90a2119ae16182dd0cd52c6e16482e30cb5030e0f6826505aa2c6c4ae405780ae00b40614be784e20cc45834b8180fe2e02448cbc912f1141618f8890848f09bc11682d503da09941458247085e14125f2c40516d51e4e1d883a90f251ebe1d883a90f5d015e02b80c297c7003c00b81fa91230c6c18a889097c313041eb853697930ea45e447bf87520ec43df4bdb97c22f6a5c5c2d717152f8616c82dd10e12f7645082e50ccd207e5ee881e97bf2324137889e97bb0b844064bdb8d02195c16a866495af21c446e88db116e236410183bb15ad25fe5ed897f17ae2586332896111192f6e5ee8b8b17b52f76444889f059e213a5edc871058622da4acc01700220d6c4ac4bd985e6070a5ebc2e505960b843264bd397a62f5616982e710b52f4e32882cf0cd52f460f08232979f0ea41d887d0979b0b2c170886297970ea41d887ce97930ec43dd42c184d60b02414c33510512e5e13581c285f32d5c4c3855d15ca0be45cb42c1963a06fa07cc0eb16b9036e06d80f880830b0402047c98a2e1f2259ac33516691436595850c8a37146c23f8b06978f11fc28d4bc5840629c25e1c3ff075a0c6c2604bc185960b8442f4bbf81e61c1a5dec0f30e192eee19b8333116d1bc65dd88c9062e1bc25ddc311063a1baa5dcc07516292ede0798704976b100420188be976725d40594bb183c200c40fe45118a222db25bac3b316e92ebe191831b0de12eae18d8baa975b0c8c34c4bab86461bba5d4c31b11ad2e9e1938277006600bc0df4b6187662d8259fc3bb16da2cfc2bd44d5876a1352592cb25084515ce1d38573120d2e96138888c97470ebc1c148f591ea14e25d0c26f173f09b44584b9d81e61bf25cdc40109812e5e1dd840708952e560f9852c97270ea44bc48cb86260c6446547ff80fe1ffa5c8c3ad07050a4e3f08292971f103c1854a4b86b20eec5254b8d8fc214c25c5c2c505b6216a5c4c0f3165a2b825c0c7e112e52dfe1aa88ef91de05da1b2c365097a05da1b2c35707da0d925bacb610465037607980dc86eb0dd421d8b6c96c3005c0088b6096db0d641dd839c96c70d5c2c1424b809a092a3e2c3ad07621f125b0c1e903c225625adc1fb04152d6604087fe8d9f0c7c191831b0d9d2d5619186b28a77242429d4b5382ce05225a8c35703e6257a3ffc7ff11e11b861ff84030dc120ce2018832969f10042114b4d810205e2020c335008214c25a5c3a909812d261d684c0968b0cd447b4b3d95e60d9226dc4db09d92cde04084fa9667029c3624465899e0ffc2324b31835e117227ec2bf09f92cbe0db8a20837706ec5104933880624ca58ec07502f12c5e03f817892770d64200893a93e70d6420389f2962306e45ab8b0f034d2be6091801704712bb616282db10bd2bae58c844c95d32cb4213451187fe14442a24ae78abe109a2bcc5791325182e040807f0c1525f616c897c9563242c148450f84da143a54bc01101fd295e0d680e302ed27ce4f983a28907120c2124a4b84060df21d1c35907760e8a515c1f11601143e04084030a1d28862748ae093eb287c5158449145127ce2408544930f0e0c5b7498585aa0b5c44049838102242c149498188260a924bfc2d505ae0b04430497d85aa0b04326454d810215324bcc3ff098125965b4842692670b2c260455988161562494c32b12010c1e138830686070c441814571874e15c22d9c1bb163d14c618c853089f70c4c27d401b808a01244998047003624a21bfc37f12c900ae0158979008601241da83b30b6603ec4fa45b387660ed42d9497992f200ac0218047076a0ecc07d85b313e525e64bc8017046525e61da811c80030dec000402b92f20ed41d98057005616cc022804914ad))) (q (q (ReplayFast.packedGroup 6 0x1444424423d96f6078e1ae823c829f0ecc0a7820b06ba048a0c9c8e51805039e19a848a80e70e2c03940c383722bac0bb407381b2030c073807317962dd43c6870d09ee0be2073c0731062039a039c0d901ce01cc0f183f90766064c15f8c0b118602e44b6826b127621fc16788be83c701cc16380e680e7064c07382bf01b20ecc1fc8347181601cc05c852e80e70364259807303c512ce5ab839f8ad20d2623c824c868f039c06c8b570ad211e419fc24d1039064e07381930f1a2f343bc419381b20cfc3e580e78716039c3c6870f0f7a039c5e7878d03262dd406184f683270d1c18a877081cf03645ba80e703262f2c38687c305f30be40dc87850f121dbc1168b3e85f32114421883902320eec1168315073d064e06c8b7501ce0be43e184f90ad211e42af8b2b032601ce039872b045a1cca17cc4f90ad211e43e1824d03c71e6c3cc879d07520be2073c0d90966078c073872c83c713e42b484790b0a078c1a44585849a1612259c0d909661c34073c7350eae0c7c07345858f2e07b43ca44b3818603645ba825907fe10942b484790abe2cac25983ff084a15a423c855f0a0209342c247bd8762259418f87588e5b1ec40f687a88b0b1e5c4ae879889670d240c9c1b9032605da235c12703890d26095831f0e4d0d1e5da84c0867f1c3439a87770636039a0f1c4f90abe2cac0dc81e302ed09fe1d8833e81cf1e240dc80e6848f03ac242423d876622a211cc239151227fc0968a68847308e4093812f13f508e64fb812914cd055e0dc81a880e71ccc039873081870cbc196897f065a03641978329061e0e2c13f823d0372030a095c3b112f1036606581b100320ecc06c812b02de055c44f412b87f20ecc0d8832f088610cc01e8b61047103660d883b307f2036422182f50e59036609581b100320ecc06c816f02af03d4098c123029903660958329061e03641b980eb0766161417a824702622f2c40588f7056a098c576413189f2159c2308349077211ac3de40d982560c3c0e780d917b625845c5813081b3036417a8a6315160694549413181d6059c44587af023204c2009c013096504ae0d8801907660fe444f834708860bd40b6815302ae2f6c096811f02550d261e982630692204a1a3c329061e0ecc00c81b1113e16141d9889f048e0ecc44f88a1107a13e42b3846111220d1a3dec7bf130d11ae4ad83331792261a061c0c30f7e25e446d87bd0f81030e460846b01851ef65ef88d9119204643de4247979e2594455824711b923064a0889186662242454c00f002e2d6a450c8130eed11ae23580e711a1227e0b78150848f239c442824711a91ef611689f288d72f2c061833308d6101c07388e28b0b207c5ed80c112c1030e3de87b10b0a030a41ec75711521e22409c7bf12f11cb64bf816c8033006405e872c9017227c43888c903da1f740bb472d83620ecc1fc84430af710cc250c235007900661fc83b30942006229ec32f17b102fe13d8bd880330fe429e8019076602fc179832f0386151e1f58442817f0064197853d017e0bcc0ed4539977622c419a88c88187030c3d444a18176302a0f1cb570ad211e40c9c1c5024e2c4200cc019032614f40f183b304160fbc2504511836e202a11ec2db0a0a20f41ff872d11d208f20f1c3b303c602f41fc823701762c6a13fc81f0a722f3c4b2878c849b06e40e341e3803214f41d989588183222c1d5898680e70eac288401987660fe40d981e300322234028c433046e00f200cc24d06ba078c028827f03c6093411b835d07e20fbc02881b307660fe458d80c100e60062126c97f076614f410580f503c601441c5827f041e0932292ca93156e112455c427f803209fc250424d81d60932250c3290541123e5d28b9f1129078e0d983b307f2302c4bf81e2872f05dc247852483c70ecc1ad853d041603ac025839703c6079460688a0872f0fe41d9853d07160d6c10580eb017a06cc2a3824d8a0a012c176824d10262ba40bb84b708ea2b941c3857b07722b5c0dc84a116ca0e5c46048a98ede091c3a348a18a0a09344098829837215da2bdc177037212dc572857a90272e1441e424d9812204c574824c8fbf0dec3c247d987fe1f6427c47d38e8e09943bb472d90521cb23e7c1b90fbd1cde1d488a88e471c8c0db87368e2306f40dc87108f972f5c5e947c384ee303229cc53911410d160dc8b2482eb05cc0ba423d8f8608f41a289530f9e0eec3e5434597d61e7211ec95b0f9e1f2c1a287c117960d64203823d11fd1f0e3e187d30f9a2f3c18d8b9a8a7b14f42564bdb8f4225822c2c7c106661ef20bac17500311146228864b05ca213a228c2df05ae1942225c3a909090d162258451080e06e4421423d8b0a1184572831b068a08f4264424d91ce0934442453d83660ecc1fc8bdb0a7a07841978547046d302e44681a3019d2f7618d8bdc8fbf06f43ef4bdd84ca0d225edc1b307660fe405e8b1b807a110a4b0cbdb12c109361d482650499091e1d482468c8f207432342b784e20cdc15b48cf865e09ec00c8085054520f62828b1b1079209659684f8903f303c6058bdc90272ba4409457b88a215ec467833311b1204e44281ed11550b6e16d8819104a0b5441e42db903e0b6c16b8812981f221445582d511b9302e16d82d710e52c6e6078c0a92fb25f458d4c11866a0ccc3ad4c0f9072) (ReplayFast.packedGroup 6 0x222231ac6350c7523860de8b6491ab14e446a44e5875a23821f8c32109c90f7e195891a82730f7c1f840fd827203f200ec05f003902de0b780b683ab0aac0ea4193883e064a44fc3b5113d202e021880a92b30ed45bd495787662d6a2a6c3210a9904ce1d7813283270ffc0c9489f835e227a418c65b106119ae16a866a8fb7077c0f281be805f00bc590425b805a07840fe422184421f6c10f821b042e2702110c25b12ae089411089c492af2b2c11389be84b7096c566492b92562a8a1f8c3e307e20fa433f452d863607cc16b852c81ff03fc0a8445388a62b6a491c3b511150b660db883a80130b64004491b85d60a8a470c31f172923761fc8922911f0b4c5fa4467876a2bd2146c355075a2bcc481407b864201ec233828c8aaf0fec2ab425b84b62b4212fc1af04bd22260408321015d145e28b81eb169e157c1cd855c90b70e9c1d7879c9007223c16f86728cb7200c167865a9007200c16982df1095200e32582c50c99197e4be885b109e197c1688888824f200c09389ea811f0254052403180620a7c57e808e913706e45b24899910a21cc165886281ff03ec07f83b5170d1ace03c807f0d650ce61aa840d067120fe2008b5c9007012c0938a37025e28fa0f3c1e704191ab6356880303da1d02401c1f30d59198e48d808100f2198a3ecc32113051f5e0db81bd1035020e036808289270eb41d488e0821306bc08440a580f2029424981788cff079c107456d8a72237228cc1b702cd1126201875a87830c8436043bf802a004404443818cfe226a163c3310a3103de5238a25013a26ba04fc0f7013e283c0518994813f028404f899284bf05bc0e8425b8fb6088c4e34255864202041494251876e082a127c187055a2c7a109c1bd012a0b4c3ec4165858a05920d2c2f30545059613681f3063e0a2a096c7bd0abe2b8a084c3b51085037e1f883e30319017609681bd058d00de1c082108043262401b810913c600844ef822301bd00de08489e3006e008412740378212278c0d28165006e27544c489d313b601140b0805c834b019c4c4416586ee00844ef810913c6084c2a781df0ada2782010c9d10212278c128803713aa26244e989e513b6019c15980208213262408483c513cd037e5bb89dc81a301945cc403781a2279c4e880371311034606880df13ae274c0d289da8213096c01a89d113a627944ed803713aa09540b28449008a042401083c105660efc4ef83770421096e12f825b13be06044f04037806e1f5c12ac06500ce09544ec47d793b605944f2844904c2274c022810907820efc1bb87d7034a275a12ac3d113c5093e127825513be27844f383810a9d1f6e3ed89c3043a2b3a3edc2150432272a3e7c45117160b9c170865e8c5b0ec431646a585be0b9444c464983721d6231dc803036e20fa31ac1b9037a1f6a163c12d036e1922096c6350c7504a63e782c6824f04a4096812713d904a64f48129147118a630586668bff17fc03c807f0d4917fe31480810bfd254e2b68a2e92832504519824313c52506122823b13c124c6018809084cf019c1334207858a2172003c007040d246e303807f0da518d60dc8634851b09b4162828c920f2b845878ade8a3b0cb447242ff845a0ea428e82fe920304b40948a1491ff027450f45458a8a23fc4c58127131d23fe094812d133515164c68999025e268a240c3b508b90e761d48271045a12042a2839c91ef0cbc0d8834491e30ea4477c323070523a648682f891cb10c422148e387ee0fec17848d9875a1e6a461c40516b914565df877283b3139c28a4097812e0762460cb69169d21261d78848917f2d0c1b148ab86aa160a011c067004522a61d38b6282cf10140b3489b91360b94331467f85ae0b7c33f48a180fe1b5a448c0810d2107160db8adf038a045c5a9488b87f612ae0d984aa909303cc3cd452d8a5a2ca224cc00f0931210e1fd8433064e110a41ec3331261207e01881c2823b2bfc1368b0c813306f40d3400184be0002038c07101310396072811c902707f400a8088803b007401f480b808e01144f7437f8d921b0c19986c081af0dfc06b820a807300dc01c8188816f0ed405b47c3864a0a823dec07f11e51e6e5ae83d511dd1e661f782a08c671e8431940f181e205da3cbc323130d102e1918964872f102c1cb4111875a237a070c0e10221075612e81d483b3095c0ec82068107007c04144f18a0213c23cac32712011cb618c8b808b0b107c17944c78812131c5b2455580fe23c2288c40311e113de48d824c89d3098c26a44e1865e2c12245c31905ae2c9a1cdcb2b06160e0c18782c086f726841bd89aa868f0e9c5fb43458862150217cc3a7120d0b6e19385548047088c011803e811700c457e808a847b00c40fd418f92ea25aa0b3c4e90845053e03c88f08263138412640f7944e26c404e8a4881b30ccc58f40bf87e20f8c0c7407384de0a42027c31b1265006603981b301b20ecc1fc81a30032033c446401980e600640d98131029e03d402780f7065e02fa09ac1b70aed04c603981b3009e0cbc0fa83b307f20144221404f871603640d1807303660ecc1fc895701b2068c03981b3024a00641d980ab06520cb411e80f5026204d406b823502ce0bd41e3804f05b6207c4b083ff068908f60d983b30479013e5458aad1506282c4d88ab902b6034c1cd804e858f)) (q (ReplayFast.packedGroup 6 0x22ca2acc3230d750a0e1ab857305060c2a287c323062a1ba2286c31f06361d3a27ec07507b509861918260895f0c7c25744e986460c7c36a4261863e0982271ca430142269a1cec3590739131618f84c48993229416f8684898b0c8c36844af86461b4a245c80105ae1fca188c6a50621120e1d983f91609114618d831f0fe107460cf81d0884b0c8c18f86d887830c7c5aa437f863e0dfa1ccc3230d3504663c1871d0e120464398414d829a05221a2c34500310e5e1d883a90f4d0e26040802082330464483437f86461a4a1b0c72709c61ca219dc4010f990c661d48892862709ac5f743118cfa0b5c33042ad864a110a13ec327045d098618a86cc849f09f4119825884270b3c1738616840f0ea41d68874838f23c45ff86cc8377207c15141a985ce218a0d3c803058a0b4c3334185866e24ba0b2c3210a1d052e19083130dc9040e19183150d810366189826f0a1a05e2069c18501b2052c389816501a6040c329879510b20eb4264418581b21a42081c4f90abe133408181bd03521e5405381a710cd040e30082130d7d034e0b2871301b2034c4c681bb120206f42028103172213142c0824f1095040e5b78b2b1699034e0b2871301b213e42ae8ae5038e034c2bb810306320c744274103880a2d22069c4f90abe133404c857d014e15742618405037a06140818559167209841a0820701a60c9412c82a1030209ac1f283ef0aa60e241aa835710f5034e20283c1109a13045d18361074e034c19d8399095d081e5958b4d10a1071e20286bd13161b120b2c71301b2081a0a5c0d90a2e1f5c0a58165040e0ab418881c710550c4627c84830abe15a4266879508f206a41bf80a7049a2042156c1650a2e1f5c0e388150d6224a41d684c91021081e28b88790d9210141d6832316d5059628b87ef0fd61abc3ea824d09be0eb4477414b81b2052c0b281bb075a24044c341bb840e21420b2c14b0a2e1f1c42b414b81b2052c28b84050fae059427c855d0986061c0dd8c0082cb288440d414b8a2e1fbc3f586af0fc60ffc1908b4881b3059428b839708a2036444c87f70e7e0b2c42e832f17820d5c1d381bd05ca0ffc0a589270c4e042432740d9862213e42ae8ae5084a06f42d9873f01b21e540d3c1bd09f2157c26688251712069c07582ad0f49109627c855f0fd61fa421281090f1e0c6c5d144258fd213e42ae8ae50abe0ffc3f3899b066620f45d18b03077213a43c74311865e145c43c87ef10e6220c20283a706ae10942af855304d62e245dc87ab062204244364451872e11441cb848b09fa13e42ae8ae50e7e238439d45b389f21574572857790de238442e44fd8a2e1d22245c3970a2e1fbc1ff87e90fc6122c19a87e4872f032c0b242ad822e02da0b2c4fd0a2e1f5c0b287ed055a18f4109880e855b194c444819d12d2248c2bb86270c9a03cc1cb82ad0b6515de10987a301e615da329c653042621723f6c5171036196459782d310c5059627e87ed137e2704406881d080a10942af850102c927064188888937f101442885550ca51fb628b887910ae0eb427188628aab0b7c2aa44fd8a2e1f5c3f787eb09fa1f5c4df83fb033a25a40ff87ec937f0eb43f184e30fc913f63f484fd0fc9131e04a84c6924f0ccc49344c9814e0c5c26484cb0af9219e599886687830f044df86bc931b263435e49bf86420c5c42647d7836e1f5c3ea41b7836e06e43f749a38d221c4c30989990e75145e4c0898e89c30fec270414d892a0532182c3550802145a058c0b10609266e3f483110fcd1fb63c787ed01e62cb24ccc2cd011d1fb63f6863715c61f92361c32306361b0a4cac819036e1fb211dc995133208fc11d8a0293332a641228a06932b282455582431535018e3a0874500c61cf2034c1eb00d121de43b865305a62172160c1eb0582232a42cc86b0c9e0b4c42c42b988220ae248bc1b7122e20ea4c7c2b10725263636382c50d7d257e2018b6a91eb242c4b9452d854a0f943e1416582ca203a25dc07909750c6619083190d850d86201826d098210842af85010aa60d8457f43d7863e07cc29683d507ae23d44af498b89ca2ca24c4c2df13110f9e5c783e687830c4c1e04063845a018a4c4c4e515cd135e04084d700411f1e16288628caf21540f9887682c7195c3e3400182c600024c1c3ad17fd0ae604a82b887b70c9c1ed497d8a8a08e4050812692eb0edc445446b836e11ac56f49319262294a296c3ad0a5922ae1d688aa882b10540c1496b86560d422a5c93114a10d1e20084050e3901a619781da80c70be42a5834680c30184504806913f90186030806315192586021804913e1256e19581da926324c415982ad158524c656282af1591135e4b789310415056e18d8bac82370eb426b40d381a6056c08d48ff91fe269a000c05f000124f6596842092030c8c18f86bc90c3240401046578f9621c416686568f8f1f2c338886105c622da278c2ab055a293a161c93d0f8e0eac46f422985862c04278822892370d5448148d383661a82302c3ad0c0918a61d486d4838f071c5b98b568c17182c31480790db1024600a8011012118ee05380810c75228618b80a700f225d405747e18fc2234a304c60900f22282304c6650102182224bc1b7092d1e6603c813082af13242658156887f110421f879904151196232815691130e7c27c463b92ea) (ReplayFast.packedGroup 6 0xe2c30784510f261002069c2e10016034c1db83f90a0a2bdc05e889e81a70b8400580d30362107c19e456b865210cc2414505883e0062069c60f07f20b8400583b3036211ac28280d307521f3c2b540d38c1e0fe4170800b076606c4235850517ca141420287af0f7e0ec421182d70f76157c13785011196034c145460f85c2107c28e81b1001514761d983f90a3a0062301c3a90d510b8631a838b068e108c2af860f05c2180a307c69111e21d12301c6370c6a183c31986028c6f18d41d487450c670e2c1a38633084518d630786990e321014211855f11e21dd2319c56708c22f72308c0cf08e5183e064800a8c071b0c4b2424b8646092a300cbcf12c916de32487268b6b0ea4318458587fe1f145b5457d859a2cd21c0c38112c915b61e28220870323041c040e987ea03a413d407b8e721a4439d861300f61d1a2a9c6a1009a1c32027c04f0eb90c36208830c8a8b0c6c58c440188022592088c3a9022110062008b6a8a87150c36582710d99150e137826d0db514e60f988aa861b0c345f3440f881e1fe42068804881f103c20888bc893b127447c4531916214c446444e997420a4222ac4550cad01be274831f0abe1584037451990c2284a082c41f020a21da245c3d51679100620084050915049e093809d0a89138e1e183d289870b4455243bd869e0ef2235c433123111560f781ed11450ef62718a92855b10cc15643ab8a7215b446a833111890df61d9820a86c323fc521434586e60e4a0ebc1d70f110c4e1dd8624842b0c4c10a821904462b02189cabf136e087455e40ed8c3a03b431142df84ba094c4e242c19282254c51642bd865e07e210ac9b9042a26ea114c229058109d615e89a084e70274522416384e6058a109c21304e909ce3e5827285b30cac57a40a19506028451e42cb929a0672160caa5128a26c215eca7d043a2a02142c1f9044109d631182d10ec5068649581a1126a26ba139c27305c60b2433842738d020b4445b4229845226bc10d89aa8453087c4a1420585662aa20ebc22d0edd06760ce8a9c838f1c5404a874a838b102452541a1924a08544d4419d93620864552418783da08a20b3c43306522372077c10301de0c5419186ed0db6292c373411986360c5419186e2820b0b9c167866c81e30c8c18a86a681df0c5422440d383d60d4c105406f8752071a02ec31b16d5009e1ab8363172e0c2a012c357117d002e0128027001615f432a402780160b9c169885f004b0094013800b0c720b3c31b40278016009416982e70fc9009620284230abe2cac01380250016107c31983ab17ca0174142817880bb009c30a8025004e002c02e82df05a61014211855f099a09d202ec00b05be1c9c013c0250016009c20284230abe2cac2b082bf08aa0eac0bc80750a5e01741678bff0cd101765ff864e804f146400582e705a6203a012c0250016009c20284230abe23c401cc603059e1802013c00b05ce0b4c01284050846157c59588eb0d7d0096005805d01a603c420284230ad211e42ae84c30abe133459581b3015605dc0bc803901d6009401383b70389009e330828507522f92012c0250846157c2a18357074215cc077855300de075c082802681e31014211855f16560afc3e583fb02f201d44b683eb03fd034e00580d305be0b4c3a540d380160b9c02e81b307f6034c1db80f10a3a1f5c0b340f185ca2f5202ec41f001603c4323841f033a04641fd862703fe01744b441198c860b2c31f40f18016107c323841f068a034e00582e701a5002e005871f00161884078800b080a10842ae84c30abe2cac16c817881e304640788405084215a423c855f099a2cac005817708d61c2a096cbff0ed9046620284210ace11842af8b2b0016107c58b8119030e0d1444e8bdd10a5046620284210abe2cac58b800b083e06843aa83b50366189c1be878b0eea2f0c3be40f18e66002e005860f01e2002c1d4812d12ca109c2b0838b02322ffc18d893b0e2e1c6413587c2825b1c6c42486fa81e3002c07884270abe2cac475868c81e30ea420f800b01e2061c1a2845112c903c600584270abe14cc38d8bfd0e2503b64c586148017002c59784050842157c595861111d61a3a005c2bd068204b420f8187071600642228b2f080a10842ae850b0aca10dc2af8b2b0c2216d42db86fd0e621c94394817701da03c41ac8b8f04060814139800a830f0cb40c342bd8582143415e42c1825a0cbc1c582c10b0a1014210855f1656157408c8359171e0c4c0bc434583660cf619783448583107c0968187061e0af62028b4a830f06cc1a2412d965e1014210855f165604b40c382bd0c89061e20284210abe2cac096818702f21acc3084187830e0c3c1604187874e2592096c4050842157c299812d0e5e2e7449c412d880a10842ae84c3083e068419e8361105a191409680950c4e18d40c34361876a06cc1d3836106fb033c2ab433d883e06841be8645067a20b21bec405074e2dac18782c106c104b6096882c867b107c179888e857b23ac35b42bb83e20a3a13ac9510f5904b609688208017025415d82bd04ea09c4005833c840b0d641de820506f9189e21889228b6707940e140d3883e034a1ebc2d707ad028e02289608107028c04142ff862a0bfa160c4270abe2cac299835705820be216cc0790dbe0b6435c457d85ce0b3c33745778466)))) (q (q (q (ReplayFast.packedGroup 6 0x1441af80690636031c28a4069833a01a44b2405186be1f143cd402f8172014414c83fb083e0d7c01781a3019e021c14f81eb00ea0cbc0a281fd03be08a44748744805f02141fd802e80a304b4197835f083e01440e183eb0216017449180fa82170cbc0e18279010e068c0c6810b119d014615f8075125900be02e802f035a0142096c12d00150c664d689b305f6265a000ca79134e2a44500800115290c462c3889a85ff03cc253425d8932156a003c48709ce0acc12e800712a90bc6278893085cf1c4439141e383c6083a172c99714c2087452f403b940a264410e8a08806b00d401d89aa831b0f940c6421394fa0974542406f8e8e1e143b18553042601ba16cc3b706ba03d410542d586620bfa167c41712e1036e13b843307f62e9c06d42b7961602d2150c7b101021aaa06ec3af01b90a46272852917b90a2e29b83d90b05094630d86170c3e07243094239804221840978a1a83e707cc30a422d81e618320f1c3bf0fb506361f9818c83a30c7c29c41c983de114c48d411d85aa101c1018335023900be01781ad802e2a5a096c185083e0d7c09681ac83770d7c0d6c0fb00b906a60cf825e81f3101407c8102834f0eb408180eb03910616081815f81d62362081c1030072057c0d381a9098a0c8c48286f7030a2d5a0d4c1a70352257c0d48987020600e448288ba835300e408183a911721bcc201893f00f21a0a0c2c55d15ca1b740c287950dc9057e081805d00721adc4168403127e01e432240ed866e03b20adc1f30521040e0d3890500ba056c0d4815f0646040c0d686e10ae506b625986f8835301740ad81a90646156435c83ff020615ca0d4c3ad130e20cc5b5415b82b606a40af415b875a0f044c386bb104e056c4234103864607ac0f7810305b60f6c15f80750a221afa0d4c4b30849057e1d6898702bd069e02e800a833b2dac1ea858283270a8c0dd88130385059e03f88f4829f10c427040b1862e02c2096c16f029d045620f898e80bb017415881a681db09c417f405d807201740b3812d022a03b424987790f160c6c58a8965115201d4034c2bf00d103b646b8ba901d904560b3805d033a0452076c49301d9059e065812d825a017435183ad0646057e6038b6a82b702044868b50825b017401c8780822b017401c81a881db24cc45d405d822a059c02e89230212128202ec0ed022a032c5ab855f025a0ffc1d6805c825b1d3c18f8b9081db059c08a80cb007203b408487730a8a18743be82e5172503b608a80cb00720c441ff841f0ea215540764115822a059c01c80b7022e056c1d6812c82b72d5c2b384611756064c084898702b61bbc30286e505ca14d20adcb570abe13345958179035a01e45be412d82b6261a08ac11502ce0ed45ab85610abe06bc1d681d10aae042411a812d02be23c4116869683a30eb41bf8986822b059c1da81af0072064c2ab8109022a1da4053869a832724445bc41678326059c424870e8393122c5b54167832600e40e48bfb02ce1c1a0e4c0cb17f60eb43cb868a832700e40c987808353229418f88a50d0a13243ff41938072064c1ff87c507322daa0c9c0cb0325069e01c841f072506763ac83d70ef1064e3b98167863616120a7c1b103a104861d6862c81e303cc38440ef836211aa03dc1b302cd00e61c58039120a034a01cc505007101be1018a0c8073034c48280ef027203c45ab855d15ca15a423c806f01de01ec01c898680f70afc1d4812100f60b3c40b818510d101ee126807a81df03bc0a7840b0d45053e0c983a90df2053c34340ef80de064c2108565086e06744c3879501dd067603780f10f2a10842b484790aba142c1d4824d00f6210440b82b7106d052617982da81df03bc287413982720b4c1678658827306a4339406f81a624140c980f100de108c2b48479067e069a03dc3a9105d01be0a48193076e03c403d826100de04e418c819d014e18a209cc2610842157c280823903d6082c1a984210aba2d642a1830a80f701ec09c843e833b13040e484650e6d04e603d844101e204e40ce83c1111210920cec19301e213040e488890e6d04e60c9831f03d610842af8501051609ac150407b82920edc0f1820b0272107c07881a305e2067403d41e38292078c25889588473257457f8b590db507261d486b916b2208a0a4c41f03921b3c4bf81490701072620f8831076603c41fc81c904c206d415641c992ca052621a87af07520ec43ff863080df109c037896481e303243e580f0824322cc16d81e10aed03c60698149024203c20a4c505071603c40b780f101a6048407883b304720fe40e48149061e18420e4c3b307f207244218235007a110c187814982920ffc30041498292130211cc0d304a208e41d981e30416043c06f425181a62f8c11c810f031508e60e780f082930ec411c4121878e2452078c38b083e0484200812101a603c44828149076e0b820a4c3b7035e05441fc82d907d212c412840f181a624140908b751166064c21080f10aca158421b814881e303c41ff833a85c309a427140f181e22dac11cc603029e16d20a4c3b103262dac077812c82430484069841f120a0062090c121076e06bc0a481e30245048620f80c905ea078c0908059047217fc4964039864600e417382d30d7d034e20f82e101a6002c200c1b10679034e00581e301a6048c05b40d381a6) (ReplayFast.packedGroup 6 0x89c4c9406b80ce073403183f907660ab40b780cb0716082c06b83e906b6037c2ab823700b2034c046835c80c70fe41d982ad069a018a033c0c9076601941e9834f0072019c28e81b303d2068c1ba4067876601941e9803907160fe415481a300ce12c410580bf02520ef43114067869e068c0678aef036a08440a38b7103161d8c3c6871105e1019601c838b0f0a0f0c1dc8905054a0f943e1876f0f121d8c1ce8720801b1ea4363804d10aa0ecc00684d680bf05940534015869a000c1e9400d801a0054009895680ab00bc081403f8f0a1d8c1018746805b225c3c04023845a187200fc37b136900765ab855f165602d2008c32d0205001e0168a81003e0834008802314f6001c53f89471292090c00e89f8805b001c53f88fb00472ddc00fc071143228f4035800714fe29f412b80a1004629ec47e801f1509008e51e817d150229f401189f91342001c53f80a10136025c5414023947a12c40558a5900e22864035800714fe008c2448b4701520bec542402380e228640358a7d014200fa00ec56304d201542bf888c800f007404d8a81021a28f401680a1000e29ec4d0802308da121c01fc955150900b60388a1900d628f200fc9550566124427784a4800f007c4fc80070136007200fc02d00aa12b40f0894903f625d412d401d950a00744fc8a830456251c4a489a1003e00fc0328a8114ee060409f8a7d043e017c05e80bb079d017e155807114320284258810314f60a1c0a681d4807f2684033801e803b2a0c0388a190142268402f818114fa087c00e8a59015a020c036809114f5007e5418a7f00e228644d0801f014200fc1028a80807f26840688a8300e2286400f80a114f6089401f846d09ce075408640d19342054453280a107a20f1453b8a8700ca056406884710952116c0b589f9024a12b20a8c07100660dcc0a881f9093209ec04d82a282a309a419581f8821b060453e4007950202844d0810d003a11b411f8a7f030229f454280a1000e28f2086ca8102a209d2036c071143202b4036846d021a02a2048c2f7046101c60c68a7d041a063453e807102b608a40ec81e5012602420c6c201147a084c0ad8a8300e229ec10b80a1055e129410a84ea80e32ddc53e815b1506268410f815b134208a425889f916ee29f454180a1003a11b42438a3d14b20abc038415b84662a040c68a7b053e063453d8229096208f40ad89f884670d3c0ec4229818e076210ac48d00e229620ecc21503b2197c541421585de076605082691502076454182150ca209a454081d915060d0c5424215844e2682102c2530686099a0ecc26915020a7c53d818d848a00a44fc414d83b20ba204bc21f055e025c00e40a1934202840a6809b150105364d0814d0052286404e8a3c829b053453d8b77147a05f6542826314fa09d4159873a82a306040a8415b847e078453f4151847e29fa0a6c24513f103f62af8215007102d6114817680e71a4c03c861480c71284221404b863a01e415b88ea806f2aec1028a4c80070d4419680030206125401b804b00c602d401080731462091451a40b586a20cb44b5808c80e7000c20f896b1061018e1a8832d0006040c4b58072806f0d441968003020625ac01b404b92d60d44196804a80070d44196896b00c600dc001804b91221af403c864a8007018c025896b06a210f41968441000500de039803680070e441e381f9000606b407d814d12de03f411982c080e70dcc0fc4037806e15b2025c96b00960d7c22a806301d60d44196830f0c120eb44858073121e056a039c53b0ae2229a025c96b00c603ac1a88325065a0c3c0a8860900e607ac03180eb06a20c94196830f12d6063436b885502fa12fc22380b5009615b44b38afb01220b020c6c96b06a201cc03180eb065a0c3c13786c7011a05f425f8447016a012c0c6894084df07b4039c06306a20c94196830f12d601cc44a86eb010209bc28484e880e725ac0318351065a1824196830f04de1424039818f0dad09be075890882a3115437a88cd114609bc0408ab080c705441a8828512d60c941dc86ad00c50bc6178854a850b00dc4b5828482a30e444b58351065a110421e83c7070212c404581510eae1a842a98388870325ac1a8843d065a0c941c0820b06b6259c11043818d8e215431d886a86eb027c311435d8c120b0216ac095042210b452a423984e20b52093c127047214621a9c00f07290cfe04685250c16289a19dcbbd0efd09e60758038837b06f4263425d89ee226a114c0eb00b90856075857483d302e40da41df87522db20c6c085072200641c5822b031a00e4442887d0d8e0c8c44083a906e906360758085071605941c8808500321b1c19180eb090a0ea44404165970a20fc43f40a7903221ac44286c7014e2d7a0a2c93d0c45042e39a81b90f1903d65408aa30fbe2ad2042c23303c207a41d9820b16ea03d448282a9078a048c1e3823500f60ecc1c8812d0336002c042810b03422652096c1af0299042e1c88085042a1d1c348873b001605940848738810f21f444283bb110102161c5854e805f04b420e802e80a300cc0168b7a805f0d7c017805104ba0172034c1ad03f90146028841f034601a41fd80cf03fd01a601781eb010a10cc03440858a8a0eb40ce406987f601441da84aa805f01440d983b5005e0cbc1fd8547037d01461af87c5005e)) (q (ReplayFast.packedGroup 6 0x10540318211059500861c8804d0e821054315802104be1d7407d82030986008c5354059835e1202026c02106aa07ac04d8179097a0fb41b1836701d60d7c0c183e10f8a06bc240889f057a12c2010c39103060f94010804d014e026c20a805901ba1dea053c30f0386143202cc41504be1c22026c41504be1c241c881eb01361054476877a8043060c1f280210656032c1c881928043060c1f0802107ee119c1da816f00290086065808d0136105402c809f0042181c026862e813701d404d407380e6028603f800c8137027c00640278f962d9c01383a9048e031c08140278cb61f2c013852d057e14bc03a8b790271009e18a809b0892028405384230abe14cc15f830f004e1572053c8af05a619ea050c3150cb9026e3e580010209026628d803705fa0c32048c1a100c5022e16480e6810f065c067401586960052032c8f10abd015603f80728083018c175832b00020e3c0c9869b0d3a1a5413581ef075a10341aa88be806326043ca83150ee21d6c3b6831500020e3c3b4876b00c607141e4891a801b00c4006808b0c3a0c6c30d838f010e187a018c00d00620c7c30a40318116187400684350c4600c4182861e806300c430a8623001a10d4045861d0f3603ac02a4031863e003600680310c2a026431182c50c2d00c6045861d075a02643118041130e00c431240418c46022c0d3861c801b185c045861d075a003430a81f305150036020809b07ee024403a808b0c3a028430f806506aa2fc400683e507e6248c33f802301f62f1403140a1871e026a020c0410137188c045861d075a25e4312848501d6040c0118431124618540f98be08133022c30e838f0c3e025e14680628083022c30e8041071e187a048c08b00761872045c0010722058c311808b0c4609e40a2408b8806185a032c2eb04a1010630b80650082186a006c43108661884189800c810f0d7c187831f06460c5430a85fd0c3209dc17583df05b610cc03a81eb0a7e1834011853b010d01962fe8323051a0192004c0090ea21d3c1c787530083072403140098a1a0e3c031866b01160024148878080130024020861c80130cd451581f10a02047429480090c3d022e5c0861a810f0ebc17f40858762092a041c347081d009e1d38026804b0e9c012407180f20c74057406d878a0a9a035c3910ea1018e39d80650c26017c39c850d1701017e39d80650e7e184c166806300be0cbc0358725036201b43a481bd0e26065c067845d074a0c6c5a2406d80d61c9403188f70a2d01ae02f873b0c26019439f89170e26105c12e82a50e910196032874900cf000428b40658e76018c02f84090196184c39281b90262093403a807f09ba1ce45728551089e0cdc39e40638c26018c348872500ce1e643a440638d22018c032873880c7018c03387490d22017c17586130e7e1cec03c857d11e614a2031c06b0e7e017c59187130d22184c47584b7099612f41f68001071e1d043a18355171e09ac03680630dfe0bfc0f580930d59018e033874900c602dc08b809880db0004103406b80be2c8c4d1406380c6019e4c0805e80c7018c348805f0e92019c38981970c261e64392406780ce000439f806d0e75019e39d869100ce01c43a180eb02ee12dc3a08355171e09ac0d6873900da09c4035873f0e7a024c5d381fc80e30e3c02f406d8d22266430940678d220196190861317021cea031c05f13021d24033806500c5019e02f89810e9203ac34887390e76019c16786130e7e01e42be89370a51019e02f87390e760e3c3a180670e821a44075871300d605dc1aa84bd096e0fb45c7836704e207ac16d873c80d71ce402f861305d6266439f40678722017a032c6910502017c07584170722060c15f86ad0fb1018e222805f00c606dc392825f093d018e34880eb010205ec23a805f071e1d0c39d850304da1cfc19c80010e81017e03180eb0e8a0ea43a3805f0909018e3a283a90e8e00e428b87410e920d5c1ff8b570ae6157c2ae81eb07361ab202fc8d90e820c6c000873e80a721c4442825d103100ee1d68b14806f2f1c5f340318c4e0484116879a803f0d241c3401187220062006c6250c3203b43104003863e202448f81ed0e7500060018391034600041b98011069a0cb424a8325046a08ea001c011069a0ecc1a5800307a60004196849506560dcc1b7839109aa073c04682a9067e007c00686090af1007e195830f027203043d0401181920fe41d9801f00222dd401e8aef018e06d2008c01f0062004411a403187f2007c1e2803d03fe0aa400f838b042200041a783730722068c165825907160e4400080eb00bd007e1c583b3003e0f4c1e18391000200c41fc8431028602140d1800106e608ea018c00107660dcc1c883f9006223945ba8053034608ea018c3b3003e0f4c1c583c2803f00041b9813f003e150409e8170803f05740b4824502a500061c8800080230d3412787c28003019c5c1800107a2019a000c06300ce01940b8800107f2019403582a90766033c2218557069600440468609067e027c4fa86890cc9000615483b3071611040a08351042200e43c288d300022fe406b8031003e1cec0438036803f00ec17280ad129d0006089812901ea007c548821d000101ae154801880c701ac1b68067039a018c0b780cb07660fe406784430aae0d2c00884b1011618240068a27144a) (ReplayFast.packedGroup 6 0x111401583150035004e1d9801300be0e44000820b07de14f4066405f87220e2c1a2800100721e1401c81eb00be1d8c386877706362b6c23e827e80b7004c0b8401b8e760e5c4af801b0f09002e1f28b7504fa004c5ba84190836104c108819b0016075c01f8aa080371cec44083590035015609386fb0d161c0c4cc87068027004c0fb843107f20e2c1c8836d068a01541f283f3023e03a4482811280ab0e44009836d001a01540fa81f708620fe402d829b00d2106c0ba83f480d3067c04f405b80020e440d2805580260e2c1c88345007218ac1d9814f03ee016c14f806e80270a94009838b07c60ff4209837d042203ac5ae874700020136179856c802700041d9806906fa0e4402a82a707ca053c00980890099015602a806987c60a9a02ac0010766244c1c882a707ca013617981d2804f009c213400380062cea025c2d10eb501261af8516808f0084237404385d60082015c7710056010c28b40458f0a1bac4588895091e1034040830b09fe14c2021c39110d500ae28b8039000203ac432831b090a0ea4434401b90d6220411c88708007000c283855f0846100c2dd400380962604001801b0b62011c2f780450092010c02a40038056000c02380450bd2012402683070bc10136025802b0006013402385e9062e117c1c28391075a17c2001c001008e16f402680690006178c18b8045075a055a034c045009209c402180b08007000c2e8404d808e006c2d4804d008a012418385a68057011c00d8045009200ac2d885a90606013629084770099015605882710bcd011e00d804700aa16c44c0804a80ab011c025802b00aa01a42fb85230aa101a628f852d00f2165202ac02b008a010c02a852d00d21d3a02ac047008a010c03485dc808f015400d8071008e01342d384770621011e02280470972126c26581aa80e3006c00180450b4213b4269844700e2163202ac04b0036000c022804300aa16842e984ed09a6111c1f885cf0aa201d419180b280ab011402381b90356133c23d804b003601542d580010b5a0e3c03b85a280ab12ec006404d8036000c022804703561682025c01b0b5e01342fa802b89b612e200dc5c5009600ac00d811f12ee202a020c21d00c500ae00d80450092011c08f8a5a8037006c051801b1016010457c401b803600ac194853e8057006c0228049008e00ac02a888b027608d452d40558a1a0114023811a8057006c0228049072217ac276802b09a6222c22f84b50bb1012e196804b003614fa025c055009501de48d85c28097012c2dc8077008a01242e384ed0a3e134c03a845f0aa225b42e483e5060e0a942e64077808a011c52b80f30002170202ac2eb0b72012e02a8043008e162c27684d1026e04cc00085968007012c065804b00ee023c03e8021057e02140d78002810b0114021859f0b1602542e3400387ee00ac15680030b122cdc2c94003808a010c03f84fb000616a40428508812b12741f8408f809601dc01082eb0b1e169403c851e80fb0084175807d011e00042ec408f808a011c0798a5680fb01f402a80cb0b1101de025804d809a01dc2fd408588c60fc203bc3a109e61522026c0010bf1012e02685bf0096166402685bf009617b402482c70bc9012e02280770096164427a8300809700ac024804509ea2b74181802100860bbc2f3814f0096169a03bc5df0b26011439685d70baa13b426784d109a62c24217844702f201c403a85a9065e01240218265049200ac0f584e107d606fa026c04d00ee012402380850bee17cc27684d108760e8c1d085c3071a17c2042c08506361362042c391074a1f140b7838f05c101de03b85f90092010c02384ed09a204dc21781330b9604242ed850d0a4d01de03b856b0b5d01de2fa831d008a010c04285cb011e0e1c1c2854d08c6115c2ed80b300ee13f2047c3b10b95021603e81090bb501f6022804300d3136c1f8404d808a010c2df804d09da1344269842f088e01a42d7831d07e202cc01585db00ea0f6c03b83fb064e2bdc2e5407783d60124042406989da134421d80690bf20e842fd406983620fe4034404d809a01dc2ce80450086011c27684d109a604dc223813300e20e442cb407787ee06c4034c02b08d5013601583f701de01342cf81af108616942c48055962e038c276404d8866011402683271662162c26d8070809b0c740228043176601e4040858e80830ca4219853e806f2874520809d134900ce3b780d90ead0096019837300d10086026800d013600340268b230042009403a8037011e0102012c021001a01340128b2300aa003401080790a5e01060c78716804b025403c8a10804303140128699009a0034591868d004201d401b869704e20cc415c4037818a0efc2bb8054804b03140208054804300840628b230d1a0134006809508220154297869704e2029403e8077006e1a64195895b124207ac0e5845d06e21a6c012869e806f0254208859d0b362f9c04c80370a260774234883b0312058406a83091682041c1bb837905a90296006868d012a284202ac04d1646031405380a5001a0dfc4b9850908ea01540bc40a5801a1a4c0e380a4814f0034026809b85a2018a026c00d009a1d2c39d831f00fe07b416e8292809b013419787610af614fc241870317da1d72026c73b07221d741c7875f001a1a5403c8179097a0fb448d40218042))) (q (q (ReplayFast.packedGroup 6 0x29c046806500b900ce00e800d00b6020c055805d00fe00ca00ec109003a002400688a10145022e04580628037006c3bf40838036020a009c01b002500ce00d8032816b006c15040b380361e12058c01b067502be00d810a815b006c3e940ab80361152054c01b0585029e00d8608814b006c5d740a380361a8204fc01b0eed026600d878c812b006c3d8408f80361f02044c01b0f6d021e00d876280f3006c386406980361cd202fc01b0e41017600d8756809f006c088402b80361e22013c2770011006e015801b004e017c3c080790ea20b5c41280eb00ba13e2013c01b005601e403480270f02013c31387c4804f006c01580270abe2cac0bb80eb00bb1574572807900ba1d7444d872e80f301a400d80790056021c397801b0efa009c2b083a917fe002429684b30f01021e0658079803600ac3b9401d8af6248a00dc15f003a009c2b0801a803b007408181b300f100760dd801c810b08bc004402f8f2a002200ec185010e009c2ae8085003a21240178089074e0e7c3e84089803a021c04288490706009c2ae802f165614cc25981790fa21ecc14482f8805f216c3cf879d0e4e0e0c1ff8282803b00bc0438b2b0a660d7c3e28849011200740f58009163a0f6a00ec35f0f8a0072044c2f90f910216013856106be1f145ff80850011021e2af8026810b1e5402f40838156234c03cc3b500f1020654f8a9905f6297203ec3b5009501d603a81e680f701d44b1407980ea11aa03bc07501c901b603a80e080b301d457a405380ea11ca026c07515dd012e03a8442803b018c0f783150339006e4c1800980121cac00d80530039006e02687670096016400e80210ee2018c132831b009a0bbc00d857b09c20e94045405980f60072025c75b00c6007401082bf0ee2012c19a8b130a5214ac299847f0e2e018c0068b0707b2240a026c0cb0035012e00e83910ed2007400d804b010e018c1d681ef06d603ac5db889f017a0162025c0090e5500e6107862b0b65002601c8009009a03cc41440098096006c036804d003a002403b82ef065e30440bf853e80ef012c3b3400980961d9c026844500960074004801b00da0074006832f036612040b682e300c501b6025804d0f7209743da404b8e0a0034031801d003606cc1968481019e10b4025816c809b007402987708073020400ec01d0ee201343b7401d80da1dbc013855f165600740bb80eb007212cc41a406d80ee1dbc013855f0a660be40f583a706ae15741ff839b096601b203bc76f0966007441b406d803a1dbc32089890e4d00763b7804d003a1dc2024c1ef00c5006e00d800c808b07c4031401b8d2e006c0228771009200043b4406583e207e4518401b8d2e003400d8771008b1e64022401b8036014e1c880490ed100261c880090eb50116036872a803701b400d883900da1ad402288368037006c37188c9118e011603280268037014c075801b0de2011424288cd074e2342029c1030edd01161c5878500ee1dc4468835900a6011203bc25d116101b6036876f020603ac0268b850ee101b603b808300d901de041807d032e00840318391071e241403b86750cd219e40e4867680ef1a5c3b8807900ee018c514829d053e078c54f89b304322a9a041c02105d60984006875b17021d3203ec08300fa061407c87fc8107020c03ec07d0edd020e0268771020603ac02d88c3000204643fd87910fea04aa03ec02100fa0bac03182bf01061b6c443839104aa07c44564083801a02140108063057e0e440414085804201f4175874c810701fc1368b17170212fc0a58459057502061c8876880fb1d6c03e87670ee2012404083910ced02063b8804901020e443fe40818ee201244cc83910dc901f63b3807d001a01e434b407d80c60cd401082bf02f212fc2308b1280f70e44456407798221d9a03ac8e300ea0fe41fd81f90d5a25ea03ac3f707f620c2038c42d019d01be18f8be880db0bbc010405f80be0a92034c10301d6006a02fc0710826106c026872100be10c41ee81ff0826013429684190f0a01bc034848f00da2e3c25b8b4d0d4101c6209804d08321e14037806900be14b4247833b07ce104c20d804d00be14b45f9806d0ff2059c006406f8002017a036c413009a1d5a02fc04d00bd01a61aa835911bd017e20984190025015602a800c809b013408a4053801600fe03480eb0036014c1c8806901d6017c01f807b00021434036806f1102229c4688177130a07b43ee406f80021434225406d8896236a02fc0690002016c1c8805f120a014a02fcbaf01d601b4225880680a7000402d8391002201a4075838b00a608ac0378785175e05dc25e8475165610ec1c384df00be0ea4473405f83be09344224053802201a4000839106e603ac1c580530232017c0388a9f155e09042424071980a0eaa029c39100b601a41b980eb07160004108814905da014c134822080a725fc39d8053165a252a037c0eb180901b609a873480d30e441c58001007201a4000805b019901a60d9833d0025017e1c881a300b7016c16c812300bd016e02d801106e612c444f405f80b605bc1db80110259016e48283910351013601c838b120a03ac20f808316b900fe313800a805703f4013401b965a009a009c50d00c61d5c3b187d3007e061a005c05b0722002c1d980010716084402f801301b601b41e983b9009a) (ReplayFast.packedGroup 5 0x201fc0030e5d00e60018726806f000c0664035885a0002019c183000100b60018728804f002c012c0150f0200341d6802d0eb21d9404d80250ef20c6c02c82b4804b0004175816d0eca01241c78787004e017c566802514e2225c4918010805b0eb40374027802600e2011c00303310086001872700161d640398130803b000400e842d14dd003e0358000800f16dc001c0010006008406482ee80070004010842d000600fc01384b08007000c000803f035e0e441da816f001e00ca001c01b0002008400180cf072203ec21483d10002008401f829f052a009c021807b00ee0152001c023000200fc010838f0c5600d41c880fb019e0a6c14f8295038210a40368007016600b4030800d013a2474046803705be26440aa812f000500b61e680528047000401f838f0c5600b41c880fb004602aa016c001007e0084482829f00860e4407d802d005d00fe000838f004210b401f8211012100fe000804304d100b604e891d005a0ccc28a40278002008421680cf09c20f2c0008021065e10b41c7803f0122060410780270fb602440c08081014d00fe000832f0362008401f807108b900fe000843900420a7c19781b10902015a015c9a71526028c0418a910c562a3a00eca7314ea028c4cf401b871e000200ccad315b2028c4e6401380020cbc1958012802b0e440004011802a000419582eb071e0e440c9849907ca004200ac00106560bac0ed809306a60f941c78011808e043c0ca40018002004400580ae8023002c04c8087002200540008068802b102427b844f066e00ba000c00100220074058802b06ca006a000c38b002a0e4c00c800b000200fc03c8099010e027c05683b10115009e013805a80230174050804f0a1a004458a404f81920174005809900d200441a484a28023013c1d880a9002202d4000808f012a2e3404440a7852e029c02d409d933a28ec04e8a16816703ec07b802314d902360208273144501560c58054810302040468318814b2a3c0528a90814f029c55540ab94d626740208a6c814f2acc17d8a60800b2f44002405b80b60212031c21b00c5029610c80628147087c031408d8446018a041c22500c5019e16e806280cb089c031405f8406018a004c3290011016e193800880a310cc004400f801e0142008c00b002100660058018807f0c8c051401380420332005c90513020ac402d803f0016019c009405b80360eb403280b100b6005402f849700d1019600d83ad05622dfc059405b80ce10c428689230149013e01f804e80b309940314033876a03fa00ac033003a05bc02d83b5015607e400a815d00b100ce00e806300b6006c17a897f0066)) (q (ReplayFast.packedGroup 4 0x101c2228021075a002c3808005062a001c2b7400b800600e40008407018500260e8800300161d62002c0510011000e0058003002600440e182a316ee0012008c01700860fac1f98075003200441f5801700860fcc03a80c7003300bc00c8037003e00c400a892301f6145400e401f80321de401688b5062a0ea400f401980360844001802f00460064199802480470d041344001877600543be81d1012e1d5418d80010ee9000e01a8002800b005414c80131762064c05c80850046001413483cb0099008e14c8013032602e45d8803d00460f3402540238006126410480470532004c0c980b9176200a401e800b00fa003403b804112fa013a00bc0230007005c00a800300aa00cc0fc802a8067006c108402b8056005c1a78090802f006c134800300560bbc02180cf0066005c0b9820f0322024414a807a8067043c0c58002801300240294003803601240058003042200ca024c015001600ac0fc829f001a000c1b04033814a269a015c033003601240154033808600ca020c0570082019403189b880af26ec56080a3158d01064de80411585006600c80571392018c4e7405780ca010456a403186620cdc3bc402b800600aa000c0310001000e00182e680ab0b3c00040538a7e0002027c003020101265788000808f10ac0004043882e) (q (ReplayFast.packedGroup 2 0x2402280070002019c03f800b000a05e414984bd097e10d41f68459051e0f640788368801701fc03387e0801300043bd400380061d4a003c003000e000400d84af0cc600ea003c00100361dea000c027000e101c0008009001a002c22687bd0b01002e00a81b9007d0026001800f000f000c0e880090002) (ReplayFast.packedGroup 0 0x2a006c0008003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16871 : (runProg 6 (evenMask 217) (s16871,get4 s16871 0) p16871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h76 h79 h80 h84 h90 h93 h100 h102 h107 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s16871 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1765,(R (R Z6992 u28 28) u95 95),Z1765,Z1765⟩,(R u57 Z3020 57),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u26 Z459 26),(R (R Z5703 u100 100) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z2136,(R Z7592 u28 28),Z2136,Z2136⟩,Z3390,(R Z4887 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6020 u68 68) u111 111),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2318 u61 61),Z3708,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z1358,Z6652,Z1358,Z1358⟩,(R u116 Z2645 116),Z3882,(R (R Z5182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5611,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1829,(R Z7129 u28 28),Z1829,Z1829⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩,⟨⟨Z555,Z5773,Z555,Z555⟩,⟨Z2183,(R Z7748 u28 28),Z2183,Z2183⟩,Z3458,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z6220 u75 75),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u62 Z2367 62),Z3741,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R (R Z6808 u28 28) u68 68),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2744 u61 61),Z4071,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5643 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u38 Z1930 38),(R (R Z7238 u28 28) u75 75),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u126 Z3209 126),(R Z4830 u76 76)⟩,⟨⟨Z696,(R (R Z5812 u107 107) u117 117),Z696,Z696⟩,⟨Z2243,(R Z7777 u95 95),Z2243,Z2243⟩,Z3570,(R Z4994 u100 100)⟩,⟨⟨Z1116,(R Z6368 u95 95),Z1116,Z1116⟩,Z2454,Z3801,(R (R (R Z5132 u20 20) u84 84) u100 100)⟩,⟨⟨Z1606,(R Z6858 u68 68),Z1606,Z1606⟩,(R u120 Z2856 120),(R (R Z4167 u20 20) u84 84),Z5296⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5678 u100 100) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1997 7),(R (R Z7357 u28 28) u77 77),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3326,(R Z4862 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5859 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2259,Z3616,(R Z5028 u107 107)⟩,⟨⟨(R u7 Z1146 7),Z6492,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2566,Z3860,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117)⟩,⟨⟨(R u65 Z1692 65),Z6895,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2954 121),(R Z4595 u107 107),Z5442⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5505 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1788,(R Z6996 u28 28),Z1788,Z1788⟩,(R u57 Z3030 57),(R Z4749 u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5754 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z2154,Z7639,Z2154,Z2154⟩,Z3424,(R Z4903 u76 76)⟩,⟨⟨(R Z942 u20 20),Z6056,(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z2342 u111 111),Z3715,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R (R Z1365 u25 25) u28 28),(R Z6713 u68 68),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,Z2665,(R Z3975 u76 76),(R (R (R Z5188 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5617 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1839 u52 52),(R (R Z7134 u28 28) u111 111),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u116 Z3105 116),(R Z4774 u76 76)⟩,⟨⟨(R Z621 u15 15),(R Z5785 u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z2188,(R Z7753 u28 28),Z2188,Z2188⟩,Z3517,(R Z4933 u117 117)⟩,⟨⟨Z1079,(R Z6248 u77 77),Z1079,Z1079⟩,(R u126 Z2384 126),Z3759,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R Z6840 u28 28) u68 68),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R u62 (R u38 Z2780 38) 62),Z4091,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5652,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u38 Z1946 38),(R (R Z7253 u28 28) u75 75),(R u38 Z1946 38),(R u38 Z1946 38)⟩,Z3231,(R Z4837 u76 76)⟩,⟨⟨(R u80 (R u79 Z794 79) 80),Z5821,(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z2247,(R (R Z7791 u95 95) u111 111),Z2247,Z2247⟩,Z3579,(R Z5001 u100 100)⟩,⟨⟨Z1124,(R Z6412 u28 28),Z1124,Z1124⟩,(R (R Z2480 u16 16) u64 64),Z3809,(R (R (R Z5137 u20 20) u84 84) u100 100)⟩,⟨⟨Z1643,(R (R Z6866 u68 68) u111 111),Z1643,Z1643⟩,(R u120 Z2914 120),Z4223,(R Z5303 u117 117)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5683 u100 100) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),Z7518,(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103)⟩,Z3339,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨Z859,(R Z5956 u68 68),Z859,Z859⟩,Z2266,Z3645,(R Z5032 u117 117)⟩,⟨⟨(R Z1203 u20 20),(R (R Z6536 u28 28) u95 95),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2585 u58 58),Z3864,(R (R Z5166 u20 20) u84 84)⟩,⟨⟨(R u65 Z1704 65),(R Z6903 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2958 121),Z4623,(R Z5447 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5590 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R Z7049 u75 75),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,(R u57 Z3034 57),(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z491 u90 90),Z5761,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z2161 u58 58),(R (R Z7734 u28 28) u95 95),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3430,(R (R (R Z4909 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z6172 u75 75) u77 77),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u62 Z2351 62),Z3722,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R Z1391 u75 75),(R (R Z6721 u28 28) u68 68),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z4015 u76 76) u107 107),Z5214⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5623 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z7148,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5794 u107 107),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z2202,(R Z7759 u28 28),Z2202,Z2202⟩,Z3531,(R Z4979 u100 100)⟩,⟨⟨(R Z1098 u30 30),(R Z6268 u77 77),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2402,Z3775,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u126 Z1542 126),(R (R Z6844 u28 28) u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u62 (R u38 Z2792 38) 62),Z4119,Z5275⟩⟩,⟨⟨⟨Z290,(R Z5666 u100 100),Z290,Z290⟩,⟨(R u7 Z1984 7),(R (R Z7261 u75 75) u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4842 u76 76) u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5833 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2251,Z7823,Z2251,Z2251⟩,Z3594,Z5015⟩,⟨⟨Z1128,(R Z6440 u111 111),Z1128,Z1128⟩,(R (R Z2501 u111 111) u128 128),Z3833,(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R (R Z1654 u95 95) u128 128),(R Z6884 u75 75),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4435 u107 107),(R Z5309 u117 117)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5691 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z2095 57),Z7548,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u26 Z881 26),(R Z5980 u68 68),(R u26 Z881 26),(R u26 Z881 26)⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3653,Z5040⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z6580 u95 95),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u116 Z2598 116),Z3874,(R (R Z5171 u20 20) u84 84)⟩,⟨⟨Z1726,(R Z6926 u77 77),Z1726,Z1726⟩,(R u121 Z2962 121),Z4651,Z5466⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5596 u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1822,(R Z7097 u28 28),Z1822,Z1822⟩,(R u121 Z3055 121),(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z515 u15 15),Z5768,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z2171,(R Z7742 u28 28),Z2171,Z2171⟩,Z3447,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u29 Z1032 29),(R (R Z6200 u75 75) u95 95),(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R u62 Z2360 62),Z3735,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6794 u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2731,(R Z4043 u76 76),Z5239⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5630,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z7204 u75 75),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u126 Z3197 126),(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R u80 Z690 80),(R (R Z5803 u107 107) u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z2212,(R Z7765 u28 28),Z2212,Z2212⟩,Z3564,(R Z4987 u117 117)⟩,⟨⟨Z1108,(R Z6292 u77 77),Z1108,Z1108⟩,Z2418,Z3782,(R (R (R Z5128 u20 20) u84 84) u100 100)⟩,⟨⟨(R u29 Z1557 29),(R (R Z6849 u68 68) u95 95),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2825,(R (R Z4151 u20 20) u84 84),Z5285⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z5672 u100 100) u107 107),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1992 7),(R (R Z7322 u28 28) u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R Z4848 u76 76) u100 100)⟩,⟨⟨(R u65 Z843 65),Z5845,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2255,(R Z7843 u111 111),Z2255,Z2255⟩,Z3610,Z5020⟩,⟨⟨(R u7 Z1139 7),Z6468,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2518 57),Z3841,(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R u1 Z1672 1),Z6890,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2945 57),Z4567,Z5436⟩⟩,⟨⟨⟨(R u26 Z452 26),(R Z5697 u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u121 Z2117 121),(R (R Z7588 u28 28) u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384,(R Z4878 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6000 u68 68),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2297,Z3675,(R Z5053 u117 117)⟩,⟨⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6600 u95 95),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2629,Z3878,(R (R Z5177 u20 20) u84 84)⟩,⟨⟨(R (R Z1759 u100 100) u102 102),(R Z6961 u28 28),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u126 (R u121 Z2996 121) 126),Z4687,(R Z5479 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5498,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1773,(R Z6993 u28 28),Z1773,Z1773⟩,(R u57 Z3021 57),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z462,(R (R Z5704 u100 100) u117 117),Z462,Z462⟩,⟨Z2141,(R Z7593 u28 28),Z2141,Z2141⟩,Z3413,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨Z917,(R Z6028 u68 68),Z917,Z917⟩,(R Z2319 u61 61),Z3710,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩,⟨⟨Z1361,(R Z6664 u111 111),Z1361,Z1361⟩,(R u116 Z2646 116),Z3883,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5613 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1831,(R Z7130 u28 28),Z1831,Z1831⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z561,Z5777,Z561,Z561⟩,⟨Z2185,(R Z7749 u28 28),Z2185,Z2185⟩,Z3498,(R (R Z4920 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z6224 u75 75) u111 111),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,(R u62 (R u38 Z2368 38) 62),Z3754,(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6818 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2745 u61 61),(R Z4075 u100 100),(R (R Z5249 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5645,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u38 Z1931 38),(R (R (R Z7248 u28 28) u75 75) u95 95),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R u126 Z3210 126) u128 128),(R Z4831 u76 76)⟩,⟨⟨(R Z703 u77 77),(R (R Z5813 u107 107) u117 117),(R Z703 u77 77),(R Z703 u77 77)⟩,⟨Z2244,(R Z7778 u95 95),Z2244,Z2244⟩,Z3572,(R Z4995 u100 100)⟩,⟨⟨Z1119,Z6404,Z1119,Z1119⟩,Z2459,Z3803,(R (R (R Z5133 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z6859 u68 68),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z4171 u20 20) u84 84),Z5297⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5679 u100 100) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z2030,(R (R Z7358 u28 28) u77 77),Z2030,Z2030⟩,Z3327,(R Z4863 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5864 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2260,Z3619,Z5029⟩,⟨⟨(R u7 Z1148 7),(R Z6500 u95 95),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2581 u52 52) u58 58),Z3861,(R (R (R Z5163 u20 20) u84 84) u107 107)⟩,⟨⟨(R u65 Z1698 65),Z6896,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2955 121),(R Z4599 u107 107),(R Z5444 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5508,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1791,(R Z6997 u28 28),Z1791,Z1791⟩,(R u57 Z3031 57),(R Z4750 u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R Z5757 u107 107) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z2157 u58 58),(R Z7648 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3425,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z958,(R Z6068 u95 95),Z958,Z958⟩,(R (R Z2344 u77 77) u111 111),Z3716,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z1388 u75 75) u95 95),(R Z6717 u68 68),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,(R u120 (R u116 Z2693 116) 120),(R Z3983 u76 76),(R (R (R Z5189 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5618 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1871,(R Z7136 u28 28),Z1871,Z1871⟩,(R u116 Z3106 116),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z652,Z5788,Z652,Z652⟩,⟨Z2194,(R Z7754 u28 28),Z2194,Z2194⟩,Z3519,Z4935⟩,⟨⟨Z1080,(R Z6252 u77 77),Z1080,Z1080⟩,(R u126 Z2386 126),Z3760,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z6841 u28 28) u68 68),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R u62 Z2781 62),Z4095,(R Z5257 u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5663 u100 100) u107 107),Z247,Z247⟩,⟨(R u38 Z1949 38),(R (R (R Z7254 u28 28) u75 75) u111 111),(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4839 u76 76) u100 100)⟩,⟨⟨(R u80 Z800 80),Z5822,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z2248,Z7798,Z2248,Z2248⟩,Z3589,(R Z5012 u107 107)⟩,⟨⟨Z1125,(R Z6416 u95 95),Z1125,Z1125⟩,(R u80 Z2493 80),Z3823,(R (R (R Z5148 u20 20) u84 84) u107 107)⟩,⟨⟨(R u80 Z1644 80),(R Z6874 u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u120 (R u116 Z2916 116) 120),Z4247,Z5305⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5685 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z2083,(R Z7524 u28 28),Z2083,Z2083⟩,Z3341,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z864,(R (R Z5964 u68 68) u75 75),Z864,Z864⟩,Z2280,Z3647,Z5034⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R (R Z6560 u28 28) u111 111),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R (R Z2586 u52 52) u58 58),Z3866,(R (R Z5167 u20 20) u84 84)⟩,⟨⟨Z1712,(R Z6905 u75 75),Z1712,Z1712⟩,(R u121 Z2959 121),Z4627,(R Z5448 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5591 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z7083,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u121 Z3045 121),(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5764 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z2162 u58 58),(R (R Z7737 u28 28) u95 95),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3433,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z6184 u75 75),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u62 Z2354 62),Z3724,(R (R (R Z5090 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R Z1392 u75 75) u95 95),(R (R Z6738 u28 28) u68 68),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z4019 u76 76),(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5624 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z7158,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4782 u76 76)⟩,⟨⟨(R Z677 u30 30),(R Z5795 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z2207,(R (R Z7760 u28 28) u111 111),Z2207,Z2207⟩,Z3545,Z4981⟩,⟨⟨(R Z1101 u30 30),(R Z6272 u77 77),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2404,Z3776,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩,⟨⟨(R u126 Z1546 126),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4123 u20 20) u84 84),Z5276⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5668 u100 100) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1986 7),(R (R (R Z7262 u75 75) u95 95) u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3258 u111 111) u128 128),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z5834 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2252,(R Z7824 u111 111),Z2252,Z2252⟩,Z3595,Z5016⟩,⟨⟨(R u7 Z1132 7),Z6452,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2507,Z3835,(R (R Z5152 u20 20) u84 84)⟩,⟨⟨Z1659,(R Z6885 u77 77),Z1659,Z1659⟩,(R (R u120 Z2928 120) u128 128),Z4443,Z5312⟩⟩,⟨⟨⟨(R (R Z436 u75 75) u77 77),(R Z5692 u100 100),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R u57 Z2097 57),(R Z7549 u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3359,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u26 Z882 26),(R Z5984 u68 68),(R u26 Z882 26),(R u26 Z882 26)⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3654,(R Z5043 u117 117)⟩,⟨⟨(R u121 Z1276 121),(R Z6584 u95 95),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u116 Z2602 116),Z3875,(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R u38 Z1729 38),Z6947,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u121 Z2963 121),(R Z4659 u117 117),Z5468⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5597 u100 100),Z35,Z35⟩,⟨Z1823,Z7107,Z1823,Z1823⟩,(R u121 Z3057 121),(R (R (R Z4761 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z519 u15 15),Z5769,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z2173,(R Z7743 u28 28),Z2173,Z2173⟩,Z3451,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z1046,(R Z6208 u75 75),Z1046,Z1046⟩,(R u62 (R u38 Z2362 38) 62),Z3737,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R Z6795 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2735,(R (R Z4049 u20 20) u84 84),Z5242⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5631,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u38 Z1925 38),(R (R Z7205 u28 28) u75 75),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u126 Z3199 126),(R Z4812 u76 76)⟩,⟨⟨(R u80 Z692 80),(R Z5806 u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z2213,(R (R Z7767 u28 28) u111 111),Z2213,Z2213⟩,Z3566,Z4990⟩,⟨⟨Z1112,Z6356,Z1112,Z1112⟩,(R Z2423 u15 15),Z3783,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107)⟩,⟨⟨Z1560,(R (R Z6851 u68 68) u95 95),Z1560,Z1560⟩,Z2836,(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5673 u100 100) u107 107),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u7 Z1993 7),(R Z7337 u77 77),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5848 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2256,Z3613,(R Z5021 u107 107)⟩,⟨⟨(R u7 Z1141 7),Z6472,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2541 121),Z3854,(R (R (R Z5157 u20 20) u84 84) u107 107)⟩,⟨⟨(R u1 Z1677 1),(R Z6892 u95 95),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z4583,Z5437⟩⟩,⟨⟨⟨Z453,(R (R Z5698 u100 100) u117 117),Z453,Z453⟩,⟨(R u121 Z2119 121),(R Z7589 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385,(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6008 u68 68),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2310,Z3677,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z6614,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,Z2632,Z3879,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R Z1760 u100 100) u102 102),Z6978,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4715 u117 117),Z5481⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5501,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1782,(R Z6994 u28 28),Z1782,Z1782⟩,(R u57 Z3022 57),(R Z4745 u76 76)⟩,⟨⟨Z473,(R Z5707 u100 100),Z473,Z473⟩,⟨Z2149,(R (R Z7594 u28 28) u111 111),Z2149,Z2149⟩,Z3417,(R Z4893 u76 76)⟩,⟨⟨(R Z938 u20 20),(R Z6036 u75 75),(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2320 u61 61),Z3712,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R (R Z1363 u25 25) u28 28),Z6672,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R u116 Z2649 116),Z3885,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1833,(R Z7132 u28 28),Z1833,Z1833⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4767 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z5778,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z2186,(R Z7750 u28 28),Z2186,Z2186⟩,Z3501,Z4927⟩,⟨⟨Z1076,(R Z6232 u75 75),Z1076,Z1076⟩,(R u126 Z2377 126),Z3756,(R (R (R Z5115 u20 20) u84 84) u100 100)⟩,⟨⟨(R u29 Z1461 29),(R (R Z6829 u28 28) u68 68),(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2772,Z4083,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5648 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u38 Z1937 38),(R (R Z7250 u28 28) u75 75),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3211,(R Z4832 u76 76)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z5816 u107 107),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨Z2245,(R (R Z7779 u95 95) u111 111),Z2245,Z2245⟩,Z3574,(R Z4996 u100 100)⟩,⟨⟨Z1121,Z6408,Z1121,Z1121⟩,(R Z2475 u64 64),Z3805,(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117)⟩,⟨⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6864 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4183 u20 20) u84 84),(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5680 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u38 Z2041 38),(R Z7491 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3333,(R Z4866 u76 76)⟩,⟨⟨(R u65 Z854 65),Z5868,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2261,Z3620,Z5030⟩,⟨⟨(R u7 Z1149 7),Z6508,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2582 u52 52) u58 58),Z3862,(R (R (R Z5164 u20 20) u84 84) u107 107)⟩,⟨⟨(R u65 Z1700 65),(R Z6898 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2956 121),(R Z4615 u107 107),(R (R Z5445 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5588 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z7018,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,(R u57 Z3032 57),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5759 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z2159 u58 58),(R Z7692 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3427,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6092 u111 111),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R (R Z2345 u77 77) u111 111),Z3718,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R Z1389 u95 95),(R Z6719 u68 68),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u116 Z2694 116),(R Z3999 u76 76),(R (R Z5192 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5619 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u38 Z1879 38),Z7146,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u116 Z3117 116),(R Z4778 u76 76)⟩,⟨⟨Z657,(R Z5790 u107 107),Z657,Z657⟩,⟨Z2196,(R Z7755 u28 28),Z2196,Z2196⟩,Z3524,Z4953⟩,⟨⟨Z1082,(R (R Z6260 u77 77) u95 95),Z1082,Z1082⟩,(R u126 Z2390 126),Z3762,(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R Z6842 u28 28) u68 68),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,(R u62 (R u38 Z2789 38) 62),Z4099,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5664 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u38 Z1950 38),(R (R Z7256 u28 28) u75 75),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z5826,(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z2249,Z7799,Z2249,Z2249⟩,Z3591,Z5013⟩,⟨⟨Z1126,Z6424,Z1126,Z1126⟩,(R u80 Z2495 80),Z3825,(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R u80 Z1646 80),(R (R Z6875 u68 68) u111 111),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u120 (R u116 Z2917 116) 120),Z4251,Z5306⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5686 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z2086 57),(R Z7526 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u26 Z869 26),(R (R Z5968 u68 68) u77 77),(R u26 Z869 26),(R u26 Z869 26)⟩,(R (R Z2289 u100 100) u107 107),Z3649,Z5035⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R Z6572 u95 95),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R u116 Z2589 116),Z3868,(R (R (R Z5168 u20 20) u84 84) u117 117)⟩,⟨⟨(R u38 Z1723 38),(R Z6906 u75 75),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u121 Z2960 121),Z4643,(R Z5452 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5592 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1819,Z7084,Z1819,Z1819⟩,(R u121 Z3046 121),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨Z503,Z5766,Z503,Z503⟩,⟨Z2164,(R (R Z7740 u28 28) u95 95),Z2164,Z2164⟩,Z3441,(R (R (R Z4912 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z6188 u75 75),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u62 (R u38 Z2356 38) 62),Z3725,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),(R (R (R Z6754 u28 28) u68 68) u75 75),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,Z2722,(R Z4023 u76 76),(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5626,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z7163,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,(R u62 Z3191 62),(R Z4800 u76 76)⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z5798 u107 107) u117 117),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z2208,(R Z7762 u28 28),Z2208,Z2208⟩,Z3550,Z4983⟩,⟨⟨Z1103,(R Z6276 u77 77),Z1103,Z1103⟩,Z2407,Z3778,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R (R Z1547 u90 90) u93 93),(R (R Z6847 u28 28) u68 68),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4137 u20 20) u84 84),(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5670 u100 100),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1987 7),(R Z7274 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3259 u95 95) u128 128),(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨(R u1 Z827 1),Z5837,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2253,(R Z7827 u111 111),Z2253,Z2253⟩,Z3596,(R Z5017 u117 117)⟩,⟨⟨(R u7 Z1135 7),(R Z6456 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2509 57),Z3837,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩,⟨⟨(R u1 Z1663 1),Z6888,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2939 57),(R Z4483 u100 100),(R Z5431 u100 100)⟩⟩,⟨⟨⟨Z440,(R (R Z5694 u100 100) u117 117),Z440,Z440⟩,⟨(R u57 Z2099 57),(R Z7561 u111 111),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3378,(R Z4876 u76 76)⟩,⟨⟨Z897,(R (R Z5992 u28 28) u68 68),Z897,Z897⟩,(R (R Z2294 u76 76) u100 100),Z3658,Z5045⟩,⟨⟨(R u121 Z1277 121),(R Z6588 u95 95),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2611,Z3876,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩,⟨⟨Z1746,Z6953,Z1746,Z1746⟩,(R u121 Z2964 121),Z4667,(R Z5473 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5608 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1825,(R Z7118 u28 28),Z1825,Z1825⟩,(R u121 Z3059 121),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨Z548,(R Z5770 u117 117),Z548,Z548⟩,⟨Z2175,(R Z7744 u28 28),Z2175,Z2175⟩,Z3454,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z6212 u75 75),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R u62 Z2364 62),Z3738,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R (R Z6796 u28 28) u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R Z2740 u61 61),(R (R Z4051 u20 20) u84 84),(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5636,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u38 Z1927 38),(R (R Z7217 u28 28) u75 75),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u126 Z3207 126),(R (R Z4826 u76 76) u100 100)⟩,⟨⟨(R u80 Z693 80),(R Z5809 u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z2214,(R Z7769 u95 95),Z2214,Z2214⟩,Z3568,(R Z4992 u100 100)⟩,⟨⟨Z1113,Z6360,Z1113,Z1113⟩,(R Z2425 u15 15),Z3784,(R (R (R Z5130 u20 20) u84 84) u100 100)⟩,⟨⟨(R u29 Z1566 29),(R (R Z6852 u68 68) u95 95),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2837,(R (R Z4159 u20 20) u84 84),Z5290⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5674 u100 100) u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1995 7),(R (R Z7354 u28 28) u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3323,(R Z4860 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5852,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2257,Z3614,(R Z5023 u107 107)⟩,⟨⟨(R u7 Z1143 7),Z6476,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2542 121),Z3858,(R (R (R Z5159 u20 20) u84 84) u107 107)⟩,⟨⟨(R u1 Z1678 1),Z6893,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2949 121),Z4587,(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R u26 Z454 26),(R Z5700 u100 100),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u121 Z2126 121),(R Z7590 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386,(R Z4883 u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z6012 u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2313,Z3696,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6636,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R Z2634 u52 52),Z3880,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z1761 u100 100) u102 102),(R Z6982 u28 28),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3018,(R (R (R Z4733 u20 20) u76 76) u84 84),Z5482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5504 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1787,(R Z6995 u28 28),Z1787,Z1787⟩,(R u57 Z3029 57),(R Z4746 u76 76)⟩,⟨⟨Z484,(R Z5753 u107 107),Z484,Z484⟩,⟨Z2151,(R Z7596 u28 28),Z2151,Z2151⟩,Z3422,(R (R Z4900 u76 76) u117 117)⟩,⟨⟨(R Z940 u20 20),Z6048,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2321 u61 61),Z3713,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R (R Z1364 u25 25) u28 28),(R Z6708 u111 111),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,Z2658,Z3886,(R (R Z5186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1836,(R Z7133 u28 28),Z1836,Z1836⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R u29 Z609 29),(R Z5784 u117 117),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z2187,(R (R Z7751 u28 28) u111 111),Z2187,Z2187⟩,Z3505,Z4929⟩,⟨⟨Z1077,(R Z6244 u77 77),Z1077,Z1077⟩,(R u126 Z2380 126),Z3757,(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R Z6839 u28 28) u68 68) u95 95),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R u62 Z2777 62),(R Z4087 u107 107),(R (R Z5254 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5649 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u38 Z1945 38),(R (R Z7252 u28 28) u75 75),(R u38 Z1945 38),(R u38 Z1945 38)⟩,Z3228,(R Z4836 u76 76)⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R Z5819 u117 117),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z2246,(R Z7787 u95 95),Z2246,Z2246⟩,Z3575,(R Z5000 u100 100)⟩,⟨⟨Z1123,(R Z6410 u28 28),Z1123,Z1123⟩,(R (R Z2477 u16 16) u64 64),Z3806,(R (R (R Z5136 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6865 u68 68),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4219 u107 107),Z5301⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5681 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z2055 u56 56),Z7508,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3337,(R Z4867 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5871 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2262,Z3642,Z5031⟩,⟨⟨Z1182,(R Z6524 u111 111),Z1182,Z1182⟩,(R (R Z2584 u52 52) u58 58),Z3863,(R (R Z5165 u20 20) u84 84)⟩,⟨⟨(R u65 Z1701 65),Z6900,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2957 121),(R Z4619 u107 107),(R Z5446 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5589 u100 100) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R Z7043 u28 28) u75 75),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u57 Z3033 57),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5760 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z2160 u58 58),(R (R Z7733 u28 28) u95 95),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3428,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6124,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2348,Z3719,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R (R Z1390 u75 75) u95 95),(R Z6720 u68 68),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,(R u120 (R u116 Z2697 116) 120),(R Z4011 u76 76),(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5621 u107 107) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1897,Z7147,Z1897,Z1897⟩,(R Z3120 u128 128),(R Z4779 u76 76)⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5792 u107 107) u117 117),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z2198,(R (R Z7756 u28 28) u111 111),Z2198,Z2198⟩,Z3525,(R Z4954 u100 100)⟩,⟨⟨Z1088,(R Z6264 u77 77),Z1088,Z1088⟩,(R u126 Z2393 126),Z3763,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u126 Z1541 126),(R (R Z6843 u28 28) u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 Z2790 62),Z4115,(R Z5273 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5665 u100 100),Z268,Z268⟩,⟨(R u7 Z1981 7),(R (R Z7258 u75 75) u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4841 u76 76) u100 100)⟩,⟨⟨Z811,Z5830,Z811,Z811⟩,⟨Z2250,Z7808,Z2250,Z2250⟩,Z3593,Z5014⟩,⟨⟨Z1127,Z6428,Z1127,Z1127⟩,(R u80 Z2498 80),Z3830,(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u80 Z1649 80),(R (R Z6878 u68 68) u111 111),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u120 Z2920 120),Z4431,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z5687 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z2089 57),(R (R Z7528 u28 28) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨(R u26 Z873 26),(R Z5976 u68 68),(R u26 Z873 26),(R u26 Z873 26)⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3651,Z5036⟩,⟨⟨(R u120 Z1223 120),(R Z6576 u95 95),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u116 Z2590 116),Z3873,(R (R Z5170 u20 20) u84 84)⟩,⟨⟨(R u38 Z1724 38),(R Z6920 u77 77),(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u121 Z2961 121),Z4647,(R Z5453 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5594 u100 100) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1820,(R Z7085 u28 28),Z1820,Z1820⟩,(R u121 Z3048 121),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩,⟨⟨(R Z514 u15 15),Z5767,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z2166,(R Z7741 u28 28),Z2166,Z2166⟩,Z3443,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z6192 u75 75),Z1023,Z1023⟩,(R u62 Z2358 62),Z3733,(R (R Z5094 u20 20) u84 84)⟩,⟨⟨Z1427,(R (R (R Z6769 u28 28) u68 68) u77 77),Z1427,Z1427⟩,Z2723,(R Z4027 u76 76),Z5237⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5628 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z7203 u75 75),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R u80 Z689 80),(R Z5800 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z2210,(R (R Z7763 u28 28) u111 111),Z2210,Z2210⟩,Z3563,Z4985⟩,⟨⟨Z1105,(R (R Z6284 u77 77) u111 111),Z1105,Z1105⟩,Z2413,Z3780,(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R u29 Z1554 29),(R (R Z6848 u68 68) u95 95),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u126 Z2816 126),(R (R Z4139 u20 20) u84 84),(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5671 u100 100),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1990 7),(R Z7314 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R Z4847 u76 76) u100 100)⟩,⟨⟨(R u65 Z840 65),Z5842,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2254,Z7829,Z2254,Z2254⟩,Z3609,Z5019⟩,⟨⟨(R u7 Z1137 7),(R Z6460 u95 95),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2512 57),Z3840,(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u1 Z1668 1),Z6889,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z2940 57),Z4559,Z5435⟩⟩,⟨⟨⟨(R u26 Z443 26),(R Z5696 u100 100),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u121 Z2115 121),(R Z7578 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382,(R Z4877 u76 76)⟩,⟨⟨Z909,(R (R Z5996 u68 68) u95 95),Z909,Z909⟩,Z2295,Z3663,Z5046⟩,⟨⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z6592 u95 95) u111 111),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2613,Z3877,(R (R Z5176 u20 20) u84 84)⟩,⟨⟨Z1758,Z6955,Z1758,Z1758⟩,(R u126 (R u121 Z2992 121) 126),Z4671,(R Z5474 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1827,(R (R Z7128 u28 28) u95 95),Z1827,Z1827⟩,Z3071,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z550,Z5772,Z550,Z550⟩,⟨Z2177,(R (R Z7745 u28 28) u111 111),Z2177,Z2177⟩,Z3456,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z6216 u75 75),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,(R u62 (R u38 Z2365 38) 62),Z3739,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6803 u68 68) u111 111),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R Z2743 u61 61),Z4055,Z5246⟩⟩,⟨⟨⟨Z163,Z5642,Z163,Z163⟩,⟨(R u38 Z1928 38),(R Z7227 u75 75),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u126 Z3208 126),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z695,(R Z5810 u107 107),Z695,Z695⟩,⟨Z2242,(R Z7771 u95 95),Z2242,Z2242⟩,Z3569,(R (R Z4993 u100 100) u107 107)⟩,⟨⟨Z1114,(R Z6364 u28 28),Z1114,Z1114⟩,(R Z2427 u15 15),Z3789,(R (R (R Z5131 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z1578 u15 15),(R Z6856 u68 68),(R Z1578 u15 15),(R Z1578 u15 15)⟩,(R Z2850 u56 56),(R (R Z4163 u20 20) u84 84),(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1996 7),(R (R Z7355 u28 28) u77 77),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3325,(R Z4861 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5858 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2258,Z3615,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R u7 Z1145 7),(R Z6484 u111 111),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2560,Z3859,(R (R (R Z5160 u20 20) u84 84) u107 107)⟩,⟨⟨(R u65 Z1689 65),Z6894,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2951 121),(R Z4591 u107 107),Z5441⟩⟩,⟨⟨⟨(R u26 Z456 26),(R Z5701 u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u121 Z2128 121),(R Z7591 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388,(R Z4884 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6016 u68 68),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2316 u61 61),Z3707,(R (R (R Z5061 u20 20) u84 84) u100 100)⟩,⟨⟨Z1341,(R Z6644 u111 111),Z1341,Z1341⟩,(R u116 Z2643 116),Z3881,(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R Z1764 u100 100) u102 102),Z6988,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u57 Z3019 57),(R Z4734 u76 76),Z5487⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16871 ok16871)
