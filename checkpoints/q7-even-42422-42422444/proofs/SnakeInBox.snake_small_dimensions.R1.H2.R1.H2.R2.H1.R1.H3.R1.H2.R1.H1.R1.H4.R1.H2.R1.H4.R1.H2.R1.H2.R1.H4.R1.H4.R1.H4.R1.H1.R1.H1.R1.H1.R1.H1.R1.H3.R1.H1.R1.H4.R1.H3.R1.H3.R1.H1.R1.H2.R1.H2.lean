import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s33137 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 589835) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 119859653066816) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 1130525563669954602) (lf 5839151171) (lf 5839151171)) (node (lf 2007269) (lf 7969930269934786052116) (lf 2007269) (lf 2007269))) (node (node (lf 80999653353768227677749252) (lf 100061329932312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 450611) (lf 1117012562409111624) (lf 450611) (lf 450611)) (node (lf 122610379350219) (lf 909804095508938760) (lf 122610379350219) (lf 122610379350219)) (node (lf 9408965512754617893054) (lf 7305703376888051138596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 954848892909928580) (lf 8633895967397272535068) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 138000520839176) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134568224772871192612) (lf 936845484885409800) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522861) (lf 882806693846089776) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 94563771940908) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 1103490770423824406) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 828753600296828940) (lf 1957999) (lf 1957999)) (lf 3162479))) (node (node (node (lf 1597575) (lf 16643981323) (lf 1597575) (lf 1597575)) (node (lf 103915728511141) (lf 125358553464916) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530389) (lf 138001998348358) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783975) (lf 6494019608349008805910) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695889) (lf 105557948629016) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 1144030862041071700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 1071938082556772360) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 7453376408669798318116) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 954848888547246108) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 138003608223752) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 909834881834975240) (lf 15504007367) (lf 15504007367)) (node (lf 3522881) (lf 7969930285327948841008) (lf 3522881) (lf 3522881))) (node (node (lf 1351717) (lf 8412697176895033917484) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1130512368456482842) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114718415) (lf 8781559983183671934988) (lf 17114718415) (lf 17114718415)) (lf 3506553))) (node (node (node (lf 4630683653) (lf 139646433148939) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 128658162139236) (lf 4228259887) (lf 4228259887)) (node (lf 65427317907479) (lf 1103490773510832196) (lf 65427317907479) (lf 65427317907479)) (node (lf 1007707) (lf 7674737329858134196246) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 1035944469373550616) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 1026940568519524438) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587343) (lf 909811792090447880) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 855785095410728998) (lf 3162391) (lf 3162391))) (node (node (lf 981870491076804746) (lf 8412697168098940895260) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182403) (lf 1130512367516958732) (lf 125908377182403) (lf 125908377182403)) (node (lf 16644882660) (lf 1071971067906097160) (lf 16644882660) (lf 16644882660)) (node (lf 3539277) (lf 972888582535184458) (lf 3539277) (lf 3539277))) (node (node (lf 3691372583) (lf 125356540198966) (lf 3691372583) (lf 3691372583)) (node (lf 5436465227) (lf 1130517866685792292) (lf 5436465227) (lf 5436465227)) (node (lf 1941681) (lf 7969732111551181389844) (lf 1941681) (lf 1941681)) (lf 1138695))) (node (node (node (lf 1630343) (lf 1116978477548142616) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 9150539929242110165056) (lf 16040452263) (lf 16040452263)) (node (lf 12691900403601495457864) (lf 1130517869235929162) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1810621) (lf 7453340374375221149722) (lf 1810621) (lf 1810621))) (node (node (lf 12013723795) (lf 1144050653250650136) (lf 12013723795) (lf 12013723795)) (node (lf 12684992669) (lf 9150639028225121796196) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 101166210138120) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 7674755353052736733222) (lf 3227943) (lf 3227943))) (node (node (lf 12684861581) (lf 11543314476) (lf 12684861581) (lf 12684861581)) (node (lf 98531217785703672605851654) (lf 1103492969312894996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 8191020978444014092300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163))) (node (node (lf 162730271342600) (lf 9150539923744552026166) (lf 162730271342600) (lf 162730271342600)) (node (lf 16040714443) (lf 1130517866820010022) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 909828289731313684) (lf 2056437) (lf 2056437)) (lf 819740903416971292)))) (node (node (node (node (lf 548875) (lf 14630838362) (lf 548875) (lf 548875)) (node (lf 11068532859376786292772) (lf 136352327729216) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 1103489672657010736) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 6125057705276382412822) (lf 8121147495) (lf 8121147495))) (node (node (lf 774698310208405636) (lf 1053942375476805656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100067571941522) (lf 1144039658134208584) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610245001371) (lf 738671705165299720) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 855785095276511268) (lf 3227907) (lf 3227907))) (node (node (lf 116558702747780) (lf 116558702215196) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691389105) (lf 134703328296968) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 108863999754248) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 1071957878195994672) (lf 3424565) (lf 3424565))) (node (node (lf 6644097059) (lf 1144008871808401452) (lf 6644097059) (lf 6644097059)) (node (lf 12101460473106039078920) (lf 1103496267982045206) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438324303) (lf 7453277316283856453644) (lf 69826438324303) (lf 69826438324303)) (lf 3309935))) (node (node (node (lf 1335443) (lf 17046790270) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 14630469718) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 138002669437008) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 7453277321781414592534) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 1026926274868150296) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 9150566961834990714964) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 792716001010696200) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 8781541981979301953572) (lf 3293453) (lf 3293453))) (node (node (lf 1261021641035644936) (lf 1144000075715379228) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15235326147) (lf 1130484879725854732) (lf 15235326147) (lf 15235326147)) (node (lf 16040911015) (lf 1071964470836232200) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 909831590682116158) (lf 3227975) (lf 3227975))) (node (node (lf 6778363941) (lf 8634103141776224976940) (lf 6778363941) (lf 6778363941)) (node (lf 5436432397) (lf 1130522264061280282) (lf 5436432397) (lf 5436432397)) (node (lf 140203773485263) (lf 7010438369321756573716) (lf 140203773485263) (lf 140203773485263)) (lf 3375485))) (node (node (node (lf 13221601413) (lf 1144040758250029158) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215052822) (lf 1103500669115629636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007725) (lf 7969930271034297679894) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 125351037157400) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1144034160575987798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967087313) (lf 765702099425329160) (lf 14967087313) (lf 14967087313)) (node (lf 3293463) (lf 936849888703545382) (lf 3293463) (lf 3293463))) (node (node (lf 51129237069837) (lf 8486529180390187106332) (lf 51129237069837) (lf 51129237069837)) (node (lf 125357547602052) (lf 1130525561656688652) (lf 125357547602052) (lf 125357547602052)) (node (lf 61030076801067) (lf 5682263784414951669772) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375445) (lf 999913478834339920) (lf 3375445) (lf 3375445))) (node (node (lf 127005875298467) (lf 139650191573046) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 1130496976098770982) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 7453232284685629177876) (lf 1007735) (lf 1007735)) (lf 196619))) (node (node (node (lf 79791760533807327459983364) (lf 94562832187416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362477613) (lf 8412697187890150195264) (lf 4362477613) (lf 4362477613)) (node (lf 16711885013) (lf 1130534361910591562) (lf 16711885013) (lf 16711885013)) (node (lf 69826975096895) (lf 7674755346455666966554) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7748434236364146507923) (lf 774704903586414620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732417495893667069982) (lf 134699569741832) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 936839987327189000) (lf 15369789635) (lf 15369789635)) (node (lf 3408169) (lf 7969930279830390702118) (lf 3408169) (lf 3408169))) (node (node (lf 2080595991) (lf 125355869110316) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 1130534358286712852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742821) (lf 6272568601973985820684) (lf 7315742821) (lf 7315742821)) (node (lf 3391845) (lf 7969930296323065118788) (lf 3391845) (lf 3391845))) (node (node (lf 10994466657705893576714) (lf 1035927976699150390) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8781650092566125297862) (lf 1103512761730449446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056439) (lf 7969849205141493235732) (lf 2056439) (lf 2056439)) (lf 85770967367708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301959780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 14630469704) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076821) (lf 1130517867491098672) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800663) (lf 7453223278585886048278) (lf 8523800663) (lf 8523800663))) (node (node (lf 647185) (lf 14227767320) (lf 647185) (lf 647185)) (node (lf 20669825044) (lf 1117021358502264904) (lf 20669825044) (lf 20669825044)) (node (lf 9224371956933029609626) (lf 101165002031112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 126454307012636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559225) (lf 138001997414408) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 122058139484168) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 7969876242132420296752) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 8486457131592242069548) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1130493676758532122) (lf 58829979607107) (lf 58829979607107)) (node (lf 110621361574202983892762670) (lf 891813890684928012) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3391859))) (node (node (node (lf 872488965) (lf 981901276328181844) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 16643981398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 134706147819630) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 25233924184) (lf 936849887629803542) (lf 25233924184) (lf 25233924184))) (node (node (lf 1140957193) (lf 119852807815192) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 9150611997831264501844) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 891795194289242120) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8191327236412815376420) (lf 3244303) (lf 3244303))) (node (node (lf 50029725442067) (lf 8486457122796149047324) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161633475) (lf 1130493675819008012) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 999907975236206600) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408201) (lf 909834889216999492) (lf 3408201) (lf 3408201))) (node (node (lf 125905692565667) (lf 9150638997438796218412) (lf 125905692565667) (lf 125905692565667)) (node (lf 6241738765) (lf 1130496975964553252) (lf 6241738765) (lf 6241738765)) (node (lf 9372022478413690945710) (lf 7453178241490100633620) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3473789))) (node (node (node (lf 882795696851353733) (lf 10469212184) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603545) (lf 1130514570432561222) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056429) (lf 828753601236353050) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 1053962166686400536) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 1144039658134208598) (lf 12886417590) (lf 12886417590)) (node (lf 1827025) (lf 882795691481792520) (lf 1827025) (lf 1827025)) (node (lf 3522841) (lf 7453340380972290916390) (lf 3522841) (lf 3522841))) (node (node (lf 10537361549) (lf 9150638988642703196188) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 1130493676355878932) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 6493920523659648335884) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539285) (lf 7305793463174249873470) (lf 3539285) (lf 3539285))) (node (node (lf 1035927981061849222) (lf 100061330079798) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 1130507971215212582) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 7969759133148945661972) (lf 1007715) (lf 1007715)) (lf 116557292929048))) (node (node (node (lf 352267) (lf 1026915279751708696) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 9372062987713613070400) (lf 106114751783085) (lf 106114751783085)) (node (lf 52233044189211) (lf 1130534363252768862) (lf 52233044189211) (lf 52233044189211)) (node (lf 140204310388959) (lf 7305658340891777351716) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 46731190542357) (lf 8633850931400998748188) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200686117039) (lf 137998775795720) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007331) (lf 882798990016725000) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 909828291207708714) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 139649520484396) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 1130494776001740822) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 7674521151578461880332) (lf 7315693613) (lf 7315693613)) (node (lf 3539301) (lf 8781560015069509140550) (lf 3539301) (lf 3539301))) (node (node (lf 129204361732267) (lf 8412697182392592056374) (lf 129204361732267) (lf 129204361732267)) (node (lf 1513254010252492816) (lf 138001058709546) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056419) (lf 7969876226739257507860) (lf 2056419) (lf 2056419)) (lf 94567060389932)))) (node (node (node (node (lf 1335429) (lf 15704342535) (lf 1335429) (lf 1335429)) (node (lf 103915460059301) (lf 16643981384) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544182333624451366932) (lf 134702926594110) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986667575) (lf 7231871356900223533078) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 15435874328) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 1026937269984608340) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 909808493555515400) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 7453340379872779288612) (lf 3178761) (lf 3178761))) (node (node (lf 10134634630) (lf 7822284264148849655836) (lf 10134634630) (lf 10134634630)) (node (lf 1597507) (lf 138002668584968) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 909831583300042760) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309887) (lf 7674755358550294872112) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 981879282807259180) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 134702523695130) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 1071957875780075532) (lf 16040943791) (lf 16040943791)) (lf 3408249))) (node (node (node (lf 1409392645) (lf 125353654517846) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 128657491050586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775720983) (lf 1130514569895690302) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521802424) (lf 7305793441184017317910) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957257) (lf 136347495497752) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 9371981933915436531796) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364418639) (lf 999881586956746760) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 828759099599880230) (lf 3178773) (lf 3178773))) (node (node (lf 10404368998033136959498) (lf 981870486714236956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5704851525) (lf 134702523580428) (lf 5704851525) (lf 5704851525)) (node (lf 1892581) (lf 999910174259494920) (lf 1892581) (lf 1892581)) (node (lf 3260747) (lf 972886383511928902) (lf 3260747) (lf 3260747))) (node (node (lf 1026915284114751620) (lf 12214403126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802479684) (lf 1103490771363348516) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1958097) (lf 828752501322055700) (lf 1958097) (lf 1958097)) (lf 3383707))) (node (node (node (lf 319495) (lf 981870486713761816) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 1116998268757803072) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 1103503967784779846) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007261) (lf 891813891624452122) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 1144039658134208536) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 9150612001129799385178) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777873) (lf 972867685371379720) (lf 1777873) (lf 1777873)) (node (lf 3277083) (lf 7969876236634862157862) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186381) (lf 7822239236948668891180) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630151012419) (lf 134702523645972) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407411765419) (lf 7305577262904345001996) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359067) (lf 7674755366246876266558) (lf 3359067) (lf 3359067))) (node (node (lf 2617548809) (lf 8043735279319965663286) (lf 2617548809) (lf 2617548809)) (node (lf 14966989007) (lf 1103492970520854566) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7674638249566820237332) (lf 811059) (lf 811059)) (lf 119852807421959))) (node (node (node (lf 1400971) (lf 1144008871808172056) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 1117009263874179144) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 792710503452475400) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555360443678942) (lf 7453250307880231714852) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 83418980732527781374738436) (lf 7822239228152575868956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139650863194286) (lf 134701314785288) (lf 139650863194286) (lf 139650863194286)) (node (lf 1876069) (lf 101166881308680) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 7453367404769078444074) (lf 3326251) (lf 3326251))) (node (node (lf 1581213) (lf 8412580083304722071596) (lf 1581213) (lf 1581213)) (node (lf 44535120453641) (lf 134702523662358) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 828752500785184780) (lf 15906726061) (lf 15906726061)) (node (lf 3359083) (lf 8191327255104513048646) (lf 3359083) (lf 3359083))) (node (node (lf 1053937981860438154) (lf 9371981917422762115126) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5839167571) (lf 1130512369530224682) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 7674755343157132083220) (lf 1859763) (lf 1859763)) (lf 12214951990))))) (node (node (node (node (node (lf 155653) (lf 1138760) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 125357211287616) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 1130534359763107882) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 8191291198819703324692) (lf 2007253) (lf 2007253))) (node (node (lf 95118293082253) (lf 981884780365135896) (lf 95118293082253) (lf 95118293082253)) (node (lf 417811) (lf 1144034160575987784) (lf 417811) (lf 417811)) (node (lf 122610379350171) (lf 936825693675814920) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 7453277329477995986980) (lf 3162371) (lf 3162371))) (node (node (lf 116558702747794) (lf 9150404801462079504412) (lf 116558702747794) (lf 116558702747794)) (node (lf 21475369022) (lf 16443179016) (lf 21475369022) (lf 21475369022)) (node (lf 1603340847750348836) (lf 972874282441244680) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3309873) (lf 891813893100847152) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 981879282807144492) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 1130512368188047382) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 7453232280287582666764) (lf 69826438324327) (lf 69826438324327)) (lf 3244399))) (node (node (node (lf 1204363) (lf 16644137080) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 128657088397396) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 134703731900490) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 7453250300183650320406) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433739) (lf 954868679756480536) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 8412697198885266473044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761885) (lf 738672804676943880) (lf 761885) (lf 761885)) (node (lf 3178765) (lf 7674737337554715590692) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346069) (lf 85767678918684) (lf 48929945346069) (lf 48929945346069)) (node (lf 13356277955) (lf 138004682096648) (lf 13356277955) (lf 13356277955)) (node (lf 15504007335) (lf 936856480001851400) (lf 15504007335) (lf 15504007335)) (node (lf 3547567) (lf 8191327243009885143088) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 8486484153190006341676) (lf 303139) (lf 303139)) (node (lf 5436432453) (lf 1103492969715548186) (lf 5436432453) (lf 5436432453)) (node (lf 17114718383) (lf 6051207677487115059220) (lf 17114718383) (lf 17114718383)) (lf 3539321))) (node (node (node (lf 4630814725) (lf 1026940571136852058) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (node (lf 65426780905495) (lf 891820486613844036) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 7674755344256643710998) (lf 2089211) (lf 2089211))) (node (node (lf 1450129) (lf 1053958868151468056) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 1035947767908483158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612367) (lf 936833390257324040) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211543) (lf 882806693175001126) (lf 3211543) (lf 3211543))) (node (node (lf 119857170497674) (lf 8486484144393913319452) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377182341) (lf 1130514566540247052) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 999917870841004040) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 999910180299456586) (lf 3178833) (lf 3178833))) (node (node (lf 6912663591) (lf 126456051843126) (lf 6912663591) (lf 6912663591)) (node (lf 5436465223) (lf 1103500666968145956) (lf 5436465223) (lf 5436465223)) (node (lf 15906513073) (lf 6494001592850987663380) (lf 15906513073) (lf 15906513073)) (lf 9060401163))) (node (node (node (lf 1677795333) (lf 1144000075715018776) (lf 1677795333) (lf 1677795333)) (node (lf 16040583343) (lf 981890277923536960) (lf 16040583343) (lf 16040583343)) (node (lf 12691760790363645214744) (lf 1130522267282505802) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1126034063100707004) (lf 7453367395972985421850) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14161207443) (lf 6715389547731715719196) (lf 14161207443) (lf 14161207443)) (node (lf 105565801250972) (lf 9371999957110039068772) (lf 105565801250972) (lf 105565801250972)) (node (lf 7181492323) (lf 882796790993436680) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 7969903258232626429990) (lf 3260711) (lf 3260711))) (node (node (lf 14832345229) (lf 116559775957036) (lf 14832345229) (lf 14832345229)) (node (lf 98531217821735768226848774) (lf 1130514567077117972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224435015574619766954) (lf 8781316788803793485836) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3342687) (lf 7969885260326791331908) (lf 3342687) (lf 3342687))) (node (node (lf 162730942431240) (lf 9371900852629469298742) (lf 162730942431240) (lf 162730942431240)) (node (lf 14966972615) (lf 1103500667102363686) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 936849887495585812) (lf 2007267) (lf 2007267)) (lf 10469212171)))) (node (node (node (node (lf 286739) (lf 14630469643) (lf 286739) (lf 286739)) (node (lf 11068532859376786292748) (lf 139650862661696) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 1130512369932877872) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 6272631657866327261206) (lf 8121147479) (lf 8121147479))) (node (node (lf 774704907479523466) (lf 1116992771199516696) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 20669939748) (lf 1053968763756265544) (lf 20669939748) (lf 20669939748)) (node (lf 120410684874907) (lf 747678904554258440) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 882806693040783396) (lf 3252619) (lf 3252619))) (node (node (lf 47830433718291) (lf 10469687324) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575609) (lf 138001863180296) (lf 12953575609) (lf 12953575609)) (node (lf 15906676901) (lf 111063023042568) (lf 15906676901) (lf 15906676901)) (node (lf 3473717) (lf 7453340386469849055280) (lf 3473717) (lf 3473717))) (node (node (lf 3422904355) (lf 954857684774584364) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 1130517865746268182) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 7969786150348663422988) (lf 69826438291535) (lf 69826438291535)) (lf 3342703))) (node (node (node (lf 1597587) (lf 9328836680) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 15301640278) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 134704671424600) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161176) (lf 7969786155846221561878) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 1116998268757737496) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 9371927890719907987540) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810645) (lf 101165136265224) (lf 1810645) (lf 1810645)) (node (lf 3326221) (lf 7674755351953225105444) (lf 3326221) (lf 3326221))) (node (node (lf 10330573011789929414664) (lf 954848888681562140) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624729795) (lf 1130488178260787212) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 909835981346619400) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 936853188446388286) (lf 3260743) (lf 3260743))) (node (node (lf 827429) (lf 9150611975841031946284) (lf 827429) (lf 827429)) (node (lf 6241738821) (lf 1130525562596212762) (lf 6241738821) (lf 6241738821)) (node (lf 140203773485231) (lf 7305586274501646270484) (lf 140203773485231) (lf 140203773485231)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 1144040757645852683) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 139653412798566) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 1130525565414785092) (lf 1777753) (lf 1777753)) (node (lf 1007709) (lf 8191327228716233981974) (lf 1007709) (lf 1007709))) (node (node (lf 1543675923) (lf 128649974693912) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1035953265466703958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 792723697592205320) (lf 1827037) (lf 1827037)) (node (lf 3326231) (lf 972878685722574886) (lf 3326231) (lf 3326231))) (node (node (lf 1279072873654468620) (lf 9150611967044938924060) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1026937276495052932) (lf 1130534357749841932) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 6051198665889813790732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391829) (lf 999917876880851032) (lf 3391829) (lf 3391829))) (node (node (lf 127005875364007) (lf 8043645207327418089526) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 1130500274633703462) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7969741118750436147220) (lf 974947) (lf 974947)) (lf 1138712))) (node (node (node (lf 1138699) (lf 954857684640038936) (lf 1138699) (lf 1138699)) (node (lf 3288702993) (lf 8486484164185122619456) (lf 3288702993) (lf 3288702993)) (node (lf 16644776148) (lf 1103500669920936016) (lf 16644776148) (lf 16644776148)) (node (lf 69826438225983) (lf 7969903251635556663322) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 1220629) (lf 1220629)) (node (lf 11732696719070564040734) (lf 137998104625160) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789603) (lf 972868784883023880) (lf 15369789603) (lf 15369789603)) (node (lf 3457321) (lf 8191327237512327004198) (lf 3457321) (lf 3457321))) (node (node (lf 4228112411) (lf 126455380754476) (lf 4228112411) (lf 4228112411)) (node (lf 126457193447558) (lf 1130488178931875862) (lf 126457193447558) (lf 126457193447558)) (node (lf 893035) (lf 6493929530858903093260) (lf 893035) (lf 893035)) (node (lf 3424613) (lf 8191291225207982391364) (lf 3424613) (lf 3424613))) (node (node (lf 90068884478223274941366282) (lf 1053942375477067830) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1130534359494672422) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7305793440084505690132) (lf 2023651) (lf 2023651)) (lf 85771235803164)))) (node (node (node (node (lf 1106053) (lf 15436144742) (lf 1106053) (lf 1106053)) (node (lf 103915728511147) (lf 15301640264) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933972254741) (lf 1103500667773452336) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 7674584207470803320854) (lf 8523800631) (lf 8523800631))) (node (node (lf 385035) (lf 704536) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 1144042956669141064) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 855765297221763080) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 972878685588357156) (lf 3350935) (lf 3350935))) (node (node (lf 84023517438318590189256710) (lf 128653330300956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559217) (lf 134703730999304) (lf 12953559217) (lf 12953559217)) (node (lf 61029808365607) (lf 130854232637448) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162431) (lf 7453376415266868084784) (lf 3162431) (lf 3162431))) (node (node (lf 12013838499) (lf 8634031084182186917932) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 1130494776270176282) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 909828289194442764) (lf 16040943847) (lf 16040943847)) (lf 3506547))) (node (node (node (lf 1409359877) (lf 119852807929863) (lf 1409359877) (lf 1409359877)) (node (lf 8707655931444491223180) (lf 17046683734) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002017000365523092) (lf 138004682702958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130777) (lf 972878684648833046) (lf 16712130777) (lf 16712130777))) (node (node (lf 3288473613) (lf 125351037042712) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 9371972926716181774420) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909938767) (lf 909809593067159560) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 8781623046772594769956) (lf 3260687) (lf 3260687))) (node (node (lf 10404098780955983101962) (lf 8634031075386093895708) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235375299) (lf 1130494775330652172) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 1071965570347876360) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457353) (lf 936856486981271620) (lf 3457353) (lf 3457353))) (node (node (lf 125905692565637) (lf 9371999926323713490988) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436383245) (lf 134702523777060) (lf 5436383245) (lf 5436383245)) (node (lf 1958125) (lf 6125057704176870785044) (lf 1958125) (lf 1958125)) (lf 3506557))) (node (node (node (lf 1105927) (lf 85766739034136) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 954868679756546112) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882121) (lf 1103496271203270726) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056413) (lf 7453232287984164061210) (lf 2056413) (lf 2056413))) (node (node (lf 3422773267) (lf 1035953265466703896) (lf 3422773267) (lf 3422773267)) (node (lf 136352328261814) (lf 1144040757645852758) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832836817) (lf 891802890870751240) (lf 14832836817) (lf 14832836817)) (node (lf 3162395) (lf 7305793449980110340134) (lf 3162395) (lf 3162395))) (node (node (lf 12684861595) (lf 9371999917527620468764) (lf 12684861595) (lf 12684861595)) (node (lf 56629748359235) (lf 1130494775867523092) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307900137643) (lf 828743704692031500) (lf 130307900137643) (lf 130307900137643)) (node (lf 3359063) (lf 7969876249829001691198) (lf 3359063) (lf 3359063))) (node (node (lf 1035927981531652230) (lf 1035927976699035702) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 1103489671985922086) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 828759098391920660) (lf 1007699) (lf 1007699)) (lf 116557561364504))) (node (node (node (lf 614411) (lf 1035922479140667416) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 116554004594760) (lf 11879702701) (lf 11879702701)) (node (lf 51133398212635) (lf 666609712007053320) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388927) (lf 7453232293481722200100) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5704458261) (lf 9150359765465805717532) (lf 5704458261) (lf 5704458261)) (node (lf 140200551833775) (lf 137999044263944) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442819) (lf 891806189405683720) (lf 15772442819) (lf 15772442819)) (node (lf 3244331) (lf 972878685991010346) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 864785691287486508) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 1130496975025029142) (lf 48933166964805) (lf 48933166964805)) (node (lf 892973) (lf 7453178237092054122508) (lf 892973) (lf 892973)) (node (lf 3359079) (lf 7969930297422576746566) (lf 3359079) (lf 3359079))) (node (node (lf 129204227498147) (lf 9150566945342316298294) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712335) (lf 1130507971483648042) (lf 1712335) (lf 1712335)) (node (lf 2056403) (lf 7453376399873705295892) (lf 2056403) (lf 2056403)) (lf 1026915282369413164)))) (node (node (node (node (lf 1597573) (lf 15704580202) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 17046683720) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200348022960848916) (lf 138001461477438) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114800375) (lf 7453232285785140805654) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 15704342552) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1035944469373567060) (lf 34638307581975) (lf 34638307581975)) (node (lf 761947) (lf 936830091722391560) (lf 761947) (lf 761947)) (node (lf 3211529) (lf 7305793448880598712356) (lf 3211529) (lf 3211529))) (node (node (lf 100065692762246) (lf 8043645193033766928412) (lf 100065692762246) (lf 100065692762246)) (node (lf 4765294659) (lf 134704670638088) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 972881979022753800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3350935) (lf 7969903263730184568880) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 1026915279752052780) (lf 15235080355) (lf 15235080355)) (node (lf 1053955576127045770) (lf 138001058578458) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114718439) (lf 7453340366678639755276) (lf 17114718439) (lf 17114718439)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 126452897726550) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 136354072559706) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1130517868430622782) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 7453367393773962166294) (lf 2056315) (lf 2056315))) (node (node (lf 5436219409) (lf 116554004594712) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 9150639019429028773972) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357382577569822) (lf 101165404733448) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195157) (lf 7305703377987562766374) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 1026906483659030556) (lf 120407060603027) (lf 120407060603027)) (node (lf 6778593349) (lf 138001058463756) (lf 6778593349) (lf 6778593349)) (node (lf 16711999717) (lf 1071967769371164680) (lf 16711999717) (lf 16711999717)) (node (lf 3342667) (lf 999907981276201030) (lf 3342667) (lf 3342667))) (node (node (lf 125355399856260) (lf 116560447045686) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285399777292) (lf 1130512369127571492) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1958065) (lf 7231862348601457147924) (lf 1958065) (lf 1958065)) (lf 3408255))) (node (node (node (lf 581639) (lf 1026906483658555416) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 954868679890862144) (lf 12819226795) (lf 12819226795)) (node (lf 48933972287513) (lf 1130525565549002822) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007229) (lf 909828290133966874) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 1144040757645852696) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 9371981937213971415130) (lf 16644571321) (lf 16644571321)) (node (lf 122060556402896) (lf 999889283538255880) (lf 122060556402896) (lf 122060556402896)) (node (lf 3293467) (lf 7453376409769309945894) (lf 3293467) (lf 3293467))) (node (node (lf 10537312397) (lf 819749695953223724) (lf 10537312397) (lf 10537312397)) (node (lf 56630687883331) (lf 138001058529300) (lf 56630687883331) (lf 56630687883331)) (node (lf 129207851638955) (lf 7453151215494289850380) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391835) (lf 7969903271426765963326) (lf 3391835) (lf 3391835))) (node (node (lf 3288653833) (lf 8412670160794827784246) (lf 3288653833) (lf 3288653833)) (node (lf 16040730831) (lf 909818392448942118) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 7969786154746709934100) (lf 679987) (lf 679987)) (lf 126452897726488))) (node (node (node (lf 1663115) (lf 12214255640) (lf 1663115) (lf 1663115)) (node (lf 12953460881) (lf 128649974693960) (lf 12953460881) (lf 12953460881)) (node (lf 104576584825608357357961290) (lf 101164465094664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1148555360443678910) (lf 7969759141945038684196) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117108525670547) (lf 819740899860201500) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019871287656622) (lf 137999849668616) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1603340847750594628) (lf 882802288551657480) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3391789) (lf 7674755355251759988778) (lf 3391789) (lf 3391789))) (node (node (lf 1581201) (lf 8486367059599694495788) (lf 1581201) (lf 1581201)) (node (lf 48933166964745) (lf 138001058545686) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941733) (lf 7453223273088327909388) (lf 1941733) (lf 1941733)) (node (lf 3391851) (lf 8781623065464292442182) (lf 3391851) (lf 3391851))) (node (node (lf 1053936882281627786) (lf 12885491776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107603027) (lf 1130514568553513002) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 7969903248337021779988) (lf 1728691) (lf 1728691)) (lf 100064618528822))))) (node (node (node (node (node (lf 155659) (lf 14227767307) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 126456722931776) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 138001058758704) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 8191327227616722354196) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 1026920777309929496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 1053967664244621384) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 972854491231649800) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 7674638258362913259556) (lf 3195139) (lf 3195139))) (node (node (lf 116558232961156) (lf 105563585773596) (lf 116558232961156) (lf 116558232961156)) (node (lf 21475369008) (lf 16845832200) (lf 21475369008) (lf 21475369008)) (node (lf 15369789637) (lf 104465953177608) (lf 15369789637) (lf 15369789637)) (node (lf 3375413) (lf 909828291610361904) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 1053936877918814252) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095364) (lf 1103492969447112726) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030076833871) (lf 7453250294686092181516) (lf 61030076833871) (lf 61030076833871)) (lf 3260783))) (node (node (node (lf 1335435) (lf 17046757502) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 136353669906516) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 138002266783818) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 7969759134248457289750) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 105558888153112) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 8486484175180238897236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810651) (lf 747680004065902600) (lf 1810651) (lf 1810651)) (node (lf 3195149) (lf 7969885242734605287460) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 1026906483658915868) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 972885277557686280) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 882809992917844030) (lf 3162439) (lf 3162439))) (node (node (lf 6778298403) (lf 8634058105779951190060) (lf 6778298403) (lf 6778298403)) (node (lf 6241787979) (lf 1130514567479771162) (lf 6241787979) (lf 6241787979)) (node (lf 131407411994831) (lf 6124994653782087483412) (lf 131407411994831) (lf 131407411994831)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 1053962168901124186) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 139653278580836) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 1130512371275055172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 7969903249436533407766) (lf 2056427) (lf 2056427))) (node (node (lf 1712273) (lf 1117009263874179096) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925158) (lf 1053962166686400598) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139652943790286) (lf 972862187813158920) (lf 139652943790286) (lf 139652943790286)) (node (lf 3227927) (lf 891813892429758502) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 8634058096983858167836) (lf 1286173) (lf 1286173)) (node (lf 125358554259650) (lf 1103496267310956556) (lf 125358554259650) (lf 125358554259650)) (node (lf 61030211084331) (lf 1071975465952673800) (lf 61030211084331) (lf 61030211084331)) (node (lf 3244369) (lf 1071967774337515594) (lf 3244369) (lf 3244369))) (node (node (lf 88859811120685952352403462) (lf 128655075131446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1130525563267301412) (lf 6376005711) (lf 6376005711)) (node (lf 1712305) (lf 828753600833699860) (lf 1712305) (lf 1712305)) (lf 85771235328024))) (node (node (node (lf 1677860873) (lf 11543085080) (lf 1677860873) (lf 1677860873)) (node (lf 1450033) (lf 1026926274868330560) (lf 1450033) (lf 1450033)) (node (lf 103972048106303450790821912) (lf 1130525565817438282) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089087) (lf 7453376403172240179226) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 774704902646890524) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 9371999958209550696550) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 891803990382395400) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 8191264187117543702566) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 11543429164) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821735768159698950) (lf 1130517865612050452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444022773874507946) (lf 6051207673089068548108) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3514795) (lf 8191246189211708604484) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 981884780365398070) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1130522264866586662) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 972878684514615316) (lf 2007251) (lf 2007251)) (lf 85771235688476)))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 548883) (lf 548883)) (node (lf 11068532857727317475340) (lf 14227767368) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981901281160872082) (lf 1103492971191943216) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147447) (lf 6493992586751244533782) (lf 8121147447) (lf 8121147447))) (node (node (lf 774704907278172292) (lf 12885426200) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 20669939732) (lf 1117019159478976584) (lf 20669939732) (lf 20669939732)) (node (lf 9224371956933029675210) (lf 765693303332175880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 891813892295540772) (lf 3260675) (lf 3260675))) (node (node (lf 47830836387863) (lf 119857237147676) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575601) (lf 134703462531080) (lf 12953575601) (lf 12953575601)) (node (lf 15369543845) (lf 114361557975048) (lf 15369543845) (lf 15369543845)) (node (lf 3506485) (lf 7305793455477668479024) (lf 3506485) (lf 3506485))) (node (node (lf 6644129827) (lf 8043735273822407524396) (lf 6644129827) (lf 6644129827)) (node (lf 6107521091) (lf 1130525562327777302) (lf 6107521091) (lf 6107521091)) (node (lf 13503516619794991923246) (lf 855785093665898508) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3482023))) (node (node (node (lf 1597603) (lf 128652189450312) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 15435874390) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 134705074077790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25233924214) (lf 891813891356016662) (lf 25233924214) (lf 25233924214))) (node (node (lf 927837190414745734) (lf 116553870278680) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105015777091735) (lf 8486529211176512684116) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810589) (lf 855766396733407240) (lf 1810589) (lf 1810589)) (node (lf 3162383) (lf 8781559996377811468324) (lf 3162383) (lf 3162383))) (node (node (lf 1261056275853246472) (lf 8043735265026314502172) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 14161600707) (lf 1103472078054785036) (lf 14161600707) (lf 14161600707)) (node (lf 16577781927) (lf 936857579513495560) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 972881985465417790) (lf 3293511) (lf 3293511))) (node (node (lf 3020201989) (lf 9371972904725949218860) (lf 3020201989) (lf 3020201989)) (node (lf 7315480645) (lf 1130534358689366042) (lf 7315480645) (lf 7315480645)) (node (lf 140203773452495) (lf 7453160227091591118868) (lf 140203773452495) (lf 140203773452495)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 774704900767711256) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603593) (lf 1103512763743715396) (lf 48934106603593) (lf 48934106603593)) (node (lf 893021) (lf 828752501724708890) (lf 893021) (lf 893021))) (node (node (lf 1812111379) (lf 136347495612440) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1053967664244621398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967054545) (lf 101166075904008) (lf 14967054545) (lf 14967054545)) (node (lf 3408153) (lf 999900283486847014) (lf 3408153) (lf 3408153))) (node (node (lf 1279072873654419468) (lf 9371972895929856196636) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1026937276495052932) (lf 1130485979774369812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 58830516477995) (lf 6124985642184786214924) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473749) (lf 1071975470918910040) (lf 3473749) (lf 3473749))) (node (node (lf 819750800901554310) (lf 8633941017687197483062) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 134702523793446) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 6494019607249497178132) (lf 974931) (lf 974931)) (lf 9060286488))) (node (node (node (lf 106507) (lf 94563771711512) (lf 106507) (lf 106507)) (node (lf 4362477585) (lf 8634058116775067467840) (lf 4362477585) (lf 4362477585)) (node (lf 1794139) (lf 1130525566220091472) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 8191264180520473935898) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5704425491) (lf 8412490002516081475612) (lf 5704425491) (lf 5704425491)) (node (lf 106115691372719) (lf 134700106678280) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772475619) (lf 999890383049900040) (lf 15772475619) (lf 15772475619)) (node (lf 3522857) (lf 7453277332776530870314) (lf 3522857) (lf 3522857))) (node (node (lf 6375596059) (lf 128654404042796) (lf 6375596059) (lf 6375596059)) (node (lf 126457663250566) (lf 1130493676490096662) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315742765) (lf 7231799293808627335180) (lf 7315742765) (lf 7315742765)) (node (lf 3457381) (lf 8191327254005001420868) (lf 3457381) (lf 3457381))) (node (node (lf 10994736874783114616842) (lf 1116992771199778870) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5436465225) (lf 1130500274902138922) (lf 5436465225) (lf 5436465225)) (node (lf 2023635) (lf 7453367392674450538516) (lf 2023635) (lf 2023635)) (lf 11543085067)))) (node (node (node (node (lf 1138821) (lf 15435874315) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 15435874376) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200349672429731908) (lf 1130525564072607792) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7986798679) (lf 6494001593950499291158) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 14630469656) (lf 385055) (lf 385055)) (node (lf 34638307680295) (lf 1144050653250650184) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956382669815962) (lf 882786895388639240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 999900283352629284) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279781031942) (lf 136349911810076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526449) (lf 138002265882632) (lf 12953526449) (lf 12953526449)) (node (lf 56631493189671) (lf 882809985133166600) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211583) (lf 7674737344151785357360) (lf 3211583) (lf 3211583))) (node (node (lf 15235063971) (lf 9150539918246993887276) (lf 15235063971) (lf 15235063971)) (node (lf 129207314800843) (lf 1130496975293464602) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114718443) (lf 936849886958714892) (lf 17114718443) (lf 17114718443)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 119855827861590) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486540) (lf 125358956118106) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834291348) (lf 1130512370872401982) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130745) (lf 1071957876451164182) (lf 16712130745) (lf 16712130745))) (node (node (lf 5435957261) (lf 126450682888216) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 8634112170965712289876) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451415) (lf 936831191234035720) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 828755801064947750) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 9150539909450900865052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1130496974353940492) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 936859778536783880) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490121) (lf 972885284000301124) (lf 3490121) (lf 3490121))) (node (node (lf 94569074278532) (lf 9372062976718496792620) (lf 94569074278532) (lf 94569074278532)) (node (lf 6241787917) (lf 138001058660388) (lf 6241787917) (lf 6241787917)) (node (lf 16040960209) (lf 6272631656766815633428) (lf 16040960209) (lf 16040960209)) (lf 3539325))) (node (node (node (lf 73735) (lf 954848888546885656) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 105558888218688) (lf 12819243183) (lf 12819243183)) (node (lf 48934106505241) (lf 1130517868967493702) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056381) (lf 7453250302382673575962) (lf 2056381) (lf 2056381))) (node (node (lf 5570256915) (lf 1053967664244621336) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261814) (lf 1144050653250650198) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810649) (lf 909817289648668680) (lf 1810649) (lf 1810649)) (node (lf 3195163) (lf 7453367402570055188518) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 100067101294636) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630151028807) (lf 1130496974890811412) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 7010429357724455305228) (lf 131407411962059) (lf 131407411962059)) (node (lf 3178841) (lf 7453376422963449479230) (lf 3178841) (lf 3178841))) (node (node (lf 8486322024707295297670) (lf 1116992771199664182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448523) (lf 1103490771497566246) (lf 14027448523) (lf 14027448523)) (node (lf 1007667) (lf 7305703368091958116372) (lf 1007667) (lf 1007667)) (lf 9060401176))) (node (node (node (lf 1155211) (lf 1053936877918584856) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 1035944469373550664) (lf 12953460911) (lf 12953460911)) (node (lf 52232909905947) (lf 738667307118723080) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310257855) (lf 7969741127546529169444) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5704491029) (lf 100066027552796) (lf 5704491029) (lf 5704491029)) (node (lf 105565935550638) (lf 134701180551176) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772442787) (lf 909820588183601160) (lf 15772442787) (lf 15772442787)) (node (lf 3260715) (lf 1071957877793341482) (lf 3260715) (lf 3260715))) (node (node (lf 12953297041) (lf 864785692227010604) (lf 12953297041) (lf 12953297041)) (node (lf 40136939708425) (lf 1103478675795738646) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 6125057699778824273932) (lf 1941739) (lf 1941739)) (node (lf 3408231) (lf 8191291226307494019142) (lf 3408231) (lf 3408231))) (node (node (lf 783720904639398026) (lf 9150611981338590085174) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712273) (lf 1103489672254357546) (lf 1712273) (lf 1712273)) (node (lf 2056371) (lf 7674737328758622568468) (lf 2056371) (lf 2056371)) (lf 1053936880133685292)))) (node (node (node (node (lf 1204359) (lf 15704342539) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 14227783764) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544200349672429617172) (lf 134703329247300) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712130791) (lf 7674593214670058078230) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 16643981336) (lf 1187975) (lf 1187975)) (node (lf 65425170161703) (lf 1053958868151484500) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241869853) (lf 972858889278226440) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 7453367401470543560740) (lf 3227913) (lf 3227913))) (node (node (lf 12215050374) (lf 8412580074508629049372) (lf 12215050374) (lf 12215050374)) (node (lf 5570601027) (lf 138003205521416) (lf 5570601027) (lf 5570601027)) (node (lf 13208400238163494748198) (lf 999903577189629960) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408193) (lf 8191264192615101841456) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 1116987273641639980) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173398212746) (lf 1130507970409906202) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040911055) (lf 7969885229540465754124) (lf 16040911055) (lf 16040911055)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 126450683002891) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470487) (lf 1130525565012131902) (lf 52232641470487) (lf 52232641470487)) (node (lf 1040507) (lf 7674728322658879438870) (lf 1040507) (lf 1040507))) (node (node (lf 1187981) (lf 981901273039798296) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 9371999948313946046548) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658223678075989245982) (lf 882790193923571720) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227925) (lf 7453277330577507614758) (lf 3227925) (lf 3227925))) (node (node (lf 85772310036618) (lf 1035913683047989276) (lf 85772310036618) (lf 85772310036618)) (node (lf 55531042054213) (lf 1130507969470382092) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040039) (lf 972891874627551240) (lf 2040039) (lf 2040039)) (node (lf 3457357) (lf 1071965575314260038) (lf 3457357) (lf 3457357))) (node (node (lf 125355869642884) (lf 12214517814) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285802430476) (lf 1130514568150859812) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16040730801) (lf 7305649324896429572116) (lf 16040730801) (lf 16040730801)) (lf 3473791))) (node (node (node (lf 1237127) (lf 1035913683047514136) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 8412670166292385923136) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 1103512763877933126) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 936849887898239002) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 1117021358502264856) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 9150639022727563657306) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 1071946878649925640) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 7674737338654227218470) (lf 3375389) (lf 3375389))) (node (node (lf 12684861589) (lf 8412535047308448284716) (lf 12684861589) (lf 12684861589)) (node (lf 56630687948871) (lf 1130507970007253012) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234498250) (lf 7674512144379207122956) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3473755) (lf 8191264200311683235902) (lf 3473755) (lf 3473755))) (node (node (lf 3288637449) (lf 8486457137089800208438) (lf 3288637449) (lf 3288637449)) (node (lf 13893198023) (lf 1130514568285077542) (lf 13893198023) (lf 13893198023)) (node (lf 13651140118577370775602) (lf 882806691967041556) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 136348502523928))) (node (node (node (lf 1155085) (lf 100060390408216) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 136347495612488) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584816600607743361050) (lf 882782497342062600) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148555360443547838) (lf 828759099465662500) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 117108525670533) (lf 8412535038512355262492) (lf 117108525670533) (lf 117108525670533)) (node (lf 139650796011694) (lf 138000118136840) (lf 139650796011694) (lf 139650796011694)) (node (lf 1603340847750594596) (lf 891809487940616200) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3440941) (lf 7969903260431649685546) (lf 3440941) (lf 3440941))) (node (node (lf 12886179984) (lf 8633941012189639344172) (lf 12886179984) (lf 12886179984)) (node (lf 48933703852101) (lf 1130507970141470742) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941677) (lf 7969732107153134878732) (lf 1941677) (lf 1941677)) (node (lf 3441003) (lf 8781650089261079969866) (lf 3441003) (lf 3441003))) (node (node (lf 1053937981793255562) (lf 116561118134336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5704933443) (lf 1130517867088445482) (lf 5704933443) (lf 5704933443)) (node (lf 9224480056518695862450) (lf 8191264177221939052564) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035927978913873974))))) (node (node (node (node (node (lf 286731) (lf 704523) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 128655746220096) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1130507971886301232) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 7453178242589612261398) (lf 8523817079) (lf 8523817079))) (node (node (lf 702640716170477700) (lf 1035927976698888216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388627) (lf 1117018059967332424) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 675621309442588680) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 7969786163542802956324) (lf 3219847) (lf 3219847))) (node (node (lf 954848892909928580) (lf 10469572636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575613) (lf 138001460477960) (lf 12953575613) (lf 12953575613)) (node (lf 15369789605) (lf 107764488110088) (lf 15369789605) (lf 15369789605)) (node (lf 3391797) (lf 972878686393663536) (lf 3391797) (lf 3391797))) (node (node (lf 3422871587) (lf 1116987273641525292) (lf 3422871587) (lf 3422871587)) (node (lf 12101460469257547055112) (lf 1130514567211335702) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030076833839) (lf 7969759128750899150860) (lf 61030076833839) (lf 61030076833839)) (lf 3285391))) (node (node (node (lf 1597579) (lf 17046683659) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 139652204838996) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510599237781) (lf 134704134553680) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144050661371723958) (lf 828759098526138390) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1433735) (lf 981890277923356696) (lf 1433735) (lf 1433735)) (node (lf 105015777091763) (lf 8634058127770183745620) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 765694402843820040) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 8191246171619522560036) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 1116978477548503068) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 666609718919331852) (lf 14161584323) (lf 14161584323)) (node (lf 16040911047) (lf 999906875724562440) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 891817192172601406) (lf 3211591) (lf 3211591))) (node (node (lf 368677) (lf 8486529189186280128556) (lf 368677) (lf 368677)) (node (lf 7315529803) (lf 1130517866014703642) (lf 7315529803) (lf 7315529803)) (node (lf 131407411994799) (lf 828744804740546580) (lf 131407411994799) (lf 131407411994799)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1144034161448697946) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 128658296356966) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 1103496271069052996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 8781559988681230073878) (lf 2056411) (lf 2056411))) (node (node (lf 14027202705) (lf 119852807929880) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1117012562409111638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967087321) (lf 747687700647411720) (lf 14967087321) (lf 14967087321)) (node (lf 3277079) (lf 909828290939273254) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561454579844) (lf 1130517865075179532) (lf 116561454579844) (lf 116561454579844)) (node (lf 59930564976683) (lf 5534689831825006821388) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342673) (lf 972891881070067792) (lf 3342673) (lf 3342673))) (node (node (lf 127005338427555) (lf 136351656640566) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 1130534359360454692) (lf 7449747535) (lf 7449747535)) (node (lf 130857723101360) (lf 7305658332095684329492) (lf 130857723101360) (lf 130857723101360)) (lf 1105944))) (node (node (node (lf 4899151881) (lf 864785690750451736) (lf 4899151881) (lf 4899151881)) (node (lf 3288719405) (lf 1116998268757917760) (lf 3288719405) (lf 3288719405)) (node (lf 12691900403601495359512) (lf 1103512764146368586) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 69826975227967) (lf 7969885237237047148570) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14161240211) (lf 7822194192156302082076) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 9372063008604333998182) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772459235) (lf 909818389160312840) (lf 15772459235) (lf 15772459235)) (node (lf 3375401) (lf 8781559997477323096102) (lf 3375401) (lf 3375401))) (node (node (lf 8117414155484147122316) (lf 119858310889516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 113263053914246) (lf 1130525562193559572) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941613) (lf 6124994649384040972300) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 8781541999571487998020) (lf 3375461) (lf 3375461))) (node (node (lf 58827026571307) (lf 1026920777310191670) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 1130525563401519142) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 7453340371076686266388) (lf 2007219) (lf 2007219)) (lf 954848892238331932)))) (node (node (node (node (lf 548899) (lf 15301640203) (lf 548899) (lf 548899)) (node (lf 11068532859376786243596) (lf 704584) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1744981) (lf 1130514568956166192) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 828752501456273430) (lf 8523800679) (lf 8523800679))) (node (node (lf 253969) (lf 589848) (lf 253969) (lf 253969)) (node (lf 169328146415636) (lf 1144040757645852744) (lf 169328146415636) (lf 169328146415636)) (node (lf 9224371956933029675162) (lf 792714901499052040) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 909828290805055524) (lf 3293443) (lf 3293443))) (node (node (lf 47832447000599) (lf 125354795368476) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115557171377) (lf 108859906113544) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074083391570215076) (lf 118759604551688) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522869) (lf 7453367408067613327408) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 7181393995) (lf 1130534358420930582) (lf 7181393995) (lf 7181393995)) (node (lf 13503584176538181550126) (lf 882806691430170636) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 116557292945492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 15704342614) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406036) (lf 138003608961118) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307161176) (lf 909828289865531414) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187857) (lf 5771952152) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 8634103163766457532500) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832803997) (lf 882787994900283400) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 7969930278730879074340) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 8412670146501176623132) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 738667312957390860) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 972886377069330440) (lf 15503777959) (lf 15503777959)) (node (lf 3342663) (lf 891820490707484740) (lf 3342663) (lf 3342663))) (node (node (lf 6778363941) (lf 9371981911925203976236) (lf 6778363941) (lf 6778363941)) (node (lf 5033730061) (lf 1130494776941264932) (lf 5033730061) (lf 5033730061)) (node (lf 140203773452463) (lf 7969669061156398088212) (lf 140203773452463) (lf 140203773452463)) (lf 3441021))) (node (node (node (lf 13221798021) (lf 819740897712504856) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 139653681234026) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 1130534361507938372) (lf 66526426882133) (lf 66526426882133)) (node (lf 208915397443676) (lf 7453223280784909303834) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5570207763) (lf 1026940568519524376) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 1117018059967332438) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827033) (lf 855774093314916360) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 1071957877524906022) (lf 3490073) (lf 3490073))) (node (node (lf 10537361557) (lf 9371981903129110954012) (lf 10537361557) (lf 10537361557)) (node (lf 125358554259588) (lf 1130488178797658132) (lf 125358554259588) (lf 125358554259588)) (node (lf 109412288176133265261609034) (lf 6272559594774731063308) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490133) (lf 1071978769453793374) (lf 3490133) (lf 3490133))) (node (node (lf 1035923583015338118) (lf 954863182198407222) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 138001058676774) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7453250299084138692628) (lf 974899) (lf 974899)) (lf 9328721944))) (node (node (node (lf 221195) (lf 981879282806915096) (lf 221195) (lf 221195)) (node (lf 11215908654132681342992) (lf 8634103152771341254720) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189259) (lf 1130534362313244752) (lf 52233044189259) (lf 52233044189259)) (node (lf 14093884496544902398014) (lf 828753601907441700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1946361877) (lf 8486276978811053899804) (lf 1946361877) (lf 1946361877)) (node (lf 140200686117047) (lf 137998641561608) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007363) (lf 792726996127137800) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 7969786166841337839658) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 136350985551916) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 1103473178237517846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893029) (lf 7453160222693544607756) (lf 893029) (lf 893029)) (node (lf 3506533) (lf 8781623064364780814404) (lf 3506533) (lf 3506533))) (node (node (lf 10994736874783047434250) (lf 1144014369366655030) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436416017) (lf 134702523826218) (lf 5436416017) (lf 5436416017)) (node (lf 2023603) (lf 7674728321559367811092) (lf 2023603) (lf 2023603)) (lf 11543863340)))) (node (node (node (node (lf 1204357) (lf 15436177510) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 15704342600) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544200349672429731860) (lf 1130534360165761072) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986798647) (lf 828753600967917590) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 15301640216) (lf 647199) (lf 647199)) (node (lf 34638307680279) (lf 981901273039814740) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810525) (lf 891794094777597960) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 1071957877390688292) (lf 3514795) (lf 3514795))) (node (node (lf 100065692762246) (lf 139648446742556) (lf 100065692762246) (lf 100065692762246)) (node (lf 869299194305118384) (lf 134704133701640) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808136231) (lf 891817184522125320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277119) (lf 7969885249331675054128) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 9371900847131911159852) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 1130500273828397082) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943823) (lf 972878683977744396) (lf 16040943823) (lf 16040943823)) (lf 3375481))) (node (node (node (lf 4630585349) (lf 119856096297046) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 126458467762266) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 1103492972131467326) (lf 52232775721031) (lf 52232775721031)) (node (lf 16711884985) (lf 7969849206241004863510) (lf 16711884985) (lf 16711884985))) (node (node (lf 3288473609) (lf 128649974579224) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 9150621005030519259220) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 972859988789870600) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326223) (lf 7453250308979743342630) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033204142090) (lf 9371900838335818137628) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 6778560579) (lf 1130500272888872972) (lf 6778560579) (lf 6778560579)) (node (lf 9076870067985174806694) (lf 972888576092618760) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 936857586492899398) (lf 3195211) (lf 3195211))) (node (node (lf 125355869642914) (lf 105565330604086) (lf 125355869642914) (lf 125355869642914)) (node (lf 7315529741) (lf 1103489671851704356) (lf 7315529741) (lf 7315529741)) (node (lf 16040960177) (lf 6493992585651732906004) (lf 16040960177) (lf 16040960177)) (lf 3359103))) (node (node (node (lf 188423) (lf 85767678558232) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 1053947873035092032) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882073) (lf 1103500669249847366) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007277) (lf 7453277323980437848090) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 1117018059967332376) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 8634103167064992415834) (lf 16644513974) (lf 16644513974)) (node (lf 1810641) (lf 936838887815544840) (lf 1810641) (lf 1810641)) (node (lf 3244315) (lf 7674728331454972461094) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186389) (lf 819749695013699628) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687899719) (lf 1130500273425743892) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 7231790286609372577804) (lf 131407411962027) (lf 131407411962027)) (node (lf 3277145) (lf 7969885257028256448574) (lf 3277145) (lf 3277145))) (node (node (lf 3288653861) (lf 1144014369366540342) (lf 3288653861) (lf 3288653861)) (node (lf 14027448519) (lf 1130512369261789222) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 7453277320681902964756) (lf 811091) (lf 811091)) (lf 9328836632))) (node (node (node (lf 1269899) (lf 1116987273641295896) (lf 1269899) (lf 1269899)) (node (lf 12953460909) (lf 1053958868151468104) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 765688905285599240) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 828755800930730020) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5704425477) (lf 819740898920677404) (lf 5704425477) (lf 5704425477)) (node (lf 139650863194294) (lf 137999715434504) (lf 139650863194294) (lf 139650863194294)) (node (lf 8634112179769926238370) (lf 972870983906312200) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309867) (lf 7453340383171314171946) (lf 3309867) (lf 3309867))) (node (node (lf 1286289) (lf 8043645201829859950636) (lf 1286289) (lf 1286289)) (node (lf 48933703852103) (lf 1130500273559961622) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726117) (lf 6493992581253686394892) (lf 15906726117) (lf 15906726117)) (node (lf 3457383) (lf 8781587036667273412678) (lf 3457383) (lf 3457383))) (node (node (lf 8633859947400709554314) (lf 9371972910223507357750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 1103490771766001706) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7969885233938512265236) (lf 1859795) (lf 1859795)) (lf 12214255627)))) (node (node (node (node (lf 1335431) (lf 15704612970) (lf 1335431) (lf 1335431)) (node (lf 130303739125901) (lf 119860995244116) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 134703463465030) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130743) (lf 7969741119849947774998) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 17046683672) (lf 1433745) (lf 1433745)) (node (lf 65425170161687) (lf 1117009263874195540) (lf 65425170161687) (lf 65425170161687)) (node (lf 761941) (lf 999880487445102600) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 7969876235535350530084) (lf 3260681) (lf 3260681))) (node (node (lf 100065692762246) (lf 8633941003393546321948) (lf 100065692762246) (lf 100065692762246)) (node (lf 6644342851) (lf 134705073340424) (lf 6644342851) (lf 6644342851)) (node (lf 16040911075) (lf 891820483057057800) (lf 16040911075) (lf 16040911075)) (node (lf 3440961) (lf 8781560002974881234992) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 1144008871808516140) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173196812426) (lf 1130511268944838682) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 7674755338759085572108) (lf 16040911023) (lf 16040911023)) (lf 3473785))) (node (node (node (lf 2483200005) (lf 136348502523990) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1130534361105285182) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 7453376400973216923670) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 1026937269984591896) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 9372062998708729348180) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587355) (lf 891797393312530440) (lf 17114587355) (lf 17114587355)) (node (lf 3277077) (lf 7969786164642314584102) (lf 3277077) (lf 3277077))) (node (node (lf 119857237680266) (lf 1144000075715493916) (lf 119857237680266) (lf 119857237680266)) (node (lf 6778691653) (lf 1103489670241091596) (lf 6778691653) (lf 6778691653)) (node (lf 2040037) (lf 999913472794427400) (lf 2040037) (lf 2040037)) (node (lf 3490125) (lf 936859785516154954) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1103496268921569316) (lf 1695823) (lf 1695823)) (node (lf 1941713) (lf 7453223277486374420500) (lf 1941713) (lf 1941713)) (lf 9059893259))) (node (node (node (lf 1368199) (lf 1053928081825431576) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 8634031095177303195712) (lf 12819226791) (lf 12819226791)) (node (lf 66526426767385) (lf 1130534361642156102) (lf 66526426767385) (lf 66526426767385)) (node (lf 1941693) (lf 972878684917268506) (lf 1941693) (lf 1941693))) (node (node (lf 10403111059) (lf 1144042956669141016) (lf 10403111059) (lf 10403111059)) (node (lf 12953559197) (lf 9371999951612480929882) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 792724797103849480) (lf 6913040483) (lf 6913040483)) (node (lf 3490077) (lf 7969885243834116915238) (lf 3490077) (lf 3490077))) (node (node (lf 14832345237) (lf 8633895976193365557292) (lf 14832345237) (lf 14832345237)) (node (lf 98530627489893313900199942) (lf 1130512368053829652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234498218) (lf 7969660049559096819724) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3277151) (lf 8781560010671462629438) (lf 3277151) (lf 3277151))) (node (node (lf 162730942447652) (lf 8634031089679745056822) (lf 162730942447652) (lf 162730942447652)) (node (lf 14966972619) (lf 1103496269055787046) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 891813891221798932) (lf 2023669) (lf 2023669)) (lf 774704900767711243))) (node (node (node (lf 3020136461) (lf 954863182198259736) (lf 3020136461) (lf 3020136461)) (node (lf 1466419) (lf 1053962166686400584) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 891789696731021320) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148555359906676926) (lf 7231916400593078714404) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 85771907383428) (lf 8486322014807327686684) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 134701985955848) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 909823886718533640) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457325) (lf 855785096081817648) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 954857684640268332) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1103489670912180246) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 8781388846397831544844) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 8191327260602071187536) (lf 3457387) (lf 3457387))) (node (node (lf 1417261) (lf 12885606464) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1103500667370799146) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 8781559987581718446100) (lf 2040053) (lf 2040053)) (lf 1105992))))))
set_option maxRecDepth 524288 in
private def p33137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c32280b720e22bcc7d4826b13491a1e02c86470c86026435781db0d0e2bcc26286d51f3e04d2835cb73180a42c483550d380e6051402c8243219a026435786b10d0e1a2c37886c521a62dcc602906b029e4342869c073048606142a581db03d6080c57550d196e62d5457e90cf82420442866c0b701662baa865c1d703b62bda5d8c20704062ec2862c2ad2171430e3ca869ca173017408e50858c8e191458a8fc516212f968158691210a42e43288b7121862f92842c64500d601bc0388b93210a2f2285cc0b715f52f963488b71217230cc86282430ca2191c321903b061602ac17b8293218213145f3843917ca432626c85c6a18f152c5ee50c58c8e19141e683d117ba3f145eb50c382e241ec5f350c180ae02648378114a173032406890b8a17f191c321843f098a2f9a85ec0bb013142ee05b80b320e2423457550b9a01e2e4a85bc6470c8a42d603d839ca1670a2c7fccff90c5941ae03986470c8641ac5ca80990d5e1a1c36a813508ee131460050b1a06202dc57e50af80ea0222856c201166142ae32185f50bd240ec16482fca1532f7428b8c50a14f1e9c35250a58c8e19145c98ba50a2e3f145d04f978bba193c7cb878ea147315484e8c6ca143011c042509f8f4e1bc284ec3e3210d426e35687a50d4542660248088a11b0f548465097879a0f4462846938e5e026434986b6a12b1a2c849c6b10131424618d809906c21ac4847c7950e51423603a908b8c8e19141ce5089864210fc1b250878c8e190c2625085a01e096c840c02903f941866078fc51815409e03b902696773f1462d46918d22413c818906116762fc282fc6c50221301606480d1201e2e5259dcc0518661a44830904f04be190c17c82fd05762cec5bd805f20be05a402b80b304060bfc12480712102421405683bf04dd42163289083818a171a840c64500f61fd42a58c24a0bf2e6c8078017005206d482f4c05a0c2301283fc07b20cb0f54056506184be40ea348c25f00be41840c790650d21417682e8098a0fb1e54362506f8d8a1e54358505d8d661c0e7db81108d23097c05e9061031e01d482e805f1866190c17c82fd015a0bfc15d905520de07fc83981cf20fa2e6c6028243077e14bc5bd80570d2202dc137469180ae0efc323864516222bf434883d507b23ea458a8b210a9610fc5624691848641c4137c0990d6a09bc3488702a0fb2dec0b48b9aa0f713442e35079a0ee2eac0b88b6aa0ef05a40b68b8ca0eb152c5c3507380de01c45ca5071817602dc58c506f831e41b602381b4a0d72e540b48b72a04701d40ad90228d831e943605025a04a1a62834c43f0229419e12f805f20cb0aac0e650638f0e1b62830c25f0c860bf4155905f976a30140ee8b04a0bb19140cb81fca0b7190c18482ab05ed416603a8086a0af05a4088505582a240fa829d043209d41463d386d4a09f19543288645046a08e403c825b2095413611c904b832207f2824c3df09891c963d28724a08f1b54822c7a70d5d410e321904184aa40d618682f8986740d4619503f8c8e40f603b813ea03b17d42f4805d00be0b2480e5035a06a40ee321830b05f140e606b8116a06b095460b825f206a2faa81bc6c70f0e1b8a81ac1db164540ce3d386baa0631914816c07920593eb603d8fac8dcb1a4437247bb8f761dee3d6877aa05f0ab408b50278c8e409a816c25b03f106f62688c70836f06dc00c81bca057190c156830b05ed40a62628c70a04f037c0a150258f4a1ab2811c045010940863238645079e0f2c80fcc5f1f8a31a280ec643014e0bf280dc643013e0bf280cc42902093e3e7c7862aa02f0184191836aa02b006c809c02d03691ea63d4864ea02321b42298868a01f191c806c0770285402e1f184c4a0130f8c26d50078b3619ea802c199033617f2801c41720031d3c31786978d2e1e827ffc6090c553ff6303866e9ff70a347fcc7990e0f1eb43834ff78f3218ba34ac79b0d2a1c7c1804ff58c2a0d5c2224ff387d6171a7f8c61f0bfe0b3c31c4fef8322011c0dc47118f721c42384c5750cc519be31e866e832b0a3432781950e113fb608782a29fd71d643dc86dc9fd3190c30d867a9fcf1c3409686cf8d2e1b3a7f2c06708aa32da7f1c35700ce34227f0c7b90eb13f7e061827c9fbb11143a4c7490ea71ee43a944f789ee17f27edc79d0e113f6613d827501593f5e2d9866289ef00a401584f69fab0b7c3314fd384b607d27e8c44d1f9f0fe420a4fcd802e00ac1a34fcb809a0d3a7e4c191043207d27e3c0db01fd3e8e1958fa29f8b01ec1ee832b07413f0e06b80fe9f8303fc01481ba8e271e943894fbf8c863ef616e86629f7701841b34fb98e563ede3c386c68a57148429585fc9f6b0294054802e9f67140c7d8c64f0ed606563ce87ae8327064c0ca85fc9f5f01841ee83669f5b0f7c1d04fab87ce02b27d4c4d11f3d3e9e2ff861b0c713e963218645149d3e8e03d83dd07313e8626b86629f3f2c5423b8b209f3701ec1928f9a9f3b0f5c1b4c06106460da27cdc3d507313e6624d8641071e15ac23d864f0eb23e5e3dc87a89f2b09740fc4f93832e07d27c8c62d09fa1da63cc86ff8f5a1da2104c641093615cc104864f0dfe1e343d84f8f8f2e3e363dc87b69f17182c22b862e9f1318343174f87880a101c0174f858b9e0a2a7c1c19704b207527c0c3570709) (ReplayFast.packedGroup 6 0x4e41c881ee853f42dc6284297853e0a5c7cb51519f8a31928a7c43f2181417e3ca905ea12f425c62f83c918d145363568098a297423461c5149a25a09045f951478a4e302a8a2c37907e1450e8a1824d049e2f428a1cbeb049630fa59dcb3b18c945062e28bfca27f191c31d86430c8a19ac51e82eb149e11dc23a84710a9215145ee913d853a0a547cb513b8a9628e2890d121013144e62a58bf2a26f1eb43c8c7910bb944d60c281ff03d1448e323864322460b9c51e51338c8e2802898c04b01fd44be6018ba9178d44b6123823d180d14d629a85b0a257152c6324155806200cc599815516a544a61278c02a24f14440e751258a5216c2810c3d32041448e32389bea2431acc88fc7870e2d447617f911b83fe09f288ccc0705362dda88bc0d102d201c414d813310361b5e83e86d6a08b004404c90450d0944563b086f6a227410c5f9504b80f2412a5d4c1911751046e02e811aa2230c2c16d510782d601bc883510f832208d2817c0d7205d443606b910b80ba0462397c71b0e5d442603a8645042a07e2883c2e90266441638c87610db5426e84d8098a20706440da50f38d5e0262823c099208e04ca877c31505b541c603c8a92a0a743dc1824fa5817e09f25d4c64500f208440fd4b6d831e419a5a7c05501622d3a5adc62905b52d460908b5a969f020403490c30d4d206e06881108ddb095417c413f80e207a2031c81b00c62d3c7d2813f20e2409c03b86550bea17a43288645201e415400e9053059a06fc549823504ca094c0e7853d03be1bb439187a321c6293209fc063204e2d3c5d48b6d00ee191c09f814f16a2048487a4ba980c62ea483881b4a17709a41824ba980ee191c00b8142969f068403180770c8a403c82a8029034e25b432a86510c8a08e411b825103f92a4e32290f28bc31e1c37a406395e6191451780630bc2019c32386430c8a133c5d58a93096a29fa2f0c6470c86191446f88d1096a133c5d5406380c62e5c0ed8b931736206c1588b6b1752049487a406395e6018c85d8063103617d42f485e1062a0b1a2f0c063103617d42f48b4f062a0b12031c81b0bc2410c0318b4f0bea17a416290d58c6e0b6a5a7c81b05622e6a031c5e1208643d40318065220643bc5a790d504a6030c13e81ff02fa1364267814502b62e9c5d58b2b078a0fc403680810e8e1c6c355510380ce43d22f0cba9208617841c1837b07022e9c5d08b9f21fb01841eb832306cd17865d490ef169e194c2f085f3173a43f45c990d503b2092c06b8b910096041407f842d028a14340db81bb03fe088c108817f16562e5483980b1006207ac04091018dee1d8435450fd80aa206c129910121fa440c034812517360ac45b551038d3a1e543a285c50b762e9c5d683c707e143f605c90fca20300c401a8b2b172243fe05f822304f943f62e28ba6a1f701d405f8223214143e68218b96a1ef1e6c38f50ef97362bcc87782db21ea049c31b8ba8a1df43bc57950f58c8a226a879c19704b207f2877c81b17361914877889aa1e31e6487150ef82422dac158831521db2e4c0ed8b96a1d743ac07780f3126543ae46180f510bd1a3e37b80110ec21a3a874cb8d0cd62e3a873c2530399439631690398c9e1e643d687aa8dd71e343755025813240940344b4d80ba40e240dd0e5169a2dac322881b02392d36322881f0c8e04fc0a790e50ca617842f98b4d085e11a416b8b7a969b1914511902721ca2d3432280f311351a5e34b874ea1cb19144e2889b021e28ba871c6070c594386821900f20aa00a400b904f03692f965f28bcaa1bf14bc0e9475b8f5a1d6a3cdc79d0f35437635a8098a1b72e748138b7c96f72dec86cd02717351d2e3d6874aa16319148588fa4a1af191450350d597262e742fa85e90c8a2dac166829b138942ee1848b9aa1630b9c4e250ad80ee19140fd90718052403a0aac0770c8e0552811c0770c8e00c40198b3d16ba055606c815502813ff605e90228f6f1ee43db8ffc8d771aec3d3869a8e072e542a58ba484df099413786910e0641c2137c70304de41c65e781db16093e7e7cf8af284df098c32182fd0e0640748188645057614a42d881cf077e0f6c1f38029201e41cc83c864305fa0aec17c82ff16f6015c5f88c29047a02ec137506987b602b2602c05718022fe4602817120d11c0e132870320e22f92845c643055a0bf25d7c1dd175d421606c900ea05f017481747038e0641c6131903aa0570e847d4c3d50b8d1c0e322896d0d0e30cc818902b2076028c055870303b62bf2381c54b03b6191c3228af1162a05a41d08af30056403a343c2650d0d1b8e38180590d661b8c04c858b03892ec604c90450de11bbe3d286ee94db2ec48568b34934b19447f9468b8c8e19145fd8fc517f11a1e5f28c33218a090c323864520760c2c04f80a30156096c0be8145134a1a2c8279055073a1a1c84280b720e22bf45798fa90a9609b45365085a0e642c2343d073174a2e1c58a80d1016e1a1a4d2c3c7079a0f4c8458c6109a23192345c64306160bdc149903b04b602ac05180590486191c32289a507160e8485d802b201e41cc04c86b10d161b840ed8afd210a434e0c28517038926964d281db162941ae3ca86e0934b0514321830b05ee0a4c81d825b0156431402c824300e6434c82a906b0a962694858c1db15e22bcc0688686934b)) (q (ReplayFast.packedGroup 6 0x11d43358391204201bc0b682e52286015404c86b50ec21e248b38bc90a93145c2c7454580f6191c3228c0308eb07f4238c02d073d0a5e23b8825233e11dc86f8bfb104a08ec053839118d211c423a902102da01bc02a863b0c8619143358a4f0a8a152489e8253181e02dc04c86b30f0e1c5c1758293052e456a89ec39108ee31a433590df17f6209411d902102da01bc02a913d227e02628adc11d22d544fe3218065113d44f623b8bdd0c8619143358a4f0a921514238847502da18ec35987870e2e44f417550df87224084037816d104a08ec02a847704a2303c05b80a3152631a412d8c390cd602ac05390770a220db4854507781321ad43b087890b1d209683b839108ee31a42388475204205b4037805521be2fec124913f104a30e48ad80990d5e1acc3d387870de21c5c8c9917ea2b702dc8ca48258c8619ac4148825018a02b289fc39108ee31a486f8bfb049241dc810816d00de015489f8099016e1714607513f872211dc86f8bfb20ee190c8938c3905f244fc8c98bdca24f1acc3c3871707ae31440548c69049205b433582eb22b60a4c08e50df88ee437a83bc39108ee40840b6806f00aa318405c90770476026435987870e2e46045fd9127233f30e412f8255232d449e328912704a6171a893c477224e31a28c0c65104a2171a83bc47718c202e41c88c6908e211d4810816d00de015483b90df17f6092404c86af0d661e9c3c386f10e2e45fc02f91811872464e8218690a30331a432186510cd620a405680c30b8d45fe3218bdd22fe30e489f82f8a2ff2f740c2824902da01bc31d866b03d207bc175856d0a9244f286fc645232541de23b8c6101720e44634902102da01bc02a864301520fa41a8907717f6092404c86b30f0e1c5c86f916905fa0be489f8bdd0556309289fc1db184a0c2460750df88ee31a4124816d0cd60bac14990df224f05b4124913ea0ef029423b864522fd0e46323864523020e42625d0c30de52f161f090b6872316e4893839104ae09848cf4391a24e31b43218c4b178a30041c8816b20ee30f417e90430576467e60a81db17cd0e4632186450b6214448938c65072230f48cf91a121330f0402a832121310e4632186450b6214441e080b900de015412380990d5e1ac43d387950daa1bc43948391231a46862938c5aa31b015484cc37906c12f16322912700f22f12625d12718ca31b405280a1213230f48ce8c011896463483b4c4b8c860be48938c65017201bc02a8c4b047a3054617c309185d312e1e08c4aa33f31941e080b900de015439487950d62026411e90431829426689380a1014a0f0405c806f00aa05ac8ce8c01048e312e04c86af0f4e1bc41c783a3075207b46258b4903fe42628cec645178b2a4c0fe8be7032207645e2519b816e02c459b5127a24e098412b80ab014611dc3238645073a465e607918983b62f72893c5b90c8e19148cb90b50c8619148cb85b1224e11dc61c91890a5242aa8cbd127232e11dc0b6806f0c860efc1f283e118a230e48c48c6105fa45ac05c829301a210fc860823d2329465e23b86470c8a465c85a86430c8a30e45fd82f900f22a4c0fc8bdd04ee076c60751978c8a02941f0917f17f546568218c0ea24f16e489351838c8a01e40fe801f2335449e32386452302460c123919708ee05b403780550c8619148b58c6101a202e41e280990d5a1abc35887a50f4e1e543a186d50de21ca43708133224e16c4288919918a214d45ee829b030a0712893cc61078a029405480a107ca31441bc9127232a07a28cbc4770caa194402e919707b616f48cd90b717f6303c06280ad00ea2d0c11a82030fdd466e32a86510c8a01e40fc81fd015a06448c351978c8e19148c18247230211dc0b6806f00aa190c3228c6101720f1404c86ad0f4a1d0c8cb85b12332149c6285199878a02e48a2519780de11dc63080b902da01541e280990d621e5439486af0f4e1bc436a805d014a02841f28c5106f2449c0f491950266032408c512780aa05fc007818506c2449c5ee5195828a07fc045807f1685464e03c917f952645fa8c8c0210159463e100826ea31b422c617518b87522d228c4cc3904c6422c6125187818208e28c2c0790c8a09740fe802d0c8e0f841d0518388ee191c32291810c8a2fec03c8a9304ba45fa8c0c07b07c20e728bfc1fd17ba06440ec8bbca2fb14bc1b6517b8a6a302c2de8c54a2f331c421f8b8ea2ef191c3218bf316e63004601843f0cd62b228bacb49211a31b28b9cb4b211a31ba8adcc6918ca19ac8ad514b987a30ec59e8477229545c66008b3517fa11dc8468bfaa2df088c836516d971e034409c512b8cd644aa35bc6b70131199e24e863b0c8619142a584790317293c0f681ef0cce062a8b5cb8d08ee2e1a8b2d12922c9407e3238645203d45a63238645186a30f47e284771871459e3458477180145965f98249187d43a683986470c8628f409c80d121d1458e1bc812100d145860908112a2bf074c13e829305fe0ba288ec05501321acc3c387170d621e5439486af0f4e1bc41ba831b06c214440e781d302fe0a4c0f4911d05d1457600c81cea2b7191c3218a3d146611dc21f8b86a2b3018c3818baca2af2d0c5a5847722ab152c1c95129848e44a28a9c2930399063682d8c2e831706340c585731f2d14d632186450a690e46123800d001e) (ReplayFast.packedGroup 6 0x457440f81ed098a07fc05083e701122d2a897d1090b7631a2884c131048e01bc0b5805501321abc3d386f1031a191c321838f03de13140c283e717d53fce3238643098a2cc61ec83e718dd04c60c68131134b191c32190488263063423a8ff3134a093c0b5818d00de0154323864301321ab43d28743026241c48978825a0e2421c1ec914517f904c64d2824f02d6063488481311662209289ed00b18a120960c688251777191c321900b17ad2096323864320162092598c24f02d6465c03786470c862cc45e58bbb177b02ac2624bbb80f219140fe8191175d2cc602a80990d621e5439486470c86145c84c84c507b20e360ed8c10826301e4037805501320634322825117522d240fc81fd03fe05fc098909d18a21abc3d386850d5a1e94351806f00aa2eec5a08035071904c6037805501321abc3d386850d5a1e943518b31006a07645ee8b33064204c2598c6af0f4e1a1435687a50d4601bc02a8bbd16620c84018813182620202884c24f00de05ac02a80990d621e5439486470c862fec5e49109225f402c5fc51098a2e42642688bfc934b063423a89a49fe7427484b49a5980601e45498beb227a204e601807915262fac0ec912e8ccf09041258bca8a93190c322825d0a4e16c223ac6470c860e461f384c4852f034414d90c0831b0e4414b84750a92151461e866703191516409806f02d61512409c0b1017245d22a2c6450c8e01ec2a289a5235631b22a2c6450c8e3f146388c5b07a2092402a80990d621e5439486e11026017c35987870e2e1abc3d386f104a646546368545231a14440e781d302fe0a4c0f7858305d5151603d86470c8a1512409cc710492316c02a85f10bd22f9c29b81850a2e07144098293053604745c64549852e11d4600807b15262f9c2a4807b04a2467223ac29708ea02dc60a80b90b8a31b261fc537185f145c5234b4984a2442223ac391052e319423a8c3d169206365f3818d0d212d2614b86678a92190c12a8c2f05f111d61c8829718e20f34037805502d6093c04c86af0f4e1b54378847520e230042a5866703de002c099447587220a5c63883cd00de05ac02a824f01321abc3d386f117ce11d4600854b030a07ba23ac29717ce0e4463883cd00de05ac02a824f013211d42a4c1db182911d603c86af0f4e1a1435687a50d460a5c03780550c8a094488481f903fa2d240ff817f00620e36040838d026304c4008429787220a5c23a8549187e3fcc05880b92326452a7f9c47507220a5c2a48c3f180a092403d902102da01bc02a86470c8a026435687a50e863fcc3489169228a46ac61d4ff387224084037816d08ea0a5c2a48c3f180a092402a80990d5a1e943a18253232a3fcc32286471f8a45148c0508b80f6191c322908a9fe730ec82d8c28987f05b40378c3f04a645c403d86470c8a30fc05583a1005a094c123902100aa02647f986b30d6a19ac3c387610e2e1e24175858f0526017c28881d0987f30fc05880b922e619ac89f4c3f848e30fc8d19166a11715148c64ff38ca23fcc03d86470c8a46ac6374c3fa042015404c86b50ec21e2435987870e2e017c845866b05d60a4c61f858ea117465481086450c8e3f1462f919918dd30fe28881d28a930a5c8458297187e152405b80b10172452c821916a8a9311d41c88c3f180a09243228647052e3f1403d902102da01bc02a80990d621e543708549234a469c8d091ab87aa0e728d3d02100de05b460282492333015404c86ad0f4a1d0c8cc4be597ca2f3a8d2cbd7104b076c605454987224084037816d08ea30fc602824900aa026435887950dc21ca43228647052e3f148ca91a7104a01bc0b6824900aa02642a491a4904b19143238fc50c8620948d4cc3505f20c2461051a7a34231522a4c54923014696321909597a2425417c45498d6a1d843c482490a91465603d86470c8a46528d0c24900aa190c5f08c3b030a145c17e8293038946068218c34987f0e442f486450c8e0a5c7e285f10a6e11d40b6806f0c86091c8c0866b1496468c8d080b9187d4686335902100aa026435686b30f4a1e1c3a1871723420baa8d1c3d5216d4686322864700f60e7433586430c8a17a43238fc50be214dc525902107aa468428b914517c146860e18bd6a303460405880b922e546065f582470bd219143238fc50be214dc810805501321ac435987950f0e1ca438b918122b5467e192839ea30319143238fc518be01ec8109181104a31bc8cac3d5018e46468c883a0904b01541bc8824a303190c52581c305d5209603d86470c8a12d41af854586320e7a23ac3910a8a11d4838919317e511d62a2882508ea096c1288bd122ff076c6034475904a11d414b509586122f3a23ac6470c8a01ec23a4c3f97c2145c62a4c05986630fa412c5450c8a191c14b8fc5072240840b6806f00aa300c5e48bf3049a45fc4129095180945fe14b908b80f6191c322917e980b1b1432182fd052630145b9908b17e1151614b807b0c8e19142a2917f81560e728b8c0b7017245ae8cd908d1821459e32885c6a2b72fac89ec1db182d151614b8391104a11c42a250df8c86286a238d071204201bc0b680552252026435a87610f12300c335858f0a22017c03d86470c8a11c40e7482580f6191405780b7016202e48b881fd003e02b41ea8c1122122d1a2a2c3910c8a191c14b807b0a8a))) (q (q (ReplayFast.packedGroup 6 0x4474335919f189d11c6044825308e1047e02f82b121ce00a408f484782d605b461e4089a0860222422c4a31f2d0526323864500f244e44224089811205242e28c3a829304c4323864302920efc26288469507191c1df8645216a425a423c6470c8a16ec8108c7107a20f348a891348293052404490870262191c2f885e907b20f8c1f38b31177a2f8428ac5372359052609886470c8616ec8cc816b00de01540448a830b76450c04c81310c8e190c32281491f8a14544238a39225628f2423c061108e31b460080c722d5211e03081310c8e190c3358847018602b412891408a2b05ac037805501321abc3d386f10daa04c43238c6f1026031c0c2880d026e07a403f814503fe022c5a54149a28604c432385f10bd214dc89a91ad0d5e1e9c37886d502d604c403786470c76190c3228c711026061451c8a3d026e04e40f48a370cd2033406a80d303fe15b428a8f9716d205247fe8b4a9507022409886470c8616ec8a18a8322e20f5c6368c4518dd2a0e0b5806f00aa026435987870ebe04c432385f10bd2190c1a88537234e2f9c5f5866b22ea2b6c1ab8a82a34f04c432391a7235b145c51b51a782d601bc02a80990d5e1e9c36a81310c8e18ec321864518e231bc40983d5224e28e48b6ca3d026e04e42a3854d0cd22d0625180d501a63e5a044cb4101120efc843408981122f445a086470c861314098806f07c60f9c1ef8c35180a30e428b83212132468439387a70e6d022604483c3078e0f042dd901e81132d043238643011213128b5c07904a202b28a5c05506f2452a044c16b168204c4037805507c60f9c1ef914301321abc3d3873701122f5c5ee8beb064245aa044c06f02d6015404c86af0f4e1bc42f483e70be20f8c29b83df015245b40448c50a2db01bc0b5805501321abc3d386d50262191c09c8a370192034428b8119171d2d06098806f00aa191c3229169168246a48b68c3d186a05b40308fc5187216ec8a18c0501321abc3d38737234e46828d4c6470c8a0f141e08b3aa2db2d048b481310b76450c8b69134a3332f9c6228beaa317030c056516d8c8a191c7e2806f02d6015404c86af0f4e1cdc09886432352462c51e919902d601bc09886af0f4e1b5409c80c900c204648b6518b8d661e1c3af816b0262462c40951a980c2469e18c8366a33345548cc51a5818645ca8d1c2510c8a01e40fc913d84f202b25a0d169026201bc02a86470c8a0efc5a08c3d186a05b47e283e51872450c60280990d5e1e9c36a8737227a46821d2c3a51f2d46868aa8bf307522d2459e519d8a1a464e027834896830efc8b4813100de015432386430c8a05ac5a0914301321abc35987a70f0e1cdc3af91711f8a46048c9918b22aa28f48ccc66b18c9462e8c5866b0975462e6328c011692462a8c9d16900aa04c45a083bf00de05ac8a180990d5e1e9c36a913ca3031abc3d386d502d60284052813100de407c1d183a9026e313c5a581450092021a8bac66b097945ce18a817ca2e304c489ac6470c86316c62f8c458cd628f25a0c16b077e01bc1f083e518a22f5c12580990d5e1e9c378808984960284052806f07460ea46228b41169201245fc9135011145ae8aa83a917922d24599516982620de43238a10a2970d441af836306320c8461f90a918d1451e015839ea27b003409c5113813241bc08950f58c86191413185b1212b149c8a3818d83b62f5a098c18d0c8e190c09884c4a0b7134461d501d89a2410c61d4c3f8c8e1914614c07b07410e7680e80ac8263063432883d907ce171c32180ab026206341f191a9031a0f9c1ec86510b8e190c0558131031a0f641ce8c3b05f20c24614439d831a0f9c1ec86510b8e04c40c683df187e0e7461c905b18490e76098818d07ce30141ce83790c8a152c50b4c3f826206341ce83df0156190c61f8c3905f20c246124c3f831a0f9c2f483e30be214dc0988c050156190c322854b148e145c84a439d831a0f9c1ec86510b8e04c40c683df015602941ce83a9187e2d248894c3f8262410c59e439d8c8619145fd8c3903f209dc17c4131831a04c405c839d09a212c48514bbd87b20f8c62a439d831a04c405880b9229601d405b913d21ea02bc3238645187e45741ce8bbca2bb017c12980ac987f06341ef8c3ea29713445a34bbd8b7613446308c6f0a962ef289ec4d1182143d62688b4716922ff261fc131017202c405b818d07b22cc46308c11168e2d245fe854b00ca43d20c5c6f103152ef61a885f10bd2191461f8be08263191c0c6864320920634323864302620efc262453584c214d2098c131048e05ac0c6806f00aa191c32180990d5e1e9c3788bbd2296062c89e514b977a06343238643225e13127f9c6430c8a3fca89fc1db228d0a5e0b5806f052d44be1f183e718bd2ef60c686470c862ef42624c6386f60de463184cd18c12ef6098824700de05ac02a80990d5e1e9c3788bbd031606341ec8c6106f201bc0b580552213026435687a50e860fc20c5c24700de18ec321864508f211cc2a5818a977b0634321864522122ef463483e71fe709848924bbd831a191c3218bbd1fe544268979109232d44be098824700de05ac02a80990d5a1e943a1912f04a63fcc63485b9228a31827f9c05f0262091c037816b00aa026435887950e521abc3d386f1031a191c32186451fe64264288838f0752) (ReplayFast.packedGroup 6 0x11c42a59135213a31422a2c11d0d6a034c334806f00aa047c044851520e2452404c86af0f4e1cdc09886470c8a151461d8c050e2e30e44dfc07b2355151608e86b501a619a40378055023e022428a90712292026435787a70e6e1bc436a81310c8e190c4068139026e003400580cd028a07a40ff82030402459c2a2882508e23082412cb6916962f1c02588248a8b191c098880d0c8628f403780a107b20f542a291570cd602145b4804b178d0476069851520e204c45f8811d177a2fe4423c05f22f90476423851520e2034c5fe8bf30d6a19a40378055023e02248a480990d5e1e9c36a805f026204bc4df84d1023a43a24dfd0710c8e190c15884c522ed211e28a907101a62ff45f986b5180619a40378055023e02248a480990d5e1e9c39b81310c8e190c1ec8c450a891ad6069866900de015408f80890a2a41c48a480990d5e1e9c37886d50d6a034c098806f0c8e203409c8137001603340a281e903fe080c10085b916ca2d1c5e08ff30096028404246b584c241c4321864517fa0f6c892454da18e2faa28ac11f203a211c069866900de015428a914301321ad43b087890f222fac5eb8bbb17c201841eb854d17cd211e28a83510bd217c429b80890262191c3218645147228f451b858322b5209606080848f23076c08f466982d6416c42345158b72047c069847583b62f8208fc0d3011204c432386451822047c23a8c170a2a302c2a383d70cd22fb42a58a7f00ce2342334c25b230514563488bcb182e191c2f885e906a2145208fc0d3011230440378055180e05ac23a8c17049e026435a87610f12047c60583d700c2301c60b824f210e30542a6c66b0b1e14441b6411f8112301c0b5847501a604c408f8c11104a0f64843411fa0e2047a23ac08901a616e4608411f823e2fb2069c0d307860f1c1e091a908ea407a2a4c29b137d151e323864520c1034e1f580890ca2034c2e343a583b62f92069d1690c86034c13182fd074a3fcc1558b7c874b022406a879121e9035660583e50a6a43d2069d169011204c403780550c8e18ec32186450a922b6c8388ff322920f9c1f083e5108e314462d8c3517f202643578a39147a1e9c2a3854d0cd21b5409c80d501a60e9256dd1690a92191c3218791228245a42a48adb203b076c5e84adba2d215242c08089026201bc02a86470c76190c322824101321abc3d386d5147228f409c80d501a6425451b84e30c1e146489b87748f230f940c645498b020224098806f00aa191c31d86430c8a301c605816b1f8a0f942a48c0f0a6a2fb45e58667147228f489f80990a9a28dc357860f0f4e146436a877502721eb406a80d30f2120961a885e90be214dc3238643180e2f2c60b8c15101319ac28b8ada823f01bc02a8089225a026435787a70daa04c4323880902720324068811e9027305421f8b76853f0514043411f82322dda044c265011241c4129811f077e0a7c409917b204204c489a909d1505204e14f83bf04a60d441e48813232a16f484b4813a16e318214fc3bf07860f1c1e0901f0a6a0a7a08fc11f102605ac821901d108d204e8218813023e0224129907100be09940988bbd22f6449c4129138a24f30ec60280c7232a44ec0564bbd977a211488e912708e244d2893cc3b07ae30d288ec84518de0f5c62f4c4f97fa0f5c5fc484587b60f9462a4813a086047c044825320e204c40378055102616ec8b280990d5e1e9c39b884522560224129811f102616ec02f8131104b191c3218a3d101a19ac05680c718dd204e08f808920e201bc02a88131682459404c882518760f6461e48258d5e1e9c39b811f16820224838813100de20942a283d907be2cc438b8c6096830f9c1ed8c6c9027047c044825320e204c403780551682459404c86af0f4e1cdc409884597e630ec60291950e2e30e2409c06f00aa026435787a70de21b5425880a1023e0224129805f0262191c31d86430c8a204c51c8a3d223a04e409b866b0cd2313c00580d501a631bc7cd81e9224e15b42a68844902704c43238643188a204a5a0c06f0c8e18ec321864507c20f6c6308c3b17fa091c04c8a39147a1abc2a3854d0cd21e9c36a8139168204da8a0c4c5108d44ee0a48c38a27341c409886470c86131489ac6470c8a316c6008c711f8a44ec632512b8d5e1e9c39b808920e2191c3218c21898a1516098806f18e230042a2871718c9047e0448253023e017c098864701862034056411fa086047a5bec3e518411c5e1909154823f047c38b816b108e0f8c61a4717823e022483885bb0262191c322871717e630d46028fc5227630e238bc08920e216ec8b2806f00aa026408f81310c8e190c322918108e21c5c51c8a3d0a96160c51b852f18b60f7c628471798020f8c5fc44718c8e190c622411f811211c40b58169023e2df2238c08920e216ec8b2813100de015404c84710d5e1e9c39b8717187a30141ef8c390642468238bc08920e216ec8b2806f00aa026435987870e2e1ac43ca87290d5e1e9c37886d508e20284129805f0262209409c800d001646340f4851103fe457a412d07118021ab43d28743104911c61bc85bb011204c4037805501321ac43ca872908e23014895811f823e306a895c6470c8619145be843f158a0d8c2c18ac888e301bc1f5835109620fa405080a50112094c02f81310c8e190c3228471147a)) (q (ReplayFast.packedGroup 6 0x11d41288bf2823f16ec323864507d2047c83882530d1642d42a2411f87d2022432386450d26047c03d8fc507422e840158142823f1a4c2dd914307d2191c2fa85e90c861c0c813868b059a131412890270112190c09887370d8e047c5ee8b870cd60a6c4e446c78c8e01dc0a180d90192409c044806300aa01cc1e6854b17922d545b981210536044436387870d6602640588791a0aa2cd239bc0890262191c03b814301b203248138055180631c459d807120421b1c3c386b310920262381c0891742151403091a28d270fa43238643098a17a42dd85f106a214dc8a183e90112015432386430c8a04c4349838b00f60e840158319064a403c5cf8bad175642941ba83d10cd60d8442587290f2a1ac404c80b10cd2423459546938bd216ec2f883510a6e450c1f4808900c617d432190970d261c0c813868b059a094439b8071134a152c8548c65170e19ac3c849a58c8e01dc0a180c9204e02240988b8f22f22fac14d90c1109302c44fc47038bd217c41a885370112190c5d38bad17262eac2a280c70cd6145c03c8251109202b2349c5bb06a2425c044813122860fa403180550c8e17d42f480b90d2601dc81381430d160b3406480d904a21cdc4d2807101321ac43ca87290d8a452c59d843f20e91a4e05c8351212e02245d68b93174a145c08e468b8c8e1a4a2a2c08922b10fa62dd808900c6191c32280ab0a8a2094098868b20e244a41f4911d189e152c5988c5107ae31821f4c0ab015216ec8388703204e191c05281430052032441283bf06a2439c14983e9232a19a46368b8b17fa10fc422c07121810fa62e283e88e0702240318ba7175a4654381468b811215144128131015602942dd80630c8e19148a1868b223a211481381430052032406c81fd189e152c53f8b319f8a465462a4a7f967a19a41eb8c50908b2e9c1eb8ba0904b02ac052808900c6191c32283d916620f7c5d38c610286152c01481fd17f91a2e2f485bb0be20d4429b854501560224321868b232a31bc5d38be118da145c813866b17161e4621f8ad28d17022409885bb228602ac05280630c8e17d42f486450d16409c0a182cd0052032406c81fd167a02c439b89f90a9641545a147378bd217c41a8853718022114412468b8112018c5d68b930f221c0a2a2c3bf015602a405285bb01120154323864501721cdc2a28131168241c48948a7f204e050c01480c901b2073c5a3838b1f8a1a2c5c18b5f00e2048404c90e70d620a4c82f4b4787d614bc1f44b4181121cdc2a281310b76450c5a04545815602940448063225e42741ef85450a9631425a0c0b9077e02ac05280550c8e191453f9027028600a406480d903fa2cf41c58fc50d162f5c5c18b5f00e20a6c090905c967b0efc044806300aa2b6c03880990d621e543628b3b0a962f745c38a8316c52cee02a8b8f16d22a0c5f54adb877e02ac05280550a2a2f245b980730536026483790d094ff022403186470c8a2e845d68fc50e062e945a483a916551cde05580a9014a16ec04480630c8e191439b9027028600a406c81fd225215340e7851114fe0f7c549837901720efc05580a500aa047428a8b8716c601c40198121204929fe2dd8a7f0e6d15360558645014a191c0a1802903fa036406490270112018c2fa85e9059a29fc1ef854d152705bc5c78b870dc7152c5b9454da25202e41df808900c60154371884500e2026435887950d8a153402a8517171e2da4541c29b219d1b8e1a885e90be214dc05c83bf0156029402a8643023a31a45ee8515170e2d8c0c280710dc529fe1a88645014a191c0a1802b07d60e7c1f449f9a0aa2d2a4d2c08902620d442f485f10a6e44a402a864318e230045f38b8d16ce01c428b81850dc70a6c09086e313f121166018517179120963218c0317922dcc335829b13f11cde1bc808900c62eb439b90710e060f7c5d5866b21bd1cde0448bad00c62e4c412870307be1cda412c0890f232ea40ec8b908e6f02245d68b930a2e0d442f485f10a6e093c05c83eb077e0154321813107d22eac335884b01321ac43ca872921151ad621f91608d2701dc0a1801d231519a604480b101722d1c82a8ba6873b02241f3813107c20efc0528647073a2e946328bdd204e050c5c380c90536453a2c4c7250d3111d604486470c8a2e745f9807708e9151604486470c8a2e8423a8bf88a2b02243238645174a2fec23ad08102850e76044838f00c504c60b78173171a409c5d5411d80aa01cc349909881a7098c1ed903b0739022604481310c8e019444a4089811204c432386430c8a034c810811d147228f42c481bc81a716e406943a5828a05f2069c08901a6191c32283a518aa3f1463083cb21450e9604480d307920f3c63089a518d905268919132823f191c3228b3a823b022406986470c8a31bc1e68a831f8a3182044c089023e04740a486910749052608e811f01a6190c13182fd029208f43c885b9052601bc5f082bb1fe62e2c4228b4101a205a48a74149823e034c2dc8bfd00f22a4c23a411d823e034c044813100de015432386450cd21454838914901321abc3d386d50de21cdc35a811d0a8a209461d8c05186a3f1461c81490a964554006800f026a07ac0a281ff04062cf4060808a904b2ef48a4866900de191c3228a39101a04e409b9167001603340a281e903fe080c10090b7104a) (q (ReplayFast.packedGroup 6 0xd9c82a904f00c609bc8708a6c80c7034c08f83670d2206f403b825f00be40fc32182f905fa05d405683e70576018c5bb81711829034e08f86470c8a04c403d8149204e050c01583a1015642aa044c7870d7d018e08f806301120d9c049cbc50d210226031807b0c8e19140a4814300560e84055815480c7047c031818d2086212a031c11f0262190c12f82fd05760be4838838d073a01dc81f9085028a0d9c348905502ea413c06983e900c6099c13740638126047c044806316ae2fb459b80d5182200cc09081e706f22d3a1f4cb77047a2dca1cec11f01122e5411e90f8871b047c098864304be0be402f80550c8e06f403b903f028642140648175015a0efc1c6809900e201cc28a438d823e190c12f82fd05560a4c02a86b10f2a1b141c68b5102210e3608f864304be0bf4155808916f50d9e821811e837b047c098864304be0bf415580891735063605b811f011243e2098c08900c604c408f814902aa096c131870318661a4c2a5918882ab409c855811e82930fa4098c11f011217d42f4864304aa0be417e830921b20b2208fc0890c8e19140988b9d00ee050c015811f073e30e208fc0890262436c5ce864700ee050c06c8b5d0242032400e8029023e212c031807302922f448388bf308ea152c6028261031a05540b88c3d07ce3fca0aac05502aa02620c6c3bf079214d461a415580aa1ac43ca86c522a604420a4c11f22fe04c608f80890c8e190c0a4815500be41c423a8bc5026219143238fc500f60224328818d1742050c015902a831b1914323807b037a06348a38142831b022402a86470c862e5c5b59073175a02dc1e880990d621e54394818d187e0c641928b9f06ea0d7c21f84c5175506f60c68c3f005604620c6c6511f5104c6824813082ab047c322864702923f141c58155031a151a0aac11f02920554322864700f617d42f4864307d2409c0a182cd00560e842a683d507be2e2c5f08c6f18da0a6c335843f13dd055604483e1187e00ac80790ec82930224031814902aa41c42a29027152605240aa90710a8a191c03b814301b203240158029023e212c8139129073a015432181bd18a22e1c5b18bfb024201c41b38099077e40842628c6486cf017c02a86b10f2a1b141b38110837b05240aa90710a8a191c03b814301b203240158029023e212c8139129073a01543218073037a02641df83cb079a40a20dec08900c641c402f80550d621e5436281bd0a962fe48688367852607340558366837b017c62f852f06d505561ce811f0112191c32183e9204e05540b7813120162e0a0aac11f073a05548c4854682ab05248a1811f07d201dc813884b0c8e050c01480c901b20e34334815507960f341e081bd18dd055685681ff00e6191c03b814301b2032481f81451096409c02a80990d5a1ac43d287950d461b1435a81db02aa0204599821b175d1ad602a8b7716ae2a0c5e546698d8e421c39b439d8292047c04480630cd241c42a2902710962a4c2a2864700ee050c06c902722520d4484b80550d6a0e745fd8b8716c601c4019812101321ab43d2869918c601a21cec6470c861314894805500e6026435687a50d32022403190270c8e01dc0a180d907b220941ce83a90a9627e235ac5450c8e01dc0a180d90192409c1a890970112018c02a881300e6026435887950d8a1b8c35a854b22f245845b446b580aa2d5435a8c008dc71b8c5c7481380aa2fec5c38b6318ca01c4090843f22251c0e6078bed0a96305a334c149023e02241f48669026226942a688248cd3047c0a4914307d2191c03b814301b2032401490271096190c1c684c50292450c08f83e900ee409c4258647028600a406480d9071a0d4484b80550e06026435887950d8a21240a4811f22860fa4813864700ee050c064884b06a2425c0ed86688e0717a41a885f10a6e01cc6348b8718ca42a421f883c8cd3303c88c8b77102601cc860438d8c8a02ac0fe8b3c829305247f9811f02920e341f480770c8e050c00e802b0cd22f5c293836e8cd3047c0a4838d07d201dc3238143003a00ac0ed811f181644fc1b7438d82923fcc0a48669134a047c425838d04ba1c0c8cb49a58112191c32184c50261212e82a919a8e070c841e480730cce191c03b814301b20324813805501321abc35887a70f2a1a1436286930e0621265b88b53217e4582381c64700ee050c06c80c900aa0614008803303b62d5a349cbed03b62f221c6c64700ee050c00e86430c8a16c40568511015e16e42628667011204c48cb83c9023a0e32334c1491fe6047c1f4c08921d9052608f808900aa191c32280a5015202ac1df83db07ce0f94334813107d2409c0a18029019203640fe84750292302c6288b8316be01cc09080990d621e5436281db0222454c5eb4149823e02ac052864707d2050c01480a902921a2e29481ce88eb44b48a48bec873b19a402a8b5516e62ff40199162871b0e345f04149823e199c04483e702620f6c33480ab0c8a029432383e9028600a40fe90270192036456d80710bea17a4166903f073a05e40a443e981120f9c09883db0cd20f941df8055172e2e945d38ba1048201cc1bc9108823f022403180550c8e19142dd811f173a436c60280770286408c01580d916ba04841f480710492152c61c8fc5074230d41df83d507be19a461d8c3d06f205c481243e9823e) (ReplayFast.packedGroup 6 0xe6a1cfc07b073d157e322855e83ab017c0ea41d180be07420e7c05f039d074e02f81d283fb01e40fe41f580f207d20fbc07903ed07e603c81f88e3301e47c941fb80f207ea340c6430d0119fe321867e8cf7190c33d46798c8619e233ec6430cf910be301842e891f191c24745638c8a158a248c6470921124e3238492891b191c246408580ea0212045c0750115143e300850e886b180c21a44318c0610c2216c603085910ce30184328ac319142b045658c8a15922aec6450ab918e62ff8638827b01dc09e414180ee050224ac64709290dae030836a86db01841b6470386563eba37bc05f1f051bc60318b208dc7018c58e46e180c62c6236ec06316291b660318b108dab018c58546d380c62bea363c06315ed1b160318af08d5f018c57546ad84c641a234ecc99028e32022a6c0711b06372410180cd028e07b42a681328d2713cc017466985ba08c214fc0bd00ea0a7c1ac4099a17202622a4c07103de1bdc3b086a906b2000c040435980e205ac3498132848305ac02c829b1035026604c86ac810f01d405e8086822f0c8c28683488133045c1ac8ebd1d6e339c7298e1b00e205ac0688669027204cc24e8145016e0154038824117b601f405e86bf0de61e5434e86c501323b942a4811307fe11ec26784d10eb23b8c77087b907061b7403480330299026637887a70d5e1bcc3ca86c501311afe038807503de07b40c181ff214239ca334c07104821b643c386f503de07b40bf818303fe41b47394549824a133c77144b3896a12cc89082ea86b315241ac466780de05140ad8133019a36b21acc669049601bc0b58359030a07bc37887a70e2a0ba423c82ff05a117860b5806f027217840688e2886b31ac477641178d5a199c1ac85491d7a3adc6738e531c36360c120807100aa02dc0b580d10062080c0f686f30de21e543d3869d0d8a1abc04c8ee5099e13447718ee1024a0e0c0344099816e01541208099022e12cc7708113024a1a4626c8ee286b31a44356866700de05ac1ac8ebd1d6e339c70d8d8304820154068820303da1bcc37887950f4e1b1438a881b022a0bac35ac125096a3b8c2678ee486b305ac037805904961ad467f8eed1c5236240c280d1016200c40f786f30de21e543d386890dc21abc00881c501320c641ac8511077e3c4c1b7c06106dd1ad6125805902d601bc23686b1030a07bc37887a70d5e1c5417482eb03b609b43328cb301320a5c1df86b3898a34e2358c1db19e90a5e12584b7096a0a5a356ced11e161a960ed8d188ccf199c348ce530cd333040ed8e568ccf19a4037816b0cce05ac037824b0d223bb4714818501a204e4349c54d03dd1a46125869105fe076c0b5806f19660ba4068910502711a464db85e1849605ac03781db04d233d465980d10bc11a2e2ca867e8cd319a4729829b1c0d19a6037816b0a92199e75e8eb71c36360c12080d10406178609c81ed0a9b178436c4549853638a40ed8cb28a8f1d8438c45458cc20c5a23ccf0503b6342a238cec7071b0a6c71743678e361cea0f3d04301a9050e3d286d281ab050c06a8063162a2c1c039903f029e051482a902700c62c0457890cd15d62bbc120805702de00e40f380810d4a1e9c357838d01322c641e584d11641079e03181ff040642b457e414381aa018c82a85c50285062e03b81748293018c58240d583ce05242a2818b08e20d9c06a447180c61944591907b08e10d9e8388367017a01d40318b0100be1954323865104c211e40c78af7046208044b38fab1f3d11e613083ef80be1a2a1b3c06316022c5432a86470ca2191411a8aeb04060d9c4b6418b81aa41c42dd91650a8a05ac838907300c6191c3228b15164611c42a584d11472062c84e87a70d5e11e40318b190c8a2c8c2a583ef142d151606a907101a514d60c781ba8a2b028426244798c8a425c04c805b1032152c62f4475976207ba06ac0d503cd0fa603c8f9481ab052406a81190ca241ec1f4447388f211cc7cb43e981aa0fa4238c0631f3e11c459043e980c62c8a133c0790caa1944322904d03f107a61ec85c681ab046406a83a104ba191403c81fd0322047e03190cb15f5035603180d51629045e05d83c50131035608c826701a60e8432384d10232199c0b5806f00c62bec08f8f9f164201640c283cb01aa1e9c35787150132045c1368a00822f01740b5806f05fe0ba41498117019204e436c87870dea09ac0f443a180c62c021cec6b30131099e08c8266871b0f0485e4367871e259a133c66702d601bc0318afb16322bf4580805901760f040c280990d5e1e9c36a86f103d207fc101820115d62bdc03a80471ffa02f45778085019a051409941e780c62bca0dec059222d046608c814980c62c1a08cc1190c8a01e412881fd003e2d240a4818d00c6050e0a18b14831b031c1eb80ac82930464322807904a207f400f8b490b76018c58a8143029205d6063815587b202b20a4c5e90be214dc03186470c862bec5918b111f3e2024590414380c62c641d48aea826323d41738904823f17d42f482cd00c6191c57d8af1160e3e7c2a4411981a616ec03186470be217a43228afb162a2c8c2a58a391f3e427429b8c2f1621035637886d508ee018c323863b0c862bec583818522da07ba069c06315f9024e05680230231018e08f904300c6034c049811e80c7047c0699071037a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1e18d835e8133165c056403d813200f478242b7857e0adc2fe47ad87c60dba3cec3e306d91cde27385628d0715d42b1422d87c63eea04cc099045a00f43418ebc8d7b050c09a403b840a00ea341ceed1cae362467f86831bae06141228c0d181e0764741804b0e6e05140ae815f0f3a1eaa341c68302421af2341c245030a016418586830d7b43147144683828e033403781690d06435478d4683806202c435e90930d063c6426885b91e3a0f4c78f468387061a0a35ed0c30d7a41f43d680688f5700c405887aa845b026436e803d1d7a08b467f4b0587ae3eea341c0690d321d9434183bf07860f1c18c8f131e3e149c1b7422d9cae3bb486286bf1c52375c0908033045900467db8010845b01bc0b4822d061630343588b0182c2058c35446b1817a05f2354c5bf0cc508b605e824500b201d478c80b903b23a0c11680690d321d9435483c300c23c4a116cf19017a0dfc1bc83831e1e3c4c78d826d0a1a18dc2a085270b8d00f601e86b11d6d08ae116822b0cc52bf629f81b695270c8c7dd4087805a0d2201ec08703b600f46604a838bfe198a043c0871ca51b5e21f81148d530efc1e380ad04c63c7a352c41301f111e608986d7026908ce54182f481130224008403d810e026435281db03ae061402c823d00e208cc36e8b1319aa11e4640804b06162bf4817873701660b4416d81eb1966051414986370de6427c88a816901a234dc83e906b0d5243cc08a81c501020efc21d8511007a34ac1b48d20846708f457e81eb222a1aa4549823295fb080c64046a58d4a11e257dc15b02f91a960ed81d70d492bde00f81b48d4b0c2c05e817d0dba2c4c3528cd495e70a4c17a4af18cee0bf2577c04720b12bae8628e1095b70f941b44a9381663202541c2630cf129fe18d836094db0c2c16849f982b641624e4cc251846198a119cc810d3a326401c8080845f08cc32f822e934b011c05e822b120b0584042484b8cee098c17d4849817a42ba423c26305e920f671d8e431f3a38fa412c0470182416239bc78b0e6e03fc28380dd0bfa0abc31a82d68f730c8c1a447b5818242ba3d9c38306f23b8c76d84290a1a1ec6191834a807700ec0c187ab810244040f54087847a02640438d83040602cc67387ab1d8d1eb607c844d02251eae1858d830062015403887ab205e386c16882db02d20a4c31b8ee3024a20643618fb7214e1a7c1ce808100d205141f6817d018a3b823d5c30b1b0600c46e4814701021a9c83e82d105260ab470d81211031021e3d28e7317ba2f6402380bd0d4a021a3d3c16102c6198a3d2c1dd19cd0c9e19483270bf91a960b081630cc609b6023826c8a9b011c043426d845a42ba04cc0990a9a1a941368e571dda36247858185052e375c123829302d607bc37a911f05d20bfc60680d508f233fc05881d91d060b6c30f85e1028a05740af85490f3b198c0ff86b38a1606da2f0c04b0e6e3f0c1664297828e0b2a136c54d0d621534352809905260a5c2f08185047e07bc37a911f03b634640ed81d7030a206c134826d190233542a481450d3a035c89842978a9a026414982970bc3076c6604297830a08fc0f786f5213e418c88f81db1a32076c038823f00b205ac40d82eb04da199487983bf1966178423682970d651a962a686a519fe3bb40c28f0b048e395c0ec8e83008e1afc6eb80cd053d1a962a686a50d611afe022815b010d1a96352854c8d6b07bc84f87148d4b1a940c2823f03ae076c66a8cc1008e021c0ad829f019a3262165c0cd06b10b0e16185ef0595153604c82931ca63b4475b8ebd048e05ac35f8d830a9a080c05981ed0de61bd488a907d20c6447c35482eb19ce00c404081450d6a386c06b913103ba39ca35ac0d11032045435a81388d7f3b4475b8ebd01320a4c729816b0d7e1e740ad8dc88f3b394c0b586bf028a091c0668133220e1b6c134911503d91afe05e824702fa1afc17f86f5223e0ba22a4c2470a9104761e4811c86b3091c1ac471780e61c5a3cac05b21a50f2e1e590888f1b01b45a7478b80963f020c6c06103191e260318f9e8f0f012c0da406980aa01a22a8c63f0aa1153e31f854e88ff190423f447b8c8211ea099c06f026507ae03881ea826b01bc09a413980de04e21b0c05b06c10206036808086bf016c1af436580b60d921b1c05b06c504de0378136838b01640e2411580ae0452089c0570225044602b811083df01c40f7439380e60e4a336c63d0cd911f6320847c83db01c40f6468b8c861a2a3b5c79d0ed51e063d687aa8df71eb437d46898f2a1a2235ec7950d791d963d2914c8d071e9434147238f4a1e02390c7230e411c3e391870e8e031c8c38046d18e461b423a7c7650e9d1cfe3b2873e8e6b1d9439a46df8eca1b7a3bfc78d0efd1dde3c687768e7b1e3439e47338f1a1cca3b6c78d0ed91a363dc868c8ef31ee43bc47738f721dca38dc71b0f151d8e38d87628e8f1c6c3a347618ec21e223afc7870ebd1d5e3c387568d0b1e9c342464f8f6a193a3d7c7b30c9d1eae3d5864e8f271ec4327478f8f5e193a2eec7930bb91a363c785dc80231a3400846898d120042342c68500211a0e3418010903705ac12382e89033034402b905690270f5c4234809a162435a3acc643200d1cee03c8fd28e6f012c7e3472980f23f221ccc07b0731023603a808c839b017c0e6439b80f6) (ReplayFast.packedGroup 6 0x367a0f6c003037a02e40f6803d03b217145b047b38626198a3d3c7130f4d0b2e1eb836e837b330400181ed007a0b2c0de4713845242ba1f6c16705c209f2165c0af0f6506f60de803d0232000c05782cb1a1602bc5898c81016a45cc69a815d1f4215d444d42cb82b61c4a0dec1ed030a00f400180af037a090668c82cb193106f60a28712800707b401e8003037a09041f68ef0907b168433c481984aa030c5b243ed84aa0c240ec8e7921fe17146c28efb00620fb46e7804b16920ecc77c850d036e06ec0ff802d0f1a0e0c1a584291df90fb657581d91cf20c2412a90ff1b0a171477d8e55028e0ecc77c850d019a20f4037805902d220640e083ed03fe06da5a4c309028a2d1e061817c95d72d1c711424180063bc40018e551dee05ac0f6824b037a01bc02c803d03b239e45918d8516922bac120910d1c452bae0188fb70d3e0e7457580689693030c5a443ed80621e3404083ed21352d2673c8b2316ad2bae1f68116907b00c43618fb7214e40cc34f808101f201a40ff8339036e143477c41bd800633d208bc5c51df5000e0f6803d030a09140de800304aa20f457581d91c9e396c1848d730062030c13e85c503fe045c0f58c4b00d12bae41e825503b2393c72d830921fd20f612a806316aa05b40ec883d18463a3c7a180c3061a09f411082250996198a41ec30916aa05a40ec8aeb04aa030c13e81ff218a061412281eb0de641ac861883c95d72bac5a44b6196463aaa575c30904aa43fc5754b55848a061402c8b5516c2030c12a807116c6437488a81eb03fe2d96186827c96c717142dd8f3f078e3d125b0c0c306120954038827d03fe07ac84f90f316be1eac0a2830902f92d7e2e285bb1b3e0f1c6d04b55861a2c2e12a81d916152d265918e8e961702fc122818500e2016487f827d03fe17142dd81eb1d562d247564003837a000c01e81ed16162d5208bce6906f20dfc73281171cc52d7601480fe96ab396c18a80c303b2393c6b98245030a45cc0a287ab03fe2d52585c0bf16152d3e1878662961707645858e4e963b0a4c85c4003807a030c0de81ed007a0764001809702d605b474c8f5d1616366c26884cf00623d647ad8355870601a4350874707e1000e0de81ed03b209140c28059007a2d3c0018e991e52366c61b8063062a0d546f382db05a2187c2f0815f02ba12de2e0866286ab00c403880cd028e1eac0ff827d0b7617140558f5f1eb20f1c86e90930ec2430c344858d00d20c641a9851106de3d52001c1ed00b20914038818503de427c87983bf0de641f412086f5223e418c83590c3007a06f40ec8b4f16ba11c441e805d169a05f4149814505d6071458e81370a22162c00184b70f9601a4056835504ae3dc43ce8f7c907b38bc6b7803105b60b440348637052639140e2838306f60e04288883c96bb0a5c5a98b57862a45cc256816704422d560db853f05b52d4e5a98d92852f35ec14b8dbe969f2d3c122818500e201640f786f30dea427c83e906321e609045aa805d077e01d403180ad04ae2d5c0a2816302c22c74066815b16c237fc1e386a91bf12d5e87d91731d1d2d56708866721f52d4e14b8de0969f2c2c74c41bd83da00f40de8b4f19812d462d48678969f030c3d94b4b99662d1c68547b38f6632cc8628d0a9693427c1e390f28d3b1a7487947378aea1cda5a3c25506120ab417a4b418aea2cf62ca8560964305b47a147b3861a0954122818505ea0a4c40c86c30d3b09f484f81ff03d506f601e80c3037a33022a4c3151cb506f60f6803d0f6609140c2807100b21a7468c816b052e15240de81ef193207fc65986f30dea427c5a6906b223e43cc14981c508e20bac2c58d3b04ae09f234ec07d048a06140a28d190d3a07bc37a911f16791ece3d981ed048a061401e8d1919020d640f780cd0dea326488f815b16792c661ac80cd1bc12c5602e80ac8f67051401e871382fa0c546854117809e045a0f6c03d1d6e2c5401e8eb71642360c0f6871319cd170e2e186628e27030c186871304aa02c4018803b1ce61ecc34d90a7223602023d9c0c317ba2f64034827d044a08847d086631dc213541c18ee28e2705140618b188ddf092484941ed99ce3adc76882471642360c05881ed007639cc0188e5316621a6403486a3010207fc3778dc90f663b845ee8bd9007a1c4c0ae8b338b863e823d9c04b06fe1ecc76a471383da2142377cb310d72033414b80f902fe0ce40da804f1da907b67298ed102d63adc1238ce71642360c058803100aa01bc5ee8bd9007a05140a38dc901861bbc03487131ce62ccc5a0827d03fe089411081ed213e43cc1f68fa11dc12d0601e83151d8d2cce0618ed100aa2ccc59ec47102f92cce768816b048e01bc88f8b3307392cde23681388e2702c402a818303de427c87983ed16211bbe06181471b923b440b582470162015403786990dde1c4c3b281ed03fe2ccc13e847185fe0c5440d8293169a11c2599c2571dce0f1c1e98ee109a23b92590cb37007a02fc5ee8eb71ca62f64599815b02c2058c6e48b211da209541868b3b84fa08a43314b21819a2c841ac4b37828a2cce01e8ec7017e45ca598c24702861bbc58e800b03dd2cae0229058964702fc585c04716152c860bf818322de39ca58ec16b02652c66186817c962b09242dd8ee696231714770417584aa05d2585c223215d)) (q (ReplayFast.packedGroup 6 0x42ba5c6c05722252e2e0278b878a1a06ea5c2c04f005d2e0e2778b7d8c4a17f25bdc0df02352d561ee8b5496ef096c17a4b73845202fc8574b719fb61c7a5b5c1c31d812da626f84fc96cf12ac3314b65895610b25b1c0d90279040e084801702052d86201842c96bf09743944b5788d22cc25aac32b06dd2d4e3b5877c96970a3c2ec8500969315ec3314b3b8bfe0d3e170857d0cc50d161a2801b069d2cce0248325068d1ebe3a787ae9663129c201842e8a6715a42994b218e961bfc27d85d7082911fe25a847e9633100c2194b1185020b9c1514b0b8f3618b257dc5db05192bae273855c9393181c31747ab84b60be23d3c40309191c4e139913c8dbb05542e346b58b461684348469d8b4602b2349d0f706051a460bb80ac8ccf0b9418145e18c9e1724317458b84ee171a2a4c5950cf514ce039807108e914c681c862e88eb13842a8447180ea02f405643ed802e06d21c6c04920b10d6602581ba82ab03140aa42ff80ae10fc1e58fb902290ba630081ba855f13b42ae429f806e0dd41b0858900d109061208f1707023c32120c37506f63c420c9c16f0536044201ec0d9029e04f201dc13d207a039c2464003807a000c01d8ef119ea0c540c9910d05b6388c31b81251df9064e67a8dcf024e3bf418a90d482330124857403b800600ec0328d0b007602bc01e8cc1053e064c81791730232056c0ae8b13190202d45998d34832700f401d80af0326061414f9173028a4314120429f853e171401e429f853e00ec17f803c853f0ba401d8193007a342c69a80b5062a02bc14f817d04aa410c25682f9099e0bd415786791902058458985b70cc50ba601d8003007a0ba417fcd0b015e0c5469a80b515f63202174cc990d6a32ca14fc0af030a0c540be814504810a5e27a8692844b14c429985fc831b1994262403b8d22018c0c98245000600f40c682971b6215245d180c302fa05140ad815f02ba08946b9803b1c9d0a5e09081271cb6381c73584d9099e39a47368297218a398214bc3c5048a061402c807102e611d20c6c03d0b8a00f400181930d220634061829704aa0c340be815f02ba0be414f82e9221a38ba174c30d04aa04944e48f41099e0bd431185b70cf10a7e0c680c3061a05f40ae815f02b6051412a8063048a061402c8071205e0ba40b4869d061a0954061817d031a056c0a28245030a0bfa14bc2970186018c122817d028a056c0af815d053e30dc11285e0853f030c122818500b205ac08b835903de034437986f520d6447c14f825705ff09f40ff87ab16bd0ba66b78b8500760894708429f80c609140c2829f169a0a4c0e282eb03b2162c63382251d590a7e72183c71c8d0a5e1228185062a11c479441ed818607b20c6c297031a0bfc14f8255061a0be426882f50b7a0afc33c429f831a1b7414b80c3048a061402c8f2902d6045c0f783bf0dea418c14f82e90cce2d4a14fc185053e2d4a0c6c297031a1364862838d0242049c722438d9b5a04946fd418d862a030c0c2805905d205f40c684d700ea0fb20c6c2e9018605f40c6814509b213441c68de71bfa37cc0b583cf022d0ba6061825702fa051426c84d105d20e36066812706b23d6a174cde71bfe37f40b583d3022d0a5e061829705d20954186817d05f212b41f682ff04aa01d458a84c116422c2a17fc6dd1c5d0ba614b81851e522d4c14b8f29053e0614061817d028a2c6214fc185048a07bc37a911f02d60bfc1748293071a378408d80cd002e0a7a36ec1211bc10a5e0618315052e09540be84ad07da030c18a829704aa05f42568063218a43fc0b08aeb170a2cea14bc0c3048a061436e82971bce366c0a38b570bc10a5e0619173028a2d5c14b46dd862a030c36e80470e26076474c4713848a06140b581ef0dea05f483181450266033438946dd862a030c0318245030a016436e90ff162230dc3d39172962309140c2805902d6045c0f783bf0dea418c575866780ea05f4056805d0ccd2bae090871383b236fa36ec0c300c6095c0be816302c21b7461b87130cc51b760b58117053e03346fc83c71bfd089e11386628d4712bc3314691832609140c28003007a030c34886a3030a330464c86dd028a090426c8d3702462d2a36ed1a51a151ad60918d368d67188c33c4691807a030c0c98245030a1a44351c6dd19822c4c351817d028a056c0af815d190200ec66a82258cc6089435946a3861a3464238c6b508e11a4601e81930006342c66083151a6a030c122818500b201c464c817d028a090412a90c5196605a40918d37099e34e41e2869c8bc3366c01d8e98852f0d6414b80cd0076356a197c32f065a17f20c9cce717ba2f64001803d032602e40588ee11b0617846e48ffd0452089c7d045e1824e1a420c9cec7007a2c44673803d0006394c5758dc91692360c018831501862f745ec819304aa05f4256814502ba198c2f08e73044a09f22f0c03b049216dc77341939692360c18a80c317ba2f647688b551ce6012c16882db0c3e17840a28b310d4602040ff83b30f0e3b540148193084604125aac247074a00ea5a4c31501862bea575c0c300aa394c0668121024e3b1c70d8ee322e6051426c84cf1dc23b940b683c5037a431476841bd80e2091c823411780e2091c23a4003807a000c0de8cf50172045a0f6c04513f106f600181bd016202e401e81ed0b8a) (q (ReplayFast.packedGroup 6 0x117c41f87fb02fa05743544d1d993e391c68e84cd09a634443788b1f21aa16fc7114d1d9c8e327c72984cf1a7e0dc46608d2699e3463c069426b8786399467882450b6634742e08d291a4209ac67d4e65814e007c2be857503ed398600e80131cc1398e053809d003a004c13e8e5b1c46398630181049cb702a40108c3f03cd395e69a83af190539562ac81fc9ca7391c03084cf1a61391e0308e4706fe0dd426c84cf1ee9391e7238c9e9c9f13647b54cc188523302726c02100260d1a723c01d002640640308e4706f2133c7b24e4789b2133c7b54e3f8b9e0a32701c1d91c0535b6030805f1dbe35b476e4e039d4a0e0c7514c9f80c2017c0108013193e371c64b8e031bea38fc6cf4e4580be371c01080131c7f0d2428681d91b79380e64f8061192e017c6e385c503b6375264fcc9f06f60de470184d1099e3802718c01d2019380e70284d91c05327e7188c9e831306240c3868c9c7310ec3ea4e31899e1344717cc9d06ee326a714c72b211e3edc84980050225388e00e80130cc60b7c07f4e1b8e161bac0f04e1189c215a427e4e098b82198c18782da9c0f007400986a901fe0b7c16d43598a1a0d626ffcdff03b2077477485c51d7d37fe73a8eaf03b617147434dfd8e0e0a426fdcf371be70dd47994c6f98da31ba0b2c1650109319e2868c669bcf00840098b49069111162ed85cf08892d263008b489bc3181c3364db180be0184672824d049634cc33b8d169a3b02a40108db08ffb017c675805d196e188c33886210cea34743fe8d1a9baf1e646e7c7070515372601080131b7f14241a44db18aea0e6a6d6c7c31719368e6cd8d089b430dfc71c4d9f80c2367c1bc837f1bd5367e0308c9706e232526cdc37906fe3cba3fec29b0ff936261bc8f3a9b0b15fc3314d8381e610726bdc0611a860de47bc4d798876382214fc31b053d35ce030805f19ca35c673881dd1d7535b6030805f06ee0e0c6724d3b83ae07646814d3998020a2a68ec0611a8a145c6974d1983b6049c6db4d0b9952048c6474cb98b8a3c8a64cc06100ba350c65c843b1a611fee16787fb06163262673c1c5206e0452660c01d00260412659c1211c61326602e8cb905363472417c0f3105d31c6383828c8fb7084413e47cd8fb61f341ab87d498df017c6708eb903ba39ba636c1db03b239f2634c1db1e05319e009801f03750ba632d82e898cb0c6c1b9835e98c7006c0108027005a3e1c2184c6187ca0dba62fc52f1791316e192839898ab188c33d4487890e4032628d0050399313e23b8138989705a40688114988b015c0b890dc987b09140e2426b80b6145c039854b030a09ac37cc1eb0df21c6c2c6426b84d61f863f0858c98770d0c025850e98731a4c3184c3787c21554199839a8ebb1dfc3ae4c35986a216c079892e986b03bc07a88be986736f46e0843b1b45024e02e8092985f017c0e78025015930963cc86ff09f5052e7f5814a984316cc7f44c178b363056310867896bf15bc5af4c11885e10d42028348981f0cf45a584190bae176c2808c0105192d2e3a687510eda1c3c5a54bfb89c213ea5f6c5cd0b9e2fea5f5c62305de19f25afc33b09f500f620184d109b2123c01e8b30902f139c39b8b5f0ab91cf627381f10abd0ef63c9873d07790c0e17383029023012404647f999c23b0c1ba8ec48fdf3ad4763854b1d9d1f065f5812883833f6c145412982521fbc3fc8bed014601d400a8025039a303c0e081c3102e14e440881b9035233346bc80b11c1e01dc726807b1d1e205c3e087f9014601ac14d8e8905fa05a4332859b0fca3a5a607c7ef00f601d400a8079004a3ad46c08ec70406081475c8e6f0b8a06e42868ec9181b0e8c76147598c421d62605cc0b1ae20e8c6b64c0b87520ebc71e4b3d8aea2cf22eec5dd0e9e1052603c49f0a611f4e25287d28fe701ec03c87f28feb0a3438787a30c5d1fce2b7856b0fe61cdc3fa4c0580ea005403c8025037608da601c4fd18031db43854beb85ba01d403c827717d52ff614080ef05191fae140828c8fcb0f3483b47e18ec24372094c12905ad1f4e03d8077097e1242094c17902511f161c7847a82532fb43e981290f8a03bc3e547c58fc21f1423487eb021e3f943f24bf180f601dc2538bf08fa71f4c094c1290ff11f4e5fe80ef01ea1f4a5fec7c501e61f9a094c023002a03fc0518025039a1f2c140828d0e1a1b3c185812900ce200a094c12919260a6c64546198c323fb23a4c3f908a2105a223c4a10c32043c22880f1088e1d2420b4bfb882e2fe61468bf38e1e1d425f8c40309252fb6011811a8a3f147c2fe42e985d208da5f5c57d04692f9e3c9876d09f52f9600a802503752cf603d807916792f863d7841497bb16542e34bdb9bca397c0a38d9697af09640cb81ce97a3094c5e4419d833a067c2fe4bcb80e208f486e4bc9831e073a5e3c7b505c241625e2c0c3062a09f25e0c51706c52ef605f8215215d2eee6f1837f1bb92ec61f2836c975f09441088bab832207d2342c255061a0bd21adc0d102d2015c879909321821a14835835b03891ede3db87968ed31da43164ba989c214025d3c3a90746355a5d1cd5f024a351a5cfc3990ac92e7616886389737031405e8d5c826705a406881328d4b01043524b9780f2096c05646bb8702104c35d80689723032c0688d488d771aec07c4b8f8afa) (ReplayFast.packedGroup 6 0x18402e8cb102461f52042c0b300c201746588d0901d60084009826b1a5a0a646978123087211341be8d311a3e109c21e8d17010a32fc718819396620d1a042c06100ba32c4065805f19ca064c36190330882427c125809d002612dc63f89a5010a087466981ff19e6060409f44b78072051c07c444180c2017465880cb028a058407c803918fd10f6220831100c2017465880cb014e014c21e8cbf00de0bd417c82931b6219dc69984b7078e058482e80b518fd12de04e817c887b007421e444180c20174658801d02d232fc21ec1530279109e18f8061161a1b6407580130cc639342848c10863f008400984ab068d0a66030826b1a5a01746588d09161a1b6414c810f021a13542678d310c6e0c7c331857d078a017c0308ce5087a109c11f824d19fa16dc69944278882017c0308ce5014e014c00f909320d6109c0fa8cf28883029c030801f00e201cc6798d2b0aa607da21ec09d00c2004c05a90af18fd109e0c28245038a14442bd85408533112c030826b1a5a017465884d5099e34c40b88441087a0f1421380611a122c3436c87dd053210ae331831f86220b6a14cc7bf00c20a646e48d1e8533018469680b300ba32c4065805f19ca2c3c02980410c5617043cb8cfd031208fc05d909320ba1a2414c831f0d19109e23487d100c2008400983470672347a135c06100ba32c426884d91a6210e469741658bee10ca082cc8306e231f2059c6870da212dc215806102ca02cc68f8c9709b234b435f83b318fd02ce576810500ba109c0598c95195e05c426c8d2904d6348a059c4d906360dc421383cf15da04140298787107e05c421f8d290d7e320c2e08d0101661cbc1b285170b663502059c06d047e02cc35b4aed803a004c26984ab095a04043c3483f80ba32bc1b88cb48f0f367c64d4427896202a402e8021003a191c3628c3f201e10fc3c48834820b00740098603020a2bb20b2c6870da212dc215806100be01743698af919ca33846528c8b19c610fc1b88ce909a61e1c32f8e99084e059473187f11932337a3c3c05f15f21b4c3544687896e018402f883f19820dfc34384d91db91a1e25b84d90d0e33041bf883f0da212dc0308df50ff61e1a694ce650cc51e1e0318e6509aa198a213c637003a004c00f810505b61e1c2138fbc8d0f33041bf883f00c217042df8686998320fc03186d1096e01846f58c411cca1354331806100be3b4c2e081db1e19321e3cf8630969f10fc3ea483f86f20dd403186d1096e10ac02e883f1cc22d3c31b846b084e019c3ea843f1c0e38f25a7c3790da212dc03084d91bf520fe26c8dee8da30084009834919821b4429c80670f991b4625b8d290c6e004c010834708523304215805d190e10fc3684227814e02745a7822704f91b4622587d5107e04b436887a30c61330666080611c8a325a72dc15120b1330666084b69bef1c3c1484de7892211dc41a4d299a52136425b4dd59922377c1bc8de29a5312dc6948cc11bc534a669484b706f233046484d29896e01846608dde9943328468483811e5d32861bd83731a0d12de25b8021003a004c25684ab068e34a40838ca09b8f182c3174d29803a004c08380611a52325c1c08dea9a530dec1b98c94994301845eacc9d1bee0dd46f844b7885612dc25884da8d0f076c78a44b797aa12dc343806306ea0dec6508d2903b6376a694c37b06ea39c40318d28994339c402f8d291b952f56343806300c2017c6508dc717aa34a2650c4b70d0e018c0308ca11baa379c1204ca183b61a1a41dcffb0c591a1e21580610d0e3424687843706e6341c02f8ce100c2342401080130b720d2441d8d128d0f10ac65084b70d0d394e05480a7004230fc81d80d48d0f12c473280a900ba008400e85b91cc21aa461f900f20f2035434383a0994310ac030805d192e321c64e843f06e6325402f8c8b00c2325c01080130b720d24650883b8a7220ea717c3110cc512de25b85c500c238bc7298df7070637d2729c37b06f23802717c0611c5e325a25bce65096d20ee28b883a9c4701847298c9f993e0dec68ec3791e8d327e79c8c5987063cda25bc061096e2c7c71185c50ff60de41ba837b1ed11fee62984c986fe310225bce5b096d10ae64f8d1d0ff631641bc837506f639a42158f6d09923da2734cc9f1a3a1fec62c8e651cd13a6600e801305c203fa73cc571035e0a44736cc010a0539a61ba837b1ce239b47344e71963e3122736c0630d5139a61bd837506f2018c010801318d63da46dfcdbf0cc5316664f8d1d0ff6018400f8c591ada39a41c083831ec20d640ec8ea29cd301840318f7306fe39a47b14c59993e34743fd84d118b1391e13281db1ae5316603180611ef231641c083831eca3dd42158d299cca1aa265cccb91efd1fee68e8c9f00c21fec6948e471cda34bc696837d1cd2347a736c7fb1a5239b469e83711cd23492736c7fb1a520ddc1b98e691a4539ae3db90e29cd310ac6f3cde71ccb0074009815d01fd394e0308d091a1e0ddc6864e47993e347426887fa82cb027400981649c47018458d8b0d06e62c22694c0a9210d3266053801f03fe07d464c8c75040231da676cff90fd53266101820719912c7e01080130c0618041a547fb80c2350c6888d3106e6349c3fd842b8042004c21583468ff701846988d4306ee34fc64c805f19da1bc458f809d0faa)))) (q (q (ReplayFast.packedGroup 6 0x205e32f8816961f05b4627403d895600f257cc0c1171d2bde1e88bc095e709548c5444787f2111a23fc3ff08fd1e56123813e8e2f0f2438b478d84921e521e5c05b07951e1e018878c833306643c344b7809e12da39ec5790e792bb62b48ba895d7037c885490581822f1a3f8c06f0c8a191c0398ba51f8a2e840388b9520e22e4c8c28bad0be217a43f8484b8aee2baa07cc52301f11c6612d8728843f096438c41f78aa6087c42581f7215d23b685a839b08060c9421941f78032006c0fb80ab0735238663a8d7503b635da425c09f014207dc016839a907f0f9c417c25d01591ff63fe8cd503b63a0a3fec1d703b233fa3f8c5170a6e20523a0c7010e811fa60d7820c8fbb063c0e6474981e61d223eac4690c711f461778c548f9b06a42b88b688f8f094c0e947c38052005c0dd47bf817a24123c3c2a903a11b460c781d08d6717ec16446878182022a308c185187916de02581068b6712ac21744f18c2a182c3088ae6890f039c24344b7842214340c881b88883019c470442b8806123a213c4f1005d089e3038226884b149c630435b9ae2076c213434f85f21acc17a431f834e06ac47641b58afa09f20a0c0c302fa09f4082c4ad069d03e62f585e30be217dc80280b384a6073a054c06f01a205a482240859f7a05f202ec56f09f5004e30484df184a18b2000c01300020214054837b00ba0de4724805f1c3e17140ed8e2a8153017402f8cb7194a0ddc1b98cb5195e17146548c670043075c651401389b20004010805d010a004c0548c67194502a602e8001004203e4362808500262c7c18f86371c1232a402f81d719490086042800100260de402e8c671c26017402f81d91c39004e02e883f06ea0de471e4001810a00040da801306ea0de42678e4f0166004c0908b4f0109004e0da8001016603e404280eb0c6e11ac255843308061364267814106e2349c21f883506e202a404e802100260e6469083a908ee041472d8cbc8283133c0548021003a34fc691843f106a0e6469a8477075e330c0828151028109ae24c83fb0829089e7c7866c836b000407c8e4d08d2109458f80210026394c1a485090855064e2448140814f06d428740638b1e0c241354053881a17f2000c08500020de41bd837500a63da418f805f1ce2018c07c80a703263c842e08663178a08846ff419380be076c7744053810a0004059812109a21f5421f808506f20dec02f8eeb03b632e2000c0b3000202140918e388003064c07c808501660d6c69e8371078634942d9831f096e089c2db80cb00a6044482e86c300da000481984411909089e58d86e3016a02ec64282271a0516de1ad8d3d003a05c40b485b71af6331425f900c8b6f02141ad8d3d06e2349405980eb015205c46bd8e4d1662131225bc29301f202cc065819306b634f404283c3096e029c02f8ceb0536346c17d83711a4a0c7c26d87fd109603ac03087cd0a6e39342fb842e8b67017c675823f049a340c2dd8d44896f017c6758053062a0c2c6818d1b047e02ec14d816f0f7e41721adc193010a13445a78d428327021405980eb032634941b88d3d09ae134421a8d43087e20ba10ec5ed0bf60b320c9c0f916361b8c0108013063e064c1888dbe83270c7c04280b301d603e40c98d3d013a05f410e8dc916361b8c331421d828a0f0c02f8ceb0196029c029801f02c2054c1708c85198a07d40368039016a05a467b8245030a06f41ad8af31a35064e58d86e3013a064c6e48d37063e13447d08d431c5e10fc0be81531bce331207cc0b301f2087425b81210246343a25bc21d010a0174655837b1c65087605980f9010a017410e8cab06f21364659421d816603e40428121096e087421f85b2896f0214683837109b2343210ec0f90166048404e84d91a1a319c666821d02fa133c18f8b03029202a405380210026007c1a38349083e1424331816102a60b8463d848f0fe207d41d48399040a33d210ec0f9016605e407787e881f30874059805d1956032c25b8e231a1a02141e183711a0e1a1c0b8843f0da233e42db86c320662c0c0a4809d0042004c1a38349081e1094284850d0f66333401f83a501f11b4602e8cab00be338411f80bb1b591a1e10e84b70b66388a2dbc21d010a12dc71180b300ba32ac065843d0b67133c68844b7843a021426c84d11a1e344421b87d4843b02141bc806100be08746fd8ec903b2319c748421d810a0dd402f84b7043a3b0a25bc5c518ce31ba21ec171087e044a10ec5c503b63c02042c061010a10f410e84b71b36136479b44b780c210f4042805f1d8a004c00f81d9170e3a3210ec08501660174030843d1c5a048464f8f3909a2087479d4441813a00840099059068e051422041938042004c0c98f9a887b16cc04284b718ce10f22d9c085016616cc2db81210f8d16de030805d1b4239022d9c4b700c2017c26c82410b66076c76f45b380c2017c1c081db1da512de18a85c521aa018401080131ada12dc1a4850d1c0512de25b838307023d8225bcf6306fe3dca113c5c1044d110620780f8887b391c0308d73084f0764740429980262bda10ec4390fa9021603080b31a12021410e426b8cca0bea10ec061043a34bc02e8cb10c6e032c135817905b509ae02f806119ca0174658809d099e05f46988315061613640b88cfd1a2e34b411f80bb05360f143e190c0843b) (ReplayFast.packedGroup 6 0x39ae0d38f1e938b27147354cf98af607ec7c8884a98db33e46668c6d1cdd3e7e2018ad283bf069c0ef4f9785923e5607185fc9f27027c17c4f918ac616640fa4879931226bc43c8fe3133d3e3e7c88226850b0a147c747b580921ed27c8c96b0b0625b27b8c09f014216c267ccf7119f13e3e143802e9f0b09840e7466d8cda183c5244f83914a0b6c0a44f7f89622b4a7a0cecb1d2607646874e5f9e8e3d047658f2d1e72343c7a68e5f049a145c0b5811c9efb15ac5274e6b844e281c2c18a04938b438c735879705ce3e344e28e2313853dd6526858314913dc60ee81d719c13dae00080ac9157299c4554f65895e3e1c01780fb085d3d6e512833914312afe54a8339157d26f617389bc9c6f38dc0908d1a99f33ae46368cf8938f0b9c4e34a0189362802603c4ad1505036e06d80dd0bf91ffe14382c4800300043ff4ad38952123254fc185022d298616d8ee694b718245694a53889e301a4c1c57905c21914452c4ad0cc5228e4cc898308aa21ba450c8a31142116c22688a49147296c5298455114522ae4558a6094cf3d6c2278f5b08ba229252aca67089e117446348a19142114452a4a7d88120e6a533c8bd08ae2a5a466ca9f119a116c2288a7c9157299c22888aa9ebf116422f88ba9ebb3d744c0845f10d93d76229845710d1262e4c58459089e26024c5c98b08a625fa53dca7b14ee114c54e4f5b94a6114c52d4a9f953e231422a8a78919b22e422688cc9eb326544ce845110ed3d5624d878e9d3306bc74c45b589b616d433c4f4589b613043484e779cee3a5c2a58e8e8a9f13842a74f43893614c279dc25505f53ca631e863f15793c8e24d849f15511ad635a86789c930fec7244d39895e10ba277cd3909f9109e27784269da30cd476847b78c0e1eda643cc8709f93c7e0338ccc990f1db46434f1d80f6464265fc281197d3c6e0908e2a992b06bc64a820c9b7f06ac6df41c18bb6070278cc6410c7e2b5a3aec75d0a9d0ee61c783b89e2f21c4087899a9e2b186c5ce49a98ad626a2789c71d21753c466fa864e9d770f7c85a4b0b9d762c2a787c5db1da93c2e02481669e0b013c80983469e0700a4016840c9baf03cc6eb4f0187be0e6a77ec3391fa136c62588db0827f060c34486f3027d3bee22e8e069df318348724ef788b20ce4800826a932715cc2b58992909321240b34ef1803200b41a34b7d8c0213945be4adf8c7e2b7a771c5e10e1e3b8c1454aa78c8218fc55349dd8c1a18244ee4eed850218341504eeb84d20c02773d10b05853b961c788ca95bb190431f8adc8bc31e8c2f04ee38baa173c2984ee1864a0e6a4d9c56b0ae626ca4d8c56b0ae626c276dc57b15053b560d3828a9da30fdc2164de1896a378275dd0e3193e1e5c7c6846f88de388a75bc1a12165325664a86fc95bf18f43208ade9d5b069c6d64eab864a0e7a74cd0e31d073e443cc85d91b9d34e62e78d389ce319048724c8381d6112c64186309cd306bc4d14e65817e171a564c6070c162b22731c4a7080610b45988e61864a394e026834896172c2c6cf4d738af635ca6ffc4e31bfd393e2538403009e012c21940a78af6029a2c5c57b216a0e7c1ea83e10b16029a716c5691c5939362be858a8d2b1a5431647698ad21da45fd4e4987fe2a7a3ddcd9f0f76388a723c76d0f9939162b887809c830fec563c3f9158d38fe0d78fb29c7b073429b4e3981e6105a718c70f1f091c7e3b5871e9c5b13840d584fc9c47160c307866c96430cfc5904e13987a42d2704c569169d381e0798afa9c0715bc3c04bf997f210726ffc35708a618bc3cf87770a3137f60d784df0c123e4230bc2810c2e1a32612c4e30b0630926fdcc01052137d639090ba9bd703cc4294de7835e33fe67f8f889baf2fe43a44dc98c3619e26dfc2811b7e1c2c1454dbf89c21db427e4d73814e35ca6d8c6790b02153a6d6c281051536866fb864e8eff1e4c3bf8d9e9ae735cc1cd4ba98c7e15ac5d440a7805a006c0534d73815602846b94d9f89c6160c2a74d7b89c218fc5f34d7780fe0eea4d4c56f0ae626a26bac5ed091d35ce13e8c3c814f0ccc19280a69ae30d1c2874d6d81ea2bea48cc4a312312fb63b787710e1e1d3c6b6828e95f72fb457d4d6d8bb6106a6a0c6090c5934fe1cd8c3d87aa30f25b4c1ab16d134d631e86070ade4392676c0f519d934c61ea839a9a571c34387874f0c9e174c20d4d298c4619f2693c56f0a610cae19583dd073533fe1408dd699eb098c2e34cf38426171a66fcc830c5d331616e8a829987036407f4cc1805200ac0fe80ab185132fe079828c997b414c31744758ad211d265cc2db176532d638985c699671d3c3b74caf8c4214da53dc44f08b229ea57dc62f0f321c1c3a58afa993f18f45d44b0b8c0e2c2c3be4c9b8f021e3c3cc8fdb193338fc31647af8f5e106a64bcbbb192132567ed8290990b1c141454c839bfa1e62637c61b1079319e5ca841a928b03d44a24c4f803606ea61ec3e10b8d1ede3db862e984b0d5c28c4c11867a3f425e3c70f05191a4e3498f88978306cc2874bad8f1e3f6c3f54ba98f0243c25d2c0f5174310745cacbf305212e4e0cb825903f92e3e04f81fd005204f25c3c61b0cf92bee57d8416969f18f43038530963f40e431841bd82d606f208bc16b022d0ba632b82e885ff05c417f42eb848e0baa08ec0b90239)) (q (ReplayFast.packedGroup 6 0x128420e4ae780c2017c762843f1d992b5667085171a1105960b2850e85d705ac1754abf8aea414a2a7c5690a9d29c63218b4894cf15a45fd4a5b8c7a416a527c63d149d294e2538b6088e7190423947e580e61f92518c05720b9280602b8e28938b076468c403786fe00dc0344101809a3f3408049b58c3619e41318b86936311ac61545af8c4216bc33d499f893e3bf24cbc04d068d25ee062906892ef05ec3dd497581de1fd234ec5a10d3925ce12a8cf492e3168c33f4879898220f2415c25723151eee17880ac8dd7379468781211c6509c611c823704e207f234dc55f043e14da337c45708be20aa336d0510d3513c61fd841a803f007c220c2e110cd0ed61cf80d487633b040ec8d0483bf42d406a41c189d63db209dc4f114b5007e29c86010af605e4256813b08960ed47c181c1003e35cc528896f0762077a1dac1c1119a04ea1d8c4031662055c24941c182760704113ca1b08be227a00fc227003d083e2cc901f0b8d070609d844b02f215ec30081c11f06083c113c15d1661083e0bc801f041e41bc220420f90f215cc5008c9e838304ec0bc90e30f461c844c590bb14cd04ee29c813b14a225c44cb81790276083c4d98a4f14a2089c6b98867095a070419a83b4870f019c1c34227949628f43048f428383100c2498157086504ee0bc820f1ae607047d5813b136225bc0ef8f9f09621e7431e866d149a292450c889d14621eec0338357076231fa0efca3b09363fca09dc179041e35cc43381c10af612b430389c90f3e1e5c3758f8d12e625d42018f9f092612c40ab813b044e19bc598858105ca13342e38265138a29840df81de92eb25d46fa89c892eb15cc5008b4e92e73e3c2588f9f088325b44b3844112d521e64bd897712fa11062b58b0a838311040e040d38742034c35748678c0215ec0bc8f828883083c0bc86070c5e1e8c390906d0c0e18f44b6896312ca15ac529420f92ea05e443384ad003e0b6c43c8335041e26d454a8441034e14346664879880615ec300864512e62292107c97502f2219c2bd84e7076a143c7d480a7041d0ed61a0820f86d621e42b986310f3e1ccc5258a1b0c12069c1078ee3076a28ca43cc2db10f125d64338179200225d455f899712e125d681084e70af62b547828fa916aa25d453889b5152a2b9c134899f1e192b56287836912ea29c44da8a9515ce09a40d38e81133f0d5c56a497592ea265e5138573093e417a4bac997135e262424f8fff0f321d2c7e8899e90cf3d6c2bd86010c8a22942568179003e100c433833512e7057421948679eb605e400f857b10ce25cc4b78e4f09ce15ec881855f1f522d545048a49143209a451883570a1a16ec786497389ce143c1a0896f06d6292450c81a712e628c21dac3b51f01219e7ad8179003e2fc42bd84e70002219c2878cf91c9e40ca433c1790af600047ad801f17e2139c1a188671f52440c1ca8be10abd219e7ad834102f215ec000801f17e2219c67c8975109533e62cb8be092eb25d41ca86070c5e1e8c390800117e200f45f085c704ca0c124bac36b140a27ec0d3897313fd219e1b588670c0e18bc3d187210f3e1ccc4b5896112ea25941ab838703ba0c124bac96512e70d5c16d8e8c90cf25cc4bd836b12ea0b6c7f18866803f15ec2738feb209a01e42879025202640844258cf90b32007c3484f5b82f241847ad902912c60ce44b05061a0c207060e0896ea05340a4837cdf521c52f862cc8690838318f45128573093e069c3c781c117c141864e487a30e424184836d0bb205340a424f89fca0c327243cc874b12c6127c20a83f912c9293e31f8a4ea0bf069c771505b8c8228f282bc341080a10ca829c5930abd3fce31e8a4d14760e3c7f9504d9fd62ebc7f250138af640948054ff3949a15b43d487791b3e29227b6c57b1fe53bce13785c69ddf3db47a94d979de63c1c1018d969cf701ec8094d8b9afa3bbc6c582051d0d361e2bd85c69afb35f410082071b0d35f66be82031cf533c61d080d519e21b1a824c57b187a40ea6facdf50f45411e16d8c6c9edf026c051827c9edb3db43358f6ea07f09440fc503b814e0e6a137c0ab04dd40ce881855ea03f094412b855ea003139c2bd901f2002029c2dd8d710abe40c600c902f84a207d2815c2d91e5940a62b98b4ea04f16ec425502589ce15ec28785bb1096157c1928251073209be050827c81a740c4137820301a5408e0c881fa9fcb3ea47f290218af6165c61e884aa03f2ebc80ec57b09ce40662dd855e87db00a41f65013864a00ba805c325187a0e62803c39f09d20c942875001909615ec2738f911fe700640168d709fdb032c0894feb89ce15ec2af85630b2e3f9605383989fa709dc11c4fc9861605227e3c25b03f933c6322902d19e13f0e2a581ea9f573eac0b182df0af6180433186450c8e05242c5830b01a930fe61f80d49f830cc41cc4fab8c0215ec7d54fb98be6198a7d7cd0f1e0e076c7654fab82c23e0a336c7a91f1a3dd43364be19eb62f82588c25f039d184e3098b109f53139c2bd884b0ac606447c84397872e212a7a6ca7b0ada327a569c4a915a53d2e7968f4b0cd63d32569c40b02762b4c724cf01092538de000802e95a712a4569848f073604ec7da4ac79c922b1c5544de99c6e37a2505c625050a17f24e3c9c71411083e31787990df6282c1348573041d) (q (ReplayFast.packedGroup 6 0xebc6ae41ed8766066e1d18d5a822300b40cd8f6d069900de13b8037160502563008534806f17fc13b82db0222085403a81ed012a180c139827704462d645f7910b16f21a9c2e28121006a309c05c803718560d548c583c300c2307a353c121006a0efc1f98c2701720d5401b8c2a874b2dfc635403780aa133c61683c5074a1a6401b43a5985a05c406580710d821d947f6843d048e09141248ae7183e306461883e515e5088e0ad87b6806f18043018037068a3072088c2771672088c088827904ee07fc1d287868223044405c82230afa196c0f680350bfe180c13c827703fe0b6c59c83a501021a9c84781d9179a16ec867852f1862144460f83c717d20d8c22b89b0822317fc13b82db0221088e0f686010bfe180c2e28541044607645ef852f0993314c174c3752199088e2ff860304ee0e0c16d89b083db088c13b8b390992088c0f6821105d209dc35583b30bfe2e62264c22303da084417486010c061324111827713f22ce62ff82db167127e611181ed04220ba42ff827713f22dbc5ba83af17330b6c60e4b758bfe0b6c6114b6f8bfe34c416d8c2693f308442f1857d20311ede02281068d57180430184c9809e0d321a5c04d020d07b613b81ec844709dc11181ed8bfe32e204ac5ff04ee0b6c04a90d1002e09e40f680b113f22ce20f6c01d00461c4c04a90d10c021f0c5d9803503fe00ac00b83bf0c02180c08181ed028a2ce41f98081184e1aac3a383f106fe434a088c5c5184d025600e802304f209cc05681110992434413b85ff05b618043e18bb321aa171461380b9019200ac00b80290c0609cc1a580948223037c00e80230e260efc13b85ff05b62e6486890d51856171461380b900aa032432c85df0cb609e413981108993434413b85ff05b62d6486a8c2b0b8a309c05c80550192007401186590bbe196c13c827302422de406f8b1517320efc088c17d099e051435a8167042a2fbc17c81bd183102561df86010bfe09942dd854116de025434c902103b200dc1bc8bd30a5e310204ac5ff0c0215041df86c10e4607645ba809507ba14bc5ec83a317a5025628885e30bbe38f41498111012a05c40b7858f0f6e2fa41bc84c897d318042ff81ab150d2dd62888c4d17d20a7c2978c5c96df14445ba852f03b22dba5acc5ff05b62d6286ad0d104f209dc2e280c90056005c86a435581720d5286ac6010bfe180c16d817d184e2d640a280b9024e1aec869c34d1839434613b8b02a19f2f5c5e88236a19b0d146234b038bfe0b6c58142e9805a006c17450cb8f6211ac6244b3f868a2cfa3d8c0490f612e363008603068928065c68a01001b00341af50c790ba03cc4984483890640f285fc0e5027942f617389b8a16f18f450d448189023fca64cc0f5193142c61fc844f082d41e607a90788fcf128c24f87e6906312b4850480d8c8220323aec49f093620c223dc38f0ad61d7423d4c79840a080c6db4c778e0e36b263acc77216231d41008c78a163080c1028cca99df028c09482f48d0701ec03c86829993009c00a834898ef31dc664820719dd386e70d828e99e7197c2ca8cf317f542ae016802b051142a62be8a82a14f12bc16f8a70a14b18fc2b584a30f0136fe2b48dbe978f299c3b487710b9e2f1a851c64d20dd42863218662a13b01e403d8736978315fc1a18bc0a12f08dc05f90589b9f2f5c07c855e909f21fc07a884e970317fc301846a96ff0de462b4b7596ea2e045bf80b9053d17666e785d909fd2e262b784ee96eb2e242e28b74830f06040c3828aa12b18347fc8daca11b17641455089834e18043019088a1171c943aa50898356263a2c4c58919f141ce2b89072a10f137c5f35085817200da6bdc5691af51ec630086030f6142060798934a0f312840ca46a38c060b84351507583523842198c331090a30a27cbc2c91f2e442a839c1af09dd0ad62fe8537200a0ad2838ccd706f63a8a043c019010d0ad612f82b5039941be0d584ee90570f9c415506d87ce0f7c1574cb180aa32c2834c6550ca208c46784cb180ae016c6584e998c0e15c474c50658c06191c2538662a0c337240ba8fe8a0bf06ac4b4505d809a10b27eecfcf07f23f723e2c3ff0f892afe2768abea0b7164c157505384ba07f2826c3d706d940ce06284daa05312843c050258356069c4ae482d8a9620b2810c03500d1404e0e981cf05664012089c0d10225400606d80fe9fff034409a4ff387be316a0cbc19707dd1cee0ce873a9fd70d2401580fe88c710ec2314fe3806201a27d5c3d51dc13ea603f88769f3f005c0158348980f0b842bc8c069f1f065c12c81cc9f0703e45e8850e9eb70c947804c7f8aee31fa7acc3d30b2119a602b805905490a862be866880230a94150805700213a0e25284bf091d371e13081d298e303cc63844ef9b8e172c2774dc79d0618b234bc6971b8d3d0e2fb848f09260ccc78042a185420a940b781129e1b0f7c1cc4c3d93163d6225cc4b90739165e61e85970ab91ef63bb87bc9e0b128c58f4efd809e39ea719c077018a4192714c151027a00742384d73a00a07421b4c52f06d119b609a866d00d131961e78c649a330f0c21d8c6499f30f24190835e833f07e40fa819f0ab91aee01986ba99eb0c1c33146d782e21b5a63fc4e70abd2fee2ca855e8857129c21547318e961cc25f0c55907352d8607a87ea9617) (ReplayFast.packedGroup 6 0x430421c8d5f00ae4374372851118e6354c29786371a9a11ac30881d909aa101c6a781db1a9610cc25b8d50852b00ac7dd424da06e18420f7c25300522e4206fd0c101230a4c0e840658db6151c88a818505361e54134881a80b3024402c8d6304c2353412b822480b3093404880df1a9201bc07180e1047e2ca459282951aa2094c0f7806500b214ac6ac40599a9a01641e890f318d6309a032c1ef01220a546a882531a9a016406f8d49049a01bc11f83cd21e60a746ac851718e6019444c429d812202ac015836e83df037c6a48091052a35441288d4f04a635340c2824d015608fc064802b213e41440f781390a86152c2368c291ab50a563c18d4d1aa60ac485c424d812202ac06f8d49003a008c0b58d5515e6097c6398d5103b63532112c7831aa1045e6358d5d18ba31ca048c0911aaa43146a9409181be35240648091044a418c08b83e707c21bd46b041178122038c0708b29164a147c011801d015a089483180910372037c6a4816b049a3534064802b073a1a0408b8d5b09ca2cdc7d64117805602443408c611ab206e406f8d4900de08fc0b5824d1a9a016407080e300460074056839d0d6e0d9c86e9115044a447c83180c900522ca45928321072607f42d88d4f0cca19c40c282eb0f2a17f408b8139053a0a5426e856d08e50e4e02c8b29164a150c1c9846d0e2e17f42ab84ba8e2f19c42624681812206e406f8d49049a35340158023003a02b41ce822520c603246b086810deb2c3c6ad46819a920e6c272c0590a86156425dca9f1a9d0e766308d5907860fd46ae4225812206e406f8d4902d609346a6805900de038c070823f16522c941ce84bb07860f046ac8d5b044a2d5225dc09101be35240b5806f047e09346a6805903720e74011801d077e0fbe5cd80ac8373007401180af18d602b41ed8d5c8123037c6a4816b049a353411f801d004600a46b181b9015e31ac0568d5d07ae0f641ea8d591ac2356c28b866b08ee02443c287391eb21c5c2a181fd1a9d02466358d5d07b235841ea8d5b08ee02443af84ba8373358c0dc80df1a9201bc11f816b049a353402c83cd21ba1d84372802b07de3584272851706d63562272c66b049a353411f80291eb2150c0fe8d4f163a18421f7c3cd00561eb46ac90b9049a353428b805901be3524037823f02d6437437282930c2207146a781810f06352c5d78d50879b0f441e68bee837306e431290b88373358c06f8d4902d60b941268d4d00b201bc07180e1047e0324015801700522ca459285fd09da13940fe8d4f030a0fbc3ca81ef03fe152c6ad86f5073a418c09c81b908da352c7d681a91ac21a043358a448deb00ac1df839a87df01bc11f80c90dea427c83190f302720f441e6846d1ab23f146ad424d96b200a40e6423f847e08ec01481cd047e09346b1824f1671093611f823b00520fba11fcd4d047e3544011824d0496355400e8af2849b353411f8d510496355411d9035049a358c1228d4f047600a42d481fc855b05cc85c82ad1aa92dd6016836a8f1b152c6a74363849a10fc28b8c1e847b35540b78d4702d608f205dc0bb02e635545ba825516522c940a040bb86f231ac1e8805b049201c41ce86b71f6e1cbc5be83630a2e35343e382930176351c21f800d0dad0d8e038824907a22df402d8c6b21ba1b9435b872f06f20d8c6a380bb0f1a35325bec05b18d61adc3978379165214441b18d47221642e414380e317322df43e18d4a99730dc48484ca784923f0a646c6e50c2131ae05c8c7298bb02dc618419d833a07f2626c0b718e52ce659c8d54989714bc0e74c318b8a3542616c4ab08650d8e21f8362984f17146ae4bcb8012353c1b2851117ad2e4614981cc8e37030c6a840bb84a62f440e98b991a95002e288800b1aba09646a782531aa209846b1805704762f2c3b0858f0cd613446b0400b84b2353c03882531aa209846b18057047602ac05d83c70d6e43cc38d90510b1a163c2a586650cd6356c6b084c508da12246a48b910271001e0b780570536001484990c120d6002c0e24005800a001c6734c238476094c12a8d4d1aaa061414d8c1f838a40dc6254c1d81c23e525f7cd5b16aa35625f4c37906f635742668d5e97b301c4123909297a72e6c1e183c1078e35646ad8d630a4e2d525ccc1d91aa60ac46a64b85864e2e125bfc5bb1ac508f65758d48832f08ec11e823f0486353c6a681971ac52de60ee8c7296eb0c246a94b718236351a5b7c3151aa51d0e1bc8c728e4702ec391874307a245125acc2b11aa51be612486f8965b094413e8211165a35346a581d918e50cc61ef833096730aac6a94b2d97ae14f416d8d528f07076c639431987862ce43c1908f06c20c6418d8b2d1aad2ce612180bb078616342a18b3906c21d16847874507e12ce618c8f00965b3fcc2448d49233a05ac0b48d4b1aaa351c59681d71a992cb615d90b896070f4428b83610e5a1b943c6cb1d0f19147e292851e95cf3bac5b88ed483d302b434e81e9107927e64fc8d2506f23da24fcc37106ea34f21a6c63f0699271e2b988709387280c17389c09363281417389c2909b271c52847b79f1227da3c3c4df0a391d965df8bb707662cb2355cc8d0246329a353c6a7040a08046b546a79aca080c70645358a6a03bc07988e68a6b21ac07a884c869b190451c4223974e37ba0f6c1ed1bf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x353c05d8d6101be198c11081b7202a31fc78040df98e607646a580c71a9e02ec6b083c306f231ac01a84811aae0c6c14f8b03098e2e8a063c2510fb502a66ac803518e60efc05485bb0b8a358c6ae80c71ab60f7c6b080bb165a353a063cc7306f231ac3a29098815309dc5b7826e806b309c2dd8d63006a353428b8d590a222d546ad83a3202e355a01acc270a222f5c6a785bb1ac609241298c2f018e356463983bf18d602ec6b083df1ab60c846398bd11a9600d412981cf02fe1f1c02a8b29164a2e646a38d530152404c2438d48818f094c02c40b3a00a073a032c3c306e229fa02ccb751895003e1e88243189a003c6a78071012200766af837b16da1b446aa82b11a8e2e8c21d816f1401003e5eb80908017139c287400984c214a46174007a216001601581751ab2003c6a48005077e0f3c1e48d6100ca356a002c0071ac6002c6a680051ac20074011882b0449001e06380051ac200740078d49016635440c58d5d01be01646a3800b1a9a002411f81751ab2145c0038d550046462c186874318e60f7c1378af703b2356c3968d4b0ec208443c6858c818f037c0058d4d02ea356402c8d47047e031c0748d630a2e001c0738d54818f02ac06f800b1a9a00146b081751ab201646a380c9011e31ac6268d5d1aa2031c12b8251022a358c6a786c90a2e3232074c0df0016353402c8d47047e0324131825d1aaa353c0b7829b1089039e12a822481bf05d46ac80591a8e10ec6af8005052902ce00580918f063532005c0910166094c6a88c4d00b2351c12f8d5502de002a059c0591a8e00146b081751ab202cc21d8116816702441298d51189a01646a3825f1aaa05bc12c8d4f00e208fc064802901bd02460078d4901ce00ac00b801d004600a45948b25039a073c2918a0a80cb12241cc4009803a008c0578c6b015a0f646ae4005805200146a6806504be2e440028d4d00ca097c02c8d4702e205d46ac843f001e352407380e5047e03240148b29164a1b5c365872f0122430403880730012353c6ad83650a222e4c0ea855b057a17f2048c029016501960028d4d005235540488065189a354412980b3816614440e740659aaa03a40ba8d59019201646a380910dae1b2c397907d000a35340b8843f001e35240728057047e00a48608bd90012353c1b282590a2201940ea8d63058e188c335884081d305d46ac80c900b2351c04886d70d961cbc83e80051a9a05c421f8057047e03a48608bd9179503a60078d4901ce2ca45928c4d1aa2094c8098511016502460028d4d03de3544626829300b2351c0b8802903a2002c0e6400580b2351c002829b025e3552002c7831aa205d46ac80911ac6145c07480591a8e05c421f823f019202cc00290c0825f1e0c6a881751ab202446b1851701d212c41498d5306120bec6e482d881d305d46ac80591a8e032412882551a9e355414d824d0dad02463c18d5100b2351c0b881751ab210fc11f80c904ae06e403290c1052603a2032c02900e201cc6a78e551ab5018e12e8e54801f018c0078d63003a008c12b81b92316003c6b180591a8e05a403781751ab2015c11f83bf07c20f9c1ed86b71ab635846ae872f00c9018e0078d6300b2351c0b4806f02ea356402b823f1aa2313409786b70e5e018c1f083e707b6356c6b08d5d00cb0c8421f874306bd018e6a88c4d00b2351c0b4823f00de015c09786b70ec602446a68065053635541498063001e358c5788d6105fa05d46ac80591a8e10fc0b4802b0cca12f423684770732356a097c0591a8e02446a68065053635541498d5100c6003c6b181751ab20f3c5788d6080cb354403181751ab2007401180651aa231341ce4117899e357a032c3bf07860fba031cc4d001e358c0488d4d00b2351c0b481751ab2032401580ab04c609746aa8d4f053601941ce8139079e0f242368d611ab630a42d584c4801f02446a680591a8e003c0318d51189a0f34639829b06ce3552031c00f02ea35640488d4d0a2e01646a3825104aa353c6aa818518460a6c1b1843b079a35846af8c6b099a3572007c1751ab202446a6851700b2351c0078063189a02cc6a880e9853635541c98d5280c702446a6822500b2351c0488d4d079a354c14d8d5502ea35641e88169047e01bc02b90dd0ec2003c28b8062801f05d46ac83d10122353428b8059025e351c0b4806f00ae08fc0648b2705260a1c07483f70166437435b8a3121821b9439784430f060714007818103120d84373806703c502ce0ba8d5900b2351c064801d004602bc63580ad1aba0f641ea8d6105fe356a048c029022e024462680b31aa1024608b8473005202441ce447382ea356400e802307a20f0c6b18d5d04c225ea0c6c6770a29045e08b85110a52358c291818d079b05d46ac83d1073b05d46ac80591a8e01bc0b480c9047e430421d8d5f087e0a562678d60831b05d46ac8d6307a201646a3816900de015c11f80c9005600a414981ef1aa231340e68f8f21e643740558d4f20a21d8409c846d173e30a46ad854b161e16440c68d6082eb01646a3829502ea35346a9829b1aaa31cc14983670f0635441c9c30905e90d9e12a829d83b635420bac52f0539031e02c8d47003a008c0ba80c71aaa457414d8d4c853b00ac1b5429580560dac14a83e31ac201646a383bf02e20f5c6ae8c6b019208fc1ee8d5b00e6) (ReplayFast.packedGroup 6 0xddc1b98d2280bf017c221838106fa34b2221cf610706347a02fc05f1ec50fde6d18f3687df12ac23484da87b717ac2fc85f103090f6607e80fb084d0f4612f81d2879b15f435143cb8b361f421e0d0a7003d09f62be827704fa3f4a1cec7cd0e3e42ea1c9c469085d0da62348367a216035c07185b2821b127c590410b821a042c82243658c0236121b1c57d1f790d8626f856f1f622d7a1afc7610b190c863018b668633137c28c405f80be3dca180c4bf1b91031e16e80c685ff03d458542039dea36641018f0885f7138c2c1851a807700ec24842c98592114c7af42c98592115c22e8a72859322b422788ae858b10a47e5423d847a1a9c6b442bd87da16da159d0ab065d0ac616382c904be02ca156c25f03a9002e2bb800a853f1ba40f0429d83560a663c9864f0eda1c3c14c429b8ae206bc37f87070533423427e429581e6263a13ec1b7037615f4887425d87f2182c80142598a52371a126c621098216b433c42459a460ea4690423f981638ea11ec07d0d4e382c1038e2084670cbc7dd4225813e05f20f7d0c701ea03bc46041cd817a022a0e3c4a1174907162ca87d08373188433e419b846619f20cbc3d50731065606686ba82cf012c023816683171e3c2e884fa831315e4662406185ba01820c2c32f06d506062b9856f134105d61f08c5a827306ac09c829082df191438440998b320262097c60b0c122b0c0978539158104be0b784ab0c062b24097860b0c1a2794302867b05de298c17982e50cf220dc3048ac3106a173c573906f1332159c2b490a1158a13b40aa8cf282df182c54b8ac9025e182c30689e50c0a19ec1798679098220dc41a817501ea05ba0bacac9025e182c30689e50c0a19ec1778a6305e60b9433c84c1106e20d42e785c9051a1c1c348871d12720c042508265032a159c36e416f8d2224e209ccc0109fd04be564860b0c12166c561411d8056006c07f411781e603bc496411580f60f7c05640f98cbe0c5a074c6eb01d2369c0938caa81d304940918c9081cf17b42fd82c681bf3e142af40c784ee0c5a05dcd431a8a19ac68d405f93f20dfc697405980be0162054c28112e902762bf850e812f034423c4091889e0fe419f849f082901961408c710f323e2a030c57d20c900d62fc85eb0589007613180ac801321ec44f82e71119001e0248e7a800b001400480c3032e3542002c00917a600746a680051aa60aac536400580121c6c0028c7303ba076c0038d4b031e3532003c009013e31cc0ed81cd1a9900166aa801d1a9a00140378d4900e6356c0388d4f001202845948b2517ae354c2918625055217f42458fc0800b001c6a3816f001202bc04f8c7300aa424c8478061006a00146a88d5703ba352c62f8bc91ab21444032406197360022002c009013a026c0028b29164a00d46a88d5305520acc02c8b791a9501660c78b84806b030c004401d801231cc061829c801f149c5d84009801202440048c4d18e6015401a823b04c2096412f8d631a9e3554038800f1aba0f1c02c8d5906f207746a5818f0e460074288858f0b1a19ac2a58d611ab62e2c18c8cb91aad00766398009189a00d411d82611ac609646a7800f1aba01646ac81dd1a9609941e380711aa6007431b8d870a8101660078d5d006a02ac1b4852f1aae2d540cd400f801e204c6ac400f98e6016401a82611ac600240ee8d4b1aa613640074059806a09846b182591a9e01c412f8d55047600240e380611ab6025c6ab831b00b1025e55f8faa80c3358c6a780710642016628883d1189a31cc02a800503ba352c5c58d5706ea0d84847910b212605bc6a3403580be00246268c7300aa00d46ae907f1ab601cc02c8d5907920c840ee85b91a96354c6b18bc916da1f7415882430a2235546a3816f2126423c1b083cb17d2358202cc0351aba017c1eb80ad004e14bc1654035801231cc5948b2500b235641e180350a2214a429685231ac6090c0ee8d4b1aa61c8c5b687dd0562163c2c68d550552351c2a1866b0bfa05bc6b0811d1ab60f7c2428f1c806b00246398bc903ba352a004cd51001200d46a6825300b314bc02c4035986235746a8800900c2031c01a83c70782358c6ad825700f602b201acd5116fe354401a80a91a9e09146188d5d18d631cc02a809700e2424c83586110526031c0048061000a02ec6ad807b015a09540738d548177354401a80a91a9e09146188d5d18d631cc02a80bb012f031c0548d4f030a354c6a8800900c200d404b823d04aa0c2405685bb04fa01ec6b181ff1ab6152c37c40c78152353c1228c731aa630c46ae8c6b1aa2002401a8055077e0f8c1ee83e51ac2356c6b180bb055a05c46a340bb8a9601c43f040a998e6354c0ec8d4b1aa20c5406340098b8a02a46398d5d0176356c0048d4f00f245746a68ba7096e07646a540099ab200d46398d5d0176356c84c872d0dca03a40048d4d0c22037c14990b91a8d00260f280bb1ab602a407c800922ba15946b1854b103d03a60f280bb1ab635646398d5d06f202a40748d4d01f200248ae8565105a358a074c03518e64264393909f030a091408e85bb1ac608f465382552235039e14d8b7081bf0f0c6398c6b00aa354c1848d55047a0a6c5ec906b0c2102ee054807b22ba35346ac8c7303b2352c05d827705323f6205dcc730b76358c6ae81d91a9617045948b25018e)) (q (ReplayFast.packedGroup 6 0x3722401c61b1006283c508871b174606ac14884b117d21c145008a1697d315f42ca8b3d0a920ad412d865a97c3286439dca130ade41bc509447d8aea165431084ed0e76155a04ac0950a81052e0a5847c97b3115c5074bd3942615c44b0430186020ad25e8c0ef1935183e30786789797241c24e8a1097932f245e583a90746363a5e5cf310766364a122c2451cae0e8c1d98c809793365479f83af1e652e9e7138e0f03ba32aa5d2c2ef19de1eea417c4af166210bc21a8407080a40344174ba38c36183c6e4482f905e0d225d0c9b91bce25825cfd0ab04651cb62fb85fb0e592e6e0bd869c973303d46f54b97924e113c4914b9582f63daa5c8c60b21c91e9e05f808a800300043d340ad800202b2017c001005d183e000860e890f0004243448b8002122a1ecc00107b104560008114884f0004213409980020262003c001000d2e160008b84971f000477e401d800200720f4c00103d1282e0008a0a96ff000483047bb80021eea4bbc00112ed25ee000897a96fb0004719469d80021a72415c00110552de60008e7a96eb00047b246b580021ad2142c00105092dc6000918a96df00045cb4af380022bca389c0010e2511c600084708d2300043484155800205525b6c0011f0d2dae3c0878f0f323f6c64c4b67893e3bea3a4cb950e912d7e0008f4494fb12fc7418a7d09211a1e3438e6501152d66381853696a7000431186b48aab165425f864b0aaa1a2c3118b770b192d465098a0d093e2d062b78b3984f60a72086c10d1fed2cde0d584df165b0a0430b8c84965307f4829825b0cf51a6e276869a8e771c0c34d465b800221e40aa8cb48603096c321819f164a1cea15acb410602163204ac001182e1d642cd86210c8615d42768557157e41b47d18b2507322e5c657869b056a006c13c80950cb6461c2e34b278aea13b42ab906d1f460e640168e3c8fd30e3c3f44b258bda3f042428b50964303d41a58004963b0d0c61d843296330234408804700152a1e53c833f150d155625284bf0bee17ac24685550c952c3e273858c8ccf186c25384690ccd0a5e00082968ccf000425f87d30c1e192e25f8678860313cc786427b800242dc18089fb0c7e285c3208a11100616542ba86670bd615741ca864b0d161eec13d90828ccf18fc50b90b70b2a19e4325c641142212fc85b45e18af2198a180c001060228643208a11216e12fc31f8a171006192c2ea85c90c92223c77d8a0d0ab6283c1ca84570bc21fd4390871b0d2216ac333867e860300043208a11094a42dc25f88030c96175430d83010c1e11a44478a0f1bae2832585c14f02f92c0e186814095ef30748854245848a31f2578c4ab08d5174e2e485d320052b4e2b788c495930b741b24ac399d2335c0eb8d00953f11746b64a7f9b86323c0ec8db68f4b1ff473987a51d7929ce25590a094db04148574a019fc217424fcc4a502dd27be2538b1893873c6c6ed4021804232924ccc1d91c2925d6236839892e715fc35149178c0215fc7d048ed8502375a466c56b21c923163208f54906f137c09c4697889e1a5c2508836915f15bc843488d887e3422422c61d0c7121061738b6a907f12ac26d4837889e3f3a41ac1dd19d520be0268f0a8bcf096c2f3482d9cfa18dc74347af9a560a342ea85db0f5d207e3268ba0903712bc21a47e994ce2d4c2a740ad80ee02b2206c4a5095610323f0c65909b5121624283df1f81184630586108e2b12ac21a42eb82d60bac38a9051026d00be2058409005d08fe605823f1ade0ecc72147dd8cf61312307c67d0c1e136a1a5c5b70696143a3edc34f0cfd13d631e8a5083e715e427a81f30abd1f161f08be08f4f01e441f47938872044a098c131122d017626f805c8f1b442c16647858946127c490478398f20012243c67b105619f2241c48716c6120c21747638ade15cc4d54761823a23b2398c4bf182d0e162268fd10e620e123afc2e112291d16050817c8e87137c5af473985e616ba396c2330a6d1c9e2ca86788e4715bc14c471fa17a286a38dc90701de223a38bc73718fe0f841cc4709992604946d446f980ea08ba37ac97305f11bae33083d720111b9e0e78bd704a608ba372c02301fd1b762b7829c8db700ac00d81068887039c12f84428daf245c07a8a268d93045c07a88bc8d7740cc0be46b78d6e03bc84046b7918a03d443046b38bf20ac2356c6ad121203cc42846ad81ea03bc44846a785ba0b6a125c1fd045d091e12582471d691a065c7822e8beb30dc246428f97e60a3a2f7c9c31489179e2f785e70bea17ec0ce4671827a124a308c60d0c0e27ba086c56f0219183e06286ac85f7183c17d45d189361f122cbc5750b2d146e014851a872712ac1c943db8bc60f6a0c4c6450311086e10d8fee81a7413c06945b58c8a301a2c8c0b11fc50a8613b82a08b1f10dc632458d8aea2fea09dc629027512f62be84bc8ab7129c3d345578aea416a2a3c0c1071909c616e82708a5b15d47c845238af635c228dc01715a513fe32e85b489cb15c43f444dd8ae23252107c575041d04ee303813a897b0b747e944bb8592233225bc323065a10ca245c55d0ac60f944174489817a0e32197c0bd1cb50b0607f8103009a294a089c16902250ae6015811b05720b04197447985c240ba239c049064a0d22221c5ed0d6505ce0b9866b20ed017e02f89f906f6) (ReplayFast.packedGroup 6 0x19604480cf00ca232c45b408981120a94032888108a621f2152c0650112115c22f89d081130a9403280890c5230f4306862d0f321c1c75642a581120194067860d0c5a1e64383879b089640442b687eb01d62cc41528453118a231a152c8c51161033e5fd80648113022403280cf0c1a18b43cc90a5034b215c2298852819f019422f84570112183431687990e0e2ff4491408980ca0a9416c860d0c5a1e5c38887990e0e0b840a282811b5a1fac3348089019e18042bf88311122227c2088ba8819f18fc45f84110ad63be2044c03f0c5a1e643bd863f09c214cc3b481a5226e033c18e80890d490b66306862d0f321c1c22586030fd603ac2d985f302090a9603282d90c1a18b43d187210f2e1c443cc8707050236b43f58123054a075c18242d98c52019416c88ab0c520b543018d2d020a0bdc0048c1a85b3019431488ab0c52184c032845f124901960328441139a0b644d3895e85b301942208889139a18c43d187210f421b3c3cc870705b226dc48042d980ca110444482d916ce277a16cc60300ca18a416c86948883019444d844100ca183431587990e0e348c3f544418882183431587990e0e0194756896c8d2b15f417081051062202417b8c1a888318a4220860d0c561e64383897d197e019434a887b155d1a56306862b0f321c1c3cb87111a5a1a5443d82e715c525f6306862b0f321c1c0328a5d1d5a25f252ec0650c1a18ac3cc87070c522f845378613197e297a47ac70710f706ac6d6406580ca23d443d49b7860a25560778a5d052123d647a806512a9269e6fa863092ab26dc31887a30e4242ec4aa48f580ca269c31f8a651e0a23d2532c6310f3242946554a5d83ba04b24d3c629088201942c289a716ce276a4d3c4e10ad206ac64346958c1a36b434a81d71dd901964d380650c1a18ac3cb87110f3214e43838a5d214a214252ec2810c1a2ff452e810f1215297615281c31221269e3148065088214e4306862b0f3e1ddc3cc87071d5a25ac27181c30a3a25841ab89648c331f1c6e385c68c270b842578a708547076c77f406585460194306862b0f321c1c4878bfd112d019603282a30c1a18fc2b58cb90a61019615180650c1a18ac3cb87110f321c1c14085851daa266c4388f170c32184c15282e5135a070c3ac89a68b0b18a416c82e10afa2972032c60d0c561e6438380650546161445442a38c1a34d2032c60d0c561e6437f870700ca38b465340658c1a18ac3cb87111a6a29944548065021e0a0469685ef054534d631587990dfe38b252ec149064101960328a6481e303c425085d3205116165fe891c88330cf420c4519844a11c2032c06514b90d76271858506ba1462696c643079934ae2b9896c9a4b0cb421649258c522492088c18f0221146e015851a8217015c08540a98c1a02a20cac1270329044600c811088f7126c23d4d2381de244a396c5ed0e59232e22f84531195308e2be832098432c7c2e98aa696c730841cd8b63184534862fd90bf1d05347e5278b1e99e7128c4a64b4d82362d3420385b299df00ac1cd49418946250260ec4a3183932be24f8cae99cf128c24f8932983b127c60e4cd78c1618344f34c3b91b2221417388a894970b742be8c3b054126c64d88a4a998b127c24d8aa29973127c5104cb5893e128c4974caf894624c2655c56b1201329e75689789233128c24f893687a7127c48c417387a605ca64cc49f094623e22fac4a50be9325661d82309927128407a8bf88beb17ac2fa4a7194e2007a647c0bd046932366108b30990b15cc2b589849903128c4944c7d818208d24a0c49b128131e624d89d88ce3129433847f5834e33fa22ec60d050203cc22e87f498e7117c22c88be97b70b6c5ed45f58bee12fc2fa864a98e30b841b24c6b98fe1cdc2d483988f1b188c3c64c6585e6168c62a4c5f895a3f52158c5eb0bf217c42fb8601221a0ac262ec09f071926be30489ae989b0b8c19040d381a6035206fcbd701bd312e04f905891df15cc4774c3b95de08d2618ca2b08ae225a3bfc56b071e1dfa614c4a50cc5309e07380b2984710ac1ef8c20833f067c2b04c218806129c33880d90925307e4a6807f1359307624d892c84fb0b7413e4c0b8c06191c20185fc81a7079c0694c0785e63daa600c40908160e6c09e849097f7115c22f8a0e950b15ac2b78a8497e74174217423387ae08ca39cc24d0e721a425f4cbeb07ce1f425ecc4a10932250220bc63d0c7e2b8a147c3f901ea0a3c20b4ba1850a17f25cbc2811d6d2d664928a18951300ac09e4925972e2d64544892517422f644474ba194262fa40308ba097d312ac4e487990c0609ec5e58e4512c20b740b78e09142d24965448b97124a169c5098be9141924965cb89b9151224944e487990e0e2d8450649258c1a24840868924951326e45cb8a8897df0b740b74a898cce2a24494860d04f615bc25190e497d3128469a4be1835633fa5cbc17916b326e45a889fb111e2f644478f890f2e1c44507810f0c252d463338a1a8b4f2e5c49045a58b4a169c7b5471f8e3e27ea157cb59055d199e5a88be11746199a3b0c7611e012e8e255846910073e9c1888fa70c862a0c1858c208ccf2f843338a130a7a200c4fd4a8b873a2a2a401c961073a2852180c5950aea0c042a4466796a22f845098643079a12ac23486671005280630d859517d2))) (q (q (ReplayFast.packedGroup 6 0xce4072452d8c5211642d3860d19d914963c783d38c7e288a133c629054209dc7c7825b85ae31b2094c4ab00a6180409482dd0afe0d9461485f30c8a17c48038b1d013a0354650901b04b60e340f38266825304a4029857b0c0212ac31482d705e305243d941298a7204a431482d714ba074463641298c520b5c02981490af6180409483d30686141417885250a5a16e47d58611111e35143138f5d1196069c73b46279d26343c0ee8f068c232d34313900101d114b631482d70af6171c12c8c6c8a4b14941f985b907ea1eec5c142f180a618a416b81490af6180447282f118d914965cd85c685e335cc31381d31b8e0bc42e384cd0cfd0f4e029800b0aee42741db803d1aa10ede2e3809982f60262144c4e70b2e15dc84e859517ba420c6a887bb097e1a2a072c8631b0624da029c065155e18a4169873700a633f417b83b080a718a4032873700160bdc19a861100a618ac3cc874b1a9e0f4c4dd8fcf1379014e39b80530c520194005857709ce0b4c29c89ff0c4e302c07282f71e5a3ce40f9c9bd0e3e0d5c4d840e580ca19142bb83210c522abc169800b0682139c2968bc100a6427414481f318fe38dc10980e519c6171a144c5bb18d904c67938f2b06f23412029c73700ca002c52d862905ee0cd427386450c02184438b8ef11f9a0a2467280530a4a0b4c4258131183a3e6c5998d8d1e560edc298471780ca002c1a0871700ca14b431485770c8a0b541908aaf1a2f084c6364c4d8cc208e239bc0650aaa0194296800b0e6e01940f88595189a0c944254c4d8b2a345c425494f91ce3ab447c452d80ca18046ae8c4d00ca002c6ad81c10aee139c4a7900b0a59357e2ca894e989b01942bb86451899357617189f89ab716ec4a74d5985c6419262ec4a31aed09c61388c5d03f9014e31380529aaf022c7b88686936726cc58f4d558aee139c77880df1a46354e2358834929f212c2bb8d510b8e09bc62d493f9a1e3a4c0ec81dd1d963c1c2dd8dce870f24fc431894f06ae0e1a6a8c5b91f36212a6a7c46b097640aa6a6c6070c7a15b46a590e492bb15cc4ae4d4b8ae625a2695c56b1a551a6e2ba869a9a9312942474d23a05e40721d8c3b11d1133f64de84530e3d33963228ce48a3f190c28f4ce58aee139c69148e98b72017a444c8890ccd23962fb850f083e11aa424c35b19ca075c67e42af89da0aba33ac8e711d2267c47245ab8afa19d433b865a82cf059c42445a98b5616a47b54bdd8aea2f722d7c2f10b5d0cde251849b128d04fe19b813e915f0cfc4574d478956415a2e9c63f0ba6288a6a2cf8f207e31b269dc64112cd34de0be80c3091208ba69ac6411129348e029850e9917390420d45158a2a20fa543cc8b150d31ae1f08678858f188c88582c68e6f31ac19287369a4311a47d34cef99de04f22afc3e9205a19ea279c55f0ac213cc1cc4d1d8f0636d2029c32700a50d8625183609a3702642af46978ade1a5a68bcf0d0fb5145628a817c99d3182c3048aca86031654180867898eb15bc44b4c619cc632323dccf7121051a5e2b989ac848b12ac5b28bf30f7108fe1118245024208fa098c131137626f434b884c87a7246463083d293ff2d5456d855c83ab02ac0ea423d847a048463a419f96aa067c01689fe995722b419f88b28dd71bac1b64c7999d232ac63c4d1588aa3ce2674cf511a2a0dec7a94ce3899a10aa655c38106e6345a653cf7514a127fe2798c86937b28cc4de89fe955718f43208aaa991315bc6444ca1a12e08c2645c33b06722ac2644c573131d26ee51389fd05ce26ea3f9c5730fe531861738c989853191c614419f86de31845aa80ab033d321e2ba852d0ab931e668d83751ead31663208a34987b15ec2874c1b80f601d45e44a5f86562afc5aa490194be2402602c4290201088e0f682231bd92fee64481d719152f860908e04907b42d475d883c9707134433f4b05960a14da34dc5930d3529762bd84eb0a1d215e42b8a5c955f3e3c12c8c7e939b27346704a7d89563ef2537cecb024a385a3e7cca10f9d2996672837319c5297e52f8ce907023b5a52fc38306fa338a52ecf391a3a343a4e6cec506f23b2214bc55f0ac201ec14b4835906a34ec66c81db1d0d20d675f88351ce9270e66c8eaf06f23a924bec97d03b6270a4becdcb0242387a4b6c34500bd24064808cea92bf3a341bc8e9092033b641bf8ee883d30bc40f448eb91d633a41bb8ce491d70dec1c18edc915722ac67548b799d63b7c1bc8ee891573b641ba8ede91133eec02f487d99ee35142a58d368483112c1c0837b0482077474d48098dc21b541b886d887ef0fdc4048df31a19215e42b8d0d06ee342242bc37b18b1214e21f8f3c90631e745d88dc88f9f1f3c79a412b80ce04aa404cd9b06e2341a17ec0ab05f91f5e6c48f488f9f343c1ba8f3883c71ba40f1438586720e1234ac64709520d92337c66f0fae114c3e7468d95a2115c46c46698946126c47546138946126c486456d8946243a27dc623094a12fc325803b07c20e6c5448a7c88eb188c32544279706109c50544418c9a367c711838b1efd10463058dfe863b127c63c418b8c5a1e643cd86ff03150436227810c8023070c008430580f201d411b42d98afa301209fc5330a9e11d4124813e82cb198432f8164854b34842fe40cf8c7e138427d8ed10d1902262018e490855) (ReplayFast.packedGroup 6 0x63631281758aae1c0c34d41658c52150209dc56f20dd027661a81af0a69014e2b789c680a30b8434a40038a72000c02980110c52014404e886702ca3194256864318e20b6c09d80251ede073c636413b86820d0c3118c650c8618040788285083e05d204ec01100a6188c00180510c0218a4632887908d603c400a80270136148c049809c81e312b435a815516bd014e029800380220144001813b01e215ec300862909f629cc0b282e305b6063403c8d36831b0d041a1862310f212ac632857b1ed61c4c14281a307ea420c203841f09b6063416341a38c46190c300828502eb14142fe413b8276089c078813b02ea068c64f41758ad60bc42298a16827705d4001857b01e2014400886290276143c0b285f1064104ee7be8335149e04ec315879f0e663c141c3892882cb0b6c0b2417581e204ec0ba8c9f027618ac3cf8777094604ec489890b12223094483417580a215ac31587a30e421e8436787990e0e281c48989b71135027616d809c81e3000c078800b043e18a402882db0aee19140ba8320843f122413a417597ae345a078c0510006002c5ad80f11ab603b410f8c6c81db139c2bb80ec81e315dc6ac40ed8ac605d463f4003802209c4158825d01e20ac41e98003051215ac53d40038562000c144863f21d6174a001c2b104e2004427d82b101e218c43cc83090f3e1ccc00880ed04e2070463281cf03fa15fc803903d0ad60c3c1d68002861f15ac55a8003074e3e0453b40f1893e03c212ec4fb183903c615880f1089e0974144863f145d097622782f081e30ac412e80f10c1618ac3cc874b21622c7c31f90ea84bb0ac412e43099256429454e4271859209c2178c56b145d09c609d862b0f3e1ddc158827105e2339c65789190f0a309450e4271893e09c412ec0f104ba0bfe2b590ea85e309c42b58a22856303b42bf80510c520b6c23584bb127d09d663f85bb045d03c66b6890a81db18a425d857b00a218040768c1d05c630a2076c0ed0562004464f8b1f04ea18c431f84fb0f32254c55e80f111bd0ac632689930ad615cc7038874851343943058609127a2dac54d427598422c7c320863f128a2a9a138c531169e18fc7948d6d12a509ae592855c84b702ac17c40ed80a2002c77882e301d903961ad884919a502762fb85f10d6501460088051013a1f443378b9a813b18a400f809d04ee0392118cc8d1662294c1928b628253162c0f340e584b6027425587a700a218042bd81291eba01fc35787b2813b18a400f825b013a14e4028801101ca096c2258f5d025201fc2b984a3149e12ac2bd9049191a08c41888165066a09ac1f583bc84d7136c1c885c684b718a425d80518a72014413b80510022096c028857b04d60394300827104ea125c17842759a56347a138c57b0c020c2418790650b162b7c06a8663092e09c430389b284e334ac298426b8022014413582710af6070413a850f039e0c3401a4271862a0142135c051062a0c4c77880e50c0215ec13a8c29039e3aac0f38b4909aa3d0212dc5bb0fa1014629c8050846318043318c29200e33c2028c62900a20f040288231013b15fc16e82390c0229f42f88489013908c6008823117d62fa40bd84cf18ca30bc41a423180a20394824826b0462096a0b2cc3d05620592135cc8d099e156a12dc25b0c0e26ba12dca4f0cd234ac87242318ae604ec527861321c907ee80380d481ef1ffc77340518c5209ac2bd825b01ca180428785f109d6014416e82311f7a414c26b85c680a3039412d850f09d607ec0818051002e023407b405184b60044072850f0bf213ac0288c6505de073c3c640518206143c27484eb1aae014471b87e70fe62d3c414425b8c52096c135c2df10cd096e2bd8ef101ca096c16e82710461096e40881011de203940fd80f78c5211ac07b41a586222d2207bcd8b0a6a376c64e81dd1b81039600580f701c9068e2518129834a117c22b892281cb0b24072800b01ef15dc32286010956139c84e80f71aa2083c3d98597172903de25586450cc60c4c01e83b681cb15dc322860118be03dc072800a81ef18a400585391aa903b62bb860109ce30a4691900b190d014e314801e80230044314886705be0b84032800b003e15546af4011825214e400889dd01da326402989df0c7e2332029c129002203b464c81c100a6002c07289590ae6327c14489e281db03b409482c881db014c07685390252070413b81d10c52096a076c0ed0a7204a400889dd0c561e64383894f094618ac4c9879b0a4903b629c81290022277431587990e0e014c00580e50fd61fd429a401181da113c22c801113a103b609485390382074402986290b4e04a40088c990a7203b457d80f5067223da076c0ed0f3218ac2e78609192623fa076c7070e960bfc20a8f0f11c5039624484bc80231834072862d0f2e1c443cc874b0e0e0a0441d80ed01ea03dc3268efb0a72014c300852d00160cd43088fcf082a09ac1fe8dad0502183475681a300220b744fc890c802323bc3ef80108c231164483452d8c1a0a04072862d0f321c1c41d80f50a7204a40e081d100a618a4756852d0b4f09dc12d452d8ad623c2072c49f01c90a26587828904ee40ba072c539025207040e880530a5a2d3c072860d0c561e643838b610e9615ec30087f50cea09dc7df84d510690396306862b0f321c1c5b0874b1252)) (q (ReplayFast.packedGroup 6 0xb5c6368265066e06ec4b7807f0ae60eec3a0820a8377251c47981a7041106360d981b11c6d062e168861f05b503f607e8b0f03162ebc5ee84d10d15062e07e84e70d160f7c2bd850f097e316a07ec18b064a0ccc07e84bf1d7503f62bd850f031a06c4694867f0b720f8482985bb216a01442bd853f03760b4c03280fd07ee28620ddc2dd0885062e0c5839a831b405481d818b9e020f8433f40fd8a722d5207dc1ab034e25e2073c1a7131d020e0c682af0c4a020a049c47b0691020e0418335214615bc0c5408381260b842be8083095e180c7dc84328127063427c8288810705740498603031a0abc31484f901060b6c0a480fd085212bc35483490646215c542906e810703f40dd859f0b3a020a049c18d055e12bc27c862904fa10b42f98093023e0f340db4093895e10b420285f301f603f430182db0b9607240e58b751f6a026c04988a501ce13fc268888884fb063415784f90c5211e40dd82db07b2009c05180a504fa133c60b43d981fa063415784790c5213e421081bb05b6052407d8603084e09fc22580eb1ff618c20ddc0fd023e2f940db847b03760f6472681c9160911e60c682af01fa13e4314859f0b3a020c16d859b0b3a167c13e80270b3a167c348427d884209f426c8c1a84fb03f430183d914160be461f4083823e2f940db827d01063daa157c3cb00c906361578645079a0632157c2af0aea19140ae8320855f0f2c27c85570b26191455f8f8f0aea0abc25784331f3e021c5c7862905a63e3c190847918d90abe2f682ae8723126c1c8478d973e3eea3c1c08717151bb604f82f4879f14fc333400d8d821c9421f83cf001a10f20b3c22b02cd0d6e376835b0f06075c424843b19491e0e669843b19450d6e1ad81dd03b635e2092c127138a04946d246ed8dda10ec706899919511dfe267813d1a911d866e88cf7024238923a4c2410dda0dcc67d47378b7a2dfa399c74506d91c266f48709024e048c656471784f608947ef8717106a25fc4c0845110d11c5e1128fdf106a3c4445047119f1e1f1c117418580be18d40c2425584aa3fa237cc3771a011bb64248e808d930f446e38fe88d6b070c0878da48d67187c31c469b8ba60daa34bccbb1cba0de472c46959b2231ec1bc8d948ceb1e745d8867889ef1f5c68842ef850e13da07bc62305de03da2e5c5ed0b9519be76283cf1d9908d63d586ed046919a6826836d17623bca32dc11d18c5110e6478c9481cf110c07343418c46190c3008505068118ee13784c4822315ec7c18111039d04a62bd86010f66191432381288c271e745aa836b065a1232308c61f0fa918365d58d1a89170f74245418f831e037a2fcc1cf1e0602ca1a0c343083e0d045d045f5932a03d447945e18c3e17fc61382c28bbb00143c182071b99174e08e84b68b9f23cc07788768b9b11a47f84319867a0c622e5c5f70bf63e5a2d6c49f115d15fe226857e8b5318f451345a788e208d218cc3570c2a3f3c7ee874d09621ddc18c86788aff0fe430a85dc88a70cfc22943018c460c022b6c5711c7d0c662c083188a5b19142f040e785f2039a292c0790df113ae08a8c6a8987130c2d68c1484cf099c62b447b805a313a1e5c17904d50a960db811e84eb18345cb80a884d702a40d08b88815304ec001856d054a09ac13a80a917220f2a13ac13b000618ec20b82751e310f2e0548c9f0276000c5688acd0c7e1ea487287790b9611ea152c13b000615b4001813b0c8a09ac054890f0796182c8728641078203bc27588cf04eb188c09d8003054a09d2275cc9f11b10f2e1e080ef119109ae275811f000604ec292826b094602a429683cb0006047c09d80651df2190446c8555119d14b666b806513ee155473889f084d7128c001813b19ae047c03280a915a2279c14085550aea1654560826b0c8214c45d69079089603ac2d98a988a4b13ac25180a9193d09ae2fb826a8153000c09d856b015214945208d4b07422912292c525000604ec487852d000604ec618452d8c0e18b43d086cf0f321c1c0018c7512aa32f2292c13b023e000c50140a9800604ec27589c1000604ec61880a918e913ae001813b121d0436305810c88fb188c2d4867918aa1304603441b867e106a1d0c6230b2a2cf41d0447b8b9a188c27d812f071e36c47cc42a58c06100c2fa82a4874331941d086788317062c2e585c917cd114e19d8a74882b127c251885487fb22fc19c88b287a70cec65543cb88ae02a21e0cc9b0b92175441d43bd8cfe03e483d43ad885e2fcc7f5842c874f03cc3a44089894e02221aec61506b90b1e82182c6874315f432d43918c7e1dfa1c3c3df0ec10c3e2c98b2686130b84417414b893a052a0b9c24f02e50bc613b8a4a851f128414742c784aa2c0a158c1450d91004e19d801284cf0dd462441a39aea19e208fc1790346047c25e826717d23194238426784ce068a144c9a920dd068e09d80030346047c14487d117d613ec1e585810962290451f8a2b146a138c150c3ff08f50a2600189691382087e61887f48347047c001862908fa150208fc1790276068c00182890c06087c08f4289996a09d644b890f153e288208fc2dd0afa09dc15083211726047c1d042718c06087a12ec89b08ae28ba10fc6450af229f20d1c13b02f2000c0d18cf3183e25344d681a70d2e07345978bd111b1068e00181791a99) (q (ReplayFast.packedGroup 6 0x1cac0fa8ec5075e3b1c7d1846d03f239440b4809683f30cac7d18bcd02ae27e20fbc0231f6e044c0a78e5083eb34642c78ec9037b134476641678ca60ecc5958d8082b70ddc0ad8a0e82bf0f141aa415b8876193a084cec3011b0ecc04640d19dca231a046c6bf1b010206845846480c70dec21d85890b21008e670868b0046016e26c8ec880af040c07f80dd0859008e670805b00ae008c32984d51d962cac306405b80ae008c670805b1ffa02346e280170242091a02dcbcf179a194c0118057045602141148c6c80af008c0b081630ca62f345e7866300ae3b0c024826d16e631b202bc5db179e008c0b18bcd02c2198c67080b902b637140a88e51019a051402b8ec50786016c0fb81671d6a31b40de82c71d81015e67085dd00462f345e786bf1b8a04842598e16807310fc5074023804600e45378ce08073093c0118e1700ae360405a8653179a2f3c67081211b8a0b1c760806302fa2c2c0a2815d02be133c72886631d9a034401c40638bea3b0c0118e1719c204846e28429009a05e40844039878a0ea40de8ec71d6a154c128821703f1008e1278d81016a0fac329910d2172442c5758dc5052600a40118e51007207d40a385f91d8a016c67089cd024e283c76584cf1d9a0ea40b68ec70972186415f8ec10102094403146198ffe19e482045f99b0214ae38185f88973095c1f08b1489670c8c070836b05d742e42e5852a849f31b42fa8ec30c323b1c192919c848f442c70b412d8d9a04b20fac3c7078a3b3c4158ecc826f0e8c76440819d6a091c09b406380da07d403181ff1d9e0204127909a826f01bc259806f026e0bac83184b881c3038488546d387520c94763468b9d9629bc093910d1b89194e04f80a1018a3b242388d810186194c76383b31d860c948ce8c6c8ca70314764809f014211c430c464fa21a385a30cc3a91b0118360938dc48bf30ea476345f5876636022eec7031d86176e1d18ec68327064c728400196de00043ee45d785c205ba0efc16f03be198a2ccc4c10fb5157e6328be91652157c0c88471097914067a788531c69110e079881f181d106e4b6866687f714e40e58c85207105367748f2103b634f203ec4db095a01f4054854d029a0fec20d8501000a110c6f883b31c01140626d84ad107e040a27fc2db1bc9110e03e8629107e12ea20dc4db095a01f4054883f03d9053626d84ad00fa02a441f814c87f720fc26d84ad043501f626d84ad107e13fc0a6807d04372e6449080ef115901f627f807d107e136c32e84ad0cc2086a0a6c1ed0299086e29f85bb068a1f0c23d81b7088616dc10d87c5044507b62868344829b003c474407d907e01f427c8a8709fe068426d84ad092e1adc2b78b4b029a106c2eb8bed0a01053653c8dfb15da1d0c55d8593156d01f641f84ff0342136c25284ad092e0fec35b8599066a13fc0d084db094a12b424b883f03da24d453c82910e1a1b7c0a6807d11d210947d186db044507b641f84db0b3213fc0d084ad092e176c493810305221c3436f814d00fa0ecc0f68de3222208222edc3390b3313fc26d84a5095a125c41f85db1552251c07a85990ea2322a2edc83f09fe136c25686b7092e16643a884f1144916660d08df687f72a1c4a58ad915620fec07a8c6689ff070427f8a43107e070427f8a87068a136c256883f02061adc0d58dba89ff13fc50785bb0fc2136c329800f09fe14f441f84a5095a125c330865d0bb617742cc835b0c32187c2fc45dd8cce3dc40be8ff11b8e0d6e1ad88348bb7442c0148f8521723fc4112874508e208e45e9871689ff003c41f896c838314fc41f81c10a723e1426d84ad0cc219742dd8a1909fe12240808adb04720ccc41a8849034e23ac1bb85f503ae376227fc4db0cba286428784e9084a017a23cc6b7044510ce22a8ff4884f08f42ee8d1c884300645ae43d980e21bba1ddc8eb116d0d260818f4b0dae3792103ce971e12081c6cc42f18356069c4d541e7805a19143218349077603540f382f720363f1c834847b202a1954329853f14e20bc21ddc6470c8a006c015802d1f8a2de44df88088763384c06a4349869200b41d88b590a7a074436989b9038628521d8c53f14310d26492864314360d240d080028693438c3cc8c7713710cde3278e3121c90a36383874b051a176c71c4333938641c41c1837719a50a8e6658e8106f63a1a144cff31f36136a13ec3f7062230a2132c4d909ae38bc3e742098a7e0824105c003143108260d080fd0a7e007c29c8a15143235043cc87070e360a420e5c62d21c6182454741bb85b60fda063c0a707320e7c0058197018e15ec1f080ab178a171a063c0a109ce01ec2bd8d1b015607d40148ee6801701ec2bd800b0a0e031c80a839f073202ac050860c818f14fc16b81bb0016143407e853916aa031c03281e503961c7c1fb84d90f9d07962dd821118fd06ee07e853f037602841cc80a704f20b5c063884d03973b040e4c2a31a0906ee005850700f615ec0dd9015073e0e64055860c8377002c28680fd0a722d5429f81bb05a607241fb89d5152a29644208a8c839305242dc89bf18fe1cf43948916837703f429f801f0af6162c178827705ba19142ac89170b8d002e07e853f003e15ec00190070016316c050838d037612f4169884d076106ee2bd9007001603f429f801f01da079419a80030716) (ReplayFast.packedGroup 6 0x4274300816f017240cc26d85b918fe00f405680a7072e123c215802f0322148a053c5b91096029c63f403d8a7202e426d85b918fe2f5c425857b0e7a031c39e8c7f072e00f41a380b6817314fc003853909ce165c1b6909d0af613441db82db10ad02de27391030a1d029e273857b1aa20e642878219014d002e7d48860800f001c13b85bb001640c463f400ba04e09dc05384e70c8a15ec300800b0a4612ac3d94007a04e139c2bd901f0c8a001c2dd8c7f0016143c19283470642084c7ef400b8b7631fc0f29102800f006481384e70af6407c300800b0b76348c63f8213000e27e42cc80b68017139c2bd850f03ca348a003c5390a7e005c00c902709ce15ec80f8601000e0d0c08885bb1a4631fc10989f9046a298400540b789ce15ec1cc8c5b014e0794287402b802e00ac1f68522816b1354265807c8163388c3de82fa812f06ac0d389ac811f25444a58dbf120502361788bb2808b06ac022408183860032034cc7901763bbc1ba8f790cd63dea031cd1303b63c2202dcad51a25015613b857d05ba2fa43118c65038a157c2d3404787020e0c73f8f9d1d0901160d38870808312b4054403383a6188462840239b72374c0ee8c90801b011c764800d00663eec00d80231d8601047638653179a2f3c1d780451b01011e0208ec700463032019c0231d8600340208ec707ae04da011c00d06463eec2129017179a2f3c046802301c20baa011c00d07c63b3467090fd1d9202e476783bf0a2201540208ec700e6008c70b8171008e00cc75c824302e61f945188ec10cca0a4c17e404799c202e476780411d8e01cc75a87ef04920d7c62240339d9e00341f18ecd19c202e4288805500823b1c0398653006605cc760403381560c3440c81b50426085460b8234801b016c0198047179a2f3c85c85cb001a16cc7658dc50ca605f485c8ff105921ada02dc04700823b1c011910b15d6038c2678e511d9a125426c8477139a22c2019c04700823b1c0068dc500460514670803300b602345758e51099e13647668ec9139a05b423b80b90cd9016e7658047001a2f345e790b90b961acc69c84ba808f00346e28e17019601047638ec50792008c0238ec900b63b0c3fc80810379016e70b80471d923b1402d8d8119c20104763802309b2018c765405b9c2e011c7648bcd179e2c042a3404780823b1c1d483a31b023b0c0248489065e0514728804701723382023c3eb001a37140118ce1139a00cc03480970d31011657c9059120a2292020c04109b23b2402d8023008e3b0c6709085218602e402a80451b0201040588e1722162bac00b8e5100de02d40b6808e816b0f0c03d8653212608ec7b583e11d9e0f641218eb5177a3ae2058c041011a008c0238ec319c2421434c86c1087a023e2678ecc811b00346e280c90196091a040c43d087e1b2c3978b06808f011c6c08045808a136402040478092194c82c8119064a2f3c1a3897308e501060208ecd01623604765838b179a2f3c670808d01ae02dc7648eb90e062c8c762837b008e058c0b085c2808f10dc0068dc50046151c0548ec3082602042c7404187be00346e280b51ca203340588d811d96008c32980dd1d86010404590af028a006c67086a5032a0e6435c808f08da1af2020c00d1b8a03747618041016a3944066806f0162360432981ff020e006c0238f0119c239bc2a18055022a08ec0f88eb5030607ac37986890636016a083c0dd1d8612141ef800d1b8a02d472880cd0162360476580230ca62f345e79059028a1a9435c814302c6041c85a851b1e8611b409a816902d6385c76082b70235041e1708bcd0a5903760588d810ca62f3408c84811eb6175c1c640d799c202e404640b58ca602c46c080b520b2005c09e40b5816205446c040b1871602c476684d1008902c667080b1011b3b2c763800d1b8a33840198023011a057c764408d99c20234765800d1b8a00cc0118ec3070201a434c87250b1e016a046c08d0b8a31b2046c00d009e143404683451992021c5b684d9085d0236255834480b71c0c76240459d9202d40118ce1008a164435083a90e8e3b1c3818ec507860fc2022cec90a562732018c46d1f35003602280311d8602340068ec507ae3eec0068ec50062016c022832d16ca1b6a046c1671d9100360188ec300b63b2c022802306e6023420784ab085a03748868e170876118c3aa87250d82003467c81131d9a064c763408d811a3b241a8910d1c2e035c268866e81af011402d8ecb00623b0c1b9802308762c1c3958fb70eae044c2338e51015203642db408d821200c60188ec500b63b2c670837b00b602347648ce1008a151c6c080311d8a013476580230b221a6434f86c10eae04cc207810701ae036470b8e510876044a099c05b1d96008c231864e811b00c4762805b02b63b2a018cce1006243f47644031811a3604018832300b63b2c01183a91d8e01ec1ee832b06aa194c1e38ecf0b4a0dba046c653008a2caa02dc4d91d9202347618429011a3b0c0228653071a265c3698d80808b2f3c5e6805b1b02194c0228a6c80b7016c7618145029e3944327802302d204cc26884d91d9a3b2c3c986c320a23ffc23684771f363b1a099c0971d92338401186990752164476387031399025e0a1813280b7025c76583b300b5025e327809708763b141d787031d8d025e0a2802303ee))))) (q (q (q (ReplayFast.packedGroup 6 0x177c4bb867c8133129425f8051011233bc2464089881604f2028c4bf094a3a0c24881a30bca10241f08bef073500d624f8c1119661d0a019c5c5049500ae29f801e803b0a042bf40118672071a005cc6502a9001e00e853f05b60074005850d0022135c00384ad0a9a12943a290b51791007600884d70af61354265807d0b8e002c256854d09561434283853f000e39341868315020619fc1a4801d00561adc64b401d8956125c1138f4d131500460058539000e00740bc817b15de04a40288b49062200cc2bd8007003a04a4005817b02f22bbc0288ac9202a34fc30083ed027a408c5a483110a7e143429c803501320dbc053803b0112004413e84bb099e0af410d8de4814f05e45e484d904ca32145e58c9f1312089c6cb4099803a001c005817b02f22bbc0288ac90af604a480a8d3f16920c4428683f317910146323858b01a500d629f801d025215ec005850d202a00d426c85c7084a28641fb8809034900d6005801d202a14fc29c81290af6143401a84db0b8e1eb44748a18806b00740bc86010af6002c29f901502f62bbc286853900a20b2c069826514310076300857b003a0264005803500a2034c7d085b90b8a134426c850d0a7e0b8c00f815d10360b6c3ed867f0976097c7d7405187e6001c81d4035803a02640288034813314fc0058825134a219a028c007137e34c40288a89002100d630080d3020a0074017c3f502f9007629c853f005e007429f800b006a18042bd802f0b8e190c2d1822b020a026416d800b014714345e44099800e15ec70980fd09f60bd201ac00b0af600bc2e3850d0a7e001c30080350b42428481d89a501170b6c5e44035805e14e429f801c805f002c286853f0b762c8c0178b490442206401a867f003e2d1a01ac035001614342dd8b23005e2d241108819011619ec0c58bc88117022c005850d164600bc5a482210c75022e267800b000e143429c8b23005e2d2411085070a7e12fc3098a53003e017c13d878507f600aa01ac00b000e1434591802f16920884137903a805f1b5437083b30d5d002e29f800a8023135c26883f318023522005c00b21de00442e2800a8023004400580c3005e00d40be40698d2a1a5c0a38dd4806b002c30082c7002214e40038867003e0b840ae81530cfe19ec62a826f099e1e7425f85ed0f8e42d469c84bb1cbd00be2dd800a80230044282800b01860c34189806904ee05e42bd86010292198c19084d500820e3408086b7005637946f1838319210046005830d062601a4300857b185209dc0bc8539000e143c7c185f109d216ec01a8321073e1a1c008810308f1002e017808b0006002a045c0070af618041858311185201a42e380b503f62d22034c6010af630a41f984d703bd002e0178539000e00cc0058ca71e123a5c0ee8d128047160c103400b80160984636400b805e001c29c803300d225ec05a85b107ce05e41f2817b02922b2404583e918da073c00c802901fe442c0058023117208f44c34069814602942d8403382f600cc5cd85a30b421f0461780f68067190c2bd86010b8e0ef426b8cf4805f15ec01785c709a200cc00f82db0cfe1f6c12f8c6c806715ec017908302f900be0018539003a16842d1802f10461a42017c57b02fa0fd405e82db005e143c61b8bc8805f14e456d817d07ea0b6c003802f1522254446e80ef10ae3014011402f8a72007456d817d07ea0b6c05a809b1492168c2c084e3005e12c426784bf10ae283c1508a80805f0b6c35d86430c0211ac20f8341006631b200ec0070af6007c3dc817c800f029c00e802f1c9e18044fc84e7009e14fc05b801f0096001c29c859706da02642dc84d909a231fc4258719041212ec03486d717a90266053801d005e393c2bd84e70a7e001c29c818f213a171c04c846b05b612ec7d7402f814e001c0178fe4816f029c00e801b09ce001c2cb8601161e1654425839901fa1c644fc40a7803a14fc00c80070a72139c2bd850f01be0d0c25d8d52805f029c003801d0366139c2bd850f009208bc0f880030a7e08e43af84bd1782006c4cb80b70b72212c26c8b7d005d02de00e81b3000e15ec2738003178214fc2e3846b0381029e003801d0366139c2bd850f0092000c29f82390ebe12f400d8bc1132e18043228105002e04f4267802f89762f6a015c987124e01fc53c857b00562c8200ec02f003a14fc003853909ce15ec0538bdd003e2c6405b82090ac62f5c8818003130e249c03f81a711c102de017853f000e029c5ee801f0af6171c00e84e7213a02dc015834b017211ac03e40b9899e026410d84bb09fd02de322857b0642001c5ee84e7041e0c1c17c40a7803a139c0038597014d00be00e800709ce165c01780a787ea16e463f884b16de0822017c02f000e15ec2e3858117ba283c29f85391432072c3cb8f8d14363784508402f805e001c5ee84e7041e191430084a513f20d8c40b82f9041100be29f820a803b14fc00e8af1003a133c00e853f000e14e4273859706da42742bd802f0b2a16e400f809908d6029c001850f0912301420f80b71a921234575855905b6002e11784f70d2a3754005823d00ce2e9c446899c816f139c2bd850f0a7203b45eb9046814f14340dd402f800e15ec864801d89ce001c2cb909d0af600f405c802f20662dbc00e8c7e807b135c265807d0b8d00be00384e70b2e) (ReplayFast.packedGroup 6 0x112c4d282250e8a198430182e505f20d3c339808505ea005c81e8581013602b402c811d080a351c25b8c2d0cce0cd419382a7025201a461c891d123e1fa448d40599f760162056c603080e001c143851f05dd01660c682db0cce464c1fb404d8066197c32a86a305ba08943308603009a02b438a85b30bda17ec2028407022a136c0be85152216026c02c818d024a16ac10e41258b66101c88582dd0cbe1954351806505a204c407488dd11ae36fc445411585ba198408a40ad8066197c32a86a3000e1e2a026c65f0caa1a8c11840338cbe195435182dd044a1d14056803317e210ac5b884cf08e208bc59881fd00520b02019c65f0caa1a8c16e8125009a00cc054813308d228645a384690e8a089411781fd005a3eec0dd4133809a049432f86550d460b74112866102fa015c0618019049500ce02681250cbe195435182dd044a198426c8057003200ca026c65f0caa1a8c16e8661009a136408ac4d10d7503462e2822e809b0b7432f86550d4604943a28225015a42d40548603081e2a4c09486a708d20d9c28a817d0c36030c026822f1726045441a802106b60eec06887fc8253197c32a86a305ba04c40948a18826311a469085148253215c234842900d21d7a092c65f0caa1a8c16e86b0821301945ac8131109a06e42a040ad815a38a40618680819f001c0db40bb834e266a021c00701760974067804317521a3205dc00704ba18fc06780430ad602ec05490e50c16335c67488390e71033e12e85690592010c2258d7b066a042438a404385920494225804314a60cd459880eb019e2f1c4658a0e819f115c02e404389360494097812902661da431687990dfe3844021844b092e1e5c067877b026e115c4199073026904de37f8e1100861dec83a87d9026b0a0c1d5813e82672b1422b88d08253126c52a4125800e30c208ac83501ca0d6c23087550e4a33e43d240218232049408a81230041048671581211a05046653f8bfb03ba076c6d94115824a342a089c527045a3722088c25704a904360eb8cd0820f20c41fb4101867a110a078c56f067e140c3b8870f051617542d640ed8afa06da02ec88f012217fc0768007112e0cec02e8497093e128c24d889110a222542eb8b5710ca03ac73c405d911e001c44b833b00ba227c31e80910ada0372076c89b020e017444f8091067635ec533849f0946126c3b3889110a222547c6877908061104086405d8122186c3e58007112e223c076889108d2224c29e88990cea03c40d5805d020206da076c0910c36223c0038897002e225424c853d113203b4449410d8a7a2262048c007112e024444d889d0ad241ba048c897022219142ba80910c4a04340ba40918aea191444b80910f321bfc44c87cd10ca0436449889d04d6043435188908223224c44e82af04d61914086856f1122180c0418105113237f443240918122227c871889c821303ac1e040918122041e00388968123227444980910c16005c69a88950c5a41cc3cc88651a5a214424e8e028123224c3058891059218bc3cc874b012103f626f887b0356300a02bc0570869037607e80dd0aea21d4270856709f206ac27e876f0e9e041c436888f133e21ac23482450a7a0cb41b5410781fa223c0d584f9036e21b429e810710e5037644780fd01ba14f443981ab10da13e40db853d0bfe041c8268669001e171c36387b2820f0d5c02e86371d19017630a835706663a9466985c50702039402e81bf0ece1dcc3c340dd895a12ac252833b0a6a21ac43780dd0e9a1db43a1853d10e500f626a803c81fb17fc27c80fd095611a40808105061217cc2168e5308f606ac3634101895613e4234853d0bfe15f44478c61075a1a6c2f685f30bee17ec202863906c60b440d581010b8a16e40cb855d020e1c543c58057221a1afc00c822f0dce3f1c166410789f2021c3c18547045e08940fe41018bfe0ccc3c1818481fb17fc07e810509f2223c19d83450da903fe23d836a81fb223c4488851067a128407a80b681b71bfc0d585d8809b013408e80ff1ca6141406d40f788d212ac2f9864716ca0e4c14486bf01a503c6234861b174603c46328b9c81db113418c40d78bca035a071c6d10e21033624d80cc81c315cc62e40df802e280206ec49909e1033e2b480ce81af17cc39640cd8ad60ee2064c575033d031e322864703ce0ed205ec53f142502ee0d083368173257c66640b78ade1eba053ca53190627ba04cc1a1015102260d582690536078a028c33b0ade06ac736887a802f1cc400b84750b2a005c3e984bf16a613ea00bc017097e014430d819a80a3005c2aa8065097e12943238a490112029c32580990bda177c2468e8316aa1bb417a80ab04be05f402882d502a6003435485171dc23cdc6c883b31e5d029e0448017108d026600b855500ca12fc25286470c9617b42ef848d1d062d545bd8b770dda1a1417a80ab05aa05f402881050a02080c4ce4089802e15543e984bf094a19f433f85ed0b42168c2468e830d2233ba028c1510a3100ee77089ee802f1f4c25f801712ee05ec4b88f6a802f130c05080ab002e12fc5f584a502f200ec1ea83e109d6136c33f85ed0efe0c2c1868029055a0fb46364017897e129432382dd06ca01440bc8089091a02641ca83e1027a19fc0148017065e0c347e387c3045d026625284bf02f21f4c16e80990a5a)) (q (ReplayFast.packedGroup 6 0x1c1c027864500d601bc03980710fda02441458dad04fe1fdc5c48807101e139c0018bc103622db42fe8623104e11fc405850d014d024601681a1000606ac40740718df6026a036c02d100a2d9c01686290121013e40e806d005a14cc3be879b009d01b6039807100da1e643bd8093102a2074271856b0aa1024e29c880e80db00b4027c0430c6100b6016880b009e201c037807307fe01b40a5402d805a005c413402d8c7a208401687e3000e203c400853d06c22052027c7e3005b2084256804f0b6a2cec039806d00e2191c3f88093166a00b45a14093a0aa1fc2027c06d00e2013c3f890ad0f21013e02780930fda12b4400809b0dfa1dac76d853d101e1d0c40a409b80da01c42728007101d024e3e48093100e115440040938a7a2004403806f00da205437583571b3a0564733404f88d220143e487ed000e01b403880f309ba203a016ccc1201d00a600a86e4804309dc2be81e880370ccc1dd81d703b220d437c80e48033013c2868092800b001400c84ab00523fc45a685ff0036136c08483110d51006e0bc8005003212ac0148ff1169a0c2c18a8311018e2a0c00d853b0aee1e741c38021005a0d6a010c6c903a602ac64684c4803700642558ff1000a0c540bc8029169a17fc1d68405080608b400d8803036e13141ad80ab0a7a074a00dc30b018e0d8a00cc1791fe242e429e810300523fc400c87030f3a0db404d901706d6413426d80a10036125c82c8021017e223c48081c3109e088a05fc103047d008608181ef0041006608180291fe200640f78caf0043008401f8a7511da274a01fc06708aa3272010ccaf03de223c44388c105020ce42268bf8803301740148005007e04642ff83111f4200b40028103007e0c5400c80291fe200847c780e3084e14d4619800701cd006600283eb020600a47f888250182151c82c801903a20084447841506ae02b40e1838510fd00fe002810300523fc401f80bf00be086c18a854d0196073205fcef1071a074405f81ed06b500fe002810300523fc401f8ef103a203b4447835703da0c5407240ed800a07b4010403f800a040c0148ff101da00fc02f8021062a1e147c780e3084e03da01fc005020600a47f886d100be00fc35a8315139e114408a40f792fe23b44ab40ed80be223a01fc03f03de070c0878e191ace0ecc70e40e7a04a03dc073810f01da10dc6d540e783560c7c0229025088e039a08cc6e30d8a10ec36c4115911e086c4be8c9c82131bc437184390d8903de0d381ab052a0112076c1b71b5e37040879024805314f40144021862a0082065c11903a2074c0718019189500fe42780ef01e623e2016c50b01d900a602e8a0f021205e47f8806701ee04540e180eb141e00147f885ff0616047437b81d10da2074c3e3809b005200b40bf80ab023630fc3848cb1062218d46b9840d1506048c6978cb702421d8466c8353019601c4100803f0d1e1e52091c0eb02461aac6858ca3040215f44b2411d99d6048c85c8ca4822b03bc47d40f7941e019c0bc80f70206327422d8a1c81ef04247f8811501ee256c0d38291000e1c2c72389e681ef12ac7f8818913d60474148870b0eda384407b411d89563fc40d580f793ce03dc56441159fe2001425581090616045406380e8822b0a0450780670386386c00380ba8213283c7f889e90a7e01445654021804220d206cc4ed0a4e3e8c2ae40bb835602ea011c53f0689001600281ab0a7e036401186390bd217b40bc8b650102040c0db8db8800b14fc50980d9000a008c31c85e90bda21140bc8b650102040c084904d192d036629f80d91426211480b80050c7217a40408109836e04244648e6b133504260db83571a2a011474640e985ba42a206cc00509be0cd40118138815b22ac532838106f63b4a04dc36b06da00b40ea40058c7217b400284ab02f214fc1d640058c7217a400280818bfe0d8c2be8277007900160bc8103004621147f890b9039a03a4002885d00fe21ca011c081004621140bc81ee8103008c04d863901d617b44228ff1086214fc7cf811b01d222d402888d28047026c31c80eb0bda21147f880ad01b205147d386d701b20514011809b108a3fc404082590dee0f4436881d10f8e028c00c802901f20b743df829721d6160c103896281b3008c31c80eb0bda21147f880d90212045412c86f707a207443e380a3003200a407c854505ba1efc14b842f11ce24cc2c18202822b020404d4109813621147f882df0146020206cc1790046026c31c80eb0bda21147d38ff1126e02b621781c30cc20034051c3d10f8e0c5a011cfa7081e008c0bc86d6804705e4207809b0c7217a44228ff10bfe03d407981c3001a096437b83d10da207443e38019005203e42a28317052e3ef43df885f004614d204dc0eb0c7217b41c98ff1014605e404d88f8814714fc7f880f3068a220429f8ff101ea028c0bc88f6814703d4051817911f9028e226833d1e69026e7f880ef01ea21fa042ccb71a8610fc69740598ba63eea026caf3090d00ee32f86550d460b743a2804d099e0164201877f0856156c06c803a80b3016416e865f0caa1a8c0268469006613644d28745216a021435380a305ba1d143538fbb0a82133c26c82210cbe0b742e385290f863b9c08440858cbe00cc32a86a3023a351c23d405985ba197c32a86a3009a11a401984cf09b2) (q (ReplayFast.packedGroup 6 0x1d94178811f011502f601c86010c06171405e83450ff502f62e280390c02180c1bc82e8811b18040ff81b703fe02342e280bd0c0217fc2dd85410bc6177c5748af505e2033c29b8253054a3e92067cb170e061ec458983a3161102f601c86010c06029c5a2837f167d029e30085ff0a82029c5df80bd0a5e07645ef40bd8072180430184c8814f00e42ff860306f20dfc1c180a708d6315a053c5ff0c06432a046cb8103fe029c1288bc5011a00e45d98c2b08b24222053c6010c060d1406785e30cae038c06887030ac618042ff8603150e010c0ff89a9003a0a9405e80c10f320a6c20b8b1f034e029a071c03906e617fc30180e3040a11ac5e140e38bfe180c2358bfe81a32ee41028bf6819f2edc1028bf4811b18042ff81b7011902f62ff82d30c02180c0db8bb305e203ec812801d1e76025c1738c18816718dc0a44039816600e450a40b38a7a033a01cc0cf0a7e284c5a080d1016600e424d8a10807302f424b8039019e191c54182e1190102ce05980bd800e199a059c0b301a2262414980bc8167034406780b3079e275a068c0d10c9a033c29f8a1312c22da40d587670ee23e343bc870f05221c6c06784970c9a17fc59d85d70c8e285c508846f1b3d034605980bd819e14fc50987cd0ee21c3c0d481ff092e00e414881b713720e744fd82cf176a2a0c16f871a8167033c05e864d01f900e632f865d0ca2033c068803909f22d4201cc0390ace2ce201cc49f016613e40db8039019e15d450684690a7a17042df8a0f07de12c43ce836906b606fc0718a5715162612071c0b11429028e31b8e8a8073033c29e80cf000a00e432e865101d214fc0db86370cbe028c2e08c6c807300e4059c65f019e194432e90a8807315d406782cf0c3e19442ff853d0a7e17042df81b7142603e40d582ed205a3a4463680b316220aec0438e0f1d160e8c7478a5f06623a3401c8e9481a33b6c50940cf9432001c39d40538a7e2a6200ec053003a03440608799019e319400e8879000e0b8416c869081a321e400b8021020e16542a485750cf213cc3768000819f005c067875d101a1fcc3c040cf98ca007443c869100a702a40678053074203043cc8017183a0d343c0808f8152068406087990e0e0342029c017003a041c2a48879167a165433c85ab056a027c5b7401d803a03dc00b86230c42001c0298459089e284451686410932023c457844f1336279c2b98ef8811f007407b8053089e001c04785df130609ac5154053800e007404786230bbe014c4c1826b015206840714053800e007400b862300a603d40768cff12b903d63118017003a014c2b780ec80a7001c00e80f70c0a127c77d801701ea3164029853081eb06bc69d8d2681db3b8c67f831c803b001c30d80171e46188404785750bd616542ae8b550c46163437b80ed149203dc3338a87068a0d5c7698c431ece144c01a801c81db186c00b8ac70c42292431189ed01da2b3a00ec9f5003a2b3a047c10b0c36188c0838007011e27d40d58108811f190c2ef81050c36188c08380170c42292400380f515ba2b1c07b86170e0a2d84047410b8c36188c08386211492001c07a801715ba2b1c1788b2d0213186c3118107002e3c8c07b89ed074e0172083c02100c903de00380170c36188c31080f714922b1c4f080ed156103de00b86230c0a177c0108065020e18bc3cc879b0e0e04244ed8aa31b5a03dc46241098c46008430281070c5e1e6403286210bbe09ac25685d70cce322414d80131321041e311802100ca177c083826b095a175c839898a820f188c0108065002e177c66289db1546190484a8ef901ef068464480410bae02a207ac4df09c62b82076cb370c9203f2010c0070041039e33e83e70cf500860bc802080ab0f2c04c804301c500860b280550eb21f042cd8c170b5e188400b80a9061e0a9482582dd0afa09dc7268c7d0041038e67f89c081a30bfc14840cb801e171a063c60b0891030606080070c5a182c871813b15a1030631880b98c4621e402185950aea2cf42a4847d15e6420a053c64d09de001c65c409b866e17242ea90b28007000c0854079800e1502037c4c10001011e2b88298801713e400581b70a7a06ac023806f00163dbc39b8a11106202e439b86370665011e00581ab008e284403c84f9036e14f403788310136029c22a80670112298a053c8a7118e09a41ab8e808137284429e800b0356011c03c883109f206dc037882d014e026c75240a7801613e40db81ab105a284429e804700f220c403786371d1a026e1ab826914c501e6005807910de18dc00581ab09f206dc78f8a1080f3002c45181ab09f206dc508886f00ce3362023c53d00de002c50884f914d6268c0d781b7011209a473e8637105a011c151406f800a002c0bd84cf00dd00ce31b83f68017002c0538a1109f214f406f8643106218dc02f841b0f0600cc6114075833a3c0c0fe400b814e13e404d82d1001616e46e4400b801601e403a8be501a1029e7d380a7017f16e42668dc8814f348450884f9068a14f4083409b8c6e0012049c0051739024631b8d2e80e711a40024071800a3c52037cc6f174a2e1a02ac11f00aa06da035c90d00d6287a036c62d0f3224348528a3880d703d4148812f1ff1013e0e188f503560a7a016c0f30519000e01680030f3218b43058806800700b403686030eb6) (ReplayFast.packedGroup 6 0x547d380050c360b44632853d10f220c401388e90b8a0fd47f48f6b004a419c056401595fa000600a8dc909a2000200ac5b90003005400080330a7620c200ac001002a00640134015817e0054418853b00020054019c831049a022a00ac469007214fc1a280328003000413c80010c3600542e2853f0a7a21e43898cc90cea009e02f8038802b000400b861b08d2005425684c709a619f443c865d0cc20c14088861b0c86301c05e802700ea08da013c039071a00ca00ac0150c36039c037830705c21d1200ac03908d2013400a80271f760d1c01984cd0b7a3722026c61b009901be321857d0041000629280e901c6186c117800100de183c23489b5002e190c03ac72700e901be00b806e80030fd42be809f01d20004071822f0026035c01c86eb00bd027e234809f01d208bc00b861b0c86037c03a40d78072093400b861b0c86017c29380d90a4214bc7f480d70bce007a074c0e901db00e4234861b0a7e0d1429e867509b200ca074c643014e03a2056c0ad106a03943a4824106e60432074c0050d61038e32e8c4c800308bc06884c10996005c30d8001013e190c06f81fd00ea021c01d836481a301f46e44037806e260a03ac03700e9033e01b82b2819700dc2eb40c7806e3f5a061c037046502f601b878c817300dc61440af806e2bda053c0370209026601b82b8812300dc0b74083806e2e12036c037028101ae01b8fbc80ab00dc354404f806e0c9a020c0371f41008601b8662803f00dc2fe4013806e4282008c13b0017002c50189c1043e004c00882751a5a25a2009ca451382004c4b482e705022b9a009c01304ea2702009c01100161612008c00b007231cc00e80130022221461d86931151004600e80110f461c8400f89fd0606276a00fc01d00221e6424f802c802700744fb88d908ba2aca008c9c90f6d002e152817900aa00dc16e83cb004200e42bc82710a5a30a4020800303420044303800b1dee24ba005c03705ba14b402081a104e20f2c01c800b212a276a008c94d1566002e22c80108007000c29f800b002629a4009800b114e00e4033801f1396000c027853d14d5002e0bc800a806b0fdc01c401f800614fc001801f146a00d42e68a1e806b01ac01c8035145101ae001853d146d0166697805186d6405c692401f802600e44538067003e29ac001805108d2298c22a83571a5e1e7482683ee80a3000c0098039114e27f422d806c803f14f4001401380b2004c85d829b0e39004e009801f00ba26840db803900ce06ac00188a3019e3364234898c803f017401c800300160b8425690a9029218dc37184551451004e29f8003806e002c51d801f147a284400e80071a5a004c035860900a2210c4f889a1018231943cc879f0f2e1c1c3bb875306022b5c27180b916a613044678ac109623dac1ab841108660d7420080af0a3a11140638587030e0a2c0d6800280d7002c00f8a3d147600746968059010641cc4d1401380b2004c005801f147a28ec00e8d2d010639a484a40138016007c51e8a3b003a34b4508800700b206040094059800e28d200fc00b0cca014400f8a3480a304ec51d403f867600e2005c00b00b900a619e8038801700e40058a3b121a03bc097845f0132337a005c06b001624e422a80510a7a1ccc4a183571e72019c048400b8a7e014401480bd00d612ac3a280ef0d761314005803f158100a605380cb0c3e02f403584ab0052108488680d1147a002c6328879000e14f47b58ac100b21e2c0e780c306b5034603580bd0956443405380510cca14fc3c5806719b21d140d58059098a021456040cb80d6014416880671a1d029e22a80bd00d612ac07780670a7a28b434d80a700ae012c29f8ac1035620dc1b98cd2814f03bc19a8837014d02f608180ef00d614fc0338c9d0a7a116c5518aa500162aac1b0406d819e14fc534406b80a211a408181170c6e1d1426c8c9117762a4c6ea405180d6014451d8021147a001c4b38e99146901ae0288a3b015206840108a3d0c0e01b4138806a80a3014401c800508d20b3c02e810300ce045c6484051800e0144135827513e1014600380bd15b202f44f98051142102f600284690072112c05e89e512722a5c140853f19260cf456040bd800a112c05e80cb10b2220c140853f051e233c0d780dc819702f400280390896032c29f89f1019f06ac08040cb8a7e032a05ec00508d200e4225892d13b222f415880bc819703cc1fc8cbf11da1c345ec874f083102f65fe810f0e1a1b3c09540a78a7e2b02046c37d007100de06880a71636023401b8b0d00722e345848371099a2c5a01bc08d006e195c26680ca814f029c0468037019e02f42668c12817b029c05e80cf806e195c06540bd811a029c26680e2814f00e404686010c060d1405e80a706fe0dd42668c52814f00e43008603068a02f404684cd019d02363008603014e00e45c0808d068a02f6133838106f63102046c08d1702029c05e80d101c7204c0ed8be2811b2e0401c80370c02180c60983450119029e2ff8603014e03462ff8603097502f605e80370cae171c2ff8603001e029c01c85ff0c0611ac1d240cf9882311c1bc8b08817b196422584da811b00dc57f83811811022e23d8fba806f022c04686010bfe180c01b81b715ea0bc44c580a788d62c6a045c5c5017a1c0c30085ff0c0600dc0db80a7068a)))) (q (q (ReplayFast.packedGroup 6 0x31c561409b813600a405040d9804601cc7574005800a07ca065c00504b5002e06e800a8167184400540ad8bc2002a054cb3b001502961f7800a81470da400540a1800a17ba04ec005136100260028008813700144dd40939f4e002a036c00500d9023e31a800a811718cc00540838c3e002a03fc61d001501ee00289fc80ef00140be40738c6e002a038c639001501be0028a0480c3001417b402f8956004403d80de8047008c7a38061005e3cda030cd0d003a008c7a380bf202e3cca017c0c71a19008e005853f00463ccc0348061005d008e005802300d311a4005406180ce3432028c4ab00a1015e46d80951459014e0028745010100ee00282d08003002c29f806100a628843568005001600042d489fd0076002c0d5805701b9018620a800700a603bc65a81ab00af02540338fe70521014e251805700a5017e06b80e480a7014c005405780160004550863d117606ac077856f1b4100ee7228f12800b002c00286370076015c0bc8103003a01846488de300be405c8268ddd0182378a032c029016d018600584d90009017e64880cd1bbd015e039800a805b03cc016812c809b14ec005404b9a0a3cb406380bf1e4e405c7924049801614f41b6403d9d4e3ac40638cda803b14f40054017802e195400e800b095601cc00084690a7a14fc1d680871f3e17b42fd8b6d0106024c024910b0dce08747c9817c803b002c32f84ab08d210d402b8b650cb6009c210910d0d7e012c2f685f70022036429e80930b721714373855d045e3f1c10e4017801614fc00584690956308c2f983ac8017001c005401380ee01a2005c05f003a00f4005801301c638443b5804d15a6005c03583cc80bf00f400984ab0196017a01ec05d00ca00f4005806701110136007809b009900f601e807080bf003c04d8017009b1b74005403d807a00ec00380ad009a0a44003800b0e161db401f8502809b004c030807e80570044026401380be00ac007801300de022c256809d011e019204ec0070c7a002c06580a7003a01ac270849917cd023e003863d001606bc24f8fb28057017c045802b067e002a045c00f0136005c009808b0f1e001c7ed800b03560a4203fc57300c900e601c8d07019a3cba01cc0390182342203dce53085901e604f8d0880d301ec0014043814202942454025893e02e4012841c805f00bc1fe403b808601a40bc803b000e022c002809d036e30d40458345007e028a021c1790076022c0598004807705e4039805d007600f400380ad036e019c666403b80e601e40038073007a06dc05682d7001600fc054808f0c4a010c281876f0ee21cfc380817500e6001c005803f007a023c0e6801d007601fc070820d0a9635fa021c0730b3e16740bd80431ed500ee039803a81cf19147d58788809b01d402640e38356002a06fc01100ea10ba06cc3d512e900e61b8803881af0ddc01c40d186ea00e2066c3790071031e1bd803881830dfc01c40bf870200e2033c067007102e622d8038816b0dcc01c409f870600e204ac455007102461ab8038810311b426240038926000a03ec4a9000501d6253800280d7191c0014069810200f2015c00f005500be27c83d2802f128c01d400f802e000c00080070016003c2c0859b0b2a02e400e838f0a9e1df43b587430071003e00b8001000e003c04a801c801f003c000802f0a86005c41e887900060004003800b00720cec1c781b7015a3a745768a930ede3a8439f80cd06f23352007c00100d2003c33d4069800200be31080788027001c2b7800a801f003c139803d208601b2007c00f007a0b6a007c03d0292029c017857d007a052405380070dea171c00b82630b4219dc05a903d08e201f400980750072003c1fb82c500d100f60308277000e15f404f8345007a1b54035406180c20b7413b857d0956308c0488fc90761002e0058a428173002c52440ad80160bc2054c00b0b9d027e0058a868137002c27a408f80161d8a045c00b0d6d01d6005875e80e3002c504406f80162942032c00b12dd017e0058a248087002c411403b8016245200ec00b1499004620180028017002c31480788017002c29c80108017189400581750a72002c3228579157e164c2ab80a7003a02a423d8211032e171a00ec0a701720864054400b800e01bc00e803b0016010c09d8ad10c1618ac3cc894d214a2b8a005c00b02762902005c13b001615f401d801d0276105c03880a900ca068411087c308f6017c69f84030ce1019687187990276019465a808f172101c62be80b9007602a40d0803b00bf04ec4a0805f0135019609d90a5127500ee09d806501821e6c038800300762312038c647014e01be02182a5027625a44d38a0280cb05e4032405f827600ee2b58a40803b001c00e803b1a5a041c060879b002e000c4d488c48077001c00e8643015206dc01d8c22809b123400140338856000a012c3390071006e2268038803300e40d5833b0032334401c81ab0ade0cec281876f0e6a0fac00c838908961dc4387876b09f20d1414880eb1662231400140198072019c02e400181da000200ac505003d000603880190002405c1918112800314fc00a8fe9170e132c00c801b02ee3fa400280010c860b8c063401b99921a7200ac0251b923e9c15582f30032005400080390a7e00cc40c801a806733240aa40258cee16e406840198072) (ReplayFast.packedGroup 5 0x2042d980cb07ce0f7c2fb821d037e2f5c2b2803915ca010c46f403980d200e402b88db00ce21f201cc6150122138c28e87750eb61742018c023004e00745168069107e003405180810b66032c1f383df0bee08740df8bd70aca28cc0588a2e804712c4052400d803a014400f800c802f009c002c5110b02008c00b8049000e15d40db80c9000a0114018804b19a606fc04880b503c21ba406d88c8806306dc3228039007602fc04f80c71d3603742e280e500822f5c0278561006200bc1a240058a22008c00b80490192001c0db803b012a02ec0028127017e031c6de8e9b003e3f2a002c0170046012400380950176160428880c9036e15d402580051b9e333c2e3866b09a2336a024c017004600ec2888049000e15d402281b719b2014c0648ea480a700ec28885810a2e024406680d11cea036474f8bd71b9e1ed47438d7d10d9012600b803b000e06dc0338cd9007f069c82f4017804615e402e803b0a22005c01f804380ce012201fc36d07b6010a00bc017000e28aa00bc581004615e432285110c7a00fc2ae868316aa16b450e83cd002d01360008908807f17dc31e803f007616b450e84ab085e03ac41b40498122025469740238076160c2888049095601745178067012a008a025ccc70a2e334a024c0070c7a012446a85ad118501260038a411446137c01480f302710016155800480830aa4002403b80e6001201cc083004d007e003801e80431424010403580a6029200fc423095639841d6815d029e000c00f84d101ce16fc020401f884612ac1d6815d1ca60ca473086bf010e007400f80d3006a1704010401f800a023c0cc8b1101aa007a01ac08706b2017a013c03b0009008e0488058801b00140398026800b003c0038005016600341a28034801b00740a4836d06d60f6c0068099004500d602484d90069003600e8149001a0db2011c0050106032c05782c2801b001405580cb0159002603e80a8800b012426c8023001a00740078061202e002468480051a090026007806100ce03340048f26801b01240118039001e01840a480690116033c05e836b01560134297806d001a072404d800900ce341a024c04900961714011404b803a01e2024c04900fe01c2024c093009201c40418061013a012a024c05b00c602ac003804900e2020c0e886d1010e0284313406380b6074c041807080b70234636805b000e03fa02dc00d00c6016c28b8c68811b16e40118079811a035c80b80791e710236060808d013e341a060cf350182343a06bc0d7019a343a050c0a11a1202fc79740a1816a031c683405f8142017c41a40e1800224c206eceaf018e3a8a050c14d01ca)) (q (ReplayFast.packedGroup 4 0x234a006c00300262882002c01d00de0006002800700020044006890f0006029c01d86e301722882002c007001e0004008800d10b6236401b88d507220022000c003000e0514000800d000a02e400d88c8800b01740018145000a0002009c0b9000b019c0024011800e004402e80f3002200fc148870d0e9e0092008c00d0006001c510400d801a004c001800d009a15bc008863d053a005624d80088027000c03d839d12c500460068003001e289a006c1ab01e100260358008800b12840164003801e003401d84ab000610b421790fd003d000e00680c500ee17cc05385f3004e020c00685fb0186028c00184d1003a00ec25580070b7201540db815d002628b405d8015000a004200accdd1d52031c7594013800e004c0228097012a12d47258be10109004e00381b7007a12d4008c0191489000e013800d00d601d4008803b002e037c00980030906055c02a401380ea004401d8bf3085a004c0358083064a0a1400a802e802f01d4008803b17e610b406f806b006600ac6618157064a0084017400d802e00ec00680de802f008c0188027006a12bc00e803b001a014421780a50bee101c885808101960f9c1ef821d17ae159400b8a4700ba019c04a887c802f024400b8f7b1eee027c69940238062008c013801d00d220fc00680510146) (q (ReplayFast.packedGroup 2 0x22400b80150e45002600780010032002446d81ab0c7a002c24f804680130064014800d01e6006c00480011cf225aa00dc0f3003212640324019800228fa001c0031181005e00189908027000c556401180062ae2006c003001a000400e80e1195e114c0f780b6801b0004006801d12910036000800d003a) (ReplayFast.packedGroup 0 0x3801d0002002400180050002002400780110c7a004c00681ab00ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33137 : (runProg 6 (evenMask 217) (s33137,get4 s33137 0) p33137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h68 h76 h79 h80 h84 h90 h93 h100 h102 h107 h112 h116 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s33137 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4375 u29 29) u93 93) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1077,(R (R Z5513 u29 29) u93 93),Z1077,Z1077⟩,⟨(R u57 Z2097 57),Z6484,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7163,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z268,(R (R Z4804 u76 76) u107 107),Z268,Z268⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5685 u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2323,(R Z6725 u68 68),Z2323,Z2323⟩,⟨Z3263,Z7515,Z3263,Z3263⟩⟩,⟨⟨(R Z488 u76 76),Z4962,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5988 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u58 58),(R Z6834 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3534,(R Z7689 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5249 u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,Z6206,Z1833,Z1833⟩,⟨Z2825,(R Z6961 u28 28),Z2825,Z2825⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4415 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,(R (R Z5545 u29 29) u93 93),Z1113,Z1113⟩,⟨Z2166,(R Z6544 u28 28),Z2166,Z2166⟩,⟨(R u121 Z3055 121),Z7227,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4826 u76 76) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R Z5760 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2367 62),(R Z6747 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,Z7546,Z3359,Z3359⟩⟩,⟨⟨Z548,(R Z4992 u100 100),Z548,Z548⟩,⟨(R u1 Z1672 1),(R Z6020 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2642 116),(R Z6857 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3619,Z7723,Z3619,Z3619⟩⟩,⟨⟨Z864,Z5286,Z864,Z864⟩,⟨Z1923,Z6268,Z1923,Z1923⟩,⟨(R u120 Z2859 120),Z7026,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4619 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R Z5573 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2208,Z6602,Z2208,Z2208⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7273,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4863 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,(R Z5790 u107 107),Z1387,Z1387⟩,⟨(R u112 Z2435 112),(R Z6773 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3422,(R Z7588 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z650 u93 93),Z5030,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1746,Z6076,Z1746,Z1746⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6877 u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3679,(R Z7755 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5425 u29 29) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1981 7),Z6384,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7091,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z3918 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),Z5615,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2263 u48 48),Z6656,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u126 Z3209 126),Z7364,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4903 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),Z5858,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z7618,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5223 u29 29) u93 93) u100 100),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1788,Z6146,Z1788,Z1788⟩,⟨Z2769,Z6898,Z2769,Z2769⟩,⟨Z3756,Z7798,Z3756,Z3756⟩⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5471,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z6432,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),(R Z7131 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4390 u29 29) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1098 u30 30),(R (R Z5519 u29 29) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),Z6502,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7202,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4809 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5697 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2336,(R Z6734 u68 68),Z2336,Z2336⟩,⟨Z3321,(R Z7522 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4969 u29 29) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1637,(R Z5998 u68 68),Z1637,Z1637⟩,⟨(R u116 Z2598 116),(R (R Z6841 u28 28) u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3566,(R Z7696 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z827 1),(R Z5257 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1844 u52 52),Z6214,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2839,Z6986,Z2839,Z2839⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4420 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R (R Z5551 u29 29) u93 93) u107 107),Z1118,Z1118⟩,⟨Z2177,(R Z6552 u28 28),Z2177,Z2177⟩,⟨Z3071,Z7242,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4832 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,Z5766,Z1369,Z1369⟩,⟨(R u126 Z2384 126),(R Z6753 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,Z7551,Z3378,Z3378⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z5001 u100 100),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u65 Z1695 65),Z6032,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2646 116),(R Z6862 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3645,(R Z7735 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z877 20),Z5299,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u38 Z1928 38),Z6280,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2865,Z7044,Z2865,Z2865⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R (R Z5579 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2214,Z6614,Z2214,Z2214⟩,⟨(R u62 Z3181 62),Z7283,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,(R (R Z4870 u76 76) u107 107),Z387,Z387⟩,⟨Z1391,(R Z5795 u107 107),Z1391,Z1391⟩,⟨(R u112 Z2482 112),(R Z6794 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3428,(R Z7592 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z661,Z5042,Z661,Z661⟩,⟨(R (R Z1761 u100 100) u102 102),Z6092,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2732,Z6885,Z2732,Z2732⟩,⟨Z3707,(R Z7760 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z958,(R (R Z5430 u29 29) u93 93),Z958,Z958⟩,⟨(R u7 Z1990 7),Z6404,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),Z7101,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z4772 u76 76) u100 100),Z163,Z163⟩,⟨(R u20 Z1193 20),Z5626,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u112 Z2280 112),Z6672,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3230,Z7383,Z3230,Z3230⟩⟩,⟨⟨Z436,(R Z4928 u107 107),Z436,Z436⟩,⟨(R Z1574 u29 29),(R Z5954 u68 68),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2541 121),(R Z6813 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3509,Z7623,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5229 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1814 u100 100),Z6168,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2777 62),Z6905,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3776,Z7808,Z3776,Z3776⟩⟩,⟨⟨(R Z1044 u29 29),(R Z5476 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2024,Z6446,Z2024,Z2024⟩,⟨(R u121 Z2954 121),Z7141,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4400 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R (R (R Z5524 u29 29) u93 93) u100 100),Z1103,Z1103⟩,⟨Z2149,Z6516,Z2149,Z2149⟩,⟨(R u57 Z3030 57),Z7209,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5703 u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2345,(R (R Z6738 u28 28) u68 68),Z2345,Z2345⟩,⟨Z3326,(R Z7526 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z514,(R (R Z4974 u29 29) u93 93),Z514,Z514⟩,⟨(R u80 Z1644 80),(R Z6004 u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2613,(R (R Z6845 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3572,Z7708,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),Z5272,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z6240,Z1888,Z1888⟩,⟨Z2851,(R Z6994 u28 28),Z2851,Z2851⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R (R (R Z5557 u29 29) u93 93) u107 107),Z1124,Z1124⟩,⟨Z2186,(R Z6566 u28 28),Z2186,Z2186⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7252 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4841 u76 76) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,Z5777,Z1375,Z1375⟩,⟨Z2401,(R Z6757 u68 68),Z2401,Z2401⟩,⟨Z3385,Z7561,Z3385,Z3385⟩⟩,⟨⟨Z606,Z5016,Z606,Z606⟩,⟨(R u65 Z1703 65),Z6048,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,(R Z6866 u68 68),Z2651,Z2651⟩,⟨Z3653,(R Z7742 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z897,Z5308,Z897,Z897⟩,⟨(R u38 Z1933 38),Z6356,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2877,Z7062,Z2877,Z2877⟩,Z3877⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4737 u29 29) u76 76) u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1158 71),(R (R Z5586 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2246,Z6632,Z2246,Z2246⟩,⟨(R u126 Z3197 126),(R Z7322 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4879 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5806 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u112 (R u80 Z2489 80) 112),(R Z6798 u68 68),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3439,Z7599,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z680 80),Z5052,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1765,Z6116,Z1765,Z1765⟩,⟨Z2744,Z6890,Z2744,Z2744⟩,⟨Z3715,Z7769,Z3715,Z3715⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5445 u100 100) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),Z6416,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),Z7114,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4778 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,Z5652,Z1210,Z1210⟩,⟨Z2299,Z6708,Z2299,Z2299⟩,⟨Z3254,Z7494,Z3254,Z3254⟩⟩,⟨⟨Z453,Z4933,Z453,Z453⟩,⟨Z1588,(R Z5964 u68 68),Z1588,Z1588⟩,⟨(R u121 Z2548 121),(R Z6821 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,(R Z7646 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5234 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,Z6184,Z1819,Z1819⟩,⟨(R u62 Z2790 62),Z6912,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3783,Z7822,Z3783,Z3783⟩⟩,⟨⟨Z1053,Z5482,Z1053,Z1053⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6456 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2958 121),Z7148,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4405 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,(R (R (R Z5530 u29 29) u93 93) u100 100),Z1107,Z1107⟩,⟨(R Z2160 u58 58),(R Z6534 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3034 57),Z7219,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1355,(R Z5755 u107 107),Z1355,Z1355⟩,⟨(R u62 Z2354 62),(R Z6742 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,Z7533,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4981,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1659,(R Z6012 u68 68),Z1659,Z1659⟩,⟨(R Z2634 u52 52),(R Z6850 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3611,Z7718,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R Z5277 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u102 102),(R Z6254 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2855 120),(R Z7000 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4600 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,(R (R Z5562 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2196,Z6580,Z2196,Z2196⟩,⟨(R Z3120 u128 128),Z7265,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4847 u76 76) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,Z5782,Z1381,Z1381⟩,⟨Z2418,(R Z6761 u68 68),Z2418,Z2418⟩,⟨Z3412,(R Z7578 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z625 u29 29),(R Z5021 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u38 Z1723 38),(R Z6062 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6871 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3666,(R Z7750 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5419 u29 29) u93 93) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1945 38),Z6374,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7085 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4743 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5596 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,Z6642,Z2256,Z2256⟩,⟨(R u126 Z3205 126),(R Z7355 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4893 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5826,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 (R u80 Z2498 80) 112),(R Z6802 u68 68),(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3446,Z7608,Z3446,Z3446⟩⟩,⟨⟨Z686,Z5212,Z686,Z686⟩,⟨Z1777,(R Z6130 u28 28),Z1777,Z1777⟩,⟨Z2761,Z6894,Z2761,Z2761⟩,⟨Z3733,Z7782,Z3733,Z3733⟩⟩,⟨⟨(R u20 Z973 20),Z5465,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2012 71),Z6426,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7123,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4017 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4783 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5670 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2313,(R Z6720 u68 68),Z2313,Z2313⟩,⟨(R Z3258 u128 128),Z7506,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z462,Z4956,Z462,Z462⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5978 u68 68),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨Z2560,(R (R Z6829 u28 28) u68 68),Z2560,Z2560⟩,⟨Z3525,Z7661,Z3525,Z3525⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),Z5241,(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1825,(R Z6194 u28 28),Z1825,Z1825⟩,⟨(R u126 Z2807 126),(R Z6949 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3801,Z7827,Z3801,Z3801⟩⟩,⟨⟨(R Z1073 u93 93),Z5502,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2086 57),Z6468,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z7158,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4376 u29 29) u93 93) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R (R Z5515 u29 29) u93 93),Z1079,Z1079⟩,⟨(R u121 Z2115 121),Z6492,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7164,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z287,(R Z4805 u76 76),Z287,Z287⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5686 u100 100),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2325,(R Z6726 u68 68),Z2325,Z2325⟩,⟨Z3317,Z7516,Z3317,Z3317⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4964,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5990 u28 28) u68 68),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6835 u68 68),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3550,(R Z7690 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R Z5250 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,Z6208,Z1836,Z1836⟩,⟨Z2836,Z6965,Z2836,Z2836⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4416 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z5547 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2171,(R Z6546 u28 28),Z2171,Z2171⟩,⟨(R u121 Z3057 121),Z7232,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4828 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),Z5762,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6750 u68 68),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3372,Z7547,Z3372,Z3372⟩⟩,⟨⟨Z550,(R (R Z4993 u100 100) u107 107),Z550,Z550⟩,⟨(R u65 Z1689 65),(R Z6028 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2643 116),(R Z6858 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3620,Z7727,Z3620,Z3620⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5287,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u38 Z1925 38),Z6270,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2860 120),Z7039,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4628,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R (R Z5575 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2209,Z6603,Z2209,Z2209⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7278,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4864 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1388,(R Z5791 u107 107),Z1388,Z1388⟩,⟨Z2441,(R Z6774 u68 68),Z2441,Z2441⟩,⟨Z3424,(R Z7589 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5031,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1758,Z6080,Z1758,Z1758⟩,⟨Z2719,(R Z6878 u68 68),Z2719,Z2719⟩,⟨Z3689,(R Z7756 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5426 u29 29) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1984 7),Z6386,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2920 120),Z7096,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4750 u76 76),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1175 71),(R Z5617 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2264 u48 48),Z6660,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7371,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4922,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5859,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u57 Z2518 57),(R Z6810 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z7619,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5225 u29 29) u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1790,Z6148,Z1790,Z1790⟩,⟨Z2770,Z6900,Z2770,Z2770⟩,⟨Z3757,Z7799,Z3757,Z3757⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5472,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z6434,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),(R Z7132 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4067 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4391 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1100 u30 30),(R (R Z5520 u29 29) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),Z6508,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z7203,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4811 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5698 u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2339,(R Z6735 u68 68),Z2339,Z2339⟩,⟨Z3322,(R Z7523 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z497,(R (R (R Z4970 u29 29) u93 93) u107 107),Z497,Z497⟩,⟨(R u80 Z1638 80),(R Z6000 u68 68),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2599 116),(R (R Z6842 u28 28) u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3568,Z7699,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z828 1),(R Z5268 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z6216,Z1871,Z1871⟩,⟨Z2842,Z6988,Z2842,Z2842⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4480 u100 100) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R (R (R Z5553 u29 29) u93 93) u107 107),Z1119,Z1119⟩,⟨Z2180,(R Z6554 u28 28),Z2180,Z2180⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7244,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4836 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,Z5767,Z1372,Z1372⟩,⟨(R u126 (R u112 Z2386 112) 126),(R (R Z6754 u28 28) u68 68),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3380,Z7552,Z3380,Z3380⟩⟩,⟨⟨(R Z570 u28 28),(R Z5012 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1698 65),Z6040,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),(R Z6863 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3647,(R Z7736 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5301,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u38 Z1929 38),Z6284,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2866,Z7046,Z2866,Z2866⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R (R Z5580 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,Z6620,Z2242,Z2242⟩,⟨(R u62 Z3182 62),Z7287,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4872 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R Z5802 u107 107),Z1392,Z1392⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z6795 u68 68),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3430,(R Z7593 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z5045,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1762 u100 100),Z6100,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2735,Z6887,Z2735,Z2735⟩,⟨Z3708,(R Z7763 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z961,Z5435,Z961,Z961⟩,⟨(R u7 Z1992 7),Z6408,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7103,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z3996 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4774 u76 76),Z194,Z194⟩,⟨(R u20 Z1194 20),Z5627,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6674,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3231,Z7384,Z3231,Z3231⟩⟩,⟨⟨Z440,Z4929,Z440,Z440⟩,⟨(R Z1579 u29 29),(R Z5956 u68 68),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2542 121),(R Z6814 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3512,Z7627,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5230 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6172,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6906,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3778,Z7809,Z3778,Z3778⟩⟩,⟨⟨Z1046,(R Z5477 u107 107),Z1046,Z1046⟩,⟨Z2030,Z6448,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z7145,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4402 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1104,(R (R (R Z5526 u29 29) u93 93) u100 100),Z1104,Z1104⟩,⟨Z2151,Z6518,Z2151,Z2151⟩,⟨(R u57 Z3031 57),Z7210,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,(R Z5704 u100 100),Z1341,Z1341⟩,⟨Z2346,(R Z6739 u68 68),Z2346,Z2346⟩,⟨Z3328,(R Z7527 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z515,(R (R Z4975 u29 29) u93 93),Z515,Z515⟩,⟨(R u80 Z1646 80),(R Z6006 u68 68),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2626,(R (R Z6847 u28 28) u68 68),Z2626,Z2626⟩,⟨Z3606,Z7712,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z845 65),Z5273,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z6244,Z1897,Z1897⟩,⟨(R u120 Z2852 120),(R Z6995 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4589 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,(R (R (R Z5558 u29 29) u93 93) u107 107),Z1125,Z1125⟩,⟨Z2187,(R Z6568 u28 28),Z2187,Z2187⟩,⟨(R u116 Z3105 116),(R Z7253 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4843 u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,Z5778,Z1376,Z1376⟩,⟨Z2412,(R Z6758 u68 68),Z2412,Z2412⟩,⟨Z3386,Z7563,Z3386,Z3386⟩⟩,⟨⟨(R Z620 u29 29),Z5017,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1704 65),Z6052,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z6868 u68 68),Z2656,Z2656⟩,⟨Z3656,(R Z7743 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z909,Z5309,Z909,Z909⟩,⟨(R u38 Z1937 38),(R Z6362 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7082,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨Z88,(R (R Z4739 u76 76) u100 100),Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z5588 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2250,Z6634,Z2250,Z2250⟩,⟨(R u126 Z3198 126),Z7326,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4889 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5810 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u112 Z2491 112),(R Z6799 u68 68),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3441,Z7605,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z681 80),Z5053,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1768,Z6120,Z1768,Z1768⟩,⟨Z2755,(R Z6891 u28 28),Z2755,Z2755⟩,⟨Z3716,Z7772,Z3716,Z3716⟩⟩,⟨⟨(R Z968 u84 84),(R Z5449 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),Z6418,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R Z7118 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4779 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5663 u100 100) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2304,(R Z6713 u68 68),Z2304,Z2304⟩,⟨Z3255,Z7495,Z3255,Z3255⟩⟩,⟨⟨(R u26 Z456 26),Z4935,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1597,(R Z5968 u68 68),Z1597,Z1597⟩,⟨(R u121 Z2550 121),(R Z6822 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3521,(R Z7648 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),(R Z5235 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,Z6188,Z1820,Z1820⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6926,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3784,Z7823,Z3784,Z3784⟩⟩,⟨⟨Z1056,Z5486,Z1056,Z1056⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6460,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z2959 121),Z7152,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4406 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R (R Z5531 u29 29) u93 93) u100 100),Z1108,Z1108⟩,⟨(R Z2161 u58 58),(R Z6536 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3045 121),Z7221,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4822 u29 29) u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5756 u107 107),Z1358,Z1358⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6743 u68 68),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3352,Z7539,Z3352,Z3352⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4983,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),(R Z6014 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),(R Z6852 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3613,Z7719,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),(R Z5279 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u102 102),(R Z6256 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2856 120),Z7003,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4602 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,(R (R Z5564 u29 29) u93 93),Z1129,Z1129⟩,⟨Z2198,Z6584,Z2198,Z2198⟩,⟨Z3124,Z7266,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4859 u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z5784,Z1384,Z1384⟩,⟨(R Z2425 u48 48),(R (R Z6769 u28 28) u68 68),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3413,Z7581,Z3413,Z3413⟩⟩,⟨⟨Z632,(R Z5023 u107 107),Z632,Z632⟩,⟨(R u38 Z1724 38),(R Z6064 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u116 Z2694 116),(R Z6873 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3670,(R Z7751 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5421 u29 29) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1949 38),Z6376,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7087,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5608 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2257,Z6644,Z2257,Z2257⟩,⟨(R u126 Z3206 126),(R Z7356 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4897 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5831,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z6803 u68 68),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3447,Z7612,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z689 80),(R Z5213 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1779,(R Z6132 u28 28),Z1779,Z1779⟩,⟨Z2764,Z6895,Z2764,Z2764⟩,⟨Z3735,Z7783,Z3735,Z3735⟩⟩,⟨⟨(R u20 Z976 20),Z5467,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2013 71),Z6427,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z7124,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4799 u29 29) u76 76) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1228 120),(R (R Z5676 u100 100) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2316,(R (R Z6721 u28 28) u68 68),Z2316,Z2316⟩,⟨(R Z3259 u128 128),Z7508,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z473,(R Z4957 u107 107),Z473,Z473⟩,⟨(R Z1604 u79 79),(R Z5980 u68 68),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6831 u68 68),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3528,Z7673,Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u80 Z804 80) 112),Z5242,(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1827,(R Z6196 u28 28),Z1827,Z1827⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6953,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3803,Z7829,Z3803,Z3803⟩⟩,⟨⟨(R Z1074 u93 93),(R (R (R Z5509 u29 29) u93 93) u100 100),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2089 57),Z6472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z7159,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4334 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4383 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R (R Z5516 u29 29) u93 93),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z6496 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z7167,Z3018,Z3018⟩⟩,⟨⟨Z294,(R Z4807 u76 76),Z294,Z294⟩,⟨(R u121 Z1276 121),(R Z5694 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,(R Z6727 u68 68),Z2332,Z2332⟩,⟨Z3319,Z7517,Z3319,Z3319⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4966 u29 29) u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5992 u28 28) u68 68),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R (R Z6839 u28 28) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3563,(R Z7691 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R Z5254 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u52 52),Z6210,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2837,Z6976,Z2837,Z2837⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4418 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,(R (R Z5549 u29 29) u93 93),Z1115,Z1115⟩,⟨Z2173,(R Z6548 u28 28),Z2173,Z2173⟩,⟨(R u121 Z3059 121),Z7234,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4829 u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),Z5763,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6751 u68 68),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3373,Z7548,Z3373,Z3373⟩⟩,⟨⟨Z555,(R Z4996 u100 100),Z555,Z555⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2644 116),(R Z6859 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3642,(R Z7733 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u26 Z873 26),Z5288,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1926 38),Z6272,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2863,Z7040,Z2863,Z2863⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4636,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R (R Z5576 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,Z6604,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7279,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4866 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1389,(R Z5792 u107 107),Z1389,Z1389⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6775 u68 68),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3425,(R Z7590 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z652,Z5032,Z652,Z652⟩,⟨(R (R Z1759 u100 100) u102 102),Z6082,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2723,(R Z6880 u68 68),Z2723,Z2723⟩,⟨Z3691,(R Z7758 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z943,(R (R Z5427 u29 29) u93 93),Z943,Z943⟩,⟨(R u7 Z1986 7),Z6392,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7097 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z4770 u29 29) u76 76) u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1182,(R Z5619 u107 107),Z1182,Z1182⟩,⟨Z2266,Z6664,Z2266,Z2266⟩,⟨Z3211,Z7377,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R Z4925 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z5865,Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R Z6811 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,Z7620,Z3505,Z3505⟩⟩,⟨⟨Z695,(R (R (R Z5226 u29 29) u93 93) u107 107),Z695,Z695⟩,⟨Z1791,Z6152,Z1791,Z1791⟩,⟨Z2771,Z6903,Z2771,Z2771⟩,⟨Z3763,Z7800,Z3763,Z3763⟩⟩,⟨⟨Z1023,(R Z5473 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6436,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R Z7133 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4392 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5522 u29 29) u93 93) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2131 u107 107),Z6510,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3022 57),Z7204,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4813 u29 29) u76 76) u93 93),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5700 u100 100),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2342,(R Z6736 u68 68),Z2342,Z2342⟩,⟨Z3323,(R Z7524 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z500,(R (R Z4971 u29 29) u93 93),Z500,Z500⟩,⟨(R u80 Z1640 80),(R Z6002 u68 68),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2602 116),(R (R Z6843 u28 28) u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3569,Z7705,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z830 1),Z5269,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u38 Z1876 38),Z6224,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R Z2848 u56 56),(R Z6992 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4500 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R (R (R Z5554 u29 29) u93 93) u107 107),Z1121,Z1121⟩,⟨Z2183,(R Z6558 u28 28),Z2183,Z2183⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7250 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4839 u76 76) u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1373,Z5774,Z1373,Z1373⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6755 u68 68),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3382,Z7556,Z3382,Z3382⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z5013,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1700 65),Z6046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2648 116),(R Z6864 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3649,(R Z7737 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u26 Z881 26),Z5302,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u38 Z1930 38),Z6292,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2868,Z7047,Z2868,Z2868⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4734 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R (R Z5582 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2244,Z6626,Z2244,Z2244⟩,⟨(R u62 Z3191 62),(R Z7310 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4874 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z5803 u107 107),Z1393,Z1393⟩,⟨(R u112 Z2485 112),(R (R Z6796 u28 28) u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3433,(R Z7594 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z5046,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z1763 u102 102),Z6104,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2738,Z6888,Z2738,Z2738⟩,⟨Z3712,(R Z7765 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z964 u84 84),Z5439,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),(R Z6410 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7107,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4775 u76 76) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1199 20),Z5628,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2295,Z6680,Z2295,Z2295⟩,⟨(R Z3232 u64 64),Z7385,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u26 Z450 26),Z4931,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1584,(R Z5958 u68 68),Z1584,Z1584⟩,⟨(R u121 Z2544 121),(R Z6815 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3515,Z7637,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5231 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6180,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 Z2781 62),Z6909,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3780,Z7812,Z3780,Z3780⟩⟩,⟨⟨(R Z1047 u29 29),(R Z5479 u107 107),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u38 Z2031 38),Z6452,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z2956 121),Z7146,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4403 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R (R (R Z5527 u29 29) u93 93) u100 100),Z1105,Z1105⟩,⟨(R Z2157 u58 58),Z6524,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3032 57),Z7216,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4818 u29 29) u76 76) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1352,(R Z5707 u100 100),Z1352,Z1352⟩,⟨Z2347,(R Z6740 u68 68),Z2347,Z2347⟩,⟨Z3333,(R Z7528 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z519,(R (R Z4977 u29 29) u93 93),Z519,Z519⟩,⟨(R u80 Z1649 80),(R Z6008 u68 68),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2629,(R Z6848 u68 68),Z2629,Z2629⟩,⟨Z3608,Z7713,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z847 65),Z5275,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1911,Z6248,Z1911,Z1911⟩,⟨(R u120 Z2853 120),(R Z6996 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4590 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1126,(R (R Z5560 u29 29) u93 93),Z1126,Z1126⟩,⟨Z2188,Z6576,Z2188,Z2188⟩,⟨(R u116 Z3106 116),(R Z7256 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4844 u76 76) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,Z5779,Z1378,Z1378⟩,⟨Z2413,(R Z6759 u68 68),Z2413,Z2413⟩,⟨Z3388,(R Z7568 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z621,Z5019,Z621,Z621⟩,⟨Z1712,Z6056,Z1712,Z1712⟩,⟨Z2658,(R Z6869 u68 68),Z2658,Z2658⟩,⟨Z3658,(R Z7744 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5312,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1939 38),(R Z6364 u28 28),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u120 Z2907 120),Z7083,(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5589 u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2251,Z6636,Z2251,Z2251⟩,⟨(R u126 Z3199 126),Z7337,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4890 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5816 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z6800 u68 68),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3443,Z7606,Z3443,Z3443⟩⟩,⟨⟨Z683,(R (R Z5208 u29 29) u93 93),Z683,Z683⟩,⟨Z1771,Z6124,Z1771,Z1771⟩,⟨Z2757,Z6892,Z2757,Z2757⟩,⟨Z3725,Z7776,Z3725,Z3725⟩⟩,⟨⟨Z969,(R Z5452 u100 100),Z969,Z969⟩,⟨(R u71 Z2007 71),Z6422,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2944 57),Z7121,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4780 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1217 120),(R Z5667 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2308,(R Z6717 u68 68),Z2308,Z2308⟩,⟨Z3256,Z7497,Z3256,Z3256⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4952 u29 29) u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5974 u68 68),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u121 Z2551 121),(R Z6823 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3522,(R Z7651 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u80 Z798 80),(R Z5238 u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1822,Z6190,Z1822,Z1822⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6946,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3786,Z7824,Z3786,Z3786⟩⟩,⟨⟨(R Z1070 u93 93),Z5497,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6462,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z2960 121),Z7153,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4407 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,(R (R (R Z5542 u29 29) u93 93) u107 107),Z1110,Z1110⟩,⟨(R Z2162 u58 58),(R Z6538 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3046 121),Z7222,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1359,(R Z5757 u107 107),Z1359,Z1359⟩,⟨(R u62 Z2358 62),(R Z6744 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3353,Z7540,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4985,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1668 1),(R Z6016 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2637 u52 52),(R Z6853 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3615,Z7720,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),(R Z5283 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u102 102),Z6260,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2857 120),Z7018,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4603 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R (R Z5565 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2202,Z6592,Z2202,Z2202⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7267,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4860 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1385,Z5785,Z1385,Z1385⟩,⟨Z2427,(R Z6771 u68 68),Z2427,Z2427⟩,⟨Z3415,Z7582,Z3415,Z3415⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5024 u107 107),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1726,Z6068,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6874 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3675,(R Z7753 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5422 u29 29) u93 93) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1950 38),Z6380,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 Z2914 120),Z7088,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),Z5611,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,Z6650,Z2258,Z2258⟩,⟨(R u126 Z3207 126),(R Z7357 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4899 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),Z5833,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R Z6805 u68 68),Z2507,Z2507⟩,⟨Z3451,Z7613,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z690 80),Z5216,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1782,Z6136,Z1782,Z1782⟩,⟨Z2766,Z6896,Z2766,Z2766⟩,⟨Z3738,Z7784,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z982 20),Z5468,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2016 71),Z6428,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7129 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4801 u76 76) u100 100),Z247,Z247⟩,⟨(R Z1229 u84 84),(R (R Z5678 u100 100) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2320,(R Z6723 u68 68),Z2320,Z2320⟩,⟨(R Z3260 u128 128),(R Z7512 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z484,Z4960,Z484,Z484⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5984 u68 68),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6832 u68 68),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3530,Z7674,Z3530,Z3530⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),Z5243,(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1829,Z6200,Z1829,Z1829⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6955,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3805,Z7841,Z3805,Z3805⟩⟩,⟨⟨(R Z1075 u93 93),(R (R Z5511 u29 29) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2091 57),Z6476,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2964 121),Z7160,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4387 u29 29) u93 93) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R (R Z5517 u29 29) u93 93),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6500,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),Z7182,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4808 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 Z1277 121),(R Z5696 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R Z6731 u68 68),Z2334,Z2334⟩,⟨Z3320,Z7518,Z3320,Z3320⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4967 u29 29) u93 93) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u80 Z1635 80),(R Z5996 u68 68),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2590 116),(R (R Z6840 u28 28) u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3564,(R Z7693 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z825 1),(R Z5256 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1842 u52 52),Z6212,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2838,Z6978,Z2838,Z2838⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4419 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,(R (R Z5550 u29 29) u93 93),Z1116,Z1116⟩,⟨Z2175,(R Z6550 u28 28),Z2175,Z2175⟩,⟨(R Z3069 u107 107),(R Z7238 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4830 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1368,Z5764,Z1368,Z1368⟩,⟨(R u126 Z2380 126),(R Z6752 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,Z7549,Z3375,Z3375⟩⟩,⟨⟨Z561,(R Z5000 u100 100),Z561,Z561⟩,⟨(R u65 Z1694 65),Z6031,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2645 116),(R Z6860 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3644,(R Z7734 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5298,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u38 Z1927 38),Z6276,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2864,(R Z7043 u28 28),Z2864,Z2864⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4648,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R (R Z5577 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z6610,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7282,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4868 u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R Z5794 u107 107),Z1390,Z1390⟩,⟨(R u112 Z2481 112),(R Z6793 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3427,(R Z7591 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨(R (R Z1760 u100 100) u102 102),Z6084,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2729,Z6884,Z2729,Z2729⟩,⟨Z3696,(R Z7759 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z956,(R (R Z5429 u29 29) u93 93),Z956,Z956⟩,⟨(R u7 Z1987 7),Z6400,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7100,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4771 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1183 20),(R Z5623 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2267 u48 48),Z6670,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3229,Z7379,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z431 65),Z4927,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,Z5868,Z1560,Z1560⟩,⟨(R u121 Z2538 121),(R Z6812 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3508,Z7622,Z3508,Z3508⟩⟩,⟨⟨Z703,(R (R Z5227 u29 29) u93 93),Z703,Z703⟩,⟨(R (R Z1813 u100 100) u107 107),Z6160,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2772,Z6904,Z2772,Z2772⟩,⟨Z3775,Z7802,Z3775,Z3775⟩⟩,⟨⟨Z1027,(R Z5475 u107 107),Z1027,Z1027⟩,⟨(R u71 Z2023 71),Z6440,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z7139,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4399 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,⟨(R u57 Z3029 57),(R Z7205 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z4814 u29 29) u76 76) u93 93) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5701 u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2344,(R Z6737 u68 68),Z2344,Z2344⟩,⟨Z3325,(R Z7525 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z503,(R (R Z4973 u29 29) u93 93),Z503,Z503⟩,⟨Z1643,(R Z6003 u68 68),Z1643,Z1643⟩,⟨Z2611,(R (R Z6844 u28 28) u68 68),Z2611,Z2611⟩,⟨Z3570,Z7706,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1879 38),Z6232,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2850 u56 56),(R Z6993 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4554 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1123,(R (R (R Z5555 u29 29) u93 93) u107 107),Z1123,Z1123⟩,⟨Z2185,(R Z6560 u28 28),Z2185,Z2185⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7251 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4840 u76 76) u100 100) u107 107),Z334,Z334⟩,⟨Z1374,Z5775,Z1374,Z1374⟩,⟨(R u126 Z2393 126),(R Z6756 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,Z7557,Z3384,Z3384⟩⟩,⟨⟨Z599,Z5015,Z599,Z599⟩,⟨(R u65 Z1701 65),Z6047,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),(R Z6865 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3651,(R Z7741 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u26 Z882 26),Z5306,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1931 38),Z6352,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2869,Z7049,Z2869,Z2869⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4736 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R (R Z5583 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,Z6628,Z2245,Z2245⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7314,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4877 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1427,(R Z5805 u107 107),Z1427,Z1427⟩,⟨(R u112 (R u80 Z2487 80) 112),(R Z6797 u68 68),(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3437,(R Z7596 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z679 80),Z5050,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6108,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2740,Z6889,Z2740,Z2740⟩,⟨Z3713,(R Z7767 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z966 u84 84),(R Z5444 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6412 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7112,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4004 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4776 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1206 u56 56),Z5639,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2297,Z6688,Z2297,Z2297⟩,⟨(R Z3234 u64 64),(R Z7491 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 Z452 26),Z4932,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1586,(R Z5960 u68 68),Z1586,Z1586⟩,⟨(R u121 Z2547 121),(R Z6818 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,Z7639,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5233 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u107 107),Z6182,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6911,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3782,Z7814,Z3782,Z3782⟩⟩,⟨⟨(R Z1049 u29 29),(R Z5480 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u38 Z2043 38),(R Z6454 u28 28),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u121 Z2957 121),Z7147,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4200 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4404 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,(R (R (R Z5528 u29 29) u93 93) u100 100),Z1106,Z1106⟩,⟨(R Z2159 u58 58),Z6532,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3033 57),(R Z7217 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1353,(R Z5753 u107 107),Z1353,Z1353⟩,⟨Z2348,(R Z6741 u68 68),Z2348,Z2348⟩,⟨Z3337,(R Z7530 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4978 u29 29) u93 93),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1654 u128 128),(R Z6010 u68 68),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2632,(R Z6849 u68 68),Z2632,Z2632⟩,⟨Z3610,Z7714,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),Z5276,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,Z6252,Z1914,Z1914⟩,⟨(R u120 Z2854 120),(R Z6997 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4592 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,(R (R Z5561 u29 29) u93 93),Z1127,Z1127⟩,⟨Z2194,Z6578,Z2194,Z2194⟩,⟨(R u116 Z3117 116),Z7261,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4845 u76 76) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,Z5781,Z1379,Z1379⟩,⟨Z2415,(R Z6760 u68 68),Z2415,Z2415⟩,⟨Z3390,Z7572,Z3390,Z3390⟩⟩,⟨⟨(R Z623 u29 29),Z5020,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u38 Z1718 38),Z6060,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2665,(R Z6870 u68 68),Z2665,Z2665⟩,⟨Z3663,(R Z7749 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5418 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1940 38),Z6370,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 Z2908 120),Z7084,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4742 u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5594 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2252,Z6638,Z2252,Z2252⟩,⟨(R u126 Z3204 126),Z7347,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4892 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5824,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 (R u80 Z2495 80) 112),(R Z6801 u68 68),(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3445,Z7607,Z3445,Z3445⟩⟩,⟨⟨Z684,(R Z5210 u100 100),Z684,Z684⟩,⟨Z1773,Z6128,Z1773,Z1773⟩,⟨Z2758,Z6893,Z2758,Z2758⟩,⟨Z3729,Z7778,Z3729,Z3729⟩⟩,⟨⟨(R u20 Z971 20),(R Z5453 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2010 71),Z6424,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7122,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5668 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2310,(R Z6719 u68 68),Z2310,Z2310⟩,⟨Z3257,(R Z7502 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u26 Z460 26),(R Z4954 u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5976 u68 68),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2556,(R Z6825 u68 68),Z2556,Z2556⟩,⟨Z3524,Z7654,Z3524,Z3524⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),Z5239,(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1823,Z6192,Z1823,Z1823⟩,⟨(R u126 Z2803 126),Z6948,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3789,Z7826,Z3789,Z3789⟩⟩,⟨⟨Z1072,Z5498,Z1072,Z1072⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z7154,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4315 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4408 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,(R (R Z5543 u29 29) u93 93),Z1112,Z1112⟩,⟨Z2164,(R Z6542 u28 28),Z2164,Z2164⟩,⟨(R u121 Z3048 121),Z7223,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4825 u29 29) u76 76) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1360,(R Z5759 u107 107),Z1360,Z1360⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6745 u68 68),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3355,Z7542,Z3355,Z3355⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4987,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u1 Z1669 1),(R Z6018 u68 68),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u116 Z2640 116),(R Z6856 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3616,Z7722,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),(R Z5284 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u102 102),Z6264,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2858 120),Z7022,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4614 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R (R Z5572 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z6600,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7272,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4862 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,Z5788,Z1386,Z1386⟩,⟨(R u112 Z2430 112),(R Z6772 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3417,Z7584,Z3417,Z3417⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5028 u107 107),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u38 Z1729 38),Z6070,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6875 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3677,(R Z7754 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z917,(R (R Z5423 u29 29) u93 93),Z917,Z917⟩,⟨Z1977,Z6382,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7089,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4747 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),Z5613,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2262,Z6652,Z2262,Z2262⟩,⟨(R u126 Z3208 126),(R Z7358 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4900 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),Z5834,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),(R Z6807 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3456,Z7614,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z691 80),Z5218,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1787,Z6144,Z1787,Z1787⟩,⟨Z2767,Z6897,Z2767,Z2767⟩,⟨Z3754,Z7786,Z3754,Z3754⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5469,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z6430,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),(R Z7130 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4055⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4803 u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1235,(R Z5683 u100 100),Z1235,Z1235⟩,⟨Z2321,(R Z6724 u68 68),Z2321,Z2321⟩,⟨(R Z3261 u128 128),Z7514,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4961,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1606,(R Z5986 u68 68),Z1606,Z1606⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6833 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3531,(R Z7688 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z811,(R Z5248 u100 100),Z811,Z811⟩,⟨Z1831,Z6202,Z1831,Z1831⟩,⟨(R u126 Z2816 126),Z6958,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,Z7843,Z3806,Z3806⟩⟩,⟨⟨Z1076,(R (R (R Z5512 u29 29) u93 93) u107 107),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6478,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7162,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4374 u29 29) u93 93) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33137 ok33137)
