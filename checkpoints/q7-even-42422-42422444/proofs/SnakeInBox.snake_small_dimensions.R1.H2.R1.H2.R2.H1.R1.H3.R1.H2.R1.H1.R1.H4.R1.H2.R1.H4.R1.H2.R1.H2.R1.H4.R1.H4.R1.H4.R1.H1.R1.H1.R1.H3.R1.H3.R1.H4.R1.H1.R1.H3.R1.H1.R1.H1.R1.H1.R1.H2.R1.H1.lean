import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29762 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83567984459800) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 98964502691892) (lf 11879637129) (lf 11879637129)) (node (lf 14027448519) (lf 8855473093253559795784) (lf 14027448519) (lf 14027448519)) (node (lf 3383707) (lf 96766150443016) (lf 3383707) (lf 3383707))) (node (node (lf 95118293049477) (lf 7895981168451274506268) (lf 95118293049477) (lf 95118293049477)) (node (lf 8855301943827497320592) (lf 7896071254737473241142) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101255881) (lf 1026943867054456922) (lf 15101255881) (lf 15101255881)) (node (lf 3408183) (lf 6272586620770541846548) (lf 3408183) (lf 3408183))) (node (node (lf 30238247673875) (lf 1080949679992700956) (lf 30238247673875) (lf 30238247673875)) (node (lf 1432179870104240182) (lf 105560230330426) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069)) (node (lf 3424633) (lf 7453232287984164061210) (lf 3424633) (lf 3424633))) (node (node (lf 14966841503) (lf 864785692495446060) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 105560230428736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056439) (lf 1130500274633703462) (lf 2056439) (lf 2056439)) (node (lf 9329000524) (lf 108864402407486) (lf 9329000524) (lf 9329000524)))) (node (node (node (lf 1335435) (lf 8265042148516679974936) (lf 1335435) (lf 1335435)) (node (lf 95669055742090) (lf 8486403092794760036404) (lf 95669055742090) (lf 95669055742090)) (node (lf 62128917192777) (lf 123151745499212) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260687) (lf 6272559594774731063308) (lf 3260687) (lf 3260687))) (node (node (lf 1433735) (lf 819740897981153308) (lf 1433735) (lf 1433735)) (node (lf 29140480991253) (lf 8855337975369133785142) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 8456585306) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195205) (lf 7453232284685629177876) (lf 3195205) (lf 3195205))) (node (node (lf 1253401) (lf 8412724189696705167388) (lf 1253401) (lf 1253401)) (node (lf 106115691421873) (lf 125351037075514) (lf 106115691421873) (lf 106115691421873)) (node (lf 16577781959) (lf 1130512368053829652) (lf 16577781959) (lf 16577781959)) (node (lf 963853892201398296) (lf 12751192096) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 6644097059) (lf 1008900880974053420) (lf 6644097059) (lf 6644097059)) (node (lf 14027399367) (lf 8412724209487914467392) (lf 14027399367) (lf 14027399367)) (node (lf 8523800663) (lf 16845766704) (lf 8523800663) (lf 8523800663)) (node (lf 125353654730852) (lf 8191237178713918963774) (lf 125353654730852) (lf 125353654730852)))) (node (node (node (lf 9463472261) (lf 8265105198911463276568) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 8486466143189543338036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151171) (lf 125352782102604) (lf 5839151171) (lf 5839151171)) (node (lf 3293467) (lf 7674539165976971395084) (lf 3293467) (lf 3293467))) (node (node (lf 1812127763) (lf 1008892084880883740) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 8855401025763917086774) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418639) (lf 1117018059967381604) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211601) (lf 909809593067241494) (lf 3211601) (lf 3211601))) (node (node (lf 1270046982634954770) (lf 1080949680932519964) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 15235326147) (lf 8456454202) (lf 15235326147) (lf 15235326147)) (node (lf 7181262891) (lf 137999044313114) (lf 7181262891) (lf 7181262891)) (node (lf 900814492802809900) (lf 91270471270436) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 55528894275589) (lf 8412724198492798189612) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979623499) (lf 963880277192048712) (lf 58829979623499) (lf 58829979623499)) (node (lf 17249018103) (lf 1130512371275055172) (lf 17249018103) (lf 17249018103)) (lf 702645111867277336))) (node (node (node (lf 1188989885655097348) (lf 1026904285038542872) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1369155863667154988) (lf 1080962875072053300) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12618104422856248672278) (lf 117656200626262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195179) (lf 107761535320076) (lf 3195179) (lf 3195179))) (node (node (lf 10268876947) (lf 900805692481929244) (lf 10268876947) (lf 10268876947)) (node (lf 34638576050203) (lf 8855464076158700388406) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 1130488177992351752) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506533) (lf 7453367393773962166294) (lf 3506533) (lf 3506533))) (node (node (lf 18143888187405) (lf 8412535047308448284716) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543813) (lf 131949851967546) (lf 15369543813) (lf 15369543813)) (node (lf 1648379043383132238) (lf 138001460477984) (lf 1648379043383132238) (lf 1648379043383132238)) (node (lf 125353654517818) (lf 8191237165519779430438) (lf 125353654517818) (lf 125353654517818))) (node (node (lf 125905692565637) (lf 7896026217641687826484) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436448837) (lf 963880279876485192) (lf 5436448837) (lf 5436448837)) (node (lf 17248821441) (lf 7231790284410349322248) (lf 17248821441) (lf 17248821441)) (lf 810731501850624024)))) (node (node (node (node (lf 548883) (lf 1080947480969297944) (lf 548883) (lf 548883)) (node (lf 1450149) (lf 8265006135112823734324) (lf 1450149) (lf 1450149)) (node (lf 14966972615) (lf 109959619362888) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 111059801817096) (lf 3260681) (lf 3260681))) (node (node (lf 774704907479523466) (lf 8855211860285916020764) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3557187619) (lf 8486367065097252634678) (lf 3557187619) (lf 3557187619)) (node (lf 1843353) (lf 1117015860944044122) (lf 1843353) (lf 1843353)) (node (lf 3522871) (lf 7305604288900155785236) (lf 3522871) (lf 3522871))) (node (node (lf 1252047977019793426) (lf 8412679153700431380508) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 106115691372703) (lf 109956263641146) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603336999258325028) (lf 1130512367516958732) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539321) (lf 104463939911706) (lf 3539321) (lf 3539321))) (node (node (lf 53330676293661) (lf 864785693569187884) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 8412679173491640680512) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 1130512369261789222) (lf 2056419) (lf 2056419)) (node (lf 126452897726554) (lf 108864805060676) (lf 126452897726554) (lf 126452897726554)))) (node (node (node (lf 7158066364012550996100) (lf 9150485864056349065240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 963869282075770932) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078771784) (lf 131948912263244) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 3227925) (lf 7453151215494289850380) (lf 3227925) (lf 3227925))) (node (node (lf 1695919) (lf 7896026204447548293148) (lf 1695919) (lf 1695919)) (node (lf 169328347742228) (lf 100061598548022) (lf 169328347742228) (lf 169328347742228)) (node (lf 794701) (lf 1026943867457142880) (lf 794701) (lf 794701)) (node (lf 3227975) (lf 111060607123476) (lf 3227975) (lf 3227975))) (node (node (lf 18143619751945) (lf 9150593952646429409308) (lf 18143619751945) (lf 18143619751945)) (node (lf 140750441922748) (lf 136347495530554) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 1130488178931875862) (lf 1892581) (lf 1892581)) (node (lf 1035911486239457304) (lf 13959299104) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 11476983971) (lf 94566456328236) (lf 11476983971) (lf 11476983971)) (node (lf 13490512009) (lf 8486529200181396406336) (lf 13490512009) (lf 13490512009)) (node (lf 7986667575) (lf 1130517867491098672) (lf 7986667575) (lf 7986667575)) (node (lf 1117024658312331376) (lf 7674755366246876266558) (lf 1117024658312331376) (lf 1117024658312331376)))) (node (node (node (lf 10000375941) (lf 1008889885857890328) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 98963160776756) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 126452293746764) (lf 1728659) (lf 1728659)) (node (lf 3244321) (lf 882782497342226444) (lf 3244321) (lf 3244321))) (node (node (lf 14161191059) (lf 1080949679992553500) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 1035927976699183158) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162959) (lf 1080990361923174502) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490135) (lf 91269531746326) (lf 3490135) (lf 3490135))) (node (node (lf 87421711769747) (lf 7084360466799689891884) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161633475) (lf 123153758814266) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 1130500273828397082) (lf 15906676909) (lf 15906676909)) (node (lf 1116987274916986924) (lf 111061680865316) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 12148056227) (lf 8855464070661142249516) (lf 12148056227) (lf 12148056227)) (node (lf 12175328519692063703115) (lf 1035937872303718472) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2056429) (lf 1130525565549002822) (lf 2056429) (lf 2056429)) (lf 6641602569237720039448))) (node (node (node (lf 7379382255801213173892) (lf 1035911484293300248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953460911) (lf 100060658876470) (lf 12953460911) (lf 12953460911)) (node (lf 14430134423) (lf 1008923972731666518) (lf 14430134423) (lf 14430134423)) (node (lf 3391789) (lf 122055186694156) (lf 3391789) (lf 3391789))) (node (node (lf 86321931657349) (lf 8412616103305648078876) (lf 86321931657349) (lf 86321931657349)) (node (lf 1414162721943142426) (lf 1035927978309894198) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 1130496974085505032) (lf 1859683) (lf 1859683)) (node (lf 3244399) (lf 7674737329858134196246) (lf 3244399) (lf 3244399))) (node (node (lf 103914386186381) (lf 864785690750566444) (lf 103914386186381) (lf 103914386186381)) (node (lf 56629748359235) (lf 8265042170506912530496) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974385) (lf 138003608223776) (lf 1974385) (lf 1974385)) (node (lf 136348770959418) (lf 8191291208715307974694) (lf 136348770959418) (lf 136348770959418))) (node (node (lf 56628540137507) (lf 8855256909476329340980) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695823) (lf 1080973869248626760) (lf 1695823) (lf 1695823)) (node (lf 3195139) (lf 7674521149379438624776) (lf 3195139) (lf 3195139)) (lf 810731504266543128)))) (node (node (node (node (lf 1138821) (lf 864774696439644184) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8855301945472603127860) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 117653784674380) (lf 53331750412365) (lf 53331750412365)) (node (lf 3195149) (lf 7305766411889671651336) (lf 3195149) (lf 3195149))) (node (node (lf 1187975) (lf 7084360458003596869660) (lf 1187975) (lf 1187975)) (node (lf 3959840787) (lf 864791192469504054) (lf 3959840787) (lf 3959840787)) (node (lf 1117015867253129368) (lf 1117018059967332442) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3244351) (lf 9932374036) (lf 3244351) (lf 3244351))) (node (node (lf 118208171548823) (lf 963856090620674076) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565935485086) (lf 1026930672914726970) (lf 105565935485086) (lf 105565935485086)) (node (lf 1892455) (lf 1130485979774369812) (lf 1892455) (lf 1892455)) (node (lf 3359103) (lf 7231979445490303877146) (lf 3359103) (lf 3359103))) (node (node (lf 1297089473536073756) (lf 900814488574951468) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 44535120437257) (lf 963875881829974080) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763)) (node (lf 136348770959450) (lf 111063962566726) (lf 136348770959450) (lf 136348770959450)))) (node (node (node (lf 2483101701) (lf 1008889885857775640) (lf 2483101701) (lf 2483101701)) (node (lf 1351106279510458380) (lf 1035926877187440692) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069898670280) (lf 1035951066443415628) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3227927) (lf 82472767504396) (lf 3227927) (lf 3227927))) (node (node (lf 14026940557) (lf 8486322014807327686684) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 100062672289846) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826911) (lf 1035951068054077536) (lf 1826911) (lf 1826911)) (node (lf 3408201) (lf 8191237155624174780436) (lf 3408201) (lf 3408201))) (node (node (lf 10268893333) (lf 8855464061865049227292) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 1026938369496236090) (lf 1597507) (lf 1597507)) (node (lf 1892553) (lf 1130496975025029142) (lf 1892553) (lf 1892553)) (node (lf 900805696709787676) (lf 891820483057057824) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 8338730055520019054755) (lf 963864885371519020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 1035933474525855808) (lf 13490495625) (lf 13490495625)) (node (lf 16577781943) (lf 16845979722) (lf 16577781943) (lf 16577781943)) (node (lf 702645108646051864) (lf 7674755370644922777670) (lf 702645108646051864) (lf 702645108646051864)))) (node (node (node (lf 13221666949) (lf 83571340165144) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 8412724202890844700724) (lf 12819226795) (lf 12819226795)) (node (lf 1728661) (lf 1117024657037197388) (lf 1728661) (lf 1728661)) (node (lf 3227941) (lf 91268860657676) (lf 3227941) (lf 3227941))) (node (node (lf 12013756563) (lf 7896071240443822080028) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 100064014581814) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269275294) (lf 1080990362862747750) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211615) (lf 104463671476246) (lf 3211615) (lf 3211615))) (node (node (lf 86871821664394) (lf 8486313016404165951532) (lf 86871821664394) (lf 86871821664394)) (node (lf 55530236715075) (lf 125352782102586) (lf 55530236715075) (lf 55530236715075)) (node (lf 7584178255) (lf 1130512368456482842) (lf 7584178255) (lf 7584178255)) (node (lf 864791193341919286) (lf 7453250308979743342630) (lf 864791193341919286) (lf 864791193341919286))) (node (node (lf 125906229436579) (lf 1035922480751755308) (lf 125906229436579) (lf 125906229436579)) (node (lf 13826089098) (lf 109959619117128) (lf 13826089098) (lf 13826089098)) (node (lf 1941693) (lf 5460866824533992112136) (lf 1941693) (lf 1941693)) (lf 8412490000317058220056))) (node (node (node (lf 1663115) (lf 1116976278525526040) (lf 1663115) (lf 1663115)) (node (lf 11879686289) (lf 1026920777309962294) (lf 11879686289) (lf 11879686289)) (node (lf 14430036119) (lf 1026938371241181270) (lf 14430036119) (lf 14430036119)) (node (lf 3260721) (lf 7453367388276404027404) (lf 3260721) (lf 3260721))) (node (node (lf 10268876933) (lf 9150485866255372320796) (lf 10268876933) (lf 10268876933)) (node (lf 12685058221) (lf 1116992771602710582) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 1130511267736879112) (lf 7181492323) (lf 7181492323)) (node (lf 3457393) (lf 10335027226) (lf 3457393) (lf 3457393))) (node (node (lf 103364630364300) (lf 94564040261676) (lf 103364630364300) (lf 103364630364300)) (node (lf 56630687883331) (lf 8855337980866691924032) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177905) (lf 16845668388) (lf 16175177905) (lf 16175177905)) (node (lf 109960223096904) (lf 111062083518506) (lf 109960223096904) (lf 109960223096904))) (node (node (lf 1324114369164140578) (lf 98961147248692) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 663631) (lf 1008916274808094792) (lf 663631) (lf 663631)) (node (lf 3260675) (lf 909801896485847048) (lf 3260675) (lf 3260675)) (lf 819738700165857304)))) (node (node (node (node (lf 1204359) (lf 864774698452910104) (lf 1204359) (lf 1204359)) (node (lf 1342130966025822242) (lf 7896107282434980642868) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 62128917192783) (lf 117654858416204) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326221) (lf 8191237149027105013768) (lf 3326221) (lf 3326221))) (node (node (lf 1302667) (lf 8264952078723155656732) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 8265042165009354391606) (lf 12282388643) (lf 12282388643)) (node (lf 6107586587) (lf 1117019159478976602) (lf 6107586587) (lf 6107586587)) (node (lf 3408193) (lf 909808493555613716) (lf 3408193) (lf 3408193))) (node (node (lf 7895918115861830975622) (lf 85769021243420) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738356162593) (lf 109959619084346) (lf 35738356162593) (lf 35738356162593)) (node (lf 7986798631) (lf 1130494775867523092) (lf 7986798631) (lf 7986798631)) (node (lf 3506559) (lf 8191291202118238208026) (lf 3506559) (lf 3506559))) (node (node (lf 2885984291) (lf 8486403088396713525292) (lf 2885984291) (lf 2885984291)) (node (lf 1477224663142154248) (lf 105560230543424) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8121147495) (lf 1130512369530224682) (lf 8121147495) (lf 8121147495)) (node (lf 1035951068658057312) (lf 122059347443786) (lf 1035951068658057312) (lf 1035951068658057312)))) (node (node (node (lf 4630618117) (lf 1080947480969445400) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 98964502839348) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906933904) (lf 123153758814284) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162395) (lf 7010456379322219577356) (lf 3162395) (lf 3162395))) (node (node (lf 936845489248239752) (lf 864776894657544220) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 846776247694688404) (lf 8265105215404137693238) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 69825498701911) (lf 1080987064327864416) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195211) (lf 8191291198819703324692) (lf 3195211) (lf 3195211))) (node (node (lf 1269787) (lf 1080949679992946716) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 125351037190202) (lf 5033746499) (lf 5033746499)) (node (lf 2040049) (lf 1130512368188047382) (lf 2040049) (lf 2040049)) (node (lf 1035913685262712860) (lf 936857579513495584) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 55528894275619) (lf 1035922479141044268) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646729) (lf 1116998268758081600) (lf 1646729) (lf 1646729)) (node (lf 25233924214) (lf 1130512370872401982) (lf 25233924214) (lf 25233924214)) (lf 702645110793535512))) (node (node (node (lf 1368199) (lf 8855446045267516456984) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 8486529193584326639668) (lf 62126769446957) (lf 62126769446957)) (node (lf 47834326425623) (lf 1026938369496268886) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227943) (lf 7231889365801174908940) (lf 3227943) (lf 3227943))) (node (node (lf 29139004497941) (lf 8486367050803601473564) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161174) (lf 8855446061760190873654) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338129) (lf 136347898544234) (lf 6510338129) (lf 6510338129)) (node (lf 3514795) (lf 114359276273686) (lf 3514795) (lf 3514795))) (node (node (lf 2214830107) (lf 7379517379178834346028) (lf 2214830107) (lf 2214830107)) (node (lf 11953832472922519257092) (lf 126452293746746) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523702375) (lf 137999715434528) (lf 8523702375) (lf 8523702375)) (node (lf 109960491499578) (lf 108862791794726) (lf 109960491499578) (lf 109960491499578))) (node (node (lf 12148056197) (lf 1116987274044571692) (lf 12148056197) (lf 12148056197)) (node (lf 5436448843) (lf 8486466154184659615816) (lf 5436448843) (lf 5436448843)) (node (lf 17249018097) (lf 7453115184498247565320) (lf 17249018097) (lf 17249018097)) (lf 9150359763266782461976))) (node (node (node (lf 1207006483456303108) (lf 1116976278928293912) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12953460881) (lf 1116992771199549494) (lf 12953460881) (lf 12953460881)) (node (lf 1843415) (lf 1080981565830152278) (lf 1843415) (lf 1843415)) (node (lf 3424565) (lf 82473304375316) (lf 3424565) (lf 3424565))) (node (node (lf 12147990677) (lf 1008892084881031196) (lf 12147990677) (lf 12147990677)) (node (lf 35738356244535) (lf 105559156588602) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1130525561388253192) (lf 15369789603) (lf 15369789603)) (node (lf 3424627) (lf 909811792090497050) (lf 3424627) (lf 3424627))) (node (node (lf 12819095707) (lf 1080958476085575724) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504854511682) (lf 105559156686912) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 974899) (lf 1130514568150859812) (lf 974899) (lf 974899)) (node (lf 1008916276754251848) (lf 111062486171696) (lf 1008916276754251848) (lf 1008916276754251848))) (node (node (lf 8486322024707295297670) (lf 1026919677798334516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 8855464086054305038408) (lf 6375989319) (lf 6375989319)) (node (lf 3449251) (lf 7453232278088559411208) (lf 3449251) (lf 3449251)) (lf 8855256894083166552088))))) (node (node (node (node (node (lf 286725) (lf 1008889885857628184) (lf 286725) (lf 286725)) (node (lf 1450151) (lf 7379562419573154644020) (lf 1450151) (lf 1450151)) (node (lf 14966989007) (lf 1035937873914544200) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 104462731952136) (lf 3178761) (lf 3178761))) (node (node (lf 6346382602072256233604) (lf 774704903854850076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 864791190053584950) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 1035951066443415642) (lf 15101255833) (lf 15101255833)) (node (lf 3424567) (lf 84672327663636) (lf 3424567) (lf 3424567))) (node (node (lf 47832447000599) (lf 1116978477548535836) (lf 47832447000599) (lf 47832447000599)) (node (lf 1432213955031851066) (lf 1080969471201902650) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 55531981545509) (lf 1130496974353940492) (lf 55531981545509) (lf 55531981545509)) (node (lf 3449251) (lf 7453250302382673575962) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459926) (lf 8265006130714777223212) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466154191170060422) (lf 1080969471202000960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023651) (lf 16845684774) (lf 2023651) (lf 2023651)) (node (lf 136348770959436) (lf 111063425695806) (lf 136348770959436) (lf 136348770959436)))) (node (node (node (lf 1335443) (lf 8486403077401597247512) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 8855337974269622157364) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396644407632502292552) (lf 125351037190220) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 3293455) (lf 81373255860236) (lf 3293455) (lf 3293455))) (node (node (lf 1695879) (lf 7084369465202851627036) (lf 1695879) (lf 1695879)) (node (lf 169328347856932) (lf 9150485880549023481910) (lf 169328347856932) (lf 169328347856932)) (node (lf 794715) (lf 1117024657037197402) (lf 794715) (lf 794715)) (node (lf 3342661) (lf 8191120062033862934548) (lf 3342661) (lf 3342661))) (node (node (lf 18143619768341) (lf 8486511165991677591580) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197744817) (lf 126450682921018) (lf 141300197744817) (lf 141300197744817)) (node (lf 15503777959) (lf 1130514567077117972) (lf 15503777959) (lf 15503777959)) (node (lf 83572212580376) (lf 13153894432) (lf 83572212580376) (lf 83572212580376))) (node (node (lf 11476967587) (lf 1026915279751970860) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 1008911876761583680) (lf 14027399367) (lf 14027399367)) (node (lf 8523800631) (lf 1130507971886301232) (lf 8523800631) (lf 8523800631)) (node (lf 126452897923174) (lf 7453376422963449479230) (lf 126452897923174) (lf 126452897923174)))) (node (node (node (lf 10000343173) (lf 8412679151501408124952) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 963869284760207412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 126450951569484) (lf 5839151123) (lf 5839151123)) (node (lf 3326235) (lf 765688905285763084) (lf 3326235) (lf 3326235))) (node (node (lf 10134659219) (lf 1026906483658801180) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 963870384271835190) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393756520526) (lf 125352782151780) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3244369) (lf 936831191234117654) (lf 3244369) (lf 3244369))) (node (node (lf 1270064574820999186) (lf 1116978477951549468) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 13624729795) (lf 1026943867054456890) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 1130493676758532122) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1035922481624170540) (lf 7453232293481722200100) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 10773132750418740527108) (lf 1008900881645305900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 109957203198024) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040055) (lf 1130525565414785092) (lf 2040055) (lf 2040055)) (lf 8855139800492854706200))) (node (node (node (lf 145140366778372) (lf 8855464059666025971736) (lf 145140366778372) (lf 145140366778372)) (node (lf 167133284139057) (lf 1116991672091082804) (lf 167133284139057) (lf 167133284139057)) (node (lf 12618104419007622332438) (lf 8412724221582542372950) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244331) (lf 108861046964236) (lf 3244331) (lf 3244331))) (node (node (lf 99516339626131) (lf 7896107269240841109532) (lf 99516339626131) (lf 99516339626131)) (node (lf 32439015923739) (lf 1026920779055136822) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321425) (lf 137997836353544) (lf 15101321425) (lf 15101321425)) (node (lf 3539301) (lf 7674728322658879438870) (lf 3539301) (lf 3539301))) (node (node (lf 2214830101) (lf 819749697295401004) (lf 2214830101) (lf 2214830101)) (node (lf 1026930679425286276) (lf 136347898544186) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1648386740367212622) (lf 138001997414432) (lf 1648386740367212622) (lf 1648386740367212622)) (node (lf 126452897726522) (lf 7453376409769309945894) (lf 126452897726522) (lf 126452897726522))) (node (node (lf 125906229436549) (lf 8264961099116549947444) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 1008916274136957000) (lf 44535388872717) (lf 44535388872717)) (node (lf 1157561459784024256) (lf 7305577260705321746440) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 8412526029114077249560)))) (node (node (node (node (lf 548899) (lf 1116976278525132824) (lf 548899) (lf 548899)) (node (lf 1351817) (lf 8412580087702768582708) (lf 1351817) (lf 1351817)) (node (lf 999913480378728646) (lf 9150666034429723279432) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3293449) (lf 114358336749576) (lf 3293449) (lf 3293449))) (node (node (lf 774704907278172292) (lf 774704906270769180) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3557187603) (lf 864791191127326774) (lf 3557187603) (lf 3557187603)) (node (lf 2040009) (lf 123153758814298) (lf 2040009) (lf 2040009)) (node (lf 3359035) (lf 7453178241490100633620) (lf 3359035) (lf 3359035))) (node (node (lf 1252047979033059346) (lf 8486466129995403804700) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 864796144030826654) (lf 963880277192015930) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848296484) (lf 1130514566540247052) (lf 195719848296484) (lf 195719848296484)) (node (lf 3187075) (lf 108861986488346) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293657) (lf 8855301941074556616748) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 8486466149786613104704) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056403) (lf 1130514568285077542) (lf 2056403) (lf 2056403)) (node (lf 126453166162010) (lf 111063828348996) (lf 126453166162010) (lf 126453166162010)))) (node (node (node (lf 1089541) (lf 900803496814116888) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 98962086920244) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353743) (lf 136347495645260) (lf 132506252353743) (lf 132506252353743)) (node (lf 3277077) (lf 6051207673089068548108) (lf 3277077) (lf 3277077))) (node (node (lf 7600842271574581133446) (lf 819740900128636956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915996995749) (lf 1008906378532192310) (lf 103915996995749) (lf 103915996995749)) (node (lf 794653) (lf 8855464099248444571744) (lf 794653) (lf 794653)) (node (lf 3260743) (lf 114359142055956) (lf 3260743) (lf 3260743))) (node (node (lf 1261025489527685140) (lf 1008892086894460956) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1153027620231151792) (lf 8456339514) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16712081639) (lf 137998775877654) (lf 16712081639) (lf 16712081639)) (node (lf 1080947482513244184) (lf 14898937888) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 12013854883) (lf 963864884297777196) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 1026926275271098432) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712130791) (lf 1130525564072607792) (lf 16712130791) (lf 16712130791)) (node (lf 136348771008632) (lf 8191264200311683235902) (lf 136348771008632) (lf 136348771008632)))) (node (node (node (lf 11074117765) (lf 83569997987864) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 1080962874132348980) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 131948912394316) (lf 14430134467) (lf 14430134467)) (node (lf 3277089) (lf 891789696731185164) (lf 3277089) (lf 3277089))) (node (node (lf 10403111059) (lf 85770363158556) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 100062672404534) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269340878) (lf 1117019159479009382) (lf 123160269340878) (lf 123160269340878)) (node (lf 3539287) (lf 6494019608349008805910) (lf 3539287) (lf 3539287))) (node (node (lf 711654513434574986) (lf 810742496027377708) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 1035953265466703930) (lf 15235375299) (lf 15235375299)) (node (lf 131957302001836) (lf 16845586458) (lf 131957302001836) (lf 131957302001836)) (node (lf 94567329153068) (lf 122056797306916) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 15369281699) (lf 1026915281496997932) (lf 15369281699) (lf 15369281699)) (node (lf 12175328519692063694914) (lf 109958276939848) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2056381) (lf 1130517869235929162) (lf 2056381) (lf 2056381)) (lf 6715389545532692463640))) (node (node (node (lf 1155211) (lf 8855473066865280729112) (lf 1155211) (lf 1155211)) (node (lf 16174686383) (lf 963870381587251254) (lf 16174686383) (lf 16174686383)) (node (lf 14967038151) (lf 8486529212276024311894) (lf 14967038151) (lf 14967038151)) (node (lf 3178801) (lf 7231979437793722482700) (lf 3178801) (lf 3178801))) (node (node (lf 99516339658901) (lf 8486403079600620503068) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953559221) (lf 1080963973644107830) (lf 12953559221) (lf 12953559221)) (node (lf 6913040483) (lf 1130500272620437512) (lf 6913040483) (lf 6913040483)) (node (lf 3285391) (lf 7674755344256643710998) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 900814488306401324) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 8412616123096857378880) (lf 47834058006599) (lf 47834058006599)) (node (lf 7583965233) (lf 1130494776941264932) (lf 7583965233) (lf 7583965233)) (node (lf 9329164346) (lf 96768432144426) (lf 9329164346) (lf 9329164346))) (node (node (lf 161631833481250) (lf 819754096684089396) (lf 161631833481250) (lf 161631833481250)) (node (lf 5436465227) (lf 1117002666804461640) (lf 5436465227) (lf 5436465227)) (node (lf 3219847) (lf 693629111553441800) (lf 3219847) (lf 3219847)) (lf 819738698957897752)))) (node (node (node (node (lf 1204357) (lf 7896071238244798824472) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 9150449850652492824628) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843434573) (lf 1008923970718318668) (lf 62127843434573) (lf 62127843434573)) (node (lf 3244301) (lf 7674701293364533772296) (lf 3244301) (lf 3244301))) (node (node (lf 1302673) (lf 810733699934355484) (lf 1302673) (lf 1302673)) (node (lf 12282405043) (lf 900819986133090358) (lf 12282405043) (lf 12282405043)) (node (lf 6376087635) (lf 125352782102618) (lf 6376087635) (lf 6376087635)) (node (lf 3277119) (lf 855765297221861396) (lf 3277119) (lf 3277119))) (node (node (lf 118209782145171) (lf 1008892084881145884) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 109958276907066) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024071) (lf 1130488178797658132) (lf 6913024071) (lf 6913024071)) (node (lf 3383707) (lf 7453376403172240179226) (lf 3383707) (lf 3383707))) (node (node (lf 1297089473536073752) (lf 7896107278036934131756) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1477224663142154308) (lf 1008911876090445888) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1728691) (lf 16845717546) (lf 1728691) (lf 1728691)) (node (lf 9060728922) (lf 114362497499206) (lf 9060728922) (lf 9060728922)))) (node (node (node (lf 4630585349) (lf 1026904284635693080) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 98963160662068) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322158224) (lf 123152416637004) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3277079) (lf 7305586270103599759372) (lf 3277079) (lf 3277079))) (node (node (lf 11879456905) (lf 819740901202378780) (lf 11879456905) (lf 11879456905)) (node (lf 103366241173668) (lf 1080963973643862070) (lf 103366241173668) (lf 103366241173668)) (node (lf 53332690034775) (lf 1080987063388291168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457353) (lf 7674737328758622568468) (lf 3457353) (lf 3457353))) (node (node (lf 10268893321) (lf 1026906485403975708) (lf 10268893321) (lf 10268893321)) (node (lf 4765294659) (lf 117654858416186) (lf 4765294659) (lf 4765294659)) (node (lf 1974501) (lf 1130500273559961622) (lf 1974501) (lf 1974501)) (node (lf 85771235721244) (lf 936856480001851424) (lf 85771235721244) (lf 85771235721244))) (node (node (lf 1351717) (lf 963864886713696300) (lf 1351717) (lf 1351717)) (node (lf 1712329) (lf 8855473088855513284672) (lf 1712329) (lf 1712329)) (node (lf 16577650871) (lf 16846028880) (lf 16577650871) (lf 16577650871)) (node (lf 7379400274593406222360) (lf 8191264204709729747014) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 13221798021) (lf 8412724187497681911832) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 8486511179185817124916) (lf 12819226791) (lf 12819226791)) (node (lf 1613973) (lf 131949851967564) (lf 1613973) (lf 1613973)) (node (lf 3260709) (lf 7305658327697637818380) (lf 3260709) (lf 3260709))) (node (node (lf 14161240211) (lf 864776896402423836) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 8412724203990356328502) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926440472734) (lf 1117019159881777254) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277151) (lf 107762206408726) (lf 3277151) (lf 3277151))) (node (node (lf 1286173) (lf 810742499382820908) (lf 1286173) (lf 1286173)) (node (lf 55530505150531) (lf 126450951569466) (lf 55530505150531) (lf 55530505150531)) (node (lf 8523751527) (lf 1130514567479771162) (lf 8523751527) (lf 8523751527)) (node (lf 963870384875814966) (lf 96768163708966) (lf 963870384875814966) (lf 963870384875814966))) (node (node (lf 12148121765) (lf 1080958476085968940) (lf 12148121765) (lf 12148121765)) (node (lf 13624688778) (lf 963880277460566088) (lf 13624688778) (lf 13624688778)) (node (lf 140754267504828) (lf 5682227753418909384712) (lf 140754267504828) (lf 140754267504828)) (lf 8486276976612030644248))) (node (node (node (lf 1155085) (lf 83571340296216) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 1035927976698921014) (lf 16174686381) (lf 16174686381)) (node (lf 16577650839) (lf 1035945569153761366) (lf 16577650839) (lf 16577650839)) (node (lf 3309873) (lf 7453376395475658784780) (lf 3309873) (lf 3309873))) (node (node (lf 12147957909) (lf 900805695837372444) (lf 12147957909) (lf 12147957909)) (node (lf 12685058205) (lf 900825483422728250) (lf 12685058205) (lf 12685058205)) (node (lf 7181459523) (lf 1130512367248523272) (lf 7181459523) (lf 7181459523)) (node (lf 3482023) (lf 855768595756744730) (lf 3482023) (lf 3482023))) (node (node (lf 846763051944411276) (lf 1008900880973905964) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12027664488512367419458) (lf 9150485886046581620800) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17248952529) (lf 1130507971080994852) (lf 17248952529) (lf 17248952529)) (node (lf 109960491532360) (lf 7231979454286396899370) (lf 109960491532360) (lf 109960491532360))) (node (node (lf 12282290339) (lf 963869282075623476) (lf 12282290339) (lf 12282290339)) (node (lf 5302214727) (lf 8855446071655795523656) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 936823494652723208) (lf 3293443) (lf 3293443)) (lf 8412535036313332006936)))) (node (node (node (node (lf 1335431) (lf 864774699795087384) (lf 1335431) (lf 1335431)) (node (lf 1342130966965354539) (lf 900818887560986676) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 53331750395977) (lf 1080981565829988428) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162383) (lf 7674737322161552801800) (lf 3162383) (lf 3162383))) (node (node (lf 1433739) (lf 8412526031313100505116) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 8412616117599299239990) (lf 12282388627) (lf 12282388627)) (node (lf 6107521051) (lf 126452293746778) (lf 6107521051) (lf 6107521051)) (node (lf 3440961) (lf 936830091722489876) (lf 3440961) (lf 3440961))) (node (node (lf 7896026202252887867526) (lf 1080949679992815644) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 175926223028272) (lf 117653516156986) (lf 175926223028272) (lf 175926223028272)) (node (lf 6912794663) (lf 1130496974890811412) (lf 6912794663) (lf 6912794663)) (node (lf 3539327) (lf 11140382752) (lf 3539327) (lf 3539327))) (node (node (lf 6644080675) (lf 900814490588217388) (lf 6644080675) (lf 6644080675)) (node (lf 114912455614661) (lf 1080969471202115648) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121147479) (lf 1130514568553513002) (lf 8121147479) (lf 8121147479)) (node (lf 1080987064931844192) (lf 122059750096976) (lf 1080987064931844192) (lf 1080987064931844192)))) (node (node (node (lf 2483200005) (lf 1116976278525280280) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577741) (lf 963869282344288308) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898621072) (lf 125351439925324) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3195163) (lf 7231817308207136849932) (lf 3195163) (lf 3195163))) (node (node (lf 1204243) (lf 900805692213379100) (lf 1204243) (lf 1204243)) (node (lf 103366241058964) (lf 8412679167994082541622) (lf 103366241058964) (lf 103366241058964)) (node (lf 52232909938767) (lf 1117015861346893920) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342667) (lf 84672461881366) (lf 3342667) (lf 3342667))) (node (node (lf 50029725442067) (lf 1116978477548781596) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 126450683035706) (lf 13356277955) (lf 13356277955)) (node (lf 1974473) (lf 1130514567211335702) (lf 1974473) (lf 1974473)) (node (lf 1080949681804935196) (lf 936859778536783904) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 29140078338053) (lf 94565114265644) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 105561572851776) (lf 1663051) (lf 1663051)) (node (lf 25233924214) (lf 1130514569895690302) (lf 25233924214) (lf 25233924214)) (lf 8264843990133075312664))) (node (node (node (lf 1630343) (lf 9150593950447406153752) (lf 1630343) (lf 1630343)) (node (lf 167130062790700) (lf 1026919679543509044) (lf 167130062790700) (lf 167130062790700)) (node (lf 52232641372183) (lf 117654858448982) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260711) (lf 7453250294686092181516) (lf 3260711) (lf 3260711))) (node (node (lf 29138736029701) (lf 864776897476165660) (lf 29138736029701) (lf 29138736029701)) (node (lf 1107986125593821334) (lf 1008906380545622070) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338081) (lf 1117024657439916144) (lf 6510338081) (lf 6510338081)) (node (lf 3375461) (lf 122055857782806) (lf 3375461) (lf 3375461))) (node (node (lf 15944730714125) (lf 819749695282135084) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495683) (lf 131948912394298) (lf 13490495683) (lf 13490495683)) (node (lf 7181492303) (lf 137999849668640) (lf 7181492303) (lf 7181492303)) (node (lf 9328869434) (lf 111061815083046) (lf 9328869434) (lf 9328869434))) (node (node (lf 15369412773) (lf 819754092120686644) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 963880278534307912) (lf 44535388921869) (lf 44535388921869)) (node (lf 17249018049) (lf 5682263782215928414216) (lf 17249018049) (lf 17249018049)) (lf 774702707247513624))) (node (node (node (lf 1207006484530044932) (lf 774704901707366428) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 16174817457) (lf 100064014319670) (lf 16174817457) (lf 16174817457)) (node (lf 1761481) (lf 1117010363385987158) (lf 1761481) (lf 1761481)) (node (lf 3473717) (lf 7305586274501646270484) (lf 3473717) (lf 3473717))) (node (node (lf 12147925125) (lf 1026906483658948636) (lf 12147925125) (lf 12147925125)) (node (lf 69823350956091) (lf 1008911876090232890) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 1130485979237498892) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 936833390257373210) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 1116987273641410604) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 1008911876090331200) (lf 127007486189767) (lf 127007486189767)) (node (lf 811059) (lf 1130517866685792292) (lf 811059) (lf 811059)) (node (lf 109960491778120) (lf 114361021104176) (lf 109960491778120) (lf 109960491778120))) (node (node (lf 11879637157) (lf 1035926877187293236) (lf 11879637157) (lf 11879637157)) (node (lf 647239) (lf 9150611991234194735176) (lf 647239) (lf 647239)) (node (lf 3482023) (lf 8191102041038283653128) (lf 3482023) (lf 3482023)) (lf 819738703521300504))))) (node (node (node (node (node (lf 548869) (lf 1026904284635545624) (lf 548869) (lf 548869)) (node (lf 1368201) (lf 864790089602433076) (lf 1368201) (lf 1368201)) (node (lf 13893198023) (lf 1080973869248757832) (lf 13893198023) (lf 13893198023)) (node (lf 3211529) (lf 107761266884616) (lf 3211529) (lf 3211529))) (node (node (lf 702640716170477700) (lf 8412490002516081475612) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3691421747) (lf 8265006136212335362102) (lf 3691421747) (lf 3691421747)) (node (lf 1843401) (lf 123152416637018) (lf 1843401) (lf 1843401)) (node (lf 3473719) (lf 7010456383720266088468) (lf 3473719) (lf 3473719))) (node (node (lf 47832446984211) (lf 85770363306012) (lf 47832446984211) (lf 47832446984211)) (node (lf 1432213954964701238) (lf 1116998268757737530) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 195719848542276) (lf 16845471756) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473785) (lf 8191120065332397817882) (lf 3473785) (lf 3473785))) (node (node (lf 35736342732825) (lf 8412580083304722071596) (lf 35736342732825) (lf 35736342732825)) (node (lf 8486466157489772093574) (lf 1116998268757835840) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2023635) (lf 1130507971215212582) (lf 2023635) (lf 2023635)) (node (lf 9060728908) (lf 114361960628286) (lf 9060728908) (lf 9060728908)))) (node (node (node (lf 1597587) (lf 900803495471939608) (lf 1597587) (lf 1597587)) (node (lf 95668988559498) (lf 9150485879449511854132) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396716465226540220488) (lf 126450683035724) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 3326223) (lf 7010429357724455305228) (lf 3326223) (lf 3326223))) (node (node (lf 1433759) (lf 7379517370382741323804) (lf 1433759) (lf 1433759)) (node (lf 169328347856916) (lf 900819989488533558) (lf 169328347856916) (lf 169328347856916)) (node (lf 745549) (lf 131949851967578) (lf 745549) (lf 745549)) (node (lf 3162439) (lf 104463537258516) (lf 3162439) (lf 3162439))) (node (node (lf 13745439023113) (lf 1008892085552283676) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624304816) (lf 7114162234) (lf 106115624304816) (lf 106115624304816)) (node (lf 1108012517094375590) (lf 1130517865612050452) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1008889888475185176) (lf 13288128544) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 12013838499) (lf 1035922479140929580) (lf 12013838499) (lf 12013838499)) (node (lf 1646791) (lf 8855446067257749012544) (lf 1646791) (lf 1646791)) (node (lf 7986798679) (lf 1130512369932877872) (lf 7986798679) (lf 7986798679)) (node (lf 131950724382826) (lf 7674737351848366751806) (lf 131950724382826) (lf 131950724382826)))) (node (node (node (lf 11074084997) (lf 963853890255241240) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1008905279020679220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761491) (lf 1080990361923141708) (lf 1761491) (lf 1761491)) (node (lf 3178785) (lf 9395503116) (lf 3178785) (lf 3178785))) (node (node (lf 10403094675) (lf 1035913683047759900) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 1008906378532306998) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357932669026382) (lf 1080989263351119972) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3342673) (lf 6272631657866327261206) (lf 3342673) (lf 3342673))) (node (node (lf 1270064576834273307) (lf 6715425585324827770924) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 14161600707) (lf 123152416636986) (lf 14161600707) (lf 14161600707)) (node (lf 16175177957) (lf 1130494776270176282) (lf 16175177957) (lf 16175177957)) (node (lf 94567328989228) (lf 93469494558756) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 10773348923200854310916) (lf 8855446056262632734764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979607107) (lf 1008916274136842312) (lf 58829979607107) (lf 58829979607107)) (node (lf 2105593) (lf 1130514570432561222) (lf 2105593) (lf 2105593)) (lf 9150287705672744402968))) (node (node (node (lf 145140366901257) (lf 9150611964845915668504) (lf 145140366901257) (lf 145140366901257)) (node (lf 11879702701) (lf 864791188308705334) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248573974) (lf 8855446079352376918102) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260715) (lf 111060070252556) (lf 3260715) (lf 3260715))) (node (node (lf 10537312403) (lf 900805693421453340) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814629418) (lf 1035927976967716918) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17248821457) (lf 1130493675550572552) (lf 17248821457) (lf 17248821457)) (node (lf 3457383) (lf 8191237156723686408214) (lf 3457383) (lf 3457383))) (node (node (lf 86322065875085) (lf 8855256905078282829868) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 7896107289032050409536) (lf 1630279) (lf 1630279)) (node (lf 1648386740367179854) (lf 138002265882656) (lf 1648386740367179854) (lf 1648386740367179854)) (node (lf 9329000506) (lf 7674737338654227218470) (lf 9329000506) (lf 9329000506))) (node (node (lf 8412526040113556504708) (lf 8412535051706494795828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448781) (lf 1026930672914874440) (lf 5436448781) (lf 5436448781)) (node (lf 3162371) (lf 7674512142180183867400) (lf 3162371) (lf 3162371)) (lf 8486313005409049673752)))) (node (node (node (node (lf 1161964990027153412) (lf 83571339903000) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1450121) (lf 8486367063997741006900) (lf 1450121) (lf 1450121)) (node (lf 1712209) (lf 1080973870188331080) (lf 1712209) (lf 1712209)) (node (lf 3326217) (lf 122054918258696) (lf 3326217) (lf 3326217))) (node (node (lf 2211918) (lf 6715425576528734748700) (lf 2211918) (lf 2211918)) (node (lf 3959873587) (lf 8855301946572114755638) (lf 3959873587) (lf 3959873587)) (node (lf 1646745) (lf 125351439925338) (lf 1646745) (lf 1646745)) (node (lf 3391803) (lf 7674539170375017906196) (lf 3391803) (lf 3391803))) (node (node (lf 100615582834835) (lf 963856089278496796) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565935550638) (lf 109957203165242) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369543845) (lf 1130517865075179532) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 111061009776666) (lf 3219847) (lf 3219847))) (node (node (lf 1297071879269613592) (lf 9150449846254446313516) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 40136939708425) (lf 963875880487796800) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056371) (lf 1130517866820010022) (lf 2056371) (lf 2056371)) (node (lf 9060565082) (lf 114362363281476) (lf 9060565082) (lf 9060565082)))) (node (node (node (lf 872488965) (lf 963853888912982040) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1008905279020564532) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353737) (lf 8456454220) (lf 132506252353737) (lf 132506252353737)) (node (lf 3162391) (lf 6272568601973985820684) (lf 3162391) (lf 3162391))) (node (node (lf 9731940489) (lf 8264961085922410414108) (lf 9731940489) (lf 9731940489)) (node (lf 103915996995733) (lf 1026920777310109750) (lf 103915996995733) (lf 103915996995733)) (node (lf 630813) (lf 1026943868799320160) (lf 630813) (lf 630813)) (node (lf 3293511) (lf 122055723565076) (lf 3293511) (lf 3293511))) (node (node (lf 1261025489527685128) (lf 8486529180390187106332) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 140750441922736) (lf 117653784674362) (lf 140750441922736) (lf 140750441922736)) (node (lf 1974503) (lf 1130493676490096662) (lf 1974503) (lf 1974503)) (node (lf 1116976279532273688) (lf 882809985133166624) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 12013887651) (lf 8412679162496524402732) (lf 12013887651) (lf 12013887651)) (node (lf 1646789) (lf 8855464081656258527296) (lf 1646789) (lf 1646789)) (node (lf 16712130743) (lf 16845881406) (lf 16712130743) (lf 16712130743)) (node (lf 6346382606463792283672) (lf 8191291221909447508030) (lf 6346382606463792283672) (lf 6346382606463792283672)))) (node (node (node (lf 13221601413) (lf 1080947480969560088) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 1116991671688183860) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 136347495776332) (lf 14430134419) (lf 14430134419)) (node (lf 3178789) (lf 909804095509102604) (lf 3178789) (lf 3178789))) (node (node (lf 12013723795) (lf 7379562406379015110684) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1080963973643976758) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926440472734) (lf 126452293779558) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178845) (lf 93468555034646) (lf 3178845) (lf 3178845))) (node (node (lf 86871888846986) (lf 7896017206044386557996) (lf 86871888846986) (lf 86871888846986)) (node (lf 8338874188302428700867) (lf 125351439925306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584178279) (lf 1130507970409906202) (lf 7584178279) (lf 7584178279)) (node (lf 1008905281637974068) (lf 7231979450987862016036) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 99517413499043) (lf 1035922479409578028) (lf 99517413499043) (lf 99517413499043)) (node (lf 13826089154) (lf 1080973869248512072) (lf 13826089154) (lf 13826089154)) (node (lf 2105581) (lf 1130525565817438282) (lf 2105581) (lf 2105581)) (lf 7379472332187444281368))) (node (node (node (lf 1269899) (lf 1035911485635477528) (lf 1269899) (lf 1269899)) (node (lf 132504104607919) (lf 100061598400566) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038103) (lf 1026938369899003990) (lf 14967038103) (lf 14967038103)) (node (lf 3211569) (lf 7305766414088694906892) (lf 3211569) (lf 3211569))) (node (node (lf 10537345173) (lf 900805694495195164) (lf 10537345173) (lf 10537345173)) (node (lf 12953559213) (lf 100064014712886) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 16845438984) (lf 7181475939) (lf 7181475939)) (node (lf 3309935) (lf 8191264178321450680342) (lf 3309935) (lf 3309935))) (node (node (lf 86321998758028) (lf 94563100737580) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630151028807) (lf 8486403099391829803072) (lf 56630151028807) (lf 56630151028807)) (node (lf 202317723467824) (lf 1130496975964553252) (lf 202317723467824) (lf 202317723467824)) (node (lf 105562445267008) (lf 107763548586026) (lf 105562445267008) (lf 105562445267008))) (node (node (lf 161635054706722) (lf 864790088797077556) (lf 161635054706722) (lf 161635054706722)) (node (lf 5436465223) (lf 109959619231816) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 7453178234893030866952) (lf 3227907) (lf 3227907)) (lf 7084369463003828371480)))) (node (node (node (node (lf 1335429) (lf 8412580072309605793816) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 864790092957876276) (lf 58827831861283) (lf 58827831861283)) (node (lf 53331750412361) (lf 1026938369496236108) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260685) (lf 8191210127429340741640) (lf 3260685) (lf 3260685))) (node (node (lf 1433745) (lf 7896017197248293535772) (lf 1433745) (lf 1433745)) (node (lf 12148170915) (lf 7896107283534492270646) (lf 12148170915) (lf 12148170915)) (node (lf 6376087627) (lf 126450951569498) (lf 6376087627) (lf 6376087627)) (node (lf 3309887) (lf 882786895388737556) (lf 3309887) (lf 3309887))) (node (node (lf 118209782210711) (lf 1026906483659063324) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015575691422) (lf 1080973869248479290) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913024039) (lf 137998641659924) (lf 6913024039) (lf 6913024039)) (node (lf 3408255) (lf 7674755346455666966554) (lf 3408255) (lf 3408255))) (node (node (lf 1335331) (lf 900814489514475564) (lf 1335331) (lf 1335331)) (node (lf 12101424440460528091144) (lf 1026926274868363328) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1126035161941164210) (lf 1130507971483648042) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 9329164378) (lf 122059079008326) (lf 9329164378) (lf 9329164378)))) (node (node (node (lf 1409392645) (lf 1035911484024651800) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 1080962874132234292) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080978823360086160) (lf 1080987063388209228) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293463) (lf 6272586616372495335436) (lf 3293463) (lf 3293463))) (node (node (lf 14026940553) (lf 8855256896282189807644) (lf 14026940553) (lf 14026940553)) (node (lf 103366241173652) (lf 100064014467126) (lf 103366241173652) (lf 103366241173652)) (node (lf 53332690034767) (lf 123153758896224) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490121) (lf 8191246162823429537812) (lf 3490121) (lf 3490121))) (node (node (lf 10268876937) (lf 1035913683316555804) (lf 10268876937) (lf 10268876937)) (node (lf 5033730115) (lf 117656200593466) (lf 5033730115) (lf 5033730115)) (node (lf 2040037) (lf 16845553686) (lf 2040037) (lf 2040037)) (node (lf 85771235835932) (lf 999906875724562464) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 29140078338083) (lf 1008900880974168108) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027399305) (lf 1035933475868033088) (lf 14027399305) (lf 14027399305)) (node (lf 1117028512710705334) (lf 16846143582) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 702645109854011416) (lf 8191291228506517274698) (lf 702645109854011416) (lf 702645109854011416)))) (node (node (node (lf 1122439) (lf 8486511163792654336024) (lf 1122439) (lf 1122439)) (node (lf 855780697969082534) (lf 8855446060660679245876) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14094467220) (lf 136347898544204) (lf 14094467220) (lf 14094467220)) (node (lf 3162407) (lf 7453232280287582666764) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 8265006121918684200988) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 8486511180285328752694) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609909481630) (lf 1117024657037197418) (lf 122609909481630) (lf 122609909481630)) (node (lf 3318163) (lf 108861718052886) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 819749694074175532) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 1080990361923141690) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584145487) (lf 1130517866014703642) (lf 7584145487) (lf 7584145487)) (node (lf 1008906381149601846) (lf 104464745218086) (lf 1008906381149601846) (lf 1008906381149601846))) (node (node (lf 11611185285) (lf 94566456573996) (lf 11611185285) (lf 11611185285)) (node (lf 113263322349706) (lf 8265105225299742343240) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523604031) (lf 630578716770140168) (lf 8523604031) (lf 8523604031)) (lf 774702705905336344))) (node (node (node (lf 42334217805837) (lf 9150666008041444212760) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607917) (lf 100062672142390) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 8855473100950141190230) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375413) (lf 8191264172823892541452) (lf 3375413) (lf 3375413))) (node (node (lf 99516339626117) (lf 963856087936237596) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 105558217064506) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 1130514566271811592) (lf 15504023779) (lf 15504023779)) (node (lf 3359091) (lf 882790193923620890) (lf 3359091) (lf 3359091))) (node (node (lf 103364630315148) (lf 1035922479140782124) (lf 103364630315148) (lf 103364630315148)) (node (lf 12027736546106405347394) (lf 900825487046672448) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16174948529) (lf 1130511269615927332) (lf 16174948529) (lf 16174948529)) (node (lf 109960223211592) (lf 104465416306736) (lf 109960223211592) (lf 109960223211592))) (node (node (lf 12282355879) (lf 98962086772788) (lf 12282355879) (lf 12282355879)) (node (lf 6375989323) (lf 9150593976835685220424) (lf 6375989323) (lf 6375989323)) (node (lf 3318163) (lf 7231862342004387381256) (lf 3318163) (lf 3318163)) (lf 8486322012608304431128)))) (node (node (node (node (lf 1597575) (lf 900803493458673688) (lf 1597575) (lf 1597575)) (node (lf 1342130966965346338) (lf 8265042163909842763828) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 62127843418185) (lf 1117010363385823308) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211535) (lf 8191246156226359771144) (lf 3211535) (lf 3211535))) (node (node (lf 1695883) (lf 8486313007608072929308) (lf 1695883) (lf 1695883)) (node (lf 819754100241744018) (lf 8486403093894271664182) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232909905947) (lf 131948912394330) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522881) (lf 999880487445200916) (lf 3522881) (lf 3522881))) (node (node (lf 7896026205551489900678) (lf 1116978477548650524) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 175926223028256) (lf 6040420410) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400238163494748198) (lf 1130500273425743892) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 900803497418096664) (lf 909818389160312864) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 2886000675) (lf 900814491930394668) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 1116998268757950528) (lf 13490512069) (lf 13490512069)) (node (lf 8121147447) (lf 1130517867088445482) (lf 8121147447) (lf 8121147447)) (node (lf 1117015861950873696) (lf 7305793463174249873470) (lf 1117015861950873696) (lf 1117015861950873696)))) (node (node (node (lf 4630683653) (lf 83571340050456) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 8265105214304626065460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1080989262411497548) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 7305604284502109274124) (lf 3244315) (lf 3244315))) (node (node (lf 1543675923) (lf 85767007715356) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8486466144289054965814) (lf 1499191) (lf 1499191)) (node (lf 69825364451415) (lf 9150621013826612281444) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391821) (lf 10066591766) (lf 3391821) (lf 3391821))) (node (node (lf 50031738724379) (lf 85770363551772) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 7114276922) (lf 13624713411) (lf 13624713411)) (node (lf 2040009) (lf 1130517865746268182) (lf 2040009) (lf 2040009)) (node (lf 1116978478555529244) (lf 999910174259494944) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 55528894341157) (lf 1080958476085837868) (lf 55528894341157) (lf 55528894341157)) (node (lf 50033081294923) (lf 1080969472141819968) (lf 50033081294923) (lf 50033081294923)) (node (lf 25233924214) (lf 1130517868430622782) (lf 25233924214) (lf 25233924214)) (lf 8412417942723020161048))) (node (node (node (lf 1122313) (lf 1008889887871205400) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154988) (lf 8855473082258443518004) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 65426780905495) (lf 1080981565830021206) (lf 65426780905495) (lf 65426780905495)) (node (lf 3309863) (lf 8191120057635816423436) (lf 3309863) (lf 3309863))) (node (node (lf 10182728842672787832836) (lf 8855301932278463594524) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974220062870) (lf 8486529194683838267446) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332689952801) (lf 1130480481410842632) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391845) (lf 7453340372176197894166) (lf 3391845) (lf 3391845))) (node (node (lf 1946378261) (lf 7896026213243641315372) (lf 1946378261) (lf 1946378261)) (node (lf 15369543875) (lf 136347495776314) (lf 15369543875) (lf 15369543875)) (node (lf 8523702351) (lf 138000118136864) (lf 8523702351) (lf 8523702351)) (node (lf 123154362794042) (lf 114360350015526) (lf 123154362794042) (lf 123154362794042))) (node (node (lf 99517413499013) (lf 7379517383576880857140) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167996997) (lf 8855401035659521736776) (lf 5167996997) (lf 5167996997)) (node (lf 17248952545) (lf 666607513789169672) (lf 17248952545) (lf 17248952545)) (lf 810731499703140376))) (node (node (node (lf 1207006484530167821) (lf 7379472334386467536924) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686353) (lf 7379562420672666271798) (lf 16174686353) (lf 16174686353)) (node (lf 2040023) (lf 117656200757334) (lf 2040023) (lf 2040023)) (node (lf 3522869) (lf 7674521155976508391444) (lf 3522869) (lf 3522869))) (node (node (lf 6641530511650192507012) (lf 1035913683047907356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 69823350956087) (lf 1026926274868150330) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 1130488178260787212) (lf 15504007331) (lf 15504007331)) (node (lf 3375481) (lf 7453223280784909303834) (lf 3375481) (lf 3375481))) (node (node (lf 12819095703) (lf 94566456180780) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 1026926274868248640) (lf 127008023044291) (lf 127008023044291)) (node (lf 679987) (lf 1130525563267301412) (lf 679987) (lf 679987)) (node (lf 9328869452) (lf 122057602613296) (lf 9328869452) (lf 9328869452))) (node (node (lf 11208532105) (lf 1080962874132086836) (lf 11208532105) (lf 11208532105)) (node (lf 778319) (lf 1026930674659786824) (lf 778319) (lf 778319)) (node (lf 3514795) (lf 7231889363602151653384) (lf 3514795) (lf 3514795)) (lf 864774695634288664))))) (node (node (node (node (node (lf 286739) (lf 83569997725720) (lf 286739) (lf 286739)) (node (lf 11879620745) (lf 7896071253637961613364) (lf 11879620745) (lf 11879620745)) (node (lf 14966972619) (lf 1117002666804592712) (lf 14966972619) (lf 14966972619)) (node (lf 3227913) (lf 108860778528776) (lf 3227913) (lf 3227913))) (node (node (lf 774698310208405636) (lf 8486276978811053899804) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 8412580088802280210486) (lf 3959857203) (lf 3959857203)) (node (lf 2040033) (lf 1080987063388209242) (lf 2040033) (lf 2040033)) (node (lf 3506487) (lf 7231817312605183361044) (lf 3506487) (lf 3506487))) (node (node (lf 1252030384833749010) (lf 8265105201110486532124) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 106115691372719) (lf 105561572507706) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848542244) (lf 1130507969470382092) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506553) (lf 96767358402586) (lf 3506553) (lf 3506553))) (node (node (lf 53328528777241) (lf 8486367059599694495788) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466157489704943750) (lf 105561572606016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023603) (lf 1130511269750145062) (lf 2023603) (lf 2023603)) (node (lf 1008923973335646294) (lf 122058542137406) (lf 1008923973335646294) (lf 1008923973335646294)))) (node (node (node (lf 1597603) (lf 8855337958876459368472) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 900818889976905780) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771788) (lf 7114276940) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157))) (node (node (lf 1695903) (lf 819740899189112860) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 963870381587398710) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 745501) (lf 136347898544218) (lf 745501) (lf 745501)) (node (lf 3211591) (lf 108861583835156) (lf 3211591) (lf 3211591))) (node (node (lf 18143619768329) (lf 8855446047466539712540) (lf 18143619768329) (lf 18143619768329)) (node (lf 1153027620231151792) (lf 131948912148538) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16175128805) (lf 1130525562193559572) (lf 16175128805) (lf 16175128805)) (node (lf 1008889888743620632) (lf 13556596768) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 15235063971) (lf 94565114150956) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 1008911878103760960) (lf 13490512009) (lf 13490512009)) (node (lf 7986798647) (lf 1130514568956166192) (lf 7986798647) (lf 7986798647)) (node (lf 136348770959466) (lf 8191246185913173721150) (lf 136348770959466) (lf 136348770959466)))) (node (node (node (lf 13221568645) (lf 963853891597418520) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 1026919677798596660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 1117019159478976588) (lf 1728707) (lf 1728707)) (node (lf 3211553) (lf 855760899175350284) (lf 3211553) (lf 3211553))) (node (node (lf 12013707411) (lf 85769020981276) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1026920777310224438) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913288357382577635406) (lf 1117018060370149476) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3359063) (lf 6493992586751244533782) (lf 3359063) (lf 3359063))) (node (node (lf 1270064576834265106) (lf 810742494819418156) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 15235342531) (lf 1080987063388209210) (lf 15235342531) (lf 15235342531)) (node (lf 16175177901) (lf 1130496975293464602) (lf 16175177901) (lf 16175177901)) (node (lf 1080958477897957420) (lf 104464611000356) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 11611185315) (lf 1008900882987483180) (lf 11611185315) (lf 11611185315)) (node (lf 12175256455500821782594) (lf 1026930672914759752) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 2105595) (lf 1130517868967493702) (lf 2105595) (lf 2105595)) (lf 702645113209454616))) (node (node (node (lf 9731907717) (lf 1026904286380720152) (lf 9731907717) (lf 9731907717)) (node (lf 132503030849709) (lf 900819985864540214) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134471) (lf 9150593984532266614870) (lf 14430134471) (lf 14430134471)) (node (lf 3309867) (lf 114358605185036) (lf 3309867) (lf 3309867))) (node (node (lf 12147925139) (lf 8265042150715703230492) (lf 12147925139) (lf 12147925139)) (node (lf 1414164371814629402) (lf 8855473083357955145782) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140752589668560) (lf 1130494775062216712) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391851) (lf 7453376400973216923670) (lf 3391851) (lf 3391851))) (node (node (lf 103914386186389) (lf 819749698637578284) (lf 103914386186389) (lf 103914386186389)) (node (lf 47833655337027) (lf 900825484630753344) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648386739964526670) (lf 138002668584992) (lf 1648386739964526670) (lf 1648386739964526670)) (node (lf 131950724382778) (lf 8191264187117543702566) (lf 131950724382778) (lf 131950724382778))) (node (node (lf 1368103) (lf 8486322028001467220020) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 109958277054536) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3187075) (lf 82472499068936) (lf 3187075) (lf 3187075)) (lf 8855247886883911794712)))) (node (node (node (node (lf 1106053) (lf 7379562404179991855128) (lf 1106053) (lf 1106053)) (node (lf 96768164659336) (lf 864790091615698996) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535523156041) (lf 1117002667207360584) (lf 44535523156041) (lf 44535523156041)) (node (lf 3178765) (lf 7231979435594699227144) (lf 3178765) (lf 3178765))) (node (node (lf 1187979) (lf 810733698726395932) (lf 1187979) (lf 1187979)) (node (lf 3691405347) (lf 9150449851752004452406) (lf 3691405347) (lf 3691405347)) (node (lf 2039961) (lf 1080989262411497562) (lf 2039961) (lf 2039961)) (node (lf 3211583) (lf 765693303332274196) (lf 3211583) (lf 3211583))) (node (node (lf 100615985504407) (lf 8855401011470265925660) (lf 100615985504407) (lf 100615985504407)) (node (lf 105565935550622) (lf 1008916274136809530) (lf 105565935550622) (lf 105565935550622)) (node (lf 1062975421309026468) (lf 1130525561656688652) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3416479) (lf 122056126218266) (lf 3416479) (lf 3416479))) (node (node (lf 1297089471455658008) (lf 864785694911365164) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 44535120453641) (lf 8855401031261475225664) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859795) (lf 1130525563401519142) (lf 1859795) (lf 1859795)) (node (lf 9329000538) (lf 122058944790596) (lf 9329000538) (lf 9329000538)))) (node (node (node (lf 1409359877) (lf 83568924131352) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1026919677798481972) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 1026943867054456908) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211543) (lf 6493929530858903093260) (lf 3211543) (lf 3211543))) (node (node (lf 11879456909) (lf 8412535038512355262492) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 1035927976699068470) (lf 99517816152213) (lf 99517816152213)) (node (lf 1567305452923486236) (lf 8855473106447699329120) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3342663) (lf 7305793440084505690132) (lf 3342663) (lf 3342663))) (node (node (lf 84122774184073) (lf 1026906484061798428) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441906352) (lf 1008923970718318650) (lf 140750441906352) (lf 140750441906352)) (node (lf 2040039) (lf 1130494776001740822) (lf 2040039) (lf 2040039)) (node (lf 83571944439832) (lf 909831583300042784) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 15235113123) (lf 8486466138791496826924) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 1026926276613275712) (lf 13490495625) (lf 13490495625)) (node (lf 16577781975) (lf 16845946950) (lf 16577781975) (lf 16577781975)) (node (lf 6641530511643681980440) (lf 8191246189211708604484) (lf 6641530511643681980440) (lf 6641530511643681980440)))) (node (node (node (lf 11074183301) (lf 1116976278525394968) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 98964502954036) (lf 11745452199) (lf 11745452199)) (node (lf 1728709) (lf 8456585292) (lf 1728709) (lf 1728709)) (node (lf 3195173) (lf 936825693675978764) (lf 3195173) (lf 3195173))) (node (node (lf 14161207443) (lf 864776895462899740) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 1116992771199811638) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269340830) (lf 9150666050922397696102) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162463) (lf 96767089967126) (lf 3162463) (lf 3162463))) (node (node (lf 85772310036618) (lf 8264952087519248678956) (lf 85772310036618) (lf 85772310036618)) (node (lf 1613893) (lf 1080989262411497530) (lf 1613893) (lf 1613893)) (node (lf 8523751531) (lf 1130511268944838682) (lf 8523751531) (lf 8523751531)) (node (lf 1026919680415924276) (lf 93469628776486) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 125905692565667) (lf 8855473077860397006892) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263322349706) (lf 1117002666804346952) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105533) (lf 1130525566220091472) (lf 2105533) (lf 2105533)) (lf 774702704831594520))) (node (node (node (lf 1400971) (lf 1080947480969691160) (lf 1400971) (lf 1400971)) (node (lf 12953460909) (lf 1008906378532044854) (lf 12953460909) (lf 12953460909)) (node (lf 16577650887) (lf 8855464093750886432854) (lf 16577650887) (lf 16577650887)) (node (lf 3244337) (lf 7453340366678639755276) (lf 3244337) (lf 3244337))) (node (node (lf 99516071190661) (lf 8855337961075482624028) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559197) (lf 1080963974583681078) (lf 12953559197) (lf 12953559197)) (node (lf 6778806339) (lf 1130507969201946632) (lf 6778806339) (lf 6778806339)) (node (lf 3408241) (lf 765696601867157530) (lf 3408241) (lf 3408241))) (node (node (lf 103364630364308) (lf 963864884029112364) (lf 103364630364308) (lf 103364630364308)) (node (lf 56630687899719) (lf 900825485704495168) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177937) (lf 1130500274499485732) (lf 16175177937) (lf 16175177937)) (node (lf 105562445430848) (lf 108863060230186) (lf 105562445430848) (lf 105562445430848))) (node (node (lf 161635054829607) (lf 900818886352912436) (lf 161635054829607) (lf 161635054829607)) (node (lf 6376005711) (lf 8486511190180933402696) (lf 6376005711) (lf 6376005711)) (node (lf 3252619) (lf 9127067656) (lf 3252619) (lf 3252619)) (lf 7379517368183718068248)))) (node (node (node (node (lf 1597573) (lf 8486367048604578218008) (lf 1597573) (lf 1597573)) (node (lf 1342104577746755618) (lf 900818886621462580) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 62127843434569) (lf 1035945568885194828) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293453) (lf 7305793433487435923464) (lf 3293453) (lf 3293453))) (node (node (lf 1695889) (lf 810733700873879580) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 900819987072614454) (lf 12148170899) (lf 12148170899)) (node (lf 6376087579) (lf 1080990361923141722) (lf 6376087579) (lf 6376087579)) (node (lf 3350935) (lf 891794094777696276) (lf 3350935) (lf 3350935))) (node (node (lf 6715326495144419672198) (lf 1035913683048022044) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581121) (lf 1117002666804314170) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 1130493676355878932) (lf 56631493189671) (lf 56631493189671)) (node (lf 3441023) (lf 8191264180520473935898) (lf 3441023) (lf 3441023))) (node (node (lf 2617548835) (lf 8412616112101741101100) (lf 2617548835) (lf 2617548835)) (node (lf 1477220814650114056) (lf 1035933474257322048) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8523817079) (lf 1130511270018580522) (lf 8523817079) (lf 8523817079)) (node (lf 1026943869403299936) (lf 114362765934666) (lf 1026943869403299936) (lf 1026943869403299936)))) (node (node (node (lf 2483134469) (lf 83569997873176) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1116991671688069172) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 1117015860944044108) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3490073) (lf 84671790792716) (lf 3490073) (lf 3490073))) (node (node (lf 14027202705) (lf 819740902544556060) (lf 14027202705) (lf 14027202705)) (node (lf 99517749035156) (lf 963870381855916086) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825498701915) (lf 9150666047623862812768) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162443) (lf 8191264177221939052564) (lf 3162443) (lf 3162443))) (node (node (lf 84122707067016) (lf 8855473069064303984668) (lf 84122707067016) (lf 84122707067016)) (node (lf 5570601027) (lf 123151745499194) (lf 5570601027) (lf 5570601027)) (node (lf 1876169) (lf 1130507970141470742) (lf 1876169) (lf 1876169)) (node (lf 1026906486007955484) (lf 909835981346619424) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 55528357404707) (lf 1026915279752085548) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027399305) (lf 1080969471202246720) (lf 14027399305) (lf 14027399305)) (node (lf 2039929) (lf 1130511271360757822) (lf 2039929) (lf 2039929)) (lf 7895909108658213191704))) (node (node (node (lf 1237127) (lf 1008889886529028120) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 1008905281033994292) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1008923970718351446) (lf 1761367) (lf 1761367)) (node (lf 3211559) (lf 93467883945996) (lf 3211559) (lf 3211559))) (node (node (lf 29138736029715) (lf 8412580074508629049372) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107989974220161190) (lf 1008906379203444790) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 131949851967594) (lf 1843297) (lf 1843297)) (node (lf 3408225) (lf 111060741341206) (lf 3408225) (lf 3408225))) (node (node (lf 18143888236557) (lf 7084369473998944649260) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715013) (lf 1117019159478976570) (lf 55530236715013) (lf 55530236715013)) (node (lf 8523751503) (lf 1130525562596212762) (lf 8523751503) (lf 8523751503)) (node (lf 100064887291958) (lf 107763280150566) (lf 100064887291958) (lf 100064887291958))) (node (node (lf 15369347237) (lf 1080958477025542188) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 8412679177889687191624) (lf 44535388921925) (lf 44535388921925)) (node (lf 1720444884563509310) (lf 7231754255613330292744) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 8855211858086892765208))) (node (node (node (lf 1206988891270258692) (lf 1080947481909264408) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132503030833297) (lf 1080963973643714614) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 1035945570495938646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391797) (lf 8191291194421656813580) (lf 3391797) (lf 3391797))) (node (node (lf 10537312389) (lf 85767947386908) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 963875879145439290) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1130517864806744072) (lf 15369789635) (lf 15369789635)) (node (lf 3391859) (lf 891797393312579610) (lf 3391859) (lf 3391859))) (node (node (lf 10671579287) (lf 94565114003500) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504854519879) (lf 963875879145537600) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1153054011597390000) (lf 1130512369127571492) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 109960491647048) (lf 107763951239216) (lf 109960491647048) (lf 109960491647048))) (node (node (lf 15503646887) (lf 1008905279020417076) (lf 15503646887) (lf 15503646887)) (node (lf 647243) (lf 1008916276150272072) (lf 647243) (lf 647243)) (node (lf 3350935) (lf 91268592222216) (lf 3350935) (lf 3350935)) (lf 819738702179123224)))) (node (node (node (node (lf 1204363) (lf 900803494398197784) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 8412616116499787612212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 117656200593484) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244303) (lf 8191291192222633558024) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 8855247889082935050268) (lf 1302663) (lf 1302663)) (node (lf 1482805) (lf 900819988146356278) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 136347495776346) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 91269397528596) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 85770363420700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926222913568) (lf 123151745384506) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007367) (lf 1130507970007253012) (lf 15504007367) (lf 15504007367)) (node (lf 83571944030232) (lf 11811553312) (lf 83571944030232) (lf 83571944030232))) (node (node (lf 3422871587) (lf 94564040409132) (lf 3422871587) (lf 3422871587)) (node (lf 13490512069) (lf 105561572720704) (lf 13490512069) (lf 13490512069)) (node (lf 8523800679) (lf 1130525563669954602) (lf 8523800679) (lf 8523800679)) (node (lf 1080989264223535204) (lf 7674728344649111994430) (lf 1080989264223535204) (lf 1080989264223535204)))) (node (node (node (lf 4630814725) (lf 963853889181499416) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 8412679166894570913844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 1117018059967332428) (lf 6107619411) (lf 6107619411)) (node (lf 3277083) (lf 7453178237092054122508) (lf 3277083) (lf 3277083))) (node (node (lf 1812111379) (lf 85767947239452) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 963870382929657910) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 1080989262411546724) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178833) (lf 891795194289324054) (lf 3178833) (lf 3178833))) (node (node (lf 50031738707987) (lf 9150666010240467468316) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 131948912263226) (lf 14161584323) (lf 14161584323)) (node (lf 1117024664420122824) (lf 1130525562327777302) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 1116978478823964700) (lf 999913472794427424) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 55528357404677) (lf 94566456442924) (lf 55528357404677) (lf 55528357404677)) (node (lf 50032947060803) (lf 1116998269160849472) (lf 50032947060803) (lf 50032947060803)) (node (lf 3080313) (lf 1130525565012131902) (lf 3080313) (lf 3080313)) (lf 8486204919017992585240))) (node (node (node (lf 145137145552900) (lf 8486529178191163850776) (lf 145137145552900) (lf 145137145552900)) (node (lf 167133284016172) (lf 1035926878798266420) (lf 167133284016172) (lf 167133284016172)) (node (lf 12618104422856248672326) (lf 1117010363385856086) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162411) (lf 104463000387596) (lf 3162411) (lf 3162411))) (node (node (lf 99516071190675) (lf 864776898818342940) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 1026920777712959542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510223393) (lf 1130485978969063432) (lf 6510223393) (lf 6510223393)) (node (lf 3457381) (lf 7305793441184017317910) (lf 3457381) (lf 3457381))) (node (node (lf 1946378253) (lf 8264961094718503436332) (lf 1946378253) (lf 1946378253)) (node (lf 13490495621) (lf 8456585274) (lf 13490495621) (lf 13490495621)) (node (lf 8523669583) (lf 2056224) (lf 8523669583) (lf 8523669583)) (node (lf 123154631229498) (lf 122056931524646) (lf 123154631229498) (lf 123154631229498))) (node (node (lf 125906229502117) (lf 819754093328646196) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 9150548940839411433544) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952513) (lf 81372987424776) (lf 17248952513) (lf 17248952513)) (lf 810731500911099928))) (node (node (node (lf 95118293082253) (lf 774704902915325980) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607889) (lf 864791189114060854) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761433) (lf 1080981566769725526) (lf 1761433) (lf 1761433)) (node (lf 3359031) (lf 8191029990041315360788) (lf 3359031) (lf 3359031))) (node (node (lf 1237015) (lf 85769021128732) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 1035933474257109050) (lf 69823216705591) (lf 69823216705591)) (node (lf 1035953273856082082) (lf 1130493675819008012) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408249) (lf 91269800181786) (lf 3408249) (lf 3408249))) (node (node (lf 14966579351) (lf 864785691555921964) (lf 14966579351) (lf 14966579351)) (node (lf 7896134315035445444742) (lf 1035933474257207360) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1666396739890462770) (lf 1130496976098770982) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 123154362794060) (lf 107764890763326) (lf 123154362794060) (lf 123154362794060))) (node (node (lf 1368229) (lf 1116991671687921716) (lf 1368229) (lf 1368229)) (node (lf 14027448523) (lf 1035937872572366920) (lf 14027448523) (lf 14027448523)) (node (lf 3547567) (lf 8191120055436793167880) (lf 3547567) (lf 3547567)) (lf 900803493190123544))))))
set_option maxRecDepth 524288 in
private def p29762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126c6c54ccd8452089c2b590d504263334668855701620234035861f0bde19648558d6b20bb012c0434cd19b1a371c85583fb206133268508cc88cab1d0c86390750b021624292817d205636842e485c719a235140ce90ab0caa195c2f385eb0cd6198410c85411aa6428c2bb8d550ad642da668c5c9218e1d0c83a85810b1214946d085c721d215dc82e90db19a215ac6c68dc7033a0fec83350278a9e326a668c06b199233442ae83d10152409a86dd0cd21b543a6863874320ea16042c485251b42428c866905d21b7362c0ce9066a0bb150424d8c948e87431c83a85810b1214940be902b1b42172c82e817121ce43a411590db01521d0a874d0cb1a011d0e3a189b912ea27344438541027a0f446a950e787d24334872c07107a1436e4e689d10a9e409a863d0750b021624292817d2056436c8618d7f1b3233a41fd90c71a0600b42fa838f071a36746cb83cf1b36340c6a385cb02e235740ab90e3126a0f0448b50e382ae023403c90e18c361c2c30750c7a1c2436c83a90c319d2366403590c7071e0e346ce8d970162013404350e1a1b641d48618ce91b3205f481585cb0b92417411f806b218e012c1c7838d1b3a365c058808521bf114c0b750c380de094411090c320b9436e0be85cb0b8e406483a8d7f1b320fec86d50dd80d6010404150db841635b486cc19721af40c40f650d596b2153c5a950d38b96010402181728beb00b42fa806303da180c00585e70d4a0dd2868c071219f0ffc1e850a387fe428a866c3f707f63712865d031215543261ba90898d5e17de04685f70c4917d632a865d0bce17d430186ad2111431e83a90c31afe366467483fb218e02a48518d9b06720dd435286ad0bce17d4301865d00c6000c0f650c782fa0c5415e90c5a06207ba861c06b04a2088411b820ea183366467483fb217f023430d861f0bce17bc30186a92113422403150bd8df61aa2813c17d06220c5c8138262a177197436a86aca1730fec04650b799922d54109825ea16b409c12f50b38bce42c630d808ca15f07b4856c195044942ae0ce81eca15311c41c250a7843242961138086a14701ac1e850a184262d5284fc5cb0b8e16342c082db065e0c3284ed0751b0242746c8819d0e8a0c5415e9036a13b172c2e3901984a240623a5c023044911d623a84d48e8b0fdc1fd8da71fd636923a1c74b0e8a15643a1507584a6172c2e3832f061a0c4415e82cd030205e469a820520e9426e7f58dc8a133017c000810684c3098404650978a8236c284ac07704b61844849c70d0cd94236846808ca1231bec3184bb3977a2edc2ac8bb2a11f18c437d861ea0eb33b46af8d4b20ea049c060908d8c42422e7f1810684c3188c13086738bea19ca844c00506e9421e2a08d3aa10b01ac04350838ab22542840cd710452364a83fc70b0c59345e035815302aa020c0248d16a0fb00c483dc12720f3017c83bc08d2047408c30150759b6a0ff4046507387a236c2838c6eb0c7d41be10c906d8cc241ae2f590698c3a02326bacd7519ca0e346bb5067811a40a430f831720cb17bc1868659057a07aa831c06b010941863858654a0bf1c3431d505d8b961724121824700de094482c505b848e41660d18224a0af1c2c35250558c76414e386861ca0a319140c750478182411a827c31101560c5c1f4818d209b02348118644829b01b40a6501d8b1a160402b805905b64072825c5e70c06017a824c0c1011a411e30d861d0c3e179c2f585ef0c8a18ec318818f028612cc084504582f20c3a821c00100bd4106083805f0c5a1c2c301503f8c8e40f63868626a0771c4c37a502f80de40ba81cc19d206f40c40f550358c3e02327edc0711fb540ce2fa865c8dcf1c3c37350318cba02342fa8622a05f0944110502b80da40aa816c19d03d540ae0658150a053096c813c08d204b19ac811c70b0c354086104832ea03f0124041501d813e028418a501b81261bc604a83148bf717ec3785019865e0c42344c1db1fd10c3e0368150861b0c3c052830c8bff17fc3444ffb9ff61a2a80bc36509d2149280acfff0c021c42809c5990b7140462cb85d69fef3fdc345500f850e40362de82a520171bfc33bc70f0ced17e638085f90d360c6a363c6c70c03180437e85bca01316941b7845ea00f0a4c15a500581aa0a92801c5970b7940060d380289fff168c2eb4ffd83160c7233fc7130cfd19e633c831d0bf21a6a7fdc7130ce93fe614282a49347040c1614885938212a44d146f98956221231bc6f90afd17f62fe86369fef1c4c37e4ff58bf21a0c1614ff38e261b1a7f8cfef0b2909fe381867884db09fc13680aa9fdf008c01284fe88c3040c230443b849e087a218c431012e10ea7f6c2af018e03f27f5c071080a0d0c1ea4fe985d60aca7f3c70b0cd53f963558fe38dd618ca7f0c51f0a4216527efc09d014600a20d3c1a5034e16527eec05b080a0dfa7edc40707a93f661da80688d9f1c2c3674fd78e161afa7eaccf5093e33e21e7c071067a0f3a267c40100b60e6c19d83808997133c05384ca9fa7015405a83ab00d10f3e1ff83ce9fa3078c0e880289f9f0bd42e94fcd85de174a7e5c5bb0a0e3f2637f86dd8e1e1b727e3c7130e213f162cd85bc9f8716742de4fc1888e11240144fbf84b215b27dec28d05f20b927ddc1a9049e07e27dcc41d084230da7dbc36f0725) (ReplayFast.packedGroup 6 0x30c8af4233834608ca8afc05702fe11b408c515d8346090a8adc2491afd1abe34b86aea2b301ac11a8220a2af4384046505585c2023482a81409faf02342148fd70c3545566c882e11b45454e037824e9a0b054c0ab91351a0908ce0378233044544ee092913aa2a3431c0c6514f80ee01848a6d0b70c25452e0608106a2930b8410b5147849a0c428a2c2fb0635450e1248224a283188c04683f507a23592346c70f0d1944fe0c681072122192289ec6eb0cc91c4618780c520561c44688913b825234aa89cc6c50d2e186289bc6670daa185a89ac06b015e08e481851338e021a6a2fbc5f70d89093e0d4824f044944c636a85f2a25f175469f5023811a408c030512da09a0642895c3a308691c063818700a253188c04651279a9a40ac69b5125a056352a890c1230549447e14382a4a22b08946ca4fe78cbe3f9c12d510992ee275417d8988999b0674666902ca20f2c0488382f905fe2eea883caed05f62a2a84ec58d0b02441c5af909d221244046a5902b222a05e418882db04f607dc5ad855316a5442688391091a9507ee0fd82d6a2132d7c2c6858120560b6453a9109223e2c0284ed107213a44846a5500ba0160a8a891c6fb0c0e017a890d02b16be172c2c685810b8e0c9c16c8b0114ea447e17e8daca13b42746a550f582fa0b6a84ed10102f243d484e51078b1a16048838d4b2056445487a82db0406368288ec5a10972175a883d1071b59446e14382a2a23343946dd511787ee36ea888c06d22214456880911382f20c52888c2230442008c887c0a5061d44360ca8222a20f352c17b910705fe0be45dd91098b96171c1945107a0560bdc88382fb2211442e2cb8654a21340ac2e5858d0b02171c16c83291515441e2c6858105b22bb2815c1772055440e0369102a20b01b4016802f1a0e347c881c0c502ca053a880c24d04b943fe14682ff05cd1c4609381251a291a2e38987112021180614382e70c021a2a87ecd470a82354a7eacfd519c143ee0609092a13f0fe41fa909ea1f302b486e50f7818a411280fc0930132407a87ac25704b9422e84586210cb602342af81f0a1e71c2c32f50f19b363fac6cc50ef833a146c0f850eda05a07bc28d8d98a1d71bec32c50e99a62346c67490db824a041a863c649216f1bec30350b199ea3fac67950a98a82362a851c3f707f6427e6c58feb1b11424e046908f021541ae22b845b09aa363a833d0d10aed40ee28d90c4a033029c18a4cc9a1120de25d9cbb11766154c5dd46db8546195680585ba8bdf1984849825e84bb41d412e909e8bd700bc02f425da0ea406412e45619b16146c6e2425d84ba15822f3c70d0c21158683a8d828a27428c2bb425d8ac2097432a85131fd636c2289c51b033a36846e285e70a26156c8338da08bcf146c6d0822b1a12428c6e383f10ad642c42f3808d0cd6187c13185ef062e196418682bd205914666a28d530a363fac6a8425d8caa05f481585611b4241d42e485c70a8209746a2851b1aa211d46ab8519044e08a41158d4319fa012c2f586db0aee327466b84bd08e231e236dc06b199117ae2e585c70aa609641978bba8a330674289c2190cbe19842f385eb0cd6195c81682bd061a0c5c12d425d8caa05f42b08da120ea0bdc12e85410db6363c23a8d890a26150424d85cb0b9214640d98229047e26ea36dc3f70a22015c2e485c7093e32842a98c9d0aee14ec36d8d89080242a236dc3390796145683586b884bb19542a085611b420bdc28a90b704ba08a424d85199942154c64e85390a66327c646850720223f1c36d44a19b8e11d46e7425d8a2a14640ce85410b96172410c865f0cc2179c2f5866b0cae40b415e830d062e09742a989d519422d7c11f81d709420b8c0d98cc30a0e15fc81d86daa16f158428a85190caa15041fb8da1093e32842a98c9d0a7214cc64f8c8d033a419c1148fca8cab05f481585611b4241d46bf8d470a3636647f584751b36367c1fb849f011a186c30e861f0bce17ac2f7866b0c761ae432c8655216e07ac15e830d062e098c861c5530a9a328285bc2270a3636647f58d9b07ee17242e380070016065c0a183cb078e35b40a9854d0ab201d465287951a0615dc82ec0b12063012c041465587ee023430e85eb0d72186c2f3866b20ce097c005854d079515860be902b1b4241d432a8feb08ea158480c8d7f1b3e351c6cd83fd20620234814861f062e17bc1868659057a07ba818c17d08ea367c24f808d044e187430f85eb0bde18ec35c865903de07b415e80070016406c18a8143078e026c0a980750112340a80cc06f04a20884861817d0b9617242e3820b203208fa668c19d2156333610c86570e871c343304561a0ea368432a817d0ac21d0c1fb808d0c3e17bc6c1865921551d0e0be84751fd6362c6e6819d07fa419a2b0c4751fd640ac1138229045615842b582590e860fdc2a08ccd0b96171c81a85ef0cb242ac6a2849f065e2e62666cd0f1afa373c035804b199302c4043456188ea40ac66483f70a82158437485ef0cb233348558d8e999b33442968ccd1929334664e8ccda156127c6a24cc988ea3fac3a1cd8b1b9a42ac1fe903088eb102423a465582fa40ac6d090750b92171c2c485810a4a431c3a1806b0caa089c1148ccd199215dc05890a319a2150482e8d7899a3433464a85610dd217bc32c90ab1a8a)) (q (ReplayFast.packedGroup 6 0x411a857c3fd173e44d4851c49f1b4d42662e385cb0d2205f419583fd1ad2029404c8d451a9a35046a48d47063208940ca91349a57171c2e5869102fa356419583fd1ad234ac6a28d4d1a8235240ce8319226935661fe8d69014e02646ac909d1a8a42646a390fd011a15047f583d50c3e14646a88331067a1bec6a786a922cd42666b480a7014a027c04c822522b2009c0ca8cfd005a023486b861b0a22146c3858d511ac3180c8514d5987fa1a440be80a5013e0264046861b0c3e188438586fb0dd6180c35486590da634ac8bf90af1ab635846b28d5d1ab2175424f822522f6131c01190990242115c15e811aa15f0ff4046861f0df61aa4695917f0c421bac369861b0e16180c307869102fa029404c90af232a17548c8849f1b3608848ac822722f2342a8cac0a5013236541109159044e45e46835191814e024c26284d709ba46446cc8d9d0742464e2ba8438a32335a405285cb22b208cc0b8891f030e055c8bd8cfea15f0ff4046861f0df61aa4695917f0c421bac369869102fa16242c083650a4a42bc6c28d8b0baa127c26d84c4a15f0ff4046861f0df6196405280990a3642bc6ca8d9b0baa127c64d517f814e029404c83bb07aa009c198833d044a365c6bf917f21e134ae1fe808d0c3a1c3435c863b0d2205f4053809907a234aa8c6c51b215545fe28d91669a570ff4695917f1b76127c2a0918ca2ff17541708497168134ae6958d60a2d3150459e4d2b9aca0b842a0849f16791a468c28691014a02646978d3f22fe45a46958d31044a009c86b80a7013e144428d8d39074a0e0283ec51121ad34ae34891851a7e45a46b48d2920fa34ec24f85411a56023430e870d0c761ae48c6c3cb001205640a151858d2205fc69a517f814a02640ca819d044a34c28b7c3f707f645ba8b6d16d011945f61138220a2e715046ca5135811a186c30f870b0df619ac32c826303da15a42a6851117651a463488d5ea1470e041c480628def1c3c37b857ea0e706741708227042d411e8b98d0585f20bf45a04a8395062e7c17f8af88d2345f43488d051b05407e310808c9b0f361c2298d189a0b171c89d82bd061a172c1978181024e35a4053809f1a9636d40608d051ae200c40cb917b0c06181c38586fb0bca18b4324800d0212064c198845708b613746d78db307420dfa682cd691a96049c05380991a0a411c04683f520e51a46851913b214603fc6b4818322fa049c0528d451b0a03048a59185227e18c4680815302aa1bec68c8691203e46446bf830185c20c02851c0ff1ad2060c8be812722fe35146c291851a0246340a981551a32407c89a82271b02428c8145191844e456411b8d811ad600c412d805f216e19ba8c6d1851a0235a46a2917d024e029404c818d2306192c17086eb1afe19c41109159044e096c6c051859ad235148be8127014a02640ab818d2306192c17086eb1afe18541108227005a01da89ac0a522b244d46bf8d6b05c206648c181551a32407c11382170cc21c348519068a30703048c18140a2ff0afc6d6517d862e45f415e830d1b060afc8c291891ad2353406080ff0306049c8c680610c061c2c316810908ae132c26b917ea31b024c04c802b005a0214683517f9ad2353403086070df619248bf818ea22b029404c8195033a44528c4c0ff1ad2060c1c49189231a36f28c4c38f2312463e2358db8a31b35a46a680c101fe060c09380a70126461c084862d0e1619148bf818f09ae10ca8bfc093013205540ab8d1f22fe341a8c3c45709c6132a8c2cd69057a0c3415f8d4d018203fc0c1812702a6461c0c786490df6181c31891850212115c26591892317138c6de51898712029c04f838f072236e46db833b06fd461e6b482bd061a0afc6a680c101fe060c09380a70126135c2658457021218b43858603230a0e242358db9071e10cc6de5185824e01928c1c63d0c761bec38686310c8e04240c7918188ae135c265517f809202128bec1271ad244ec6a2914b0c661bac31090a3011945ee018805ea2f300b40ab8076a277049c820509fa2ae01da83dc3f71b9a3fac1fd8dc89ad305ec6b48db49aeb15046e64d699aea35a4881909f227641ec6ad5103805a00bc68091031a3135d61fe90891ae945de18c8262a0fb029c04c83d09aeb44ec8bb907d03fe029c04c805d1af23fac1ea8d7706620cf422d8d7506e541f689d907d1abd45de8a98139213a45d62a08d92a2cf0e341ba514189ba10a26b4c17b2056459c6b48d3f22d2023430f86fb0cb2029404c902d03d642b46984d69a2ce05ec05380992082049c6b490990cba1b548a05099814a026481681eb215a3572820d0990daa19740f580070006410284cc60b0c6a42628b9cad105f629b28b7cd651fd6358a8b6c6210d271bac3494d599aba08cc6ac5167a2ce44ee815817b1a7e45a409c909d014e0264046861b0e16183c8b68cfb005a45bc89d8d11018a053c0a98077044e0f448888d3b22e31504698516fa05645b467d802d02f634fc8b49078a097412c30d516da05605ec69f91691a56023430d870b0c06440c688916b805e04a402f516987ea0fe469d8feb1a71459e0bc82bf220a3584093805f0c061c2c30d817902f636fc0538099011a0fd41e88dbaa2cb368c15f8d32a2c709348895053801a023482985e8a0b31b543334d6f9ade36440379058a2c3) (ReplayFast.packedGroup 6 0x470e2508d3ca0f7370c046861f0df61aa430e870d05c242fc348849b238613542688457239641ec1b951cb871e47262718dcaa0f718ec004907aa387023424d91c30c361c2c35f90bf0806372c1c782031b4e15ac2528424a38f001403151c589ae10a28e1c3651b86126c6c591bb8ac2432a8c0c38f06e646042114dc3a17e370c1e8c071080e0f426e1d0bf0d22370c6bc90cc9b8742fc348808d0c36187c38586fb0d7e1aa46e191531b3646cc6bc8d98a367454c19c91b30806080c6ce8d910ad60e3c214918106e546ce34884d509a2115c1b9838f2365370e85f8691237e370c8e0849b1b8a11d420491bb1a7547063488d791b1135de037861f0df6196430d870b0cd6180c3488da52382089c1118023032a068c0f58d77057a0afc8bd8d390242045a8e0c25b0632358a6e1c06f011a187c37d86590d52186c38586030d220d948128d8b0ac207b40f781950016000c15e82bf044a0de402f8d3b0142115c6e15025811a187c37d86a90d220ce41df8d6b01521354268845706e60e3c6c3c4e31b1935ae037861d0e1a17a430d870b0c0608940ca81a31ad600c40068063017e0e346c343bf867201bc046861f0df61aa4348851b06f2115c26a80a9204904ee037808d217e1a44124823322b208841128227032a04ec6bc83bf1b8935e62048cff88d613521dfc61d0e1a17a430d870b0c1e35dc6848031077d04ee046861d0e1a17a430d870b0c1e33fc01887631b16340419c813a99ff187438685e90c361c2c3078d7919fe0ce4016813b827601da8dfc08d0c3e1bec35486911b3635fc8de8d9908ea10248dd8d30a37b1a4419c851b06f2468422b8d9d080613528ddc4d501820afc8dcc457212546de20184e309a146d615f9040a367138c6ce50cf81820afc84950bf892e36d23b1c51b21ad0f3e17083cf1fd637241fd80710ec636ac85f91b3219e373a8d9c5c70b9210342b5857716c215645ad47639fd60f3c6e483fb011a186c38586030c3e1bec3548659040637241fd86910b1216046c78525033a146c0f8876306ea0ddc15e82bf000a115c69f80611b87048408e43cf9fd637241c6838f1b860f3c6e751b18a362d4a8acc24922b146ae10e800702810efe8d28077077e04ee09d800c8ac746ac2b58563235f01c41c791a70a9a46ba8d3c071234d46be21484b32351469e8d39190a35b0af418a519d80e20ffc05b919d07a946ae1c78071097a46a61b991a786620f4a8d2c02d00f5468e28d90be9ac301bc12782251b16006c0138195034635e404680310c36435c38585111ac215828d0c3eb067246461c783749afb08940d191911af9466e03782250036466a84dcd0b048608ac84d519b8b9617240378221044a02ac0d1919aa33f0dcc0308457024204628cec01d0155466e0588246a323023401891909a6f0b840a343c59a6e34ec1e291669aeb17546ba519987ee43c28cbd0f1093e367a89ac3d5226a0cf46db512fa32e2d040a380c1225d465e1708d311b3e175422d84c6a32b175418251918c361c2c8c4c60300c546166ae81551a35460e1c7812500c145fe09281089767049c08446918d22080c5d95179a1fa42728b3c5410795453e2ea849f123d44d630d870b0c0600cc1c680628c4b1894046511589ba3f5a884d0b70d850f1617080090016051c1e2821c976736845d98d5ea0f7129c0a04d179fd637325dbc45b21252ece34890752212345c34890750b8e172c1958bb7176640a46b4c5510aae2eea5d9cdad04b21a446b4910703ee2eca6b4c2591ad2153c5834d698d22454c1098d92976f171c2e586911a2e41d419591531ad241ec8848bbd17362c0c5db82131a8e36542ea813f027a0bfc6cf817f1a62049c89f5109863236b283dc6911a2e41d42e385cb065641ec1308bbd0aba2eda83dc0a7063242d41fb91189a2f1a448a985cb0b8e172483d90750656345c0ff823e9ae7049c8a54d17a22a15a46b4869122a6172c6b98db51a2e05fc039802d02e244d411591091a9a34dc8c48157229d442618c910904c215744c751358b9635a4039817102fe1a448a98d471b2a34c40ab83190182460c89f82ff11bd35ce018805f0c0e1bec337825f22ee08a46ca4d178d22454c6b480931b6a05fc89a8d2d1ae6350c67f8d171ada0b848c1513583fe1a4288ad11502fe36d288ac1271a69426e18c82e112d141ee1fe85690d2241d4046861b0e1619ac8bb8daca04b08940ca90d69adf023418c902504c535667f58db89a5709cc11046918d2205f48c28d691a56363c6df8d571ab2367c170907b1add426684d8dcc9adf35646cf819d014e0264046861d0c3e1c3437d86610d5208742a08dcd1fd60f546e48331067a146c8b38dc29ab3029c052809f01320894013819503460f546be8dcd00620fdc86b808d0a22146c30d8dc90e163582695c69102fa172c2e383fd1ab20cac6959099011a187c37d86a922fe35bc6ad8d851b163604857c5d5215d428e18c8b9e9adf428c2e385cb02fa0cac0528099032a065c88a82251ade17546ae8d9b215f0c6424f8b9ea1470ff404686210dd61b4c30f86fb0cb2186c385866b0b8e172c0be832b21ae07ac28d82bd226a175485190af1aca127c82351358a220ff405380a5013e02646dd8db91b2a368c24f82250442009c113838704be115c2a984c6a147175485783192146))) (q (q (ReplayFast.packedGroup 6 0x89c8bd81c300ee048414f80d902a603f46924277811a188437586d3027616242c083650a4a09dc6c78d8d0d4b17542638c9b06de0ecc5f64277811a187c37d86590152027409d851b1676326c17082ff0baa367c85681f0810f0fc40438d8504ee04ec3488d0109aa134422b84d7231e16242c08365071e0dec28d85250d4a326c64a870b0a9e1afc2144d01827610242038db91b76146c19c91a11afa1a9c1dec70d0d71021e1f882770d22021c26a846b07790f36037824901550ef634884d508ae023430f86fb0d520dec6c490cf08da34e21bdc38f0799021e13b813b0812101c046861b0c3a187c385870d0df61afc35c86a9010e36246c583391a024602043c08d0c3a1c3435c86610c361c2c3078407081202a404e813b06f60e3c6e2808707920f1c2a0800507790dee046861d0e1a1ae4330861b0e16180c20484070276468c6e2808706e3471c1e3427782760dc41bd8d2b04ee36146dc805b1fd636ec046861b0c3a1c2c38686030d7235f4198800b238e0e246874d2b87de0fac84c427786f60dc409d8691011a188437586d32282356c7f5808d0c3a1c3435c813b04ee34ac7eb8d969b8311c408c4d978c421bac369861d0e1a1ae409d8dc09a570e2402d83310016343e83e838084ef3fac30e870d0d7204ec6958fd71fd6016c31086eb0da6187438686b902761a4468785d5098a2fb46cb82491ac209dc1e3841f1949365e87883c7073a0f5c6cb51418b1216046e485250baa326c5a08ca10f2615341708ca51b3243ee1248276a0e7023430d870b0c06018c00190d684ef01bc110827701550dee1b8813b013a02a41f4837b1b723fac6dd808d0c361874385870d0c1e1ae46be800520e6365485fc54107b20f22839d1590442341c11383db00f535f68b383c71b2a0f6c8ac8d0686f70fa41b8813b011a1874310870d0dd61ae43698d091fd60dec6be8dc11faf0b848b38b410baa37326e0cd0f0baa131420d8c2c9a1f37346cf83c722b20f6c6874d7d86e204ec1f4808d1a121a4430e870d0c76188437586d31afa0dec1c4861f0df6196405183310016370422b83830a2207b26e0c3e9219e131c69f84711fad35f61f48d5b9b1e175426284dd1ab50dee7f5861d0e1a1ae409d8d2b1afa17546508bed06f6326c2a6853b194935f61f480a9013a04ec6be8dcd22ce367a263c5d5098d34ae30d870b0c06471a684c0a9013a04ec2c485811b9214942ea8b411942326c170854d1b3234ac65243bd9b3245641108d09044e01ea043c097013a0f5c1ed8dc11a1245640268d9920e6021a1b8c3bd07da0dc40464d01a2ce0f6c6bf91591a010dc61f6838f06ca187c37d86a9079a187438686b90c76186c38586bf0c0616042c4852521ca10342e384e7071e0fb41b2813b06e246442b0851b0796363c6ad854d22810dc609d800500120ce41b88061028635940c38c82879b0d941b9837706620ce41e643bd871e0fb41b2813b0b1216041de8dbf1b0a149428d808d1936325430d861f0a9e1c2c37d86bf0d5210a425c8376877b0e3c1f68365081a102c046861d0e1a18ec85f8457077a43ea897c02507a50ef6051813b0d220ef287dc08d0c421bac369861d0e1a18ec054809d027644bc6be822508b606543b18d2ea17f187c37d86a9013a0e3c1f691a89faf028c1dec58d0b020ef416b811e877b02a404e80230176030c112814702860b848c2413b877a3f5c85f86910276134426a84e308d6371a1ded1d321f641d41de50fb827642fc34884d51fae474c1f8845704960ef418a82bd059a11ac87d8d38a3a742fc348813b077a09748c5c4d50b1a1604126831508da0b6a85cc08d211e04221decfd7217e1a4409d84d5077a463a7ebd0bf0d2204ec26883bd23ae3f5c8e9907523153f5e8eb90bf0d2204ec26884d7077a0fb41c790b920ea368c2b58fd6a3af080c8e951d5859a0c528e9c13b217e0fec85c90891b0f0fec1b2869109aa115c2688d8706620ce48e8856123960dda8e8c07107a9361e1fd869109aa115c26883790a36361a85cc13b217e1a4426a8457071e474485c83fb06ca187c37d86a906e60ddc19883cd879a15828e8c38f02760fec85f869109aa115c19c91ada1120dca09dd0bf081236bc85f84031b660ef485f8407235a04ec83a849b1b75471630f86fb0d52186c38586bf071e0ce48d083730a36115c6c084cb0ad647128d6c20302770ef485f813b080e0fa40548691011a187c37d86a90cb2360c0ce851b234207c48d68dba82770ef409d91d122a641d46ca51d1a17e04ec1c7840708120fa4054809d21820884113902496ab43545aa5025a04a369c8dec56b2169430602e8d7f0a36430209dc13b0c23454c6c9413b877a42fc203840907d202a404e86910b121604292861123a6474409d91591afe42248de51d187b647428e9cd9b0ac236ec11090d5062209d45aa51d1964a2cac2ac8b228c2342fc1f4813d23a2184409d91591b2504ee85f840707d204ec68151d1a17e101c1f4813b1b351846016833907b601e430986110df61c3435486c12301473e15f854114e9472620184091b8d343668691591b390ef685f83d1077941ee1c88422877b42fc348907b07d213548e483bd1b8711ac6e243bd9b8641ec17083bd07862c928e4c69107d213441f983ed239141ee85f869120f6126c8e6cd791b89) (ReplayFast.packedGroup 6 0x9dc83a85251ab226e46c0851b0853409c64a427784ee454c09d8087085109de0438277027602341b285810b12149420685c70b9215dc348861f0df61aa41bd845709aa34946acc56b137134961b285810b1214946d18d811b56345e2ea851b1935343e6dd8541193909de09d808704ee454c83a8429881a171c2e485771a060e3c046861b0e161afc2b5842909521092681d155167a2d045dbc54f167d2d566d5845b1a6502160a98084937332943cacc9d0ab2325a13bc08704ba021c13b808d06ca16042c48525081a171c2e48577071e1e548d18d8f1b0a101c17091c50ac22d523cac13b23460f246c244a18792368a13bc08701520274206838f04ee08841128227004e0d941e99025081509de1b290c0810f04ec348808700b2092c13b83e907e20fdc25080b701561e542ae878e894343946e5427784ee021c125915300b204ec09c86910b9612844dc8311062a0c5c15e82cd1a1e340c046861f0df618c45db80b7233a02ac035878f02e2150439a8d6502ae342a681c6911b3a357469880b7024e0304055913f00d6055c6814d0f811a187c37d8631176e100468b4bb79ace35cc69e49b9894209dc043824b22a6016409d869109b22edc6ac83c913712ede6de80b7233a356c05549b99b2a36742ea80b70f2a02aa26cd1c909b21e4c1e48d2a8f2736f42008db889b336742008d988943021c125869109420c5415e87931372030426c8db5237213523c9c4a1010e1a441258315057a09dc8a9813b137213646da8403080e36743c98dca93731284043869104960c54166827722a604ec69e8d31233a34ec3c9c08d1a1a0ef430e44d981822eda250c277010e092c8a9813b0d221364046861d0e1a1ae44dc87931a4a0f3c26890e5094234348e544d984ee343c04684d91b7a100c6df44d98c3a1c3435c8277010e454c09d84d9079e100c2038d0d1b95343e13b80870496454c09d8691011a187438686b90f2626e66ca8dbd233a34346dd4793811a04ec1e486210dd61b4c30e870d0d7209dc043824b22a604ec3488d9d0baa46742628d9b067212a41e3427784ee021c348824b1a1d09de3c980870d2226e413b8d591b7e35e46dc4d5b8f1636ea6acd15302761a4469584d521ca34dc1708b3d0a82473269bc46b1b3134ae6e48d9f1fd60b848b48dcc93731e4c043915302760e3c4dc808d0c3a1c3435c8d251b2a343488c4d258c3e1bec354861d0e1a1ae431d808722a604ec34883cf09aa115c87283730942002469b43cf8276367c1e78d0d1b9926e63c9808722a604ec046861d0e1a1ae44dc8d951a1a36ec03891349373188437586d3010e454c09d89b88f27021c12586910f26343e18a82bd059a343a68bcd391ae6358a687c08d0c3e1bec3188d352296049c6af4d0d8672459a684cca1190a12e462d47938f26021c8a9813b011a187438686b91a1236546dc8feb217e36ea684c08722a6023431086eb0da61e4c09d8d011a120b8459e8b410a82156459d85231b92101c6e24d099b3e10246cc4d01a2a626e62ea8b41098a0b8426e8d5c8f2704ec04682770c3a1c3435c87931b7e101c6dd83391af91e4e043808d0c3a1c3431d861b0e16180c13b838f0276136417081470002018a26cd1531b3e101c250c61f0df61aa430d870b0d7e454c8d98d9a84ef36b413b808c87930b842ea8b4084ef188437586d3027617540e1c4d90989021e348858d0b02021c126831505b6070c13b824d07fa0fec1fb84a1233a433423a8dcc84ef0fa41f6918b1a55070e043824d0d22407409d82770792070c6c680b7233a02ac6c5806f0f1e15046bf41c3810e04ec13b83c9049a1a4480e81c31b5e36cc7f580b71b6202ac03791750f1d0f362a78c8684ef0f2413b8daf080236ca1e4c277010e360c34883c91af236ba1e4cd5f081a1a441268315057a171c2738db5027613746458c850ab2431213bcd8303871a44043824d062a0af481d408782761a4404381c31b7a02dc13b83e9222e0f346ac4277810e070c6de80b702761a4413b808d0c3a1c3431d86b9079a36e402d8feb1b761e2c05582491b2a15048b383c9001212b40a1478b80de45cc3c743cd9b0a16242c083650a3614943c4878b192a2cec64d80ab0a9e092464b8d9504ce084c4dc4277810e070c6de8d85027616242c084011b72149428d8c951936153c2ba8c96838704ec34881c307d209dc26a846b21cd09de1f483fd07f60fdc68b91408387021c0e18277011a187c37d86a91b0e47040e1808704ee1a44046861f0df61aa46c384d109aa115c25890cf09c6470a13bc13b0b12160404e80a90806102420391c91b1a372c292851b192a2cec64d854105f6153c8df8b97192e09d411041c3810e04ec34881c304ee363c6c685d5016e2d043c9879501560b848ad4277810e070c04686210dd61b4c09d82771fd60f341708b3d1aea2d021e6cfeb06ca016c34883cd1a0243c41248d60879b373c6cf80b70799340602d813b0d2217543ca84c509ae340405582491b3a34241c491929a1304ec1d08bec9a0304e42e580b7015e34346b381710c9b055c8a7427782761a442c485810a4a450428d8789192a2cec64d82e10baa153c6cf90fb192d070e043813b013a02a4046861b0e16183c301864d04ee34242008dcf0baa2d041708d9d1a1a08cc1128221005a35ec00a8023032a)) (q (ReplayFast.packedGroup 6 0x1d8e112878a89b316042c483650a4a367c2fa84d88e8b0fa4054809d001642746a290fd044a06543b141c38406070c1f480a9013a1a443a2902b02a2008c05d80c5044a1e2c7f58d891a72348415f812521191e2e1f4800b213a1e2c046861f0df618c42a08d8b1a761844691478b87d21d2e02e8d7f1a620afc046908f21d11d161f480a9013a002c84e8d511fd643f46a9823322b208846a18cfd044e023401883db21c201ea0e1c1c30406093e054809d0d2205440118225018a02ec815858d0b020b7c3a284070016427412785f50a3642a2308c2bf21b5093e1b285810b1214941f480a9013a021c6c5824f1a761844691474586ca02743488151004a10341e9840a8d730d942c085890a4a367c6c78d3f1a4e146c308c19d057e04948458ae88beb146c6bf44d99afe34c42ea82bf15d1070e1f4800b213a13648a990fd080e355c04685d50c36187c310870b0df61bac35f86a90da646bc0e144d980160e3c1f4909d1a8a146c26c90fd080e133a26cc00b22b217d467e44cf8016351428d8365081a0fa4205808d0c3e1bec35491a6898f116c8bf43cf80da05340a88019018a0f3c05544a1805e10a6092805e879f02bc0ba43c586e60dc682b86028277002c3488d4d1b2a01b409d424f80161a446a98d9b02771d2c0a84087a1124682005c08704ba002c09d824f06e20b8459e855d16810dc600591171fd6439a13bd0471505093e005808702761a442e5858d0b02171c1fe874507f60fdc8cc806f049e4264873832b22de3fac23a82df1b760c64541400b810e09741b8827702761a442149153011a1874386863b0cc21ae425083cf078a36f46dc8feb1b761e2c2a091670012002c0a1821902a6089c1158d07016202221e2c4d905c22cf40a380c121ca0f141e485411a5611d46e243cf894209dc046861d0e1a1ae409d83cf1b7a34348688dba879f1284043842922a6023430f86fb0d52187438686b90c7604ec34882e1167a2d040a38009098e133c1e48559079e0de422b84d4899f04ec1708b41080617541e744c796822cf42e385c90aee2eda250c611085309dc1b8813b011a186c30e861f0e161c3437d866b0d72196421484a1098e36f46dc8d851fd636ec85591670a220cd42678db6898f04ec13b821109b20b8459e90e5215204ec1708b411a0242aa250c42904ee023431086eb0da6186c385860306e2021c09d8691094236f46dc87931b0a365402d919b012a131c2678db70066018c1c483850866115c23584d7098636fa263c06f0a22435c1d181950446089c85a8569086912862148277011a188c36a86ed0c421bac369808702761a442508d891afe47046c6805b0802363c8cd84c70baa131404a845709ae26e2250c429011a186c385866b06e2021c09d8c9700de128459d80a1015214446bb8d011942153465290b50a76089c1c08027044534062ac85531a022cf264bc42906e2021c09d85cb0b8e43c41dd91bf1a56175419590a31ab92cee037808d0c361c2c33590c521ae0af40ca90470446089c12d44a180de12841b84429811a187c37d865906ca10a459d82e1231a361259dc5810b12149409d8b3d1682156459d44298b0216241b2852506e204ec2148d851b2a01bc28d8c9521ae326c0ca854f0d4b088c11390b4885304ec0438277192e16042c483650a4a023431086eb0da6187c37d86a9085235fc6828d870d4a363a682c0a907fe35ac19c8d8a885304ec2c0858906ca1494046861f0df6196430d870b0cd60dc4682806f085215a485a8263044e411c11182bd032a07aa214c5810b120d94292813b085134161b290ed0a362cec17f8c9a992f16042c483650a4a171c2e48d8d0aee10a628d8429192d12861128221032a089c6824371810e097413b80871b52023431086230dd61b5436986ed06e23694200805b1b4604ec3488d611b56128426385d51b22115c262919b09ae02544dcc9b90ad215941d18511070926e620083a308710dc60438da3011a187c37d86a90c3a1c3435c82771b5204ec348837122a6364425091b7079d0dc66d48d250806361a13bc3f1010e097420680870b8e17242bb827702761a441b889b91ab2454c687856b1a062cfc69582e11a6e13526acc371081a021c2e385c90aee09dc09d8d5b1b0a343c2b58d5900de144485a90d7044e44326adc08d0c361c2c3358371081a021c2e385c90aee04ec2b58ca5167e340617d826293730dc420680870b8e17242bb8277027626e48a98d011a1f36e46ca856b1fd6343a680c08d0c421bac3699153081a021c2e385c90aee09dc09d8d5b081234046954d5b9b3215ac1708b3e937304ec20680870b8e17242bb837113723fac054809d1ab636ec2b58c9d216a150411382211b29356e09d840d010e171c2e4857713721024054809d1ab608941108195044e34146818d8e9a0b023430f86fb0cb204ec8148d0503d5356e20680870b8e17242bb8277027634ac681c56b0baa32924dcc5890b0214946ac4371881a021c2e385c90aee09dc09d8da31b4a340c7f58da71ab635846d585d513720dc26b0c69119fd0dc604686230daa1bb431086eb0da6187438686b90c361c2c301813b0baa13142b28421083e0dc26adc08700de093c6c0813b015210241128dab032a175486b89b9994215346524277881a021c09d85890b02171c2e483650aee) (ReplayFast.packedGroup 6 0xb842a08b3d1faa11d429291b119e500ae1068cee80171bac31540038006002c34882530622172c2e38793065e01b4348814d02a6000c87b825300b20f3c388809707d2413c0468d15005e412a005c00b04ba000a005c00300161a442c68581049a0c5489282da8007002c34880031a9a01b40a8802500560f4c6dd402b8006002c8938d4d00da1a440a880c51a3e04942f586030e1618b430d80bb011a04241f483f508ae13546df4003810e000c01580591fd601c400586910276070c6a8413b80e21a440ca813b038744bc0a8413b80161a4469483fb011a186c30f86230e161bec36a86bf0d521bb409d91d106620cf46a7838d06e6115c22d84d51aad0656005869120560fec046861b0c3e188c38586fb0daa180c35f86a90dda04ec8e8802506620cf46a78033071a467a09dc00b07f635242e385c907fe101c6aa85771aae158c681402b80063fac038800b0d2200ac6a88d892056054406282708057000c7f580710d2216342c0858b005640ac0a882df004a0f5412783ff080e34f46c68dcf08ee0afc2ea845b158500ae1dd800b1a8a14641fd802b23a20cf46a7838d20e500ae00583ff080e133c6aa40038006454c3a2806d0d220544062902b027600ac6e28d3b1a4600bc092904b011a0fa41fe8cff1b9900ae00191530e8a01b43488151018a40ac01583f7011900ae005909d22a645c430d870b0c0615042508d1a8007021c09d802b00da1a440a880c520561d2c043813b005640ac2c6858105be1ab41fb911100da1a440a880c5017640ac046861b0c3e1c2c37d86030c62065400191031a5e10a468c4003811a187c37d86590c361c2c335860f044e002c84e825f2052153482390d703de0f040018197057e01ec696823719f506566998d1d0c223602015c00b0e8a35246a98d511a8a0fdc037800b213a023430d861f0e161bec3018659005634a415f90c503d615340ca86a48057002c01580c31a2617ac0948d408057016c037800b038645ec02f8d43005600cc0d180290676353a0e1c69100b604846e0413b8386454c3a2806d0d220544062902b06ca43341df813b1a76348c0178125011a186c385860300c20e3c8e589b909a104ee036869102a202ec815800b213a45c4046861f0df618c409d84d508ae1c44084413b811a186c385860300164274815806d0d22054406284030a8204ea1dfc74500da1a440a880c5017640ac1b290cd001642741df808d0c3e1bec31891710a82346c2638d9e877f34ec6918dcd024a116c85c41c38f2601b43488151018a02ec011858d0b0240ac16f8365219a1d8c0e184d509a2120427184830e221e2c1c791cb1b1a0efc35641c38f2601b4815869102a2008c05d80c50ec60d94866808d0c3e1bec31886b9010e1e4c815806d0d22054405d858d0b020b7c1b290cd03861364888822706ca16042c48525205242d428d90d505f2431226cd1651a662d5484941c38f2601b4815869102a2008c05d80c50ec60d9486681c3237613623b1c0a90ec51e4e0058d4a84e334e41388d208e97362c69d8d2304e30afc092904083870ce41f9806d0d22054406280bb2056023430d861d0c3e1c2c38686fb0c0617a43188659038609c435ccd2f1a3241ac8bf427180da1a440a880c5017640ac0ce800d005e3444125c2bf2059070e036869102a203148158d1b094234c209dcd1b1a6236740179182810f002c84e8691010e3534893806d02a2441401280c51a3e049409d85411b763fac1ea8db907d20ffc6de838f204504ee043813b04923652043c6910386021c8a9824b079e43943a240878386002c348808704e201c47f583d51aa200940a84271810e070c005909d0d2216342c0827120560f3c16f82490d7213543a585411b851d2e3568d9a8d730924036869102a2031405d902b0016427435690f12132362c69d8d23033a175415f812514f6041c109863312ce1bac133865b15de15340f846ad80da1a440a880c5017640ac005909d07ee15043a5427180161a446a8874500b601bc124822104e202aa043c1c300161a4404384d508ae1ae41dd807107aa009c0128331061e351428c83fb06f21ab436a865d2286002c8558d468d73070c348808709aa115c268800b213a16342c086b920560f3c16f824909c6120c24087110f160e3c8e585411b391e2e3f7882b05fe1ffa35cc365219a002c6a28d530e8a146c19c823306f2350c356819706f71b5432e81ec810f070c0058691010e0eec03883d5004a0cc419e830f1a9e14641c683fb2191021e2c0858906ca14940e1800b213a1a442c6858b010e0dec81583cf05be11dc12484d90a8215846e68d3b0baa1e4a1bdc5810b120d94292800b0d2235546a28d570e8a02dc2ea851b00de09243d180aa810f0d94866800b03864274348858d0b02021c036902b02a20f3c16f80bb018a092426c86b9011a187c37d86a906f6116c843408786ca43340058d451aa6146c04343cf8b960f3a3a2c00b22f1070e101800b038626e4054809d0d221d14541902b02a2008c05d80c5044a1e2c7f5919d1b8d2a0e6aa84011aa126e6054809d001642743488403080e35546e581510a82008c1128d9c8e8b16042c483650a4a070c054800b0d22162c3a2919d1aaa36346e7851b2056175469e84770f27116c63b47458152027434887452056054401180bb018a)))) (q (q (q (ReplayFast.packedGroup 6 0x6115800086073d442148df882a33de40a88f70843704a40aa91510bd50546250824b02a23d6c786814180ae05040988ea882a3015c0a8819d043637b477c83031d16030c08b811b02fe3c5c049804900d6126c3868661214d126e30e808d07f211c478943698092418a181c319033a01ac09485eb0c06181c38586fb0c36197c324866f011a08640c9818d22ee089c114841902a63bf482e8f148437067402b82e1043a198c33086fb0e1a196430e868f0282086c0618117023605fc04690ab06060c6479e83f908e23cda181c55f060505060ce82e1043a1984386861d0cc61bec32c86070bda02fc0a081551be200bc04690ab001a018c1f4851106620da41c483811e6d086e0ce82e1043a1984386866d0c3a198c37d86591d320234855855522ed054602b8df91e023c74170831909363a8406181170236024c0bf8f6709b21c3431d8661043a086c003815089b3187404683f908e23d8a24dc12902aa126c0c644c785da08fa250cf7904963d6c7b8819d0942131c71f8ef90456133e10c86610e1a19b41e744c7833a399479384bf8456055c00044bb8176030c0a084b5896a055c0aa8e28896b39340ad8e9880030b8410e86670daa185c0a0800100ed1286786819d05c2087433086670e1a1b5430e86470c8212840a08145017602fc02b8ea91e4e04bc18c8191022e02340bf84b51f311286056815321ba089c330870d0cda3c9c1e7c31904b5050617083cf0281126e32586470dd61c34332863b2355092e7c18f5b1ee23c340ce82e1043a198c37d865904963b5a241c041015a418a240c06b2149086e035821d0436066411390311e850cb623a9093021612fc31a832d060911d625e84bb22da0c12214ce5505c200b4115821b0cce1b5430b807702ae3c721c3c05b070d0f56170819d043a198c37d86592059051e0a383cf843a0f2689e863e865b1b5434a4325865a173c19243c38aa632520a6c6970d7502163858638805736c46d680850056092409c858d0b0240ac16c909d0b8e172c1938277078605348a981fd1b42357c18c90812051053604281390b1a160481582d9213a171c01585cb064e05321dfc22f006e01da16fc00d22621972138c0bd0246041a015c003005608046764261841a09260018cec8057000c124802a829b053413b425580aa3f62124c5cb0b8e0ca4042902b0b1a160416f8db104ee40ac09c909d029b0f0469a814d057e360a0a6c14d14fd02166a58dad0b8e172c12a832b010a454c1248da71aca366c18c82e1160e2c042a78559160614b457f4249810a09542e385cb065608148a9800319d209246754255810a000c130808500060954042820122a6000c1388ce884c308046774255840233d2119d06d043902160428d4a83e3011c7e94085810a36b20a6c14d05f62ad2043c4090a49021604385cb0b1a16042e3832b010a026405282331b16369c6b2831904aa37340bf82df1a76441c15f8a6515220b842ae854f1b3645f413040858b8e172c043832b000608cc67a8da71aca0c640f8806f04aa37341df83c909a2021432586eb0c4219c40468d6922ed0f261f483ce877f35942e58d0b02e20f240ab80a911be236c268855d09ae44b212ac00319ea01546b285cb07fa17540468b9f160e186c09e870b11be191486981710322063405684dd02423f646e541f19b4e359418c800319ea01542e385cb0656172412a8d9b077e0b840358041015a2c0458381f10156153c201857716050f3e03780a90442089c814408589ae02b40208085032108ce043849b04650f2603785cb0b92416c11042498492338a0f8caf9160e000c67a80551b9a12f425b8af703e22bea1dfcd9b1b4e172c2e4909a84930b8418c8b0115f20f0457a42338b9616342c085c705ae0c9c13b41f18906120403441ef844e065602080ad210905460a98140810f021c04c80a50126029c0ca8d5322f208cc8ac822107ee350c67e8227006e05440018ce107be0f6c6a78d55075609cc21a419583de36c42e5858d0b0207c416f8195046645640b8820d0006339c66f8ce319ca337415f83f7006e055c45990e3078222aa0cac58d0b0207c416f819483e3021c0bf820d0006172c7ea8cf919c60f24674915902e2193466e414d94ea053453641ef800600aa0cac20d000633a41708194810f000c015808700de0924112801b0442089c8ac823303e20efc106800303de33d21dfc0b7080202aa0f7c3f703dd07c6043806f0492089400d823322b20884113820d219a000c67a81ef03e20eee05b8403015507c62c085890a4a000c6738cf31faa345c67c41ef800633dc6728cdd006e0f6c0a8d15700f5021e001808722f205440f7802b0b1a160416f82e104e2362c69d819d01820afc53d8a750baa15646e681f10812135432e84570daa18d4085427185c2126c8b441ef800600ac2c085890a4a05448bc858d010e0b7c17081ef1b1634ec2b082bf14e507be0a891790b1a160404382df03dd093e45082fd117107be170820d032b000c67391cf19bd05468bc858d0b02021c16f800319d236546cd8d7f1a62030415f815106ca065420484d508ae042c31986eb0cb6081c6b681c3832e07aa0cacd9f232e175456841518b1216046cc85250bea126c564414d878229a2043cd93010e45e209dc2690155021e10680030b1216046738cef19ea) (ReplayFast.packedGroup 6 0xb8c0be814685c71ad409082e3028e030c08c8f991e4e3e5c22b83ef09ba407c303849709850b8e35a812122c2051e79381271dad03fe35a819d02420cb40a380ff018605fc1808fa91e5e3eac1f784dd2252407c81990590c0e0874171902d21560af42d382c302361a0422b847109863e8c24e85170ded0c060ce812104660f5415e811b08e20c041f783f91f610c067da83ed1f65051e35a832d014e067412b86b903060b8411984b1043a198c85b90eb028e049c77583ed1dce11ac85583010a2200cc1c3833b1dc10c0685580630a220e241c24147833a0b8410e86650d26198c8488f3b1d820fb406082bf028e042c18083050b4210fc22f831f0c621b2a196c121065a030c08b8119057a19641ea8fa91f560fbc8948471206643bc7d146598242457a196c19d0d720b8411986b70cb2030409382bf028e0cb479e46b7833a1ae411983e90d76049c35b46bb87d23cec1f68cff1e6d1ae679781271db91ade77583ed19fe3b9a35acea902523c9a359c4ff0b29196677583ef1dd912d67048001077602cc25a812100861ab225acf0d040e02cc35984b50cb11ace09080410d5b0ee403446a981820afc19681468cb3399432c8f488d4b0d1c1a285948d3f0bcc159423385c208ca1ddc3bb1ee119d6238811a8c2f0a4c159440f874e01a21ddcf5b0002185c1dd8f0c873f0e7c1c043bb8776103a333c3ef2165103e33a86090bea18142f38e651e4e00b40ab86a487770eec301819d21e608641138f270cce103c7544667815e012484243bba2f60eec7a44647805a0e441f1863580c2453403c440f817e103a30bc0010aab0834704449b801e418a214d07f20a1104e016805e877702bc0258239210909361268181077510460cc82190c6a07121d5c33306e500060008f7887530464012837e8683063c03c82638bce191a000c0011ee101f6314861280033c3413181211eb60674000822b0432416430b8f2702ae1a7c894834100fa00e47048f8b03e23e5c20985ee84c73c347ad819d000208ac10c90590c2e19942fa8f2702ae1a7c0c79129068201f401c84d707d210447c58e091f2e02d41d5843280033c347328f271eb600041d48e0904c6048409481271d523b5c0be80c3022e04648af836d857a11c47cc902d0cce3e42131c42906da3b5c0be80c30aaa02540588f9704c60194098838f023211c47c84481a18e063a1b6c42906da025404980b11f2e098c02f803308a63e2a1b6c4290092120407f836c885310a475443a9893602b47ad81350751126e056849a8cb308b432c4341805a0d02352c0790952063a351c28705c91a861f180788d3f055c11583408d3b056c06e469788020dfa34ac401086515ce2b9856f0ba519b604a80930621120624080b1033a08642f786630e8615a485b906900ca0fa41c4843484c7180c304860b216619b42fa8673062e098a348c02706c50db6240819d0432334434886630e86144477590b7212241a4060806517660fa41b6838908ae0e147d84691843217bc3318743216e41a420b80648d0742cc82843a9808201a40ce83b7008201a424082190e8641a47cb83ed07523e4224dc0411eb60674000849b0902067410c90650cc519f619d83868ceb017c0168e648cdb067483081eb057a0c2a333d0330ccd15560248481033a334410c85ef0e861554834466b834e079219bc3370a0919a60be82418186045a11ec2410ba208f22f7c5ef0431126e18b849b044e43e4177816e8ccf0fe489446618046033415a81e488330c5c185426383261064131465fa16e019232ec0490115196601b8199068301dc89b8218867f0d0419f85948ca319fc33a46358c6a198a327c037045e425216ec5b305ad0b5616a858705b900060008f708c9b42ec1ba40019eb6000415e819d205a195c3a1821d1f060b8478646018b3a1802325c0031fa918de38186368c7f1c0c341463b8e1e1af231cc70f0cd117ae37d85ea8c6b1bec32846298df618a22f2c70b0bc918ce38586b68c631a7c34e462d8d3e19f2315c6d90d91189e36c86b48c471bcc37246218de61aca30fc6f30dbd15fe389857e8c3b1a5c362461b8d2e1a8a308c6d50dd9181e37586d28beb1bac32545e98e1a17a22f9c70d0d4117c6386864e8aff1bd42bf44af8d9a12ba006c5f3001917b62f8800c8bd717b400645e98bd200322f2c5e5001910ee037843a8ac7013c7f6408b80d6022a1e9c07107a507e602c81f8844b01bc112421f80de087a110c06f0441088e03782228703016c1c0411780ae045a08ec0570239047e02b811e80d30154034408380d6020a044c06b0111046e02b811a8233015c08c414b80da052a0a7c06d029d0e0e02d8382870b016c1c2437f80b60dfa2b0c0032161157e1a18fdc8a3301647dd44d9800633da267c00319e112fe0018cde8977000c67044a1800633ba000c0011f05126e7f3821882830fe40a04429817e04a4207c155060700bc125c5eb0c0a0546386862701b905062388fa28003092c25081511ef200047808e3f1e063be4115819d099d000618180011ee102368a8805e8003015c170819d028212ec10e81170236198c33086670126029c0bf86fb0e1a1b54303861d0cda185c214808d081e000424d440f893600b4115815700c6469412f8389081e15a421a8f3a893739d41fc84711ce510a66f884bf1bb1)) (q (ReplayFast.packedGroup 6 0x117238fc6ff0cee3fe222ec7290712016c00e800f08ba34747598d290e3e1dfc1b1841d0a661e6a38fc45d00b601546f18d1d1d66015c73d8e97024e34a41c4801d001e0d8c244871f083a14cc3954d1d80b6117475a84e30e52117420683890146024421c852d0f3234643ce85990b721c1437e86211fe60e4c1a78455087a1114804878688bb353c1c4845d1a3e1c761c78eaa88bb0e246a7838d071e1c742718eaa83430dbc22c845d06d616e437e81a121ad1c7623c80571d7239fc7588d1d0146024400e800f086a0d8c29384890e39353e02a8dde834306840cf857e999316e42bf86fc8e530e24051809100aa135c20a8d4f0e5210cc6f2472989ae353c20a872900aa016c26b83891a3e386a394c7291a32353c1c4805900aa37dc248845308ae381419983fb0a363322394c4151a9e0e24051809100b201540908e0b1bee10e428d852d0e51356631387068e7b12ac39e47398a5a10e2394c72901da12ac39c42a98cee0aa26abc51b03d9353e20a8389014602446a784331d5535562298d539da635460938f229a9f114c02d8389082a347c6a6cf931a6f0e347c64d3582d6020a20ac05b00aa10547038d331a6a015402b80d5026e105402a805b1c0e015c76a81251a6d126e048849a80fb058403e4d4b9a963bdc0ad8e4a9a9705840aa8e3c9a9314cc1b145798afa15e422f4d479dbe049c7984d4380b6015c75f81251d2d151600e800f0a8a0d8a20ac38f082a350a28ac515078d351617d90109a87028c050809f00b2015400d84d11bf6146c86582251bfd350633b82a29a7f13ac2824ce799ce16fa69ecd3d1bba37440ab8dda9a7b34f46ea815b1bd534f60b081551ba501f603c807d01b934ee6998e069a730bb413a832e9a6f106c38f4d2980b634a41c783911d5d34a602d80551bc60e2c6f04d1b80ae01546944d199a32028c04f847d0916134c68d877909461dd268dcd1b00aa0e3c7064d3588a63a9a699c38f07223e22698c30100f134be1c78f949a5b15242e94d238be60d6268cc0a3013e34646914d299a4e34a46ef805700aa34ae0918de69a53015c69380551bdd349e6938127025239e2693ce91024a3af2692cde902463792691c48b1a3e3e6a690c1271e55347e05180910865347609281271d39346e02d8f949a3311f4269471b8c621c6a68bc127025239f2343c62b0d0d1c76394871d06de1c8268ac6090d560e3c1b9800500c1344e0bb8d1188e204cc08c4d0f832e07b2686c041015a01a21c0cfdf0701342e12991d49a0f0cf48e84d05817e056c0a1434b86961652681c18b096b12d42df4d0182ce1b2267fc6ff0dba141267ec44519f716cc2ca4cf989da141267bc3550a0933d614b80e7057133ce17e831c99e301340454cef9bee3d5c1c68f588dc713b428386bd8d7a1b8a676c06b00de15240ef824499d7074c11e477d83a60aea39ac22f1cad1cce3b7877d0e6a12943994ce99d223a0c0ab8e2299cf1bfc33b911e8efb12b4253877c99cb0a1406c82a499c701ac03681728c230fdc2b2c5650c2244a2670c6ff0cee446a66fc2130eaf01bc3ab8cdf02ae056c7474cdf8eae01ac0378e2102aa390a4d1c5a913451dbe1778b548eaf01ac037806d1c6a3bbc0b08e808ea31dbc3ab82fb0ea11dbe17c82ff0edd2c0e276850695f72bec581411f8132007c08f847f022d325e2ce8c9695f72bec749815b1c8d33767fa871696072c0c77945ff8bfe0b0a64bc2c30b7a17fe2ff8708976f0bbc0b84b5580d601b40b84b3b82c2055472046378c6e1c5a369c2ed0da52c0e74281611c712bee0aa81571c491d6e25b875a835f06b40d785948bcb065c2f2439f86760e7a564cf2d02ae3c4253dc04914f52a0e1eb83e31cdd29ee0578235210929b60bc814a94cb15d44dcc401086922e602280688d171a2c37e47a389da3f2a3c9c50b0f173f242dd476389da14223a5c5fb0e091d1625a8fc28e2713ac2788ade8e2300b41ed80788e1f127c1e3470da246184a068c0d1061d1c2e1c484328e07014c01446fb89f616c42ca46f5833208a410c46f382ee032c08f46ed88d61bae20483848dcb0a4c17982b4861705e4128830a847708ec36fc0af210909fe13f869a8db30bfc80a46d589d6141a369c26f065d1b360e982b28d9703cc15a46c9818a052a362c5d90ba51af631682a28d7716cc23b46b985d6076c15d46b78bba174a35ac28505fa0b0a354c2eb0ba5199614982b68cb30bac15a46078bbe09ec19745ef8dfe16f228bc4f909ee00a225ad1330639127614382e887ab09bc19343bb89da150a1b8c25122250db619d839d06fd0cb60269062860b0b8418243018bce1a9a171c37100c5098e83f860e8467058403b421d82ee032c0a5418380ee098c0c7414781a2052a046c3190119041e15f8106828300e41f1807a821708a40cc85ee800300047b840ff809a4212000cf0d096a3d6c1dd812100021ad407f810b0282051c061817d022e0db408c4141830246da085c3bb1eb612d40858f8302421ad40a081830186067411983d5057a046c23883fd07f63eca0a0c121043a030c08b8119057a40e41ea81411f5508760ce86b90466087409383fd1dd90876170819d1d821aa479e410b80020eec7ad84b501fe46dc0bf86b90216049c0bf8ed682170674170821d0cc6424476080c1057e461c08540ff81fe) (ReplayFast.packedGroup 6 0xd2a6b4c3fd2169359e12b823e9acb005c8314d638ab228326b0c0b120c5357e0eb823e9abb0a148054bb385da2eca6adc5bf0dfe19dc88f82a5050a29d2474c13d11d10aa615485bc9ab306243e04d55830a08da6a8c2f90e89353e0c4823785fa1d1211ac237046a083a6a3c0a7022d18be05280a70c5d350e011830e9a7313c42cc8cc89a370bec8018ff70d451c5e885911e8c5f18bc11247018e021c5a689d00b0b7d342e7bd8f1f09ba3df2600c54f0ab23002657c54f0ab232ba154c2a90dfd113622685949a0312f43454cff8bba139a676c49d1ff6446a5d9c26f048d0ec61d88c0494db078428747018e02400a530c27504e11b6652e855914c119862d186d88cab030c330407b817e195201bc03700f5299605b8a64846700d4119425587d6095234ec0350d391e6e2ef8d388eff05f4685472f8196344a365c2eb0d951ca617e8ffe8e430bc4676471f80960792357c21f0c5f009c8e8460b881211ac1b645a58b260b6a046c129005e02322bac0b1011115160c084d0887716942cd85a119a5106636a850709da310a20ac3b11806153460443b18aa6153c5ff434189fa00a2181c33b0d2d09c62ef857684ab0cd41eb83c6835302d412a4163835210ea069c0d3061d041e09384291ae5028e17a85dd0e3d024602383b100d101de2cc84eb19fe16ea02fc16100ed006e01a8340801f058c0c740038006035468d801b00aa017c705800f07da000c02b8de7017a01646fb80a1013e37bc20a90352122041c1388e03057a407c2fa84190325017e1c480a3012210cc23c805500ae006c6f3800f0006035409b872108b61cba00dc003005e017c181801a86f30794107430386f2000c02b860320fe003c1c78ed9017a0c0c08443798712028c0488545086618242fa80550492000c02b84d709ca138c2e983791d7a063c0b081551c62340475d43798006180c83f800f017a0de4795849b88b604221bcc003017a180c83f800f17660c0e1b590b28037180c83f800f071e0e3400180571da602f400d87291e46116c5d9401b801e0e3402c8f57071e3e3430586730c0641841c480a30142024400d84390ad215d47bb851b04be42ac113821f1ed9054605e81510c5d092e24b814280ef08bc03b401984b20c7a007c00300b6003c1bc809f0032092c0a9877f00060de400786af0497016c02b8ebf017a03546a18302801f1e6c0078379000604a4017805b00ae126c77480bd0495126e1bc8003025200bc6a3841589ae1052007c00302c2054c02d809100ae003c24d90631c65126e0a9800302c2016c0488059001e126c8318e528937000c0a9801906f2353c0b0812900b6126c8da8a6d1cd9353e0a9805b0122003c8318d4a9a6b166c363c6c708bd34662f380769a03027c00c816902951e6e1c480a3012210cc1bc8003025200bc3cd91230c911e6e26b8379000604a404f805b0032063c0a986af0eff052c6a5470b89ca174a357c1530935105626e84148d3b058403c4655806a1a7231ec6290c790d060b0834080fb00d403e46258b1e11521bcc05b00aa381a0d0c44508a9000e32a80030f36068402d80551c0e38141fc83330c4a015402d8e0700ae379c22d83f90d5e146c1bc46558006016402a8df6800734d40198d190006027c02d80570efe353c38584d709ca35447538ed50ba635546ac82f11a0219546a68f0b02ae398a6acc019001e122407e4d5580ae016c76a81531a99354602d8f248e17028c6a780910e15353e69a83911a32016c7c94d4d824e351e240805e8eff34d41c8879b0712028c048805b0efe353203dc22f00f534d668c879b00b63e22694c7050b7d34661c6879b00ae3b4c6a8838d0f36068402b8d191da517de2fb84269a3f084c7de4d1d9ab20e4a3cdc1a100b6015c2298ea71cf20fe422d8e9100ae39e402a8ddf024e1e6a38ecddf0e3a3a9a68cc3f908b61e6e85990b90c06410a2a2c0a30122151421a468b8d16400a38fc5470ba51956048800f1a6911762ce86551ff1068638f805503421174397c4e31c1911760d0845d00aa1e6c3978e1f0716114c70c472f8e5e1c7a3cdc1a100aa016c38f8e1d0e5f028c04f872d88f213520d0c71f00b6016402b81a107220e3423c8489090e1e6c7b28ee91e72049c39687210b3616e437e8fc70e5e46d42eb479b80b6138c7ca477f8ade10d20d0c71f08ba0684271805b08a634cc7c6472b9e520e3c79241a180b606842298fae83431cac02c805708f2122424384530e421cb477281a11ec11ce6240917a8e57114c02d80570e560e3c6a3472b8efe138c77281271e691ca67c684e31f1d1c7e22e872900ae1c7c395879906de1e1c39c838d08fe3554392477f9dc6049c79947398e521cac3cc871f00b2015428d8df68e571174229845d0e3e1cac1c480a301220154702838b0e72382a395c453071e0e24051809100b614b421c8d4c8e3f347c22e872b0e5234643ce805b00b2015c3bf847f01e63d6476a8f250f0e1d342cd85b90e3e44ea3bfc77f0f2e14cc39283890146024421c8d291a3a1e6a3bfc7250712028c048805b00ae1dfc21c8d290722351a694c05b00ae3ba40938f388eff34643ce852d0f32166427585b90dfe1b7467b877e9a3f1cac394805b00aa385c68f879706aa1dfa68fc05b00aa0e2405180910a6610e43cd8e1b1a3b10743bf472b88a6))) (q (q (ReplayFast.packedGroup 6 0x1d76798879d0b761bfc36e84eb0a0a0d3c37e875d0e4b19dc14384f50afd179679981030e4a000c2468778806300c42f291889e6b000c29887789e67000c3bc8f330a621e62799cf3300b6015c28d8ed49c671bfc1a78e329e67016402b8ec89e63000c24587789e5f0a3417c82c08c4b1524312850e85bf06bc11241c3832e0b7c0e1405f806a017a68ac3ed1a293cb60918ed69d3b0bcc74e4d5785d6181a532c5e109cd0e8e1d18a648c9b146c3268d569e3f0e4401980609e3b010c0344e338dba142a366c2f10d9909b61368e330ba215da78ac1b30a153c4e1438f1181b24032786c8b31e1712b45584f03896e3ffa086c10d05b519e614382fb0cf13c0617786069dfb16442c182d89df3417c3024ea985de05d2741c2fb0fd52c161b08b0498cf0a6c1874bbf98ce3aa46444af195e22efa6efd0e5005510ee21d8e8284cf09141238267044934ae14986fa9a4f349c6f78d2b1bbd3bde833802a9de708a418d4eef86ba111c22a4eed9dda2cdc2528b1e9ddb128c2548b1c9dd708a4351498392fe12a44c14ee98b9e05d239acf6b0e6a3d12773c2fd05f62552772c2fb05cd134e20184d29dc70be44f54de9812637a2770c17702313b7e7ba8e5f045e3d1a350c0390d413b760d182229db305dc06581169daf02f40844de584a2089267dc2db05ae05f408c444d99f611346f246798cf20a8a26ac09309a905260a4816e8d6b168c35a4af196c60be45784ed385f60c7267dc29319f51cae3958dee8ca30d2c32886b48bff165c2ff9002951f16c4757859494f329e45474ec185f6299a75fc2f916bd3af601780609d770cec7584eb585b63ace0678594889b16cc22640e381c600a2758c295052e00a2582c2f306ba2c12757c299053600a2755c40308652c1607c8d62951f2c1417f8a8e9d5312e462f4b9f972212cc5cf4d6399ea0ae414a8028941f358c5074b5796ba15645ab4ea781f20aea750c43f097a402274ec0eb05753a6617d82fd14d53a4e20e8fb69d230bec172484185f2203241fc83f109212f4420484790a212cc4234a7985fa0bec53c46bb822a1aea064c5ad1d1d031e06380c90b293a3e14d82d69d1733848014e8580fe05c2741c59918ed3a062108dc1178539fe5b28a7d0206203a73eca8b1032040c5c64e7b979612945f34e7989da33da739cc53094a3292737c5970b3631fa736c5970b3a2bba731c4a5146929262528a489caf02c407f45f78ad617da72ac54d13a1213e42784a510750c4e04a80930625313664f84a51899394e0f982da9c9b0cec1c14461897a1182725cddb0b71391e2f0854b0d51390e0de8d139a2615ec6944e4185fa0c6a230c43f08c138fe04a90849c7b44e421346c1877a1b0226ac09709a938e62588cfe9bf7128c6fd4d4787a2351a719c5df04da0cba718c4a9155138a62d78595068313ec1a04da39b4600a2694cd290a0d35ee2ef8d7a8e031c0488e46bd8d7a1d8a712c2591f7e137c18f4e2183920764014444b889613ec6cb4e1d88961bea61fc4a5187d386e89c84228c6718cc3074d298c3e34a2664c59d199138667f986fc9c2f12946094cb1958a0bf46454caf995e32c465c4e09827205ba6ffc0f9056937ee254899e9bf312dc25c8c5c907f12dc25c883e8dc706f43714df19ffa09fc1524ded8d4a0e1a6f5c54b0ba537a605384329bcb112c7e847cf83161f3a61bc4a5186d05ce02681728b3f167c5ec4cb18a9a32c26f1c5cd065d198e0cc85eb0cc6085a6f0c2850b3a0b026eec40709a5376e2cb859d0b322ba26ecc11905a9072e27c81cb0a1d37562038d069ba716742cd89e0973b2e7422a4dbb878236ea6e8cdd1149e12cc5214dd1897212dc51d4da19b4212a42518a2a899b025c2664dcf8b3a166c5404d479fd643946a384769b9b10847df4dcb8952128c5544dc984b20c6a6e3c4a5190d37162cd859d1571370e06e903f031d370620f841b17d136fe2548c109b7b12a46144dbb88363ed26dcc0ed02e913d621e857d1b710e0627c84f5070136e68028454934326d425289a09b6f2b142528aaa9b6b313c256893c9a8306f42cb8d409b670cf41e94d41a0063f2c37f857b1a8136a66d48db18952128c6134da9990a12946194d7f9afe36a26d5c4a9179535fe2558d7e9b5330cc256892484d709ac1074da78952128c6114a4d85fa447251bca4d094a28da6d2cda5094a128c61b4da5991212a46154b9d81da1242567cacf173a0bf46534da38b6213f42ca4c67897a12dc6334da1945a12945224d9d9b3a128c6cfc4a91859367661c84a519152dee6ce8b7b094a2e4a6cec4a309522de2617cc2f094a32026cdc34f08a936660288362907b122441e4d978b5e16526cac34f1b23035422a4d8d9b1a363e48184a91251363625684ab186d362e17e8fc3046e1bf426d8fc71ffd36266c484a9095623ea46acd8b16f612b446a4d8b895212ac4674d89985e12b44904d879b0e30e4256892a9b0f12a425589049b0b32b42548c409133361451684ad1131361625484ab1125226e51784ad11353606027845494c3151c53045f98bf216ea3c5c78b19f135fe251891899930a146644d7d89d616647e545a7850a169c2bf4d7b84f60c9a6bcc5b105b535de0de8d5d9aba3f0a6b1cd63142935d684189529ae710342bb4d6d8096022a6b5c1bd06970a1415143498692) (ReplayFast.packedGroup 6 0x1ce0398e2b1c5941b678d8ec9024e37da129c25303f141ae0ca8136889b0a4c226503985ee40e226dc28d0ded12d634584db0969186e01c83590c3601e2832c1bd1e771b7433b8f3b0a0d418617d90030d161c2426d86311da5417617d911ca0b711b4065505184f20cba765d01509fe3fbc00a80fc9d8b176c17583288db7166436d4ebb80b63aea039c0731c563b141178eca8e6b01cc1158734a09f1a941bf504b85f20bfc5ba4fd987fe4742387c3f50e1d0f167ec83ed0789368e0b8804902dd34ae1498d2b1b45077e28b81df0791411e17881df1ac535860248d609d031a941c14a819d322a026e0ce811b8230a2542ca85095229fa65dcbbf19753dde7008f7b07223dda821c1351d81410617c81850e8940fe17582baa0770bac494804f200d03be14980ef056d40e610882e4a067061425a503185ea05ba816c597205904ae2df812b0bfa1c1a816cc8b204f165c2cd847918c1409617881d30c2d407e20e8c2083f70bac149892903f60c9a80ec913095a308280ac025002e03f2808c4b318fd402e6438df919494016253885c90b7216c254883a9bbb05ec6ee4ffb82f60c3a7b7c21306de3dba7fbc5e105de0ca27fac203064d3fb611590b49fcf440418843c98a92143a10cce3721fe08641e481428bff0bfc14681030bfd3c561098e3690830d3c78a47fd88aa0d3c285473d8e7a0162041c0b101051fb63f6884105fa0bfc3fe461582c2193a195c2ef0655103e021840e800b0fbc1ed849f0286190c838814d0c2a0f1c00280789fbb0bac8034fd9871e018a136c5df04d90ea623883a89faf0fc481a4eb387160eaa066c0cd1d653f561f791149fa7054c0a54703867e1c0a7e5c17f02313de6114825e99d304cc0f843cf879e0c647bc407f85ea01fc0ba4bb5894e308a5acc933094e324a578cbb519d129e653c8ee7151201dc5784a8995122d6417c8ae89dcf2b8c5d782f916a129e653c846f00ee29ce5398a8705fe2bf2539c2fd05f629c2237ca8905fa0bec539446788de119c2ca49579d8e255c4b482ff131d3b1e773896705f225f2420c7ed1082206a3f6c7ed0ff538be53c8af09c5738ac11682291c5d38ae715822b1d8d3f261a284548ca7002c3294425a27210927ddd0b921123a0e00483728fdb3a0c3f64fb593c6257c0de8ad29d8302d478e4e5b85fa3b0259acb3515860be45c84e35954e12b44544d9797ee12a45e84ce3943a447c587459f8b42167a3abca93095a22923a3c4451b2d1cee035806d02da1cec3a387568ecb3f0c7fb8fbc8783084c038806b00de01b403a8e5b1c6a0f0409e87648e530bcc07c8ce28e371c6c3944fb3805a0b8a7d8cf21024e3b42713c1251d49352e6a58e268f4b026c04c83108ecf0bb41ea47478e8e1e9410987669f5f009c012829c9f57074c74e46c58a8e1b127d4c59b0f153e8e7d18b37095622fa7d1c4a7094623027ccc4a9095a2302536c54906c229b27c8c2f103a608fa7c4c1f70a7d0a8e292853e833f065c0cf82a29e7715ec151492181620ffc21a485d924224aa423cf3b195920fe41f884710b93bd6143821305d1359e17c8fbd063608446b34e8989da3a242dd4ef188d6157a063c0c700513a2637f86fd1c931e2c6c8c34f0e491a4600a8690854f3644153419189ba0642327c3190c9d370e05e8dc29c6f0bfc14682e4976b2ed47788e36976b058471b4aff856a172c2ca4a89976a2bfc17f8a8899e710041c2457d8afa118a38dc71b19e538ee71d815b02aa392271dce3b02c23bd2713ce271d2e055c7444e379c8a055471b464d87f61932778c15b1de117962f2856c9efb0bac1974f79832219c62fa86709ee3008c07e4883894a220a6a6c0c102850e6e0168d4c86070e6c181437586720fcc1ba4f6d805a01827b5c093014e10d27b1c0131ec50b9e14682e69ecf0a0c1734f6582fe04727b1c02506c522ae45584a5114d186e30d86189dc3248c3df818b11b1234647988e7096e2392065c0cb1dc1204e08e811b0126004c0344405880a0d0c1c347b78972204c0c581890f6d204e409818711a12e9e7b18ba71036061c46f4f639ec624ac0c2885c9ec7062c0c487c6996b21cc2448cb49ec308f47a8cd0d041d131e2a384c69e93219c2448cac9e8f030c08d4f4581e60aea7a1c05303c93cf607c86e48c6f18dc2eb44c38986050c82f86d09e772d0c17f8ad29e73130480f4f3586120c9268ecd1d0b7124a61758616924324a44908533124e154c2948922925324a4493854f124924a649486ff0dba14ec29688e7124613ac67b88f892533cd44939003125214bc2a989229e6b14e479a4f378bb60cba79ad0031251194617682750bbe0caa2d1c5a30ca133762d18cdd1ffd3cce1f9833906e53cc605f81429a430ed405a879d89c63aaa3bcc0b107fe418c00b91d080af015c02a87788f33168466e911c8f2f1c6c769478d85f21d523c4cedb1a4238323c3c3fb23451e161fd81970c991d3602c874d00b21e1425180030a621dd23c2c4a30f1215643c6477981da04da3aec2851e211d5614382e68e9b12a43c2474b85de052a02cc0030ef2016423d87868bcb1d2c2dd405980b23cd43cc40a18b22160c16d40598bca1d54798879d0b36000c2dd87790dfe14dc36e87970daa06cc02c875d0e99027e143857e80b3028404f805900ae0a4c16a8fe90621)) (q (ReplayFast.packedGroup 6 0x164c15a405780a205ca00ec2eb0d9640fc39990070b260a5c0d98489091e11fc00e8e2100ae016439e87530b721ff439b47538b3616743a947fd8dfe1b743fe473789561cda00ec77d19c2123c2448d8d0efa338423f82eb200e00742cd859d1c69007681f81d90efa338400e848903661ccc4958d890b7238cc34742a383fe0a8a128c25101a1346625688c29a1312a45844ce185d603cc803847f0de705bc0ba86f320d524ae14a86ca82b724ac0ad81571d3524ae71181551c9d244e4898907097a24aa61cd031032929166e88c391489334e466813d16cd333e7958e6902ae3c3a03dc59b00f51a3e7e08454860b0c14170868f20be051265dced106323b3a65acd190d4d217625484ad10b932262178576990b0dbc6a54c699e623be48b54c599c4e380a3bec2f10ef9249e0b1902f05ad0c064938901095630d20a0ceb306020502451c093014e10e2127c24f1146232a61cca57097a28f2259c4b709662f82063cce10b71015602a8043018d30de16682528faf1f5c3ed85530fa52efe10582ba816f02dc21c4b79999e334a566c593088e1124710869e9573129448e46e1a09e1492313c5cf0ba21b843138d731f6d233e4678479157129ce17c8ffc919f2b345398ce7119d2c6e2558b1a966f396c58c4b2f835e08f2566c47905ea0bc444c4a7388f20bc417a889908fe29cc56682f51637128c25488f695f312a447e4acd895629ce23c82f514e6212425387ba94e70bd423c80d910b9234e45d80d90ffd233e17a84791f4519c6035823c84b7096c46984a5119d096e25384ad16f1093e451824e838f071c0ea80288327096c3388192914729cc46f82ff11452b2e7cc88bc95873b8c5004ab988fa0bd46c64927895212b44934ab785f20b9a539c2fb05f222da530c1891da529367c2856b1ee923060c58185118128ee10191530479215e7b18454830f061c5d18925030a215a293c1551da50f3617d868a835729cc77340e185f61d52068c5870b1a164c16f405b86ca1224246847f00b60a540d5829901c20f346e2852701a22b1456d845f1c32400a068c283091211fc246805b052a0a641c181ab01c20f342938dc5024228ec6458bf7196a295c5a4843f0b721bfc33b86f7223e13b406a80d11e9128ee244847f091a016c14a8299070606ac070848f079a149c6e2836520061bf47f9845f148a2cdc17f900f0d1603545df445f887e12f422f452798ae31a45978ab9147a0bfc30084970d150f361c1855f06fe102434b83651476149c1e6807b0b721bf47e38a4d156e2a5455f8ac3154e12dc6dd4a4d9b3a293417f8b2d16662c2c25b8dbb163529362eb8f032016153c68443cd8b360f342dc8dc10dfa3f1c7f98dcb1b3e12e488e8465057e3da251dc3830d2e0d9451d859b079a16e437f86fd1f8e2b2c5268ad10a9e14b45664a4d9f8e30dc5a089f5167229346bb854f15f225c45308b3e986f3f1c2cd8be7149e324c2768d911f512f9e17f911c959734246508acb167a0bfc7ff4a3b80f6128c2dc86fd0dfe2cb462c8c5b14761b1e2768e48879b166c21f84b30d8d038624784891b4901ee2ce85971585016e02d848908fe123c03d40d18b260d942938c391972107484c407b894630dc70b83650b3610fc2528c39097a1b1a02dc47f091a0e0c02d8bed0a5a2fa42a78be680b7016c23f848d06fe02740708383091e122484d807b18ae32242c98c8501a2149c1e640d19902366c7d4407b88fe12342af837f0812016c244848f0d2e02740708cbb0706426c6d88da5014e025c05480e10b2604841128e7501a23c146de8eaf1cee01ec72e4e77809a11526dece75091211fc0688f05091e12342c9812100f6397473b8a611b7939de07f8b9d011139d675c8ea321463ada72ece751cee428c72e4f059e0a3c5c78c90a38a82106c6134dbda0061bf47e384a918222aa45268b789b6336c42a78dbca137164c1b28c61194e322c2cd909b194a108484c509b8b26328422a834f1f52149c6494cbb80b611fc246837f013a03841c1848f09120d945dfcbbf213634142c990a32016429465d8c2d0836322a65dcd05214e42a42998cbaa153149c07850a78972106c60850a5a1364262851d01f2131426e2cd859718c142666cd8d1c977f2efc653501f8842407a078cc8106aa3082070c0e101e200a265dcc811976315c7d48c84a12b062c8474eb387da3aca207c135081d131e13a84c680c700b40314f3182aa3cc221dc5b70875410e1da90429d6b0a6c75a42678a8e099a849c3f1237911862d084608cab004c32a443b8b2e10ea1c0c4f707013f2619d8fc89a0b2f4c5f684b917c501ee682863d00f5400602790008d830fd41eb84dd04aa1b0483d42cb804a009c1658117023602941be81f885970b2c16986a49f27013419e836286470c8419185d28b4b16142d245658baa159269dcd3b1f25356607b80e50681061e6ac81870316236a6accd591031423e76991332005422e206856ca10f151c7e7508385f241f2095c1030255420617790508f33040c17f828d0f311b1617a86c4a0fb0a344d1507381aa3822524c1f705a928ce5248a329f8b13ac67b4fb1830a3f148998ed29abf1524176826f1abd33562cc8077069e404c37f87250df9333e7d88ccf0ab233527d8c54f0aa6332a669ccd319b6153466c4e2d9f62380a715c5e10d51) (q (ReplayFast.packedGroup 6 0x2f844d186810d1a0b9c09e8bec8eaf0bac6bd44c384321d5a080c219166e1d5c5e181010985180609e8be28987400c34586010dfe1c24346863105ce234409e8b6714c22f8a080c757166e400c37f868d09860b9c66990030dfe1a3417382370202061409e8489103d130e24484c28fff12ac5fb460195e622ec6a78b0e89872bcc45d8d550ffd0b9617f90030dfe1a3450d8e8b1aee1a8c0d982e51329086610c83cd9e020572172c211098d086659b8219079a180426182e516d2198425b8b668e7b341425b84bd17a91a1e3948acc85cb0a340a98fc3211e0b9464b86ff0246425433b868d19c63b9417980f91c11130e10c8601166e0f3424484c3101e17fc23c8b648987054c080c4d7051a3f0c33082e5192e1bfc1fe85ff02021a3477284791782129426146019612129458643cd96322ff45ba83cd17ee3f0c6a886ff03161a3441582e701da04e40b7903105e626746bb8a26879b2c64244882b051a325c0818be885cb0a347e18661211e325c37f83fd0d1a41247724219966e2a945338a7d04322a6484a87010fde11fc54a421988f20f320aec15d1546303c5f58b17051a0bfc2518bf508f212245ef8829020612f466e419d962e303c5f5819d094612245fa419d96e62a8c414819d17be11e45fa818b096e1c6a0cec2ff08c21a1c83e415d84321cf41728601114a0a3446982ff1a021bfc34682e711de0bfc68086ff0d1a0b9c33b828d033a129c0ae82a51435234e2ce88f3144e403425580d917ee122441548a585ca2a944ee88a50e2e399406c84890fdd18065fe8a9b143e0bfc474860085cb299c4f7859d050a40345e2848911a508660a9873d05ca23944ac899714462f340cec2ff051a167468086ff0dfa1a3433f8e3721fe0b0c16080c1033a0862511c997144e340472186fd133a19fc1378bd109522fdc244832b08f220ac17b907d17c1265e5508aa50a9e2a7a4acc2ef17fa2a6c50f82ff0c0241cc38b48e5962a3ac458c42e582a61cf459b89971a021bfc37e86770d1a19fc47289590b3a0a3417382e505860b0409c80c1033a2a5c34583fd0432288c5b887452242412210cc68b05ce153c24b8a1b1a82086254bc59d144e403472180d5206226724accd010dfe1a3455289dd1a821c5c3aa895901aa2a4e09c903091cb340437e867f166e2c5453389ef1632344c6f085530aae436239eca930e7a398454b88e505fe2f0e47984ad17a1239600e8d970b3a16e434586ff0d1a0b9c24b8bc311c9365e479882b1a0212ac37e8bf70cfe41f45f4c47917c12a5e59b8a930b3a1cf473085b90dfe1a341738a971b2e23be477813d17d1365e2a98be4952f1a3417388f316ea05643a24a938eae1cf639e8e611526167407c82f30b721bfc37e868d0cfe2a5c70490fe952f00744158a9705ee3fdc6cb4a97a0fa2f8423c8d9695271cf473080f905e62cdc2ce85b90dfe1a3470482e68e7b3984550873d152e0bdc7fb8a92952f2a4c23c8a968e7b2cdc55290030e1218c437f868d14fa03e4179914504b205bc4ac81391ece1cf2730ce6114ce2c6475b8eaf05ee3fdc5884eb79632299c59b8eaf9d5e2c325d9c26f1ea22eca195c5e106553ac62a78b129d5f400c37e8fc70d163c0c25e8b0f08f22c2a72dccd11bc12f9617f828d0b2e3f0c37f86fd0cc21a3433f83fd1c6e432c16048e991d22f92680c5bb200616745524a97954a2a8c54b8d0115292cde59b8a7d166e412c57943cd954a2a8c53e8a67152e2a5425e83cc966f2cdc17c8e5b1549088e0d782229d473d8c00148e19786238266ac4eb19a939de25588209ceb420c7de899304262f6a00ec0f3003938a62228e2891c3239425288e09cd30c6c351825704223d82732c8a509562a625e2c8bb09562c3a473c213077507760ee84ad09562f120eec8e7095223820e6c2f108aa0ae4224844703ba07340144e61917639762568b0891e323c42538bea8dc70a1c3714dc59b8a39741ed83d71cc139767c583e31cc937167338f9707be3e32684d04506552fee1878bb697f32f3c2528bea979b2fa42528bcc97df0d3c5e4c4f519912f1e6e28bc695272a642548a92962334245874a1d97922fba50bca1d0952285a4cbcb1117f62fe45b58a9b132e287a727c0cb02dd1b8676c816e8d1f163c2c986e082f305e40b7413b84f204ea001c0030d1d39260019000959b000c56641c78006071a6acc0031ab138d6001904683bf000c0ef434180060d02714c0031c5134ae0018d2a8e07000c3814a8f80062a3a28bc0030a2d04ee001813a84db000c136444d80061132719c0031d612c160018b049ac7000c6b14e2780063aba710c0031c410936001824c9c33000c7e840ab800602aa014c0030051385e0018fc09ba33dac2734085851a2adc17c8c97063a03040ac8143010a12ba4cbc2f90b3a0a1c80686010bf2035409c82592062265a6e2c4a517c92f0e25684a7178537062d78490979312a45e44dbd88b60502071c00301ea038a6ddc0c3023103360668118847708ec0ba4db186660d623c2c3330f0935ce2f0832e99c31784495c2ef065d0ae63a982b88ee303e43b847fd9bde383426e8e0a8eeb04e455b46cb87da0dca001c6cb00051dc634f87538b261152001c0030ee212943ba474d8a923f3a39ec1d30d3d1cde17c8ef31f791b2e242874c82e703e4179805988aa) (ReplayFast.packedGroup 6 0x34a4193c867175e40cc49942a3852616c40fb82db0226387471042158cca3c74107415f8a6214442db819d0546057c00e82150a9e122403d85b90e1218c437e8fc712e629d456b8a8b20ba2afa10ac01d00f612242dc87050bf60c9c0798214864f2b6c4b38dcd1521057e15185310a22057c5864197a0a6110c231415f8b6e067403d85b90dfe1a340af81970986153c2ff83271e1917fe46384ad16490c9e17f90ff0d16125c42585ff18b5065e03d85b90e1218c42a78dc300f616e4384863117ca2c046f0897682bf01ec0cb815f15da2b8c3c583551569057e2dc86fd0cfe057c5af887318fa0a344d182f71fee36d20afc2eb0b721bfc346863902be1e8c0d98fe904631634723415f8bc231c443389cb16a2040c1468213192e0ba417b8ff7064e24cc12b815f0461065e03d85b90e1218c46d5819715da1fec4b38a910f161e8c12c834f03660c6c00c87711197061412741978b721c2431886fd0cfe1bfc4c78e090f161e8c276834f06ae06cc3b888cb10362c1c0cb8b9091972da400c88cb030a2032586c2a30a622c324b9c97317462e345f38b0092e72f946c58de112e538265dd87090c621bf433f8de1131d0a8e23c82a29b8729d47048962854714c42db85af1b860bcc39480f901c60aec27d837d0545366e27484fb09fa14144ac8d9a9cbb03cc33281c901de385c4784e4183b2014415d4ba189522e823bac775179508565bd859d0b721bfc346821505e605bc3ba8eec842b16742dc86fd0cfe3e8c6bf87651e5e154410a90d6832f0a3426d8443032d38664ac8e210575382654582592289263e4c7897d0fb6420c4d94de184b20c6c7208ebe8afb040c2be89a29b87361c2a78d7e9b7b220448c84a511fd220625384ad184d1eb65b48ab705f235440ac888120fa1eb26dccea9018a2eda6d3c0ed206135ce4298ba121062d0a6b5cad509522aba617cda7185d234646888529ac7035c0cb44f3918612ac5a141978cfe040c162819703da195c2f484f3088215fa5f5c5cd0b9e08fa0f1cbeb15b1074607c877108aa078c0e846df95d625941098a768db31b64519423984721b7a62ec5ff18b92ed645a89391112237468f88c891e723cc2568bb498d3128c47c4bd197a228ba5d2c2ed04de35ca544c4ab121d29c62cd859d158129ae56c8ba5010a2d1a1adc0f9039a0d7c1ad81d31ac5281e7c28f811da23dfc72f8dbd1f0d00167c28f831f0e3c240028e5e8c5b281c31687090b7a16742cc8adc940f446c1a58a7093e73c247c18e031f0e3c84752849f18d111be2378a8892df2cc44b78d6b14d525365198a0713e6253468f89e0957b166455e4dab96ea2b8a6d1c6c90569365e07c82f302e60ad46bbc35f06b638ca5a4c4a914d1271e4d484a9138d03d65a484a91655038e07a81d90392038a5e9ca33037a357488d8a7481eb0bcc34f82bb01ea38ca071c2f301c638cc15a48ad97a622b22b2c3fd0ac9355657a8f15170122b645384a91159353e1098a70957b166c2ce8abc95f312942548c828f7f2be43df4d2b916212b455741018a6604020e8c1d11c2d34062db81008f1b35440aa878c9237340448084a51235340625684a71851338e25688391aaa314a669cb83095a23724e4ccbf15c227245a78b691759330e26a84e697fb2acc25688b497e328d4256889e97d712a45594be983b63d12379c2ef08fe03b437948979126129444b4be3895a129c5544bd3895612b45554afd956a12b445b4985930a2eba563caad094a2b1a3a2c74517a526164c28bab1e2a2bf25eaca8715a62b8c3f9909514e11d163a28be5031620125e9cbe516852f462528a4697972a5c5a14bc595a62f0e2548aac978322bc2568aac973b32cc5d28ad9138a2da45a34b6785fa2d9c3454b75975e330c4e58b5116d3084c3b24b679f861c2431883fd216a3902504ca0909522812587c0c31f952c362db84909613025c1404a5394a612a4518490b982e12b44854af9895a20d2579c48917392a560ed86168e3309bc670462b8c561c642eb4855894e12b461241899dc206140c4885492472a54491444d9c3213dc2264aa5a0061c2431886ff0d1a0bec7458eeb22892a6e2528c9a952f12a45904923952e248a54cc1af047d2a5e2568c30952b12ac57c4a7d80264212533c2ef1b712986222847694af368c511d085176d287e4cb82da899b024c2664a1b947212a452b49dd80861152489c0d91225265e149811901860ad24acc0fb12b103a60748136905320a45d04995897a35124c8c4a710992566073802891e7245425288fa91e316c40fb810d01de34aa477c8d711d3129c5ca410d8536043213fd11b04fe4512472c4a51881238e2548c3c91a7039401448d1895220ca452c4a9182920a62548b7c8c030a4c7ee86010fff030c16d47579d6a33ea077c1d901dd180671089288987165c6708ff704ae0bdc2dc868b0e0a12c42fd908b14c90f365e584ad11d90b9e6d58bf085cb21f425689908433048c6e1419d820223c41e6813c82bb151c12e8fce827b0674080c15d04320404261875720061bfc34687ff10520bfc173813d11d20b9400e881f0bfe2f4c23c84ab0c0120a672e87ff9176198446884890f6617fc23c88e28eaf130c0ae8101043223cc3ff882905ee23cc2ce8489105617bc33b8ce50eae289a414cb1911e60a3424484791056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b742a68ade90cf39e4559854d155d210e5d4854d17591f267e28b808ebb3f1441b47358bba322222fc2ed1d0907462d0845e803b0bac00e415f82be1ca40e843c5871e0f12390c7211c691b862ce875c8987095c39a41df8e42077a0dac5310369105e36e8e4309da33e44ae8955069e166c39243278b7e1bf433f8e4311522622150cf470dc107b63e48d1f0fb906d629685290b6e06740f68327082e0a8426181ed0b6e06741938417054216fc37e85110b3a357444d81b5102a200c5c441b58a22219c0da82850e1218c437e867f0dfe1a3468f8843100a200e01d88029087210c63785510032048c86b82c490cf1f4443389ac913735742ce85b7033a0a842df889b102a219c5c4489b9aba06cc2ce85b7033a0a842df87090c621bf433f86ff0d1a226c79782f903ce39a244dc8051662219e01d86fd10070a146b142a18b7e1bfc33b86dd0dfa13b467c8b031cf217fc1a782a109ea15fc2cd8aa6882f0c9c2db819d03da117420b84c395c2153c57144178b7e1bfc673845d0dba39e45344327800207b419384c314210c9e2db819d064e00042df86fd0cfe27943f18a3f06f7420c4fc43278b7e1bfc36e81ed1cf2000440181ed8a5216dc0ce8001146616fc37e867f0e0a17ec37f86770a22219c1938bab18da2b7c4308cbf0b360a146ae810301b60b140cf81ed21ae195c20b85f11f7e0712193c001064e16dc0ce8867146616fc37e867f0dfe1b742888e431a2607040dc82a1114e0dec44d88a98faa258c4d8908312ed0dee2df86fd0cfe373c73e881915160b1406b837b0019226e000889b1465229e1a884ef0a09226e17a80d50b7e1bfc34686dd11021fdc5758ab101ae2bb467b855709de414a444c4a5194122060ba816f1a1a04e476c8ab71a4e201a433ca330b7e1bfc33b86dd08ba0a9456f857b19ee2ac2193c531064d213620e8fbe9097279473c89de8bff16fc37f86770dba13b45f78cf88987153c50a43278a5a212c2ff884b0a5216dc09e884d03560c9c2a784c28bff00042ff886690e7036448688db2106231a2ffc5bf0dfa3fcc2ff484b800214a42db813d109628ca433cd5b1465213627685bf0dfe1b7433b8e7919f20d3c27a8cc917c6229a425cdd30b721bfc36e889b1cf2210444945ff8bfe0364253884a9083129c5154803946a1fee2a78a38803b2fa400e46599e8e046c14b865882bf1ca458240018002057c3a2c2f103a63d122ffc93d0f8222cc48684611231141e41b84ad0f81057e000815f0a620346137877d05e203ec06891531bc63e42132c5af0b22141c7194225848e0914132822482bf000481281d3021a057c288874482bf0004812877d01f6074c08685290a6216dc296819d0a2217fc068825702bd034636681d3041e34340348ceb012a03422ffc001204a1df40e9810d0a2228ec8a9820306d235847c885cd198617fa3f8cda919f230ba3cfc88111fd057e03d85b90caa1c24318815f0c02334c2a78be516011d1623c85fe800314a4000473b8b2611242238e21056d19565e08afd0e7612b432a8a7e8e7722a445988a706aa3ea232ac4ad0fe22a9c7d88a6882bf0c7c0af831a8c7335544bf460191be12b45c345ff9b0e22b446a823717ca362c4608802800314b4000415f91961fb204dcdab03561d12000c09b003a057c04d8001052616c40fb82db05ae05f47f380f30e7639720afc09b003a026c000815f091229c44e485b90dfe1c2436e868d0c6217fc5da8e9d108205ca2ffc4ab094e12b4535415f88fe026e000815f0b620a4c0fb82db01360bac4948655052616c40fb82d705b605f4175899708f20a4c2d881f705ae0b6c0be82eb132e3cf449481b31b0e35fc2cb87a30f3e17fa04dc15f052616c40fb82d705b605f417b80011fce026c4cb81190eae0bcc00f80cf1cde16e437f86dd1b36130e5d68863206624c204dc531013508c643b8bbd18fe420c5b0415f8ff618040008e6d0b6e16e437f868d02be08c406a80f90c7212b45938bfd1322129c62e89d718fe2d8466b812b051a084c0acc15905d108c6118865882bf1ccc26184ab02be18e23fdc0011cda11e42dc86ff0d1a130c25484ab0c7205cc086834f03661e4c61e4639919224e445a88891e2a2502300c0011cda16ec37f86dd0a222724300872901f22b3422a834f19f218e457546019cda16ec37f868d176a180454687f914ee2bbc3c7c2fb206518e666b8be516b518066718cd2898727146598ad919723c545a34495909a128c42c42158e52057e6cb8490825f1ca43b88d770d3d04361798ea68003057c000801d052616c40fb82d705b605f40868665228e04bc107410d8b6207dc14982d70f4a0a4c2d881f705ae0b6c0be8fe7021a03bc4788e2106820d14292400182be0a4c2d881f705ae0b6c0be82f70a62130c10a82eb1252265c32a8edd0a9e1a2c82285ff00e21e3c24a80008bff40ec0fb85b10c020d04283c37d0a49085626182930b6207dc16b82db02fa0bdc7f3809b019a032c08c858f09d213ec06182230622199405481b32006153c34586ff0dba47442838001092a323204dc2930b6207dc16b82db02fa3f9c8a3866d0622085404d82a289870a4c2d881f705ae0b6c0be84c305d6265c79e84791b0d130e14985b103ee0b5c16d817d1fce0bdc8a3866d0622026c10a81b3054603344cb84e905e6) (ReplayFast.packedGroup 6 0x206a2becb891cf22dda28ccabd0b721bf4231c463141911962db81b5157a16e4095800b05721044257828508ca34e428a854d087e2e6a28ac54d171d11960da8abd0b7204ac00582b90b6e104425786fd08c7205c0968b8a88231bfc36e872901f2074c28981cd02be0d3c67c884285732af42dc86fd1fe619fc40c8e7d171a19545d8400b82560bd40da8abd0b721bf47f9867f0dfe1b742db800b0822119413985330572146428a836f0ab21fa413bcff30cfe040c231857d087e09da28cc6ff0cee0d2c0d986b70921145651f8e7914510ae629982b90a662af42dc86fd0cfe1314841862d13f5131652085ff18d5119600582270a3211942a68b6710ed119628c81b500162af427882270b721bf47f9867f0e0a188c2fe836f0206420c231851d08ca10fc0f4851509e2156c2ac87050c421bfc37384a9098a1b443a182170a860f641ee8fb68bfb089c2a68b6718fd14660da800b0a3221ac2a7886c8a3314640da85b7157a16e437f86dd0dfa19fc7f9812b001610443168a5d0bfa28c2316c6ff0cee1bf41a588031ff117f655e85b90dfe1b7473c82f50dfa19fc38285fb083a15b412b839903ae15240824519836a002c63a854f18ed104634380f903a6144c22a815f069e33e41cc84110a9a0dbc5a7886305f215f2208c54d18dd0e6642f8c6b21062d2a005c12b05ea06d455e85b90dfe19dc2db800b0a8e09cc2898a33069606cc082c23f048e14647a8400b82560bd40a981b5157a16e437e867f0e0a188437f868d0cee1b742fe8a3306963fe406a803b092610441b781490206041406e883710de002c20e860922f60e620a4c6fd1fe61bfc33b846309ea393476a811b02920472208c22718323f142088fbd166517f637e867f0e0a18840da868701f2074c22a815f069e124c03b8c3b18da3a4c65f449398e6124c43444af941a153450842b98fca17fc42f41858dfe19dc37e84f50b4d04b66ae880308b904ae0da812b025a061478584ad155e15342998bfc830b04b40da88b11166156445b412d8b6e124415c812b025a06d455e85b9095e06140da8533095a334c2a68b7e830b14cc37f84ad0dfa19fc34687ad030a14562a68b26830b20d40c28514895f0ae409681b5157a16e437f868d095e233443e8d1f11750ae62db84910bfa135c15c862d16dd17f647688ff057212a449245158e1218c46228019134912be15c81b50a2a12bc46c4515825a04ac15c81b5157a16e428a85330bf9145637f868d110e347c46242b9836a2af42dc86fd1fe619fc28a82b9171a206473e865586de15f423285d517750ae60da8abd0b721bf415c84d70c5b06d455e85b90e1218c437f868d095a129c0428b248a2b31cc4348bb10927420c5a942b99fe619fc46d87c1126a24341b7857d05fa24f2095c5b702561242114cc6911ed04ae0958228846f2a1c73c8a7e8453195468041599f8a2ac2095c12d036a0ae46808229092623a455e85b90dfe1b7473c88110b721bfc36e8cf9069e39e4276868d15ea136c21e845501aa0a344bf8b770426056409542299a02124c2568229106641040c2823716a108a655e85b90dfe1bf433f87090c62124c25686e70d1a1b7458188a7094e1eb4400818520660c7c1148956895f156446f4493957a16e437f85151a0216e437f86dd09261ef473c87b4892716e437e8ff30cfe1bfc36e84931f8a1f9a249c4d711ea0dbc081846508c615642ad8493098a1b3c25745158dba23ac4968e7911f908a611483bb07ee14522fec54d0b721bfc3468bb4857306d455e85b90dfe1b7415c8b6f17621f245d542b9957a16e415c86ff0dba17f455e85b90dfa3fcc2db9041030a06745a98b4d166601dc1b7810302560d3c23180d5087a11522fec869104a1d7443042b98dfe1b744768935125e3f1447f412d857214cc39081b5157a16e437f86dd0b6e067409685fd0c5a212c25687070fd61fcc66a87f48e0f2af47898a688c5b223445888af19aa22822feca3311661fdc7898a74825b16dc15c819d0e4206d455e85b90dfa19fc3df87c3025a06cc3d1862d13f228fc50590830fc504b62dc86ff0d1a04b422e86e10bfe20143c68814825b16e425682730e0e17f438286230ff213c443981e7041e0174686823d042228143b287dd030a40cc15f812c90e714741b78a288d6f151c12386b71a1a09223fcca0d11821f923e1c7c30bfe1f9e3de890911ae420c46147c3912a22443d79083111d1efe2dc86fd0cfe1bfc33b86dd146624c422e88a910e61d72390c2b90b6e144e28984908af32ea473c8b7e8a27151c0e9827305e2091c2ee86b7061a144c01542b98572232c0eb81b5157a16e437e8ff30e421efc695854d15422a344f488b515821fe41b790331e263c442bc855b22da46523dfc5b90dfa19fc37f86770f7e1f9c3e18ce513211f0e48788dd0f86420c46447e79422227c3f3904113f91efe2dc86fd0a9a22746ae845d1216200c3df489d941a1f94460889c8e432af42dc8a330e422b9457588458aa62bb2390c45d01aa21144548625069e1c84499886f0dc224e2499c7050c423a4c1e64721906e1b8447f42b99196077e0eb81df06ba0d84229872083bf0bc467a81df01f60ae2498c92f10c2339451948cb8b6e06d429f48c1a08227ea454c93501b221a2281cd5d069e140c5e44845921a0364422489b95c2)) (q (ReplayFast.packedGroup 6 0x11ec005415988f2235201fc00b08f600fc2ce85b90a5a34040ac8a050bfe2df20acc6ff0dba39e45d6854f175d00fe2ce85b90dfe1b7401f857916d900fe467859d0b721bfc36e803f16fa2c0c0d9854d00622e0a01fc8cf0b3a16e437f86dd007e06cc2ce87a308f22e8201fc54d006234047e28bac806309cc2a38104801700c429b800a806300c401f800b090a2b5c0a4c4a9156100fe01f803100161214456412d97c622aa01fc03f0062002c0da8abd0b721bfc36e848502e60d3c095ccf9178900fe00584850062002c0da8abd0b721bfc37e8bc5007e105c09589e6807f089c01881b51ad606d455e85b90dfe1b7467c834f160600fc01886e70cee04b40dc8cd509ea34e41458b4915560d4c1ee800d0776416410b412d8062002c095c53b0a9a27a2018c00b0a6e04b40da8abd0b721bfc36e812b02b200c40a4815f02e505260ac803102560524414415f869e33e441441498bfe2822018c159025604b400581b5157a16e437e867f0dfe19dc5d58bb1171a00c44c481eb02e62f4a018c4eb171a1db473e83890cfe0bd40a482a114660a142d383b90db60b1422184410062379a0acc12b025a002c0da8abd0b721bfc34686dd02b208c40af8237064e0eb427886fd0cfe1bfc346818503da420c12fc9f7094627d211bc0f905e605cc1a78cf90eea05ba0afc15f19f211741a7817284630564095812d001606d455e82f516aa05241d682310b7208dc27881851b4108de2dc86fd04ee17fc52942318b721bfc36e8231069e33e460a84a918c508c62dc84c509e2061451e84a9145107ae1a78077187612a46b941e985f2340a0acc12b1b51052617a835a825b002c096848511a904b600581b5025a2af42dc86fd0cfe12140a4815903771eec25487b4833f067c25684a7105d067e3dc84a50f6904b6242812d120e12a447a4159895a12ac4184149a1063e8a096c4ad0956304a095c485001706d4005812b153a2a7c68085330a9a2a82095c00b02b205240da812b025a067c299854d0ab22bba0cfcabd0b7206ec0f484f1157a16e4382862303d60dbc28e86ff0cee156c0cf903683d72aec721895c83d313c438286230dfe1b744f089e5128a0dbc58188a7036e06fc28e89db03d6195c2f4844305221bda0ddc5b7157a16e437f86dd037615a40f3823103d208da118c34f1c9a33e455d836f1b5e028c24841e9844e13c437e8ff30e0a188c37f867709ea1bdc04f828903d20dbc804851d03d6196c87586930cde465412f85f883d31b7455d8e79154d079e36e884a8377219c44d414982b2002c0da8149108a14cc5754149957a05242dc4159801606d455e85b90dfe1b740ac8ae50a662b9c2a78ae8832f15240eb83c90c4a072c27b80f711a505665728add1cf22aba096c12b036a2af42dc87050c421bfc37386dd0b6e1a1c07c810108aa0d3c0968713029233e455d889b1f6e144c4b08aad07b2353c2a141498dfe1b740ac8ade825b2b7467c8ae4801704ac0da812d0292002c5018b6f16da17fc5b585330af9002e0da812b001604b40a48abd0b72065c0dd8d0103ce14cc28c41e78dfa19fc37f868d16d239d43e641bb957a16e437e867f0dfe1a344128e751625065e2328bfe82930404680412d801604ac0da8abd0b721bf409682b90292118c0cb81e70a6613c42dc87050c460dbc28e81e90ab6153437e84af1316169c6ae81bb0886110482941e78572283c2788abd0b721bf42d3843f0bfe2e520cbc6ff0d1a11745c485330a2905262dc86ff0dba1a1c07c810108aa0d3c67c8ba90ab22eba096c1970a66052409681b5157a16e437e867f0a9a156411841978b6e10440a4812d09e2002c0958153036a2af42dc87090c621bf433f87050c46188437f867709260dbc28e855b03ce07a40cb835706963fe40c281b3069e0e5c248805d09ae083c12b831f02521ce21abc37b0fc5065e2dc86fd1fe61bfc34686dd19f2229c2ff81ed06ae040c0cb44938dfe1a3433b845d135a28fc68f896e88bb17fc4a64411829204b4005812b036a2af42dc86ff0dba1a1c07c810108aa0d3c67c83998ab22dd20afc9ad1a3e2cc2096c149001604ac0da8abd0b72057c19385330b721c142fd86fd07321044096886b0fa63efc20e883488231c142fd8a5d12a23efc20e8a3087331c142fd89af18ea3efc20e8c16864f16e437e867f0dfe1a3426282770bfe07b484189fa84ef217c0968a5882bf1bf433f86ff0dba1a1c07c810108aa0d3c67c83988293002c09581b5157a16e437e867f0dfe1a342db815f1466117419380d50926052429986fd0cfe218463690831699052638285fb0a7e3bbc1c1827706de12440a481030faa20dc426886e82933b540a4811d1eca173c6e84277936231e44268c1882bf1a1c07c82f308aa0d3c249810102de01dc09c8ab7169904060ed815e801704ac0da8abd0b721bf433f800b02022dbc5b68b651cfe203c278841114060a142d382c5088207a432682768afb15345b8441183a6057c6804101801604ac0da8abd0b721bf42db841102020bd438486310dfe1a3455e8d0103ae15240af8d6708ca14662a68b1488cb2884411862d17b1104633f81b50b6e2ffc5ed8825020610442898a330d6a3022208cc050aa63022005c12b036a2af42dc86ff0dba1bf42db800b0572104423285330a3215f41b782770ab2) (ReplayFast.packedGroup 6 0xd2c118435b9c660d6a232c41b084220e2231cf59071e3d7222ec2eb1e6d110e3bd87730eb21d0439883c10eed0a861508f2888833d04728822d1e9d10fe7c38edb057e3d7a21ec6f10869105e73b87b2882b148482744119cb2150473843d98a961c2a1e4c5b105ad0f1639e8d0509662fda1a5c41506950eee6fe822d1be90ec645c806901f60aea1ccc5e120a10e5e2a78878869b43441a642c39a760b0c69b8e0a86af007424841fb890e0d5c243852f003a07ec20a8bf3181a209c5508bdd0f322c521abc357063f153c6c342c5858a0c7a1abc357151231921abcec5003a034429781fb205e007432c82b9070a0d5c24a437b8b2213ec27e835b92b20ad21abc35b02063b3476a836f06ad0d6e53b8ae71ede25921abd0a1139d0d2e6008c0c864f106c628431f98ca32e425e900a858b37e4808900a858734cc1c58e04857302a480c42a187223c8a144cd2f1f350916122893b094e327a0fdc5ad052624a42ed82eb03f60c240ff8a1e84ef1bb41a64245890e35fa11bc4510b2908c61d88c0883d3145c7138cfc835707b40f481ab0ab2129c482421795f230942518c3083db1294256891f0ab2245a0f4c85511f9079e42e8229036b12ac2538c20835730b42ac8c24833306642568882833321fc253899e81370664256809a83332c7425388bc8313346459041598df60d04547410581c2149c88f400b820a002a042c1b31a25002e0ac800b091202146d4418780de01ac1224149828e368a080c09706d103d633183ba810b002c24480848137129445f4085810a026c0808085000206aa04dc0f5010a002c079809b02921d142798b690df227020a4c59d0b761bfc276878b069e11547d1843d09b5026e2ce80f5010a026c0a4800b1f56021204dc78b01361e8a095c187112d02160828da10016122407a812b001604840cc859d0b761bfc38486310d1a062425584ad094e021458f41898a0206245654199825603d400581210a02054c77681899aba16742dd86ff0cee3fe401d82850dfa19fc3468b6905f22adc3b282c3018206640e2865301b9061e25688408257002c244812b185d05265e58b69110904ae2ff8da0820b122400540f5801612245bd409b83660d3c3b8403f894a1f7a00cc30d1b59002e005803f0032052423c8ad68033041401f88ad001611e401f801902e60d3c08085bf0dfe1b740954019820a03d404d803f00162a1423d85bf0e1218c438285fb003227ac4f1906113b500660c3801912be29bc5528ada803300643f78dcd0f9500660c58d0300323b1a0c3c6df14ee346c57741599b9636da07ac00b08f214cc07a409b8136041623c800a8137002c467803f013616fc38285fb01ea075c2a485290a6e041412b81e30a9a15b454e8ad508362aba07ac00b007e2f1422285bf0dfe19dc36e8cf9069e115423d80d51a0239e40f38aab223e2d2204dc4790a5a14cc2df86ff0dba233c04d81b316062f5201fc00b08f200fc0f480f5030e35440da40f583d200fc2ce85b90dfe1a3436e800b01ea00040c440f581ea07a401f859d0b721c2431886ff0d1a19dc0058a3302b20d2a0f5c333078903d60f4803f0b3a16e437f868d03d6000408080f901ea2a4c55b41eb8016233c0f4803f0b3a16e437f867714663fe406a847b0b3a16e437f868d110107a601f800b08f22e8c2548b80836b231c2558b448313040423c818910c232a40f48b4c831305cc07c82f3069e05bc69f8139156e2d4a0acc47902b21cdc5a284a9164905664e187d514e625da07ac173069e2d3403b8b52807f00fc00080f5001611e40d5403f81ea00fc0058159031207b4294859d0b721c2431886ff036a153c23c8ba7003239520c4c03f01ea05640c4800a836b19dc36c81b5095a07aa0c4c59d0b72233c0eb852901361524384863108f2085c23d81050a9a095c0c4831e842f11e418041eb9ff2240406c883882b303d40ac800a81eb07ac0f6800b042e11e42ce85b90dfe1a34118854f138e347c07a4231973a362c2548c5283d7002c23c81ed042e16742dc86ff0d1a00fc29481eb095232ba10bc5b70016233c01f854903ae14dc294810504c207b47e784790bc507b6299803e83d718e45c3409b8a7600c201fc00b08f200fc000809b0357361c2ac8922813706ac7e186ff0dba07ac005817308f20d3c67c8399013507ae00581eb02be16742dc86ff0dba002c0b98479069e1fc20f5c59d0b721bfc36e800b000233e41a7817308f207ac180854d124507ae00581ab0b3a16e437f86dd19f20d3c23c81730e1218c434681d305e2151c6b38fa2836b25042ac89368357167400581ab08f220a20d5c5b90dfe1b740058cf9069e05cc0ac418584ba00aa01fc03f001606142ce85b90e1218c437f868d036a11e40d587d11a3e20120d5c1eb168606ac7fe41eb96d20be47fe89c0836b16742dc86ff0d1a17fc0f68479036a253c68f89f6836b340c6c58ac2830b16742dc86ff0d1a26142ce85b90dfe1b7467c834f088a1a3433b845501aa3fe44a489ed042638dc50a415f88f2362201fc00b007e057c0c281b5106611e42548852836b002c01f815f030a06d4296847903d6062c2548d51164107ae655854f195906d62db853f119e00c40d98d5d145e12a423c8a50830b16742dc86ff0cee1b7467c850308f2340473c87df145a062c6a889f082bf))) (q (q (ReplayFast.packedGroup 6 0x6740e9852f08620c34229822d004e0e0c103422d8062114c0f180fb03be067407382ad03a614bc218830d0b96170c06082078476083426582c483c700c40ce82f303c5077e23e81d3833a00c40cac2f3022103063528fdf1bd900167688f09018200120a4cec11985038e7b98f4d045a39aa018c03101c637fa0a3ce031e423b441cd8e5e81c700c40a3872901c5051e01881470efa0a5c00b816f02ea4214049830e828f03e401840eb96ae2d8a03ac19502e9016659a8a8105fe3a6457b40318062122402c407398aa01d44a140679f72124a02cc03100b2123c6c64059806203cc7a281db036611fc03d8059069e1e4c6c44031806214ec018848501d500c6039803104160aca018c073076200c423c80b500ce04b626a8cfe80cf01cc5df8073076202d40ce8d0d011e019c7198093029200c423c881301660abc2298313090e04b41a1800b1c5e3e145268147127d04b62298479062613540968edf140d04b604d825b05f204b20dac4350585047e0058b7880e700c40ce8479090e01cc15d82b500b206cc0ed8297069e026608d830d013238bc080c4c5109d026603d879311e501ce018848708f20674005830d1e8e38bc716820680ab015427383d104ed0156679834c80630674018808f0f4a0ec408f809d0132134402a8e2d0f121d443af875b0ed5015639384a30e4500c6039877d0d9a0a544ac858d03a6164c2c3805500620674186829703be114c11c847d0236105c13284cb020220fc3f68fad1f420e4470a41018efa077c229823908fa1b340ce82970236105c16181b50a5e04041c24265806210c20dac30d1c5a093c16183431b8a06d211cc19d092204f429f837d0601022e23e8d8c80e7022c039414784722a0c5648e6a811714e40ce811080e7022c10580728223002c6c6408b80e607240ec835b004a076c0ce8147011601cc0ed81110b0207e429f85c11bd507e62d58dc08223114c03982af033a076c0e481d9028e105c1ad8e17061a044429f847d03c6128471686a50586228c269883f1c2a3e841c68fa683c7093c25384ab19622352088c37b0221051e1ad8025061a046c08b847d014e178c6ef8dea80e70acc67a82bb01f6067400583970762024c08b80730a6a3632039cd0d0b1a164c2c382230126051c0ce80b3016a0a54132830d012a07e429f847d099a0b14186824f12ae11bc0f18073199e11042ea854d057e2bb2132c265087d0b1652682c51f0d09961028264872f0acc14a8cf51c32067400583970a5214d45bc43978576067400583970872105e1868b371c5a105a21cc2bb0566114c14a8467041e11dc29f81f908fa02540548439070a0b0a23bc4af0601119e0ce845308620b0c233853f08fa0e140548b0888cf114c161837d087f14bc248439788a60c347a3824108fa11c4451813d0476093c2538ace8063074c296803080ab0ec468680b3012a0152150c2a11bdd022e693808b03750a060528093050106ee3f6830d029e2bec0dd4221861a0884127823a863f14e424841e3858a10fc0f1430188620b0a175c9030473129c61542078f8a12b441d419d833a121400e419d833a007417582b50e66164c6bb8454833b007429d80f901a105ce33482b90a8a11da09bc39710e90446124859481d714c41808d870aa6085a068cd7f063e0c0200ec01d0b1a171c0758fe9040e3df202ac2df04790076075801d041624a200ecd57003a03ac17587330d12076c35c85870b220a5402a8135008601a41ae82791bc6143a00ec0d1003a03ac103804500d2406c19240d181a211f43998fe901d60bac15d804301a20814132853e81d703ac79e819c821b01c40358dc50ee503ae075819d03a60432075c19d05d637fc11c819d01a20bac0b980eb1d3a04dc192832f1dd204440258e3f062905ce14b85870e66067406882eb01f205cc233816f1db2136e7fd8a60896710842704239847212ca262cc591da108e60ce82eb01f205cc720823902e912ce086819d833a11e4068419d84920672257c523041d0676068847d033a0bac54a8d570a7e24a406882a300020d2e3d487a70a9e1eaa0cec19d08fa03420cec34b033a095c6ab823116f2392c38285fb060215b42109005203d0d2e39980d105d60d2c1be837b0e8e0a5c14a8e188697067410482eb1aae10c415d84530a520d2a0cecd5701a2067435c853f05d60aec0ec873303fe0bac13282b4833b355c2578295055e083c0ce8253064906766ab84af01f61ccc71980d1086214a41be819d08a60b0a257c0e701f61ccc06886891c5214fa24ac5af06821492233ce411d75117616181dc87a7207c41584b710410eee6a3802507a50d5e1dd8dd6848b147c233423b847609141c683911f4908ee7cf8e0f071e3e72110cd4b1a7a0e3471d8e230442055c74342219d2a0e3474b40d181a208842ed82eb01f20ad42c686a902e6390411d845c84430344175835719c23fdc07c8f3d22c605ba0d8c2210361124e6058bcf083e2fd2232c827103a107c41042459c220e2c70940d1803a0bac06883b104f20e6422e849083f7119442c841d106103462498245041e07ec7f4858d1c5615c4068854b0a5206ac6de449383f60bac2f08203065d118e2318df6848b07ec175824486970b0c0ce42458bc240820fdc01d092214e40fd40d1803a03420fdc01d092216dc0fd82448463) (ReplayFast.packedGroup 6 0x67429d819f000206520d5c6dd0361067e6c48ddb0b721bfc36e81ab033d06760868485000223cc6ed85b90dfe1b740ce81b1836241940cf41b19472297c7e28a268357376c2dc86ff000206aa0cfc9d1033e26720d5d0651131067e7e289a8833b06644798d41025506566c481991a822262044c575026e02220a3c14702790436294808281c70b0c0864083822212142998479033a020c21d85bb0dfa3fcc2a781948107038c041854d1535065673d8195094a0f0a0cece73033a12943ca419d98a6312c2ac8c44832b310c6138ea11831064e7268db30815058e07b8174829304f41848147a08a043e53e810e827b0bbc52b41378bc2139c23c84d4822336a40ca8d9c80eb04d403a410f9b722fea07dc9df0952278a079cdfb134103be51c884d144d039e137825c81c7222462740d18166091a060c0d10f3e03042a789048183129c24480c081a3129425689190a9e247a060caa914561b84417408b8632064a041cc490a9a313a018c96d095a21ea00fc33f0007069c3594001803e11f4001801f0b5e0674018829303ee0b5c00087a500060a4c0ce85af03ee0b5c6bc81151fce044c07d8e2880030674001801f0b5e00c414981f705ae35e408a8fe7204a0004372866505461cfc3a4876919be1e9a00fc0030a5e000c0ce801f00620a4c2d881f71af20f2408787a51fce0c4447880a9026d007e00f821503c6007e2448031033a000c2d8829303ee0b5c6bc817d1fce14a43ab8cfb1b7613f400f80130369000e0018f3d006101ce0fe81b100d1015604780688007000c00084790115000e01880550b5a000c14980e701e633ec0ff803100aa16b400180f30526039c67d81f301f614e430b85cb0a7a03041028453090e10c422e40558002020c0008073000603cc018902501f607c40e48e1701ce38841498d8d16f21774229805503fe33ea02ac58300a901ce077853b000603cc248819d000200c481281f1000603ec077853301c6051c079884f0c2e174432e819f00d205240f980d121a201ca071c11111c20d54175407382c6066404d825b00e6038c61b8d5306ad01ce09e82fb00e61042068c5d101a10526001845101e603ec01886170ba2067c03485cf01ce0a4c8128cfb0b0606ac02a8958828f114c001413d99b22ee417d8b5c81df000c00080ef028e3692077c0310c2e174407d80e7000240940f8851703bd000e0188293033a401c33285cb0392076c0ec80030b5a07fc16b87a50279000e0188665200e07ec000902503e2076c0ec81c900060d3c29d88f311c206cc0e58149041203bc31381ed188d07ee0008b7883e31e9c39f87690e921e0c1e0879083c700046c641df88a6143a0e9c2eb095a2ae20e5c5090ec613ac66541bb9a2e34920dac4851d45052660e84a518bd03be6658c7b0c4e34fa000c001204a00c206fc1fb08c900060008031152a17440ed82930cca06740da850f0396160c27b814901de037c01487a502620b620a4c00103b600c454a85d1036a072c28785370a661994149869f09ee03ec0738148836b00040ed803108a619920a4c95907023f7c047844300d206d2000c0010a5a05220d8c66d05ad06ae13581b0833f09f439a41498062052423c847f1e7a067423d8d871b1235fc46a81dd0b2e1e2c1aa8fa3033e1e3c1144149833a00c421d81490b721bfc36e8f3d000214ec47981ab0a0e0f340e981bb1701074e2568fc5126906ee6278c1911fe3ec459241958ab2085a0a4c03101e619940d98f3d091236243d18d7e81a3173c1018576800300040188f3d033a052423c80d0829310ec2dc87051236096c0cc85fb1f7e034424288e1035610743cf4147890a14fa09ec73b00062bfc7f7813c826f14c4347411f99622e4a088ccc1197a1564663410182ca0da204ccca3094a3142041c4851b19016661f8c908063016401882f3033a1224247811080b3016429d8099069e020c08f8059033a00c418682f105e6173c29c85331ec629e409b8479020207c46618090827b1c0c15b410188f2046c67884d7028e053c57d409980b214e4041819d00620c3417981bb001601b40358e2f15f61cfa041c45301ce04dc23c811b023e00c424385b5033a17441798059090a0ac4299813d01f60c3417885cb0b9e002c717814908f20264228823b0446020c716810082933b041068576826f067401880590a72065208fc52d00b104063ec886510760d54071405980b2122c0ce811f0a62016204cc6ed19e6139a02cc059090e02640ce811e81330404105819d00620164297813702020ac40e481db03b2122400184791ec600c415881d90392000c1a781db03660bcc0ce8098826f002c1a541018062016429785cf033a04dc080804708f212240f88cc300d104060058e2f061a114c23c82b709120a5c08d8100826f00c402c852f0b9e067423c81d301f603cc09b814900d1074e3a982b6826f11e40058e2f061a03cc7a38e2d026d06ee39d8454826f04dc4384059833a00c417982f100b2076c15881c903b20aac0dd85cb03a60d8c19f85c30a7d074e6b6843108aa000c2238449088a053c04e8443070e082c11041bb833a002c179852f1b1901660ce803105e20bcc0e9852f03be0adc2c9829708620c3422a847d091e33c4726811b029e132c0dd8d27041a0b141278b3700b2321423741df83a614bc11881e303be)) (q (ReplayFast.packedGroup 6 0x20fc3db8912825b0a24706400583ee14fc2d68205000a164c740843103ee113c083c2c30461033e6cc845c811b132c21880df107e3e6a002c1f70a7e16b405c81e7019e152c0a9843103ea07cc10f81ff040608142658231011a03dc014845305863ddc2e284050d4a0b2c15085d3058e05ac0b3800506322dea046c231099614fc2a5815308620af422a8e4d1b66171438e85d30e5604b407f8169012619b44f981fd03f6023418c8cbb1c02041c783412d82da04b40658d26825b10c406f87d71ef6130c73340cf85363fc2046c7fd011a342a05cc0870a6e021c0868087017208840a48215010d02e629a8490810f02e4242808681833d7c7a58f950f0a3e3a05cc0870a620442055ce43143502260188d8c810f021c0608089032607dc18480ab0b4a08a405a81368157178408c801300d202d46614087818202242d881930bc21b4c29681f7061202ac05c83210276033c050808707b2139a067c0c1061204640678dbb10ad02e62f086d30b6206d40fb832f19c2083c0d981e50e3e004c02781190e96349c57887c50f621f1c74587ae811303040c980ab011208340448309060e07c429f821b016a04b2044c309060e088c2f086d303e2338429f821b085e022405c422d8062074a060c1930bc202ac192827b045a16c40fb80c114923a3c2738f6b023108e67ac83f91ebd08b6192822384f614fa0fdc2d30401064e24880ab890e14e429785db062e07ec18383090446078c0f38fcd210202ac114822d044e09bc21883e9032608c48148f76845b14e42a5422980d202444ee42238bb6080c49581e683f707ec0f3415b82b63bec0ad8b3b1d19051e2ed8146844315240eb8d5f22a62eca0c9c4cb0325086e055842b04e1085629a81d2841316b423e81b503c607947a18d8082c716c40b14207a02a3f22100c0cd1fde04620fec4cb08623d8c22981191a4e037c41f8f3f1e323ae410d8e1e83f7176c0f682ef1fea03220f8c5cd0ba20cba02bc0f700ae1152064c0c91bb107b61778309065105262f08ff7210205220f1c5ad0b1e164c3ab41db8536030c0ed41df933a06f4513406780ce32dc1938c0a83b707dc6bc41d9809e07920b1cd79018633ea040c08102c5072e6f2915305ad01be0378670836b008c14c81f319f5065611f9153041d062633b868d01f503ce00080f2830b0e9429241818bbe421a069c0d308a9051e137892a81f7447c839875481e7051c6ce80f30302089c07d84a909462aa40c28b1c830303ec25489df13e206043304185a0061bf433f86ff0d1a165c17f8e89032903ee07d814701e606140c4854f20061bf433f86ff0d1a089c56b8b4505fe065666a8e5b0d4506266e38c34830b051c07d80f3044e29542a78a5513c6400c37e867f0dfe1a342cb89f705fe0a340c44181896e12a451540f3828e368472180f2828f12140a3826f01f6057c19582b9030a06043964147890a057c2f080fb028e09e409e810f02f63742087c13d021e0c3a0a3c15f01f60cac0c28181062a02540a34185857217845328dd1087903ee0af85df04f603ec2a3908702bb419c0c240fb82ba03ec0ca859d1436072c7218e8912f906560da89ea81f714ec280815d1a02076407d852d20061bfc3468597032a35047448cd5139906565198f151ae903ee80186ff0cee03ec0ca911a83b3400c37f86dd04be35044bb8e7912d9065628080fb1f6a12a46a0895a82bb057c13d85df065605740ec848508f201ec0ca41d982be09ec19582f70bbe1a2c258825d14ca15bc7e641cb9c8627520dace4312cd062671b855319a20b020afc001025604160428031800206d40868b59036a04340af803116fa28bc47d9003020a06220afc1b5021a2d640e5810d036a057c25689090b3616ec37e8fc71212230c4ca8914820b1bfc38486770d1a18c4082415f836a04340af41cb8062043447781b5800200c40da81cb1b0e400c37f8709113223547d186770d1a18c417d8105096a23e20e5c1b5039628e44828b2b050e07642cd8479183d076680680d91079072e0da803120061c2431886ff0d1a19dc37e859703b6129c0ec81cb020a2c720e5c4890395076e47f88930d8e22f20ecca0515ea1c5c06c84891021072e4f8878f0fbd06d600081b481eb0a2c07a41b58256072c7218d13095a06e404d81b503b21e2c2cd85971b0e11e448841d99afe24f423c8d1b05f6243434584c120dd072e01884ad0c02236c2cb878b036b0d5442e848511c100c601881e68357107467b81998b6207dc80b839280631224018810d11e503060fb8a491d1e3f2a018c031018204342db8199090a06aa0ccc1b50332390c4d484ad111506660608929033106d60608929025506ae2f082ed04de1d9c1cc81ab1f12083a0d5c26f090601a411e80151bc900c608688f3036a030449484790a5a1e6c242843b006206ac2f740319a820b940e589a519aa00c20e5d0030dfe1b746a084ad1f8a221a0dac0c1125211e43cd84850332290c2cd81958b7214b40d586fe8183122408688f3032a04340da800101810726000812a836b072473685b90dfe1b7433b81cb19f2076424281b483b320e45598ce51201072e437893919ca2baa0e4c00117e106d61aa8d008333400c37f819920ca04aa0cac52d174a06520cec47f033906c683a82010491067e000866a833b123c5794195821a) (ReplayFast.packedGroup 6 0x23c04980630b0e3c6c04a8e51015a37dc0578153006e048409481f51d3e0a4c024808c806f025472880ad1bee017c7af80b11eba0fbc01b907700c902be0588f5d00be3d7c1f7904d012a394405980af1ea602b402f8f5f1e3602c47ae84dd00c6024c0c8818f063204847aa82c903e9025602f8f5f1e3602c47ae84dd0129068e1f18e1b0d4102ce0588f5d00be3d7c78d84dd015a41b40c78649216e068a02fc4d503d6017c2358f5880bf02cc7ab80ad1ca200e40588f5d07c6115c75986a70bce017a0f5c45701663d5c0588f5d1bee11ac7ac803303d502ce0588f5d01660fb43058f58834737dc01b80648167115c235846d1d9202cc7ac80371f7502ce78d812303f9017e0568e5100be3c6a031c21b1eb20884728806303463d5c0588f5d07da0f8c05982091ea5068e031821b03f63d62031c2211ca2086c7ac8df7034602c47ae83ed006e088c031423388ae3aca111c02d0c0a18342f3861d00f212ac21141a38346088472880b11eba0f6c7ad83e31baa3d5a02fc0930d3a017c03c4221834600dc0568df7040a0194301821b01623d747ac83ed2165081678d82051bed086e0d180971b0611ac1d284150dd5068e0d180b11eba08567af84dd1e35068e7af81a31ca202c47ae809587de00dc04b86670d7e108c1ed83e3012a3d6a101c4531ead068e7af803701623d740578f531e3615ac7ea40959a0e3d5a02fc1a31d3d00de101838901623d7404b8d83042a3d7c01b8f57073e0cec1b68511048a115c2388ec900be02547a980af1ca23c6c83684dd03fa05842148f2c812b3d7c0588f5d01260254047856b043639440268e27062a15947aa421b81623d742b58f5f07e215947aa82511fda3d3a02fc0b11eba0fc405980ad1ea6394402f8f1a806f08547af80b11eba0fc41c88df7016602b47a98e511e3615ac1f1803709ba38f210ac0b11eba0fc410183890c163bc47ab8f5b07220f5c6fb80b3015a3d4c7288209a2ae00da101c38901623d742318f59016602b41f6838b1ea6394478d8f5700bf455c02f41ff82663b2202fc047006e0f6c7ad833d00be07f201bc03704163d020fdc0b11eba0fb40fd405f86c6017c2868f4083f702b47288f1b01663d4c1058f41045e42cc307823303f9068e0a981570d923bfa05ac45319dd02c605a8df7016239440168f1b03f6068c7af81ff19de080c0308205824241b4094846d161e3a7a101c1ff1eb20fec83b41ff816a37dc0588e510742080c0ff8412834707ec05a8df701623944016809307fa40d485e90b70766068c6779079040702d404b809302420ea483641a39bee3c6c7b6812120da04a474f8dbb08ae11c40d18f5883ff180c85983fb07ee3d647f58f5a83f707ec7ac83fb016a37dc78d9035216e45ac0fec4531d3d07ee05a8df70162394401683030c1611c47af906d07fa41e20facf1b1bee41b409482411d3d07ce71382dc8363098412340e78b1a16040738fe7061a06c487a41ef8c5e0c3a0e6c0f90399078e64c84a5188d06360008a3282ff0cd41ef870f0c6601e2074c0a70866028c7b540b7802a3dc203ac26f016e0bbc03a40b781d209ec13c817f071202dc161826f01fe299a05bc403031a3fdc05b417f84f209ec0bf8403031a3fdc21b418d8ede09320bfc18d02fe08346f7418d82fe06341068e0701d31dbc074418d83c605fc0908153062e0634106851b040637da0c6c3750d5617d40c640e984de09e420480e90275078e0bf81e30aa905fe0908153062e019430485f5031a078c7938153024205fc03286050bce3ca438881ef1e4a3914204806b027507be3c382031e3505fe02e826f04f203a60bd817f01d2288a0f1c2ef04de09e40388407027605ec52b41e18052389c72941a387560ddc28d8f5682f30a1417e8df082db1e5c82e416982da05a45eb853302f105a60b48bd917c2154c5ee816917b22f842cf8b0b0346073c29c8bde839f0bec721868b0bf2154c6b441a396160a1c0b48be10b3e2f645b281a317be16ec7458d410dfe06cc4c9868d05da154c5ee8d7b2072131a0d1c53902f32f740bc8bda832706f488d867b0c3e1b520bcc54f17c105b60008a1882d32f6c5f0852d0a9e2f7202ac01100a9059e2dd90030b32300a0a4c1e1039e00a2093c1271e3d04de1f99034825b356422a412581e6002a025c53303460494009804f009605b4887821e824b068c00081e4820f06f414386bc819f0fac1eb907a819307bc85a40c1a0fe415c22d83f91d06126a054ce9b1be60494761408da02a03f471387fe800b124429780050922078c05c808d092208a4049866d0191023605c8005092202a429c808d0182114c2188106818316b406082f51c9e0b5416d817918ce05ba060c5390412033a046c0b9000a124405485390b5a02342299015025a03040e385630ffd0306265843105860f14060412d8b5a06d429c81d9019f083c14091470191023605c800509220234054c3850152029c18880c8811b14e40964005863e00140f980b903ee12441028203019e04dc07280f70052054c21882270b5a132c046845304620b0c1508f770d4a0b2c1638e2d0f120c641e785d5173d04de17a8e4f026d033e102843103ee052480a8383019d05260968383059604de693808c825b10c4265808d025a0f147068ead02523caa096c4cb0e561c745d3812d148a)))) (q (q (q (ReplayFast.packedGroup 6 0x3d7c78d802d1d3e058426e80a48167013c68a8fe309363f6c7af40b1881a00dc231806588fe0242020cf5907fe00dc6c180651bee0ed4690843508663d7c0588e5100824214051848280cb00b474f80b30c1217d4032815302c21de4728406587fe00dc032804f09ae063a059c02d22d63a7a058c4d71e360fe40168e9f009e058434140a788ae116c02580cb1d91022e76480bd0935018e0168e9f009e00dc30a808b1ca2089c07f404b88b607fa01ccf1f2212033a019c00101f900b6101803700c602c46fb80b51ca200b40538f5d09c63c6c7af80331eb6012c77f80c50072053a025c15702fd00ce03180330166012a053c0b3006600dc03180b11bee029c1f783eb1ebe3bc47ad40b5806e00e41b44033806e018c0588df71eb200cc7ae83ed014e080a019c20300c6138c01b80b11bee08e47ac804f071a00cc81140b3890a018a053c03900c6135c02780a71e3e442483d403980c6135c027803702a63c6c2298f5700723d740c78649216e3c7c0588df68073114c7ab80391ca23c6c0b5806302a6135c02780371b06410c6fb8033031e192485b8061071233bc2b989b8814b013c2408f6c807300e4101404b88f2157a01cc15300c6135c01b80392086103c0528f5d1eb20e241f681a2807300e41a7815309ae013c01b8df70c8e3d7478d818f0306192485b8f6d19de100489583a300963d4a058c485014902be6fb804f0cbd029e01b83e306d23942052c1351e39025606f8f5c80c702540318f5d014e018c7ae84531eae029402780af08fe04d46fb80331e3e18142f98db106b23d6419a855f1eb502be0318f5d08a63d5c052804f006e3c746fb80331e3e180c302907f0be636c41ac8f5900120cd47ad855f08ae11c40848ec8814b00dc1c583911eb2103c6fb4095812a114c7ab80631eba013c246847b07c220b204ac4531eae018c7ae804f08ae02541c483a51eb20ccc05383b91bee00cc0528f1e814f114c1f08f56812b114c7ab80631eba013c01b80951eb2103c2af8df71eb60e440198f1f07ae0cd4052409588a63d5c0318f5d006e0e2c199809501da04c409a83691d923c6c6fb8e510066049c1f180a59a46181204ac04f006e360c40e849101be0f8c728804906d21b148424063809e00dc22980630d2a3aac7af904319de0f1423f83d280c7123423d806280cb0ecc2194063809e132c41f8f5e8097089c115822f1e9e012c7a0405f800202e408e405d884a01e2027cf1b009e3b24090812300ba3a7a027c04f1bee048402f80631eba00dc0488f570196115c39783b9041608347ac8d0d1e823d4c728822f0281018e02f804f1bee04841db820b1d8234341068f411d3e39447a98161077e183c397905b00c5017e0278df7024200dc02f806500261ab2046c03700ca004c03483a71eb20ed47ae83ed071202447ab8eff1d3e05547af84dd0346394461c848280cb0ee48af8e9f006e3bfc0aa88b91a1a3d04728820d1ea6193c1df8f550c1e05f46888063847242ca02fc12100bb013c6fb8043006e1ab2027c12100ba04a48368e9f018608147af805f009e11c433a81190196058c0538eff0cfa10141c28f571eb60e8424f86c11eb9013e02e82051ebe04a474f906d018604847ac804f1dfe02c403184531eae33bc0198333000203f480a80491ca2055c0bf861b07c63d6c7ec8f5c80c705f40a980a5018601742298f5719de025408d82bd1eb200cc0a9817d1eaa029c0528eff04723d7c0328e5102e2018c0bf82f5011a1abc7ad406582a605f47aa80a500ba02bc046806502fa029c0138f5523a229ec7ad8f53064a42ba057c0af1eb1025602e8cef1eae3d5477f82391eb2360c22b846908e6018c72882df012902c602e820504723d640948e9f20da030c090811908ae114c7ab8cef015f00cc17183aa809f0174102823900be3d7c0948e9f20da030c090803702ee04047288fd3019611a422b8ed902ee3d64061805d005a02bc7ad804f08a602cc7ab8f3307be34c2027c4570b6601b47ac8d830162069c027844d0e06067c7ab8cef044e32d41d540af819611a476c85b302ee01b40618d830692392405780b18d3e052a057c0cb08ae114c0598f5721120eaa02fc05d040a3d7c0948e9f20da04846c185870b22017c728802d01620af416482990526114c7ab80b3016a3d6411c80cd015e40ac77f40af82ae02ba066c0a5019a40d422b90bd075502be7aa802d1ebe02bc074808d811a3d3a074c21f044e427a05ac47101963bfc0ab817f1eb610140c2855e8167114c7ab802d00ba0e24677839108e2157c7ae869701963d6c80a8eff02a605fa058c05f1ca2017410281291d3e41b406181211e8e19d422b8f59047202d4057c20300c70ccc7d9837280bf017410281291d3e41b40618121006e0124031817d02ee3bfc02f8f470cea418c11c8f5908ae3d54024806b02a602540d68029066246b401b8d830712118c67780e91cad02567ac8f4f20aa40d48948009000e42f482c914906e6089c2318e5719dd017e0bb8eff02fa3d54052804900d63d7c06182bd05320a4c713811501fa0cc40a9845300ca3d3c170808d165a127c7ad83431eb208e402f408d85c211d41708145060a41c479c4065846a087a031c04900d616442c3820520da04846c181f5019a0b240f9845708e20cc47ac823908a6017e67791ac806f) (ReplayFast.packedGroup 6 0x5d4018814f00ce056c6c740bb9b4a16fc37f8677054a368205acd0d01a201a2059c0e5016311e40f340af86463bf2053c2730bc502360468da0814b081c1bf40958b3626ca048c0010035023688d8eec81172c0c51940838e520732040d0650d321bbc712407d80fa2024406854f100d01f62998805100e01f437f86dd0a7601cc73c880080fb2034801880a800b000423e848b000901e629c8bcc80e720940398bcd105614b42ac882280e7153c415407185ea0202032c2f51d090116022807280c72f1c030c5330a5208c202ec0c71dd9016e00d804f8a9e28ca025c1b30061011e0d9812e808334345db403f807e1f8201ecc070ab2303a01cca330ab2298a01bc9a70ab2269201ac97b13b20bec4c6402f86e2090a016c78b1465006e7318a4a802f062437f400f804e005c0f24009891a0672003cf1b005a3a7c02780370012003c7ae801b09ba394401a8f57065a054c0c78649212200bc7ac8007011500be004800f1eba1374027801b1ca200d47ab8037065a054c0c7864921220134842802f005a3a7c19d8363206240ac7648f2d08ae14a47264007805e003c00d8e511eb2001c23181331a19001e0038f5b067242dc85e800f1eba00b474f804f0d96010475e8df6806b003c0048f5d09ba001c7ad83f5009e0f5c01c8df7041a17dc7a9402f8012003c7ae84dd000e3d6c02780351eb200bc7ab8039074e37da01ac389006a00bc7ab4035800e3d6c19c8009001e3d7426e83f5009e0f5c01c84231bee1b0c02090bd0d9500be1c4800f003639440048f5d09ba013c01b83af015e192401a818e801f001c7ad802d1d3e013c0178f57007a003c1c483b5074237dc7ac8061216e04da007c02d1d3e00bc7ab803d0012001c7ad804f001e3bfc05f8155093e011c06e400f8096003c76484d7000e3d6c00483f5009e1a0c0a9821c801f012c26b802d1d3e00bc7ab803d000e3d6c00483f5009e00dc05e8219001e42e40a98e5108ae116c7ac8d650d2d012e6f4802f005a034a023c63d1e61010600484b1005a029c22d804b00b900be004802f1d9201040168e9f017a001c7ad83f5009e42e2020c45708b60102017cce91bee00b474f802f000e3d6c00483f5009e41e2020c3031eb1003e1ef807c80133d7c0038f5b005a3a7c02780411eb20fcc19c800f0012011c7ae801b08c60e2c7288f571a1a083410581331ea63d04764803b017a016c2b5908d2172414c2d4836f08b20a3c0cd86370c21016e03184211add011e0238f5e80133d7c0208f59009e00b474f80091bee00bc0308603000e3d6c1f990b28013011c00d8e511eba001c7ad80411eb20fcc004856b0191006e0168e9f02c2006a023c0370f3a003e0208f59000e3d6c0168e9f0712011c265845708da3ccc0078ec8808f0eb47ab80071eb6013c26b84e31eba00e41dc8df680830e94235840906fe0d14016860b08a9003e7f28f2c800f0f4478d80411eba00b474f804f1ebe137400780071eae013c3248645216e011c78f8df700b63d641d3855e80b71914023805b009e001c7ab8649216e3c7c6fb90bd1ebe3c6c0168eb3014e012c060805d811a3b2202dc0071eae0e241c5855f1eb1010678d8feb0081011e22b80071eae415c83f8eb3014a3d62004c20d1ea5001e0168e9f000e3944004801b02c23c6a004c0071ca200240588064800f00b474f804f006e0254026906302a6011c6fb802f000e0e240308605207a123406e80bd017e3b240658efe800f013401b906301fe360c7c9874d000e3d741ff84e50865001e01b80ff009a418c19e8f930a0200b474f80471bee00bc0a9809501623d641138071009e0e3c0308605207a17c406e80bb000e05240e28f40808f00dc04a80b1075e02447c98f1b0912123c29485330082020c0338f5c806b054c196401b9eba00b474f8035009e006c6fb80471eb61c343884047803637dc02d8f5d005a3a7c01a804f001202c423180b28037016c7ae802d1d3e013c01b83af01223c6c0998ec900ba3d641f6801b1eb601e4004804680f300d410c4047808e3d7426b84dd1ebe377477f80790836107c5e64079805a3a7c01a90e280370f6c26f801a80bb016c78d8f5d005a3a7c027860b016a3d7c05884dd1eb60f6c00d405b9eba00b474f8035009e3d5c32386a11bee184c85e862901ba00b474f80bd017e3b2477f81330e5e032c1198f58808f15a47ae802d1d3e00d401b805b008e115c05a8f5900ba3d5c04880091e3604cc7ad8ec907b63cb4131807880bb0fb402e40b5805a3a7c01a804f08e23b240a880a4808f016c2b48f5d005a3a7c01a80471eb20e9c2af8f5b07b60fac03c86190c3a109c26b8f5d09960852023c5691eba00b474f803507da011c7ab805d87c60e2c02e40479eba016c0168e9f009e00dc0488f1b02663b2405e80471eb60f6c03e404780b60ebc023833d1a91016e7ae802d1d3e00d40278df700b602ce1f2863481630e742af405b9eba013c6fb86471eae15a46c1838908c63fac7ad83f10e220f6c30986192122187421384d7014a3934290851f0a560cec248844f00b61652052c02d1d3e013c22b84711dae3b2204ac04f08f211ec7c9847f0a66248404a40099fd600247ae806580823c6a004c037001201946fb400981623d641f6802d1d3e00d419e8457009e0184301905706e600240598ec908da)) (q (ReplayFast.packedGroup 6 0x1a3433b805700c6041402982f5008601245e6854f16de01d4589405397f201845e380630b2e390c2df86ff0dba1bf44cd8cf909da0d3c392805280c72f1c68981b300622f1c2df86ff0dba302467c834f09da000468981df0cee1bf400c84f502d2166c04f8b1880af018c5fc812500020b9c50b8057179a14b450e8cd51621015e5fc85bf0dfe1b7467c834f09da000450b86fd0a02015c00f81690b361c9458840578a9e015a03ac2fb01f501ce776907d18c501b62df86ff0cee01a6025911a80cf03cc6c4406580ea24aa02ec59305060a9a02dc0ef1429015e5e3800f1339014e4b58001162e2f1c58c8d4113dd01162c680451ae101260218bcd1c86014c042804880a7266c2a7899c80931c6401840438a5a00040218a27146615645104043808601242ee81bd0062014c4cc8cd512d5014e2a3908704e60572021cd130002289c80180430dfd012600081b30a5a010c37f816680871b7433b808b1606446c589404193021f3c4da403d8a662ce201cca4b137a390c6474033922a12b4611402f805e2fb42428038805f00bc653848f007900be01e8033057a000452780410a52324c01783551859010664d8001149e04346498cd5168100ce2db8033008500f601c803d194e0104021c10d192501060008a4f10a2010406b80db007a329c81385bd0dfe1b746168d131f8a0d5473c88a70372326c2f5852d0dd2329420e8d1d07f6159a020c03d194e000481385bd0dfe1b74527900d0af604346498cf7185900f624380399b3e322a019c125194d00be568848f194e390c4df801f18c23ea465040138002004a015c05d1b4100a637f85be8027007c043400f800202ac0008d411b41000e01482490a5a14cc13d85df0242181c369832505de000c05b8ecb03b2083c12982cf058e08da001c2490242349c0be8013059a0b24168820f0402003c2348002802705f408b802300261dfc1bc40298a72048429d820b0052010c6868ea9045900a602a81a900d2024c04b826c804b02c400cc025119e05bc23c801901f2035423e801f00520c340c0802b0a923694079802f19ce3bb2017c05b14b500a64678029005617341ea402b80320094467844500ae03e4072802f006609bc01540338e660d02017c47b00320604229847d0e6600e2015c01f119e11142d78747053a069454c402988a611e4467847b08fe00942228057005203e406a847d003e002c7178f7f1c0600ac1c8838d1f0a3e040328694805701cc5b98c0f17ea2a8c0bc8a24805301a40568170803311f4012847f08f6007c222847908a600a40058e2f003100a62c0845f008200a40b983bb005500a626784bb02a60d94238846b1fd6158425f864b1a9a1a5432184d9029a0952012c47d003e009423c826f00163692012c8cf003e00940b28029005e002c18680331c5e36b2019c06d004a03dc07283410b5e03e40b2801f088a1d1c14e81a5165d00be19281f1005d00a6014806d08f600cc01cc1970a7d00ce2298024805309cc012854702ca233c12380e50066090c033801f061600f42ec85c7036603dc072806d005203e409c800b04223ebc2258038807b3f3c0f7802a804b00f4024802500a6019e2ef82751a11014e222845500920cec1ae802508f611f423c801f0a7e11fc76c81f909b501464718caa809311ec222845508fa11e423f801f00e20d8c29981d70862152476c88cf021a02d4033885b037602a201ec01f08f6233c23e800b08fe11e476c81751a1a349c42d4033a2ba091a00fc47b00a611f40198089003e02840c0853e803f11142d9805100a60124019847f008a007c67e847d00060d1c27481b3119e082c29f857305862f1c694803c811300cc23f804900a601442d984450112029c67e801f00023b2c22a40a78b6601160228248811300cc00e80890143171c369408988fe012402980510b66111467e801f1d960682019c04903aa111402880890df616cc024847f00a6233c1b18455016639245aa803281130124035c20b0491012623f847b009101366f28bea8093012402988cf088a01342e48455014206c2026c049088a1154028806b0df6014c1b1804d119e11e423e8175011101ae46780510092014c23e84450a7e151c139823f048e01ac22a80a19f26039c015406b8b66111467e81af09fe0cfc22a404980a611f402485470a7e07dc03580530092111402885c90df611e46cc80a119fa151c053804300aa076c24a40a788620b0c0718d5903b901ae029804908fa01aa050c44500a2014c02485c908fa3f84035c5470a7d0126467806b002a0122035c051015e33f403580a1015e01440358cfd08f211f446785d322a6029c5f540af919e02d4124406b919e02c407b80b500d500f601e81e280d7044c467818700a611f402884450492056429f82730329014e29b805100a633f427c8549119e11140eb806b06c21154024c049044901ae028805319fa13dc467854903ae061c0f48479022611fc05a847d1a5a01ac053c0af014d01ae2a481d70329014e2a488cf0b1229b423d847f0492075c05a405188fa0144222845501aa0a4c23c8283017500e60f180eb19da00e2028c47903ce014414c829b00a601ac014833b119e111405e86bb1ff6437a05ec29b061e114c818405388f2233c229817503cd014614d8299119e11e4028805306be0134133847d0862) (ReplayFast.packedGroup 6 0x16fc37f867712fa447c0248d13038206e436e804b001a41642f6907113ae1a340a983fd0aa20fec37a849d0286126469a8479136501467eb856c8097229c025404981ae12243ed404589de0cdc04f40378052057c09285bf0dfe1a3437e8fc70e1218c4689803712f2154c4ba81f7057a155c8628006806f054c17d87171a361d546a29145017e092c32090590ce61bd42a78f78805b16fc37f86770052000401689c71dda153c6d08045011900b64e289d720c225e2014c52d005200dc00240298052003c832802c806f129401b89a8805b00042968051005a28140248a0c80a328e452f8049812601da016c049090a165c0218355005901262b4894b13e228c417d90131afa01dc024868b037e06dc21683fd0ab2010c02b906906a20a442f4400b82be00042df87050bf6006c0058953090a016a005c00b0b7e1bfc00d87050bf6188436e81530aa61214021805100c2281450680930355018e20e819880c316fc37f86dd114e1c2431886fd1f8e18ec17d8d45228a153c6e483fd1296129404980ad0a1501464a389ed109a27c2005c501090a002a024ce390d15011e24b8004808b06e405340418b1a249c6c9403d96c6298c66389d90dc6336201cc9cd13a6154c4ea4033821a002a00bc4a50009002e00b800a805f12f4002401781e600144728017003a03cc801802f000a1bf47f98479094a30542308832805f03cc563401d81e630ba00bc0170de6007200bc01700ce005c0798d851e02005c0798051002e03cc2a78c3b0a9e12a46544017803a00bc80186ff0bc20bb400b80f30066035403f826f06560bdc15c868b031212c45a684e70ab210d42968b4a80670074017801701e61c5c5a6854f169e09d4051825d0ca100be00e801701e6010c3cd8cc5188203cc571859d0b761bfc176841d0bca095c19582f703122d4200ec01701e600c40d98d5d1781005e00e80f317a1001600b852f000a00f410b4005802e001429c8535000200cc8618c8f14962cfc0a381931379001600280170a722e6c01790c3172d00be2978016800b00040028049002d0016002848f002d0016002807900c601040c5802f037a19e40228039167d011602080050102018a020c063007a00140de802f0072321c12c827f1dd900160208033003200f4019804105ea2d540238017011200140308079005e01140c586791659018603c8063008a062c01784b902da01840218017012e14e459f409789663cec36b4089808a36fc0228079031600bc25c871b1c61011601e8047005e01e418b80171902315c0228ac5023e0a1408189a30916168c66e86810d0a18fc02181b90382130433b86210d363fe418e831b01ae40d40788129212617ac1b38394808b011c01e803300820bd45aa8017008a00160d982f5091600142e4824900e202d2022c0170b5a00f418b803300820bd45aa8047091601140024041807a00bc18b89b5008202244d5816d12e1022623e801680f320bc00b84a9090e2122031c03d008e30ba030c48b002d011e29a8016807b121c00b40398a72005e017808900c2005c6a08096802f00e42998061008e00f41098089002e2e540008d1b148d00f601e803880c300e42b4807900c601e4019806105ea02242df86ff0d1a19dc00b8097021a01d45ca409780f2000401c8533148d01e60008047011216fc37f86dd012e02a45158e7900f102a602380890b7e1bfc36e8cf9069e13b437e85970e49025e02380890b7e1bfc36e8b1d1cf2010c2428eec80c325c400b8981011216fc3848631228a00e42b480470aba42d2023c097008e0224030818c808f025c6468089007214b42df86ff0dba011c6138c951f8a012a023c0a90066006404485bf0dfe1b740558089007200cc296859718423bb464181cf1f8a35f46d08047008502ae2df86fd1f8e12a458e905d182102a600b8b9880730224086802f007202a4000854f149502a60c68039806600e417a82270112005c2df86ff0dce1a3433b86dd0dfa00bc2cb80a9173632746478d1309da33e40e0834f185213d403a835307ba03d42bf40a9815602a459e40ad8ad642cc834860f077a0efc1e583e6815702240178017006600e417a85bf0dfe1a3433b80750a9e2e6201cc0390156025c05680a9137502b60448e4301523232055c039000228cc054c54f005d00e601c8001149500e6044829f021a00e2053d0030dfa3f1c68d8d4507fa41ba03cc043090a368200bc09700f230bc053826f012e01e459c8001148e0224017803305de0cac17b80172005029e04b8079167200045238089005e00cc17789b7014e323203cc08900660bbc07980790bc21c641cc81ed021d01e60008da11dda025c04485bf0dfe1b7437e802f0b2e36a403c87f0814f400c37f868d0e2e41cc77a4097821a0222049c3550095022601780890ab2327a044c1e30a5a328c2a78c9e810b107402140578e1218c437f868d228a042c748403380ae00cc04284890f710216256803300ae1224417404b890a010a019c08503a600cc0e480d900ae135c816804b055100ce042891d021a00ca042c48700ad01e62768d9080c700f459f406193763504646405796364072019c15f0065014e00080b88093121c6d04043809215a4021852f0461012603c804397f2000402b8061178e01245138a330a9e010c5e6404997f201845e385bf0dfe))) (q (q (ReplayFast.packedGroup 5 0x7c0008007001a06cc00787610e9e3a2c3d0400f803e00040508086801b0bb4137800100de021c2e485810b1a08fc0da81ca8017001c54b40098b6e01f488d803e800f005c003800b01e616fc37f86dd0cee057c79e80a10012003400981b30a162c0c20c808b069e1e042d8805d001d004e1378325009a1b4a006c00902be002c2df86ff0dba001c223844904de003403780711c2d00360d981c716061e02004c00b01e6057c003850100121614013802300420054050801303c240ac6d340098042002c003815f014203cc2808013091a1a44004400b82be049400382f5001a16fc37f86dd0cee00642c982830526006c0058cf9069e115406a911f0ff5006e4f88b25054a365467c401980320034000800705ea153c0054019989e16fc37f86dd160606cc34f8a390b7e1bfc36e8cf9069e13b459585bf0dfe1bf400380250e4a166c60f400f825a1652006c00f000e006c006852d00322e1c5bf8559170100660508180801b001c00d8019001e2e0c6298719001a0bdc13783248037000404d806d0255003e00d800f1655006e007801b18a614b466a8c488037003c0008a38801f400c37e8fc70dfe1b740038025001e006c2768cf916060d3c0d9803101063bb42cb87251b41006e60c8c3320ba2c92007d0030e1218c437e8fc7000e0094113800f18322c946a29145098242d2007d0030dfa3f1c37f868d0cee1b740038cf916060d3c0d980310106003c051852d0b1611542ac80d51646447c518400f964e00b400d400d98361c0461a400b8b7e1bfc3468677164a28cc5c08075189d001e0058007001a003c00085bf0dfe19dc7808a3300d225da007c001001a16fc37f90651465003600585bf0dfe1b7458181b3000e3c040184007801a16fc37f86dd0dfa0004003801b13ae165c00784ed19f20d3c3928978801f00344e98007801a003c4ea800712ed003e00685bf001e1bfc33b86dd0dfa13b467c854f069e25f488f80d50e4a068404a4007801e002c07985bf0dfe19dc88d81c1001a447c34686dd0dfa0af42cb80450a9e00e40fb8007199a127405f81c2801f0004006804f12a5003600580f30b7e1bfc373868d0dba419400680011466022c67c854f0aa215340df81b714be07dc0038a011a1e239c109865707ba0cd41de85e9078e0a4409f82e8801b16fc37f90650121002e006800f0052390c005402d81c2011c6a2400d801a260c006897f00520034000894912d204942df86ff0e0a188436e898b19aa024c24289870a0a018c021400d805200b400580290b7e1bfc01b897d005a19dc88f80490dba012c68981c10372275c2f587050bf6414c028802902be) (ReplayFast.packedGroup 4 0x139c21a8f6b013a0834124805300be0ae471687890baa14a40184023890e09ec01140418bc2019438c876f19c204ec20384c900a6160484e90970081010e252800e807f0e4c021403d86ce010a01cc36b008500de38c813c806b028c012401385f6004a019c3550085000e00180588063000c01e402d80060262015c003109d00a60018a36804f000c01a40258006074a011c00316f100860018b56803f000c6d2401d8006307200dc003170900660018c50802b000c5094013800627fa008c00319b5003e0018c54801b000c5b1400b80062ca2004c00314c5001e6268003821a001400185bf0dfa3f1c37f868d000e00042528b7d164228bc0168c408007000c0868007185d000e0068001090a122423c800901721dbc00140098b16172c12483990451000e23c8489090a00342df86ff0cee002c000803103660024001800f00d602e2007c03100020084008808f013a01540f28435014a1434071400d8066121401985370039002e003800d0066043423d807b001e004c38c85bd0dfa3f1c33f88d1002a002c00c8d8517ce2f0a00cc00711490056003884700e62b4a009c00d006611ec03d8001006206cc242802a801f00342468032801b003c0d9803104de003c0d9800d1e6a004c6a18da6801f2e942df86ff0cee0004046400d821a)) (q (ReplayFast.packedGroup 3 0x3c0068033020d00060098025002a00042d08005097a18ac0e840118022005c00c801b8a9e001a008c0010006003c0088033010a00fc35886dd19f2001a005c0230015000600f84890002004e0218004800300ac01180010017005c00d4001800a002c0008003004a1294242801d05f6004a00ac0170039002e00b800a8027168401c803d002600bc2eb40138e2a19dc88d911f037200ec06b90528003000401440098046000400480130029008e011801e804b11f423c801e80471224011848719c20092011c487004609a413c8025006e3fdc09c817b00820c52011c479004609e4137827b0002121c01585e1090a) (q (ReplayFast.packedGroup 1 0xb2001c01b0025000600f8485003e00442ee800105ee000c2a382731dee00d2001c0010046009c0058011000e000c17d852d0041000e00080090006) (ReplayFast.packedGroup 0 0x400181108003121c00040038a5e000600180010a66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29762 : (runProg 6 (evenMask 217) (s29762,get4 s29762 0) p29762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h46 h55 h64 h80 h84 h92 h93 h102 h106 h108 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s29762 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4815 u93 93) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2010 71),Z5699,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3341,(R (R Z6829 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z290,Z4928,Z290,Z290⟩,⟨Z1232,Z5434,Z1232,Z1232⟩,⟨(R u108 Z2273 108),(R Z5817 u109 109),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3574,Z7056,Z3574,Z3574⟩⟩,⟨⟨Z496,(R Z5009 u102 102),Z496,Z496⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z5517 u93 93) u117 117),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2560,Z6052,Z2560,Z2560⟩,⟨Z3860,Z7326,Z3860,Z3860⟩⟩,⟨⟨(R u71 Z751 71),(R Z5239 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,(R (R Z5604 u102 102) u117 117),Z1814,Z1814⟩,⟨(R u121 Z2954 121),Z6408,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4540 u102 102) u117 117),(R (R Z7734 u28 28) u92 92),(R (R Z4540 u102 102) u117 117),(R (R Z4540 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4842,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5358,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2047,(R (R Z5725 u102 102) u109 109),Z2047,Z2047⟩,⟨Z3386,Z6889,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z328 71),(R Z4952 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1296,Z5451,Z1296,Z1296⟩,⟨Z2313,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2313,Z2313⟩,⟨Z3633,Z7101,Z3633,Z3633⟩⟩,⟨⟨Z546,Z5036,Z546,Z546⟩,⟨Z1634,(R (R Z5536 u93 93) u102 102),Z1634,Z1634⟩,⟨(R u116 Z2647 116),Z6144,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4014,(R (R (R Z7444 u28 28) u80 80) u92 92),Z4014,Z4014⟩⟩,⟨⟨(R u1 Z827 1),(R Z5261 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1849 108),Z5632,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z3030 57),(R (R Z6496 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4692 u127 127),Z7773,(R Z4692 u127 127),(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4869,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,Z5385,Z1125,Z1125⟩,⟨(R u57 Z2097 57),(R (R Z5742 u102 102) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3447,Z6927,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z398 1),(R Z4972 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),Z5478,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2418,(R Z5858 u117 117),Z2418,Z2418⟩,⟨Z3690,(R Z7196 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5055 u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1695 65),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u55 Z2735 55),(R Z6236 u80 80),(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z4208,(R (R Z7491 u28 28) u92 92),Z4208,Z4208⟩⟩,⟨⟨Z884,Z5292,Z884,Z884⟩,⟨Z1879,(R Z5654 u102 102),Z1879,Z1879⟩,⟨(R u108 Z3103 108),Z6604,(R u108 Z3103 108),(R u108 Z3103 108)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4890 u117 117),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5416 u127 127),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R Z2212 u44 44),(R (R Z5795 u109 109) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3519,(R (R Z6993 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u106 Z470 106),(R Z4991 u102 102),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1461,Z5496,Z1461,Z1461⟩,⟨(R (R Z2479 u44 44) u64 64),Z5968,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3782,Z7266,Z3782,Z3782⟩⟩,⟨⟨Z663,Z5216,Z663,Z663⟩,⟨(R u106 Z1758 106),(R (R Z5585 u93 93) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u55 (R Z2848 u23 23) 55),(R Z6316 u80 80),(R u55 (R Z2848 u23 23) 55),(R u55 (R Z2848 u23 23) 55)⟩,⟨(R Z4400 u93 93),Z7609,(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩,⟨⟨Z909,Z5318,Z909,Z909⟩,⟨(R u46 Z1935 46),(R Z5679 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3306 126),Z6740,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4791 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4823 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5345,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2021 71),(R (R Z5704 u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,(R (R Z6842 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z297 u102 102),Z4934,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u57 Z1244 57),Z5438,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5821 u109 109),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3579,Z7061,Z3579,Z3579⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5023,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1585,(R (R Z5521 u93 93) u102 102),Z1585,Z1585⟩,⟨(R (R Z2585 u54 54) u58 58),Z6076,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3864,(R (R Z7353 u28 28) u92 92),Z3864,Z3864⟩⟩,⟨⟨Z774,(R Z5243 u117 117),Z774,Z774⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨(R u121 Z2958 121),Z6424,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4630 u109 109),(R (R Z7741 u28 28) u92 92),(R Z4630 u109 109),(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5364 u102 102),Z1077,Z1077⟩,⟨(R Z2055 u8 8),(R (R Z5729 u102 102) u109 109),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z3415,Z6895,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z332 71),Z4957,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5456 u102 102) u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5839 u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3645,(R (R Z7131 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨Z557,Z5040,Z557,Z557⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5540 u93 93) u102 102),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6172,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4030,(R (R (R Z7448 u28 28) u80 80) u92 92),Z4030,Z4030⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5267 u102 102) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1854 116),Z5638,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3034 57),Z6516,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4724,Z7782,Z4724,Z4724⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4876 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R (R Z5393 u109 109) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5746 u102 102) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3471,(R Z6938 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z422 65),(R Z4976 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R Z5483 u109 109),Z1379,Z1379⟩,⟨Z2432,(R Z5863 u117 117),Z2432,Z2432⟩,⟨Z3722,(R (R Z7217 u28 28) u92 92),Z3722,Z3722⟩⟩,⟨⟨Z626,Z5195,Z626,Z626⟩,⟨(R u65 Z1703 65),(R (R Z5571 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),Z6252,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4248,(R (R Z7525 u28 28) u92 92),Z4248,Z4248⟩⟩,⟨⟨(R u84 Z892 84),Z5300,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1895 u5 5),(R Z5658 u102 102),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u126 Z3197 126),Z6644,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4768⟩⟩,⟨⟨⟨Z189,(R Z4894 u117 117),Z189,Z189⟩,⟨(R u84 Z1213 84),(R (R Z5420 u93 93) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2219 108),(R Z5801 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3528,(R (R Z6998 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z477,Z4996,Z477,Z477⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5502 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,Z5984,Z2507,Z2507⟩,⟨Z3821,Z7273,Z3821,Z3821⟩⟩,⟨⟨Z686,(R Z5222 u93 93),Z686,Z686⟩,⟨Z1768,Z5591,Z1768,Z1768⟩,⟨Z2878,(R Z6340 u80 80),Z2878,Z2878⟩,⟨(R Z4416 u93 93),Z7624,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩,⟨⟨Z932,Z5324,Z932,Z932⟩,⟨Z1977,(R Z5684 u109 109),Z1977,Z1977⟩,⟨Z3319,Z6759,Z3319,Z3319⟩,(R Z4798 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4827 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5349,Z1023,Z1023⟩,⟨Z2032,(R (R Z5717 u102 102) u109 109),Z2032,Z2032⟩,⟨Z3373,Z6849,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z319 71),Z4939,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1254 57),(R Z5442 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2293 108),(R Z5826 u109 109),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3609,(R (R (R Z7072 u28 28) u80 80) u92 92),Z3609,Z3609⟩⟩,⟨⟨Z526,(R Z5028 u127 127),Z526,Z526⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5526 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2613,Z6104,Z2613,Z2613⟩,⟨Z3880,Z7362,Z3880,Z3880⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5247 u102 102),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1831,(R Z5624 u127 127),Z1831,Z1831⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4644 u109 109),(R (R Z7748 u28 28) u92 92),(R Z4644 u109 109),(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4852 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5368 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2077 u102 102),(R Z5733 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3425,(R (R Z6907 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z364 71),Z4961,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1331,(R (R Z5460 u102 102) u117 117),Z1331,Z1331⟩,⟨Z2401,(R Z5846 u127 127),Z2401,Z2401⟩,⟨Z3653,Z7149,Z3653,Z3653⟩⟩,⟨⟨(R u108 Z576 108),Z5044,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1659,(R Z5553 u93 93),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6188,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z4076,(R Z7461 u80 80),Z4076,Z4076⟩⟩,⟨⟨Z859,(R Z5281 u117 117),Z859,Z859⟩,⟨(R u116 Z1860 116),(R Z5643 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z3059 121),(R (R Z6548 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4737 u93 93),Z7818,(R Z4737 u93 93),(R Z4737 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4882 u109 109) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z5397,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5750 u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3491,(R (R Z6961 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z430 65),Z4982,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R (R Z5487 u109 109) u127 127),Z1386,Z1386⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5867 u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3752,(R (R Z7248 u28 28) u92 92),Z3752,Z3752⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5203,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1715,(R (R Z5576 u93 93) u127 127),Z1715,Z1715⟩,⟨(R u55 Z2828 55),Z6268,(R u55 Z2828 55),(R u55 Z2828 55)⟩,⟨Z4320,Z7572,Z4320,Z4320⟩⟩,⟨⟨Z899,(R Z5306 u127 127),Z899,Z899⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5662 u102 102) u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3208 126),Z6713,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4778⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4899 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1220 84),(R Z5425 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2224 108),(R Z5806 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3548,Z7010,Z3548,Z3548⟩⟩,⟨⟨(R u106 Z481 106),Z5000,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u126 Z1544 126),(R Z5508 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),Z6000,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3829,(R (R (R Z7297 u28 28) u80 80) u92 92),Z3829,Z3829⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5227 u93 93) u109 109),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1779,Z5595,Z1779,Z1779⟩,⟨(R u116 Z2917 116),(R (R Z6364 u28 28) u92 92),(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R Z4470 u102 102),(R (R Z7646 u28 28) u92 92),(R Z4470 u102 102),(R Z4470 u102 102)⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5329 u93 93) u102 102),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5689 u117 117),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨Z3323,(R Z6787 u80 80),Z3323,Z3323⟩,(R Z4802 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4834 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1046 u5 5) u23 23),Z5354,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2038,(R (R Z5721 u102 102) u117 117),Z2038,Z2038⟩,⟨Z3380,Z6860,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z324 71),Z4945,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5447,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2302 46),(R Z5830 u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3615,(R Z7076 u80 80),Z3615,Z3615⟩⟩,⟨⟨Z541,(R (R Z5032 u109 109) u117 117),Z541,Z541⟩,⟨Z1614,(R (R Z5531 u93 93) u127 127),Z1614,Z1614⟩,⟨(R u55 Z2631 55),Z6120,(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3885,Z7389,Z3885,Z3885⟩⟩,⟨⟨(R u1 Z817 1),Z5253,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5628 u109 109) u117 117),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z3020 57),Z6468,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4654,(R (R Z7756 u28 28) u92 92),Z4654,Z4654⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4856 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5372 u102 102) u127 127),Z1114,Z1114⟩,⟨Z2081,(R (R Z5737 u102 102) u127 127),Z2081,Z2081⟩,⟨Z3441,Z6923,Z3441,Z3441⟩⟩,⟨⟨(R Z386 u80 80),(R Z4966 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1339 u122 122),Z5474,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2407,(R Z5851 u127 127),Z2407,Z2407⟩,⟨Z3663,Z7164,Z3663,Z3663⟩⟩,⟨⟨Z599,(R Z5051 u117 117),Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R Z5560 u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6208,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z4102,(R Z7469 u80 80),Z4102,Z4102⟩⟩,⟨⟨Z873,(R Z5287 u109 109),Z873,Z873⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5648 u117 117),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6576,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4743 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1197,Z5403,Z1197,Z1197⟩,⟨Z2204,(R Z5790 u109 109),Z2204,Z2204⟩,⟨Z3501,Z6974,Z3501,Z3501⟩⟩,⟨⟨Z452,Z4986,Z452,Z452⟩,⟨(R Z1390 u92 92),Z5491,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u46 Z2456 46),(R (R Z5871 u117 117) u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3763,(R (R Z7252 u28 28) u92 92),Z3763,Z3763⟩⟩,⟨⟨(R u46 Z656 46),Z5210,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1734 u42 42),(R (R Z5580 u93 93) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u55 Z2836 55),(R Z6296 u80 80),(R u55 Z2836 55),(R u55 Z2836 55)⟩,⟨(R Z4376 u93 93),(R (R Z7590 u28 28) u92 92),(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩,⟨⟨(R u84 Z904 84),(R Z5312 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u46 Z1926 46),Z5675,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3301 126),Z6725,(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4782⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4903 u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u84 Z1225 84),(R Z5429 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5811 u117 117),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3566,(R (R Z7043 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u106 Z485 106),(R Z5005 u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1554,(R (R Z5513 u93 93) u109 109),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6020,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3837,(R Z7301 u80 80),Z3837,Z3837⟩⟩,⟨⟨(R u71 Z745 71),(R Z5232 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u3 3),(R (R Z5600 u102 102) u109 109),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u57 Z2941 57),Z6380,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4486,(R (R Z7691 u28 28) u92 92),Z4486,Z4486⟩⟩,⟨⟨Z969,(R Z5334 u93 93),Z969,Z969⟩,⟨(R u7 Z1995 7),Z5695,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3333,Z6812,Z3333,Z3333⟩,Z4810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4819 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5340,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2012 71),(R Z5701 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,(R (R Z6839 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z294,(R Z4929 u109 109),Z294,Z294⟩,⟨Z1235,(R Z5435 u109 109),Z1235,Z1235⟩,⟨(R u108 Z2275 108),(R Z5818 u109 109),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3575,(R (R Z7058 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z503,(R Z5010 u102 102),Z503,Z503⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5518 u93 93),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2570,Z6056,Z2570,Z2570⟩,⟨Z3861,Z7337,Z3861,Z3861⟩⟩,⟨⟨(R Z754 u80 80),Z5240,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1815,(R Z5605 u102 102),Z1815,Z1815⟩,⟨(R u121 Z2955 121),(R (R Z6412 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4548 u102 102),(R (R Z7735 u28 28) u92 92),(R Z4548 u102 102),(R Z4548 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4844,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5360,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2052 u8 8),(R (R Z5726 u102 102) u109 109),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3388,(R (R Z6891 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z329 71),Z4953,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5452,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5835 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3641,Z7115,Z3641,Z3641⟩⟩,⟨⟨Z547,Z5037,Z547,Z547⟩,⟨Z1641,(R (R Z5537 u93 93) u102 102),Z1641,Z1641⟩,⟨(R u116 Z2649 116),Z6148,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4020 u109 109),(R (R (R Z7445 u28 28) u80 80) u92 92),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5262 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1850 116),(R Z5634 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z3031 57),Z6500,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4706 u127 127),Z7776,(R Z4706 u127 127),(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4870,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1126,(R Z5389 u127 127),Z1126,Z1126⟩,⟨(R u57 Z2099 57),(R (R Z5743 u102 102) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3449,(R Z6934 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z415 65),(R Z4973 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5480 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u15 15),(R (R Z5859 u117 117) u127 127),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3691,(R Z7197 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5056 u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u65 Z1698 65),(R Z5566 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6240,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4236,Z7495,Z4236,Z4236⟩⟩,⟨⟨(R Z885 u20 20),(R Z5294 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1885,(R (R Z5655 u102 102) u109 109),Z1885,Z1885⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6620,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,Z4748⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4891,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5417 u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R Z2213 u44 44),Z5796,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3521,(R (R Z6994 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z472,Z4993,Z472,Z472⟩,⟨Z1464,(R Z5498 u127 127),Z1464,Z1464⟩,⟨(R u108 Z2485 108),(R Z5972 u80 80),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3783,Z7267,Z3783,Z3783⟩⟩,⟨⟨(R u46 Z665 46),(R Z5218 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1761 u102 102),(R (R Z5586 u93 93) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u55 (R Z2849 u23 23) 55),(R Z6324 u80 80),(R u55 (R Z2849 u23 23) 55),(R u55 (R Z2849 u23 23) 55)⟩,⟨(R Z4402 u93 93),Z7612,(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩,⟨⟨Z910,Z5320,Z910,Z910⟩,⟨Z1937,(R Z5680 u109 109),Z1937,Z1937⟩,⟨(R Z3315 u127 127),Z6741,(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4824 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5346,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z2024 u119 119),Z5705,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3357,(R (R Z6843 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z298 u102 102),(R Z4936 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 Z1245 57),(R Z5439 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5822 u109 109) u127 127),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3589,Z7062,Z3589,Z3589⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5024,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1600 u93 93),(R Z5523 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6080,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3866,(R (R Z7355 u28 28) u92 92),Z3866,Z3866⟩⟩,⟨⟨Z777,Z5244,Z777,Z777⟩,⟨Z1819,Z5620,Z1819,Z1819⟩,⟨(R u121 Z2959 121),Z6428,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4632 u109 109),(R (R Z7742 u28 28) u92 92),(R Z4632 u109 109),(R Z4632 u109 109)⟩⟩⟩,⟨⟨⟨Z35,(R Z4848 u127 127),Z35,Z35⟩,⟨Z1079,(R (R Z5365 u102 102) u109 109),Z1079,Z1079⟩,⟨Z2064,(R (R Z5730 u102 102) u109 109),Z2064,Z2064⟩,⟨Z3417,Z6903,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z333 71),(R Z4958 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1319,(R Z5457 u102 102),Z1319,Z1319⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5840,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3647,(R (R Z7132 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5041 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1656 u80 80),(R (R (R Z5541 u93 93) u102 102) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 Z2697 116),(R Z6176 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4038,(R (R (R Z7450 u28 28) u80 80) u92 92),Z4038,Z4038⟩⟩,⟨⟨(R u65 Z851 65),(R Z5277 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,(R Z5639 u117 117),Z1857,Z1857⟩,⟨(R u121 Z3046 121),Z6524,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4732 u127 127),Z7784,(R Z4732 u127 127),(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4879 u109 109) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R Z5394 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),(R (R Z5747 u102 102) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3472,(R Z6939 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4978 u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R (R Z5484 u109 109) u117 117),Z1381,Z1381⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5864 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3724,Z7227,Z3724,Z3724⟩⟩,⟨⟨(R Z646 u93 93),(R Z5197 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5572 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z6256 u28 28) u92 92),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨(R Z4252 u127 127),(R (R Z7528 u28 28) u92 92),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨(R u84 Z894 84),(R Z5302 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1897 u5 5),(R (R Z5659 u102 102) u117 117),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u126 Z3199 126),Z6656,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4769⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4895,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1215 84),(R Z5422 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2220 108),Z5802,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3545,Z7001,Z3545,Z3545⟩⟩,⟨⟨Z478,Z4997,Z478,Z478⟩,⟨(R u126 Z1539 126),(R Z5503 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2509 57),Z5988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3823,Z7278,Z3823,Z3823⟩⟩,⟨⟨Z695,(R Z5223 u93 93),Z695,Z695⟩,⟨Z1770,Z5592,Z1770,Z1770⟩,⟨(R u55 Z2888 55),Z6352,(R u55 Z2888 55),(R u55 Z2888 55)⟩,⟨(R (R Z4420 u93 93) u127 127),(R (R Z7633 u28 28) u92 92),(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5326 u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u7 Z1981 7),(R Z5685 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3320,(R Z6764 u80 80),Z3320,Z3320⟩,(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z5350,Z1032,Z1032⟩,⟨Z2033,(R Z5718 u102 102),Z2033,Z2033⟩,⟨Z3375,Z6851,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z320 71),(R Z4941 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1265 121),(R Z5443 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2296 46),(R (R Z5827 u109 109) u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3610,(R Z7073 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z535,(R Z5029 u109 109),Z535,Z535⟩,⟨(R Z1604 u127 127),(R (R Z5528 u93 93) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u55 Z2625 55),Z6108,(R u55 Z2625 55),(R u55 Z2625 55)⟩,⟨Z3881,Z7377,Z3881,Z3881⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z5249,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5625 u109 109),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2963 121),(R (R Z6456 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4646 u109 109) u127 127),(R (R Z7749 u28 28) u92 92),(R (R Z4646 u109 109) u127 127),(R (R Z4646 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4853 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z5369 u102 102) u117 117),Z1103,Z1103⟩,⟨(R Z2078 u102 102),(R (R Z5734 u102 102) u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3427,Z6910,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z366 71),(R Z4962 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5461 u102 102),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2402,(R Z5847 u117 117),Z2402,Z2402⟩,⟨Z3656,Z7153,Z3656,Z3656⟩⟩,⟨⟨(R u108 Z581 108),(R Z5046 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u1 Z1663 1),(R (R Z5555 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6192,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨(R Z4080 u102 102),(R Z7463 u80 80),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩,⟨⟨Z864,(R Z5284 u127 127),Z864,Z864⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5644,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z3060 121),(R (R Z6552 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4739,Z7820,Z4739,Z4739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z5398,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5751 u102 102) u127 127),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3493,Z6964,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z431 65),(R Z4983 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,Z5488,Z1387,Z1387⟩,⟨(R Z2452 u127 127),(R Z5868 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3754,(R (R Z7249 u28 28) u92 92),Z3754,Z3754⟩⟩,⟨⟨Z652,(R Z5207 u127 127),Z652,Z652⟩,⟨Z1718,(R (R Z5577 u93 93) u117 117),Z1718,Z1718⟩,⟨(R u55 Z2830 55),Z6272,(R u55 Z2830 55),(R u55 Z2830 55)⟩,⟨Z4334,(R (R Z7578 u28 28) u92 92),Z4334,Z4334⟩⟩,⟨⟨(R u84 Z901 84),(R Z5307 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5672 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6715,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,Z4779⟩⟩,⟨⟨⟨Z247,(R (R Z4900 u117 117) u127 127),Z247,Z247⟩,⟨(R u84 Z1221 84),(R Z5426 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2225 108),(R Z5807 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3550,Z7016,Z3550,Z3550⟩⟩,⟨⟨(R u106 Z482 106),(R Z5001 u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u126 Z1545 126),(R Z5509 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2524 57),Z6004,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3830,(R Z7298 u80 80),Z3830,Z3830⟩⟩,⟨⟨(R Z703 u110 110),(R Z5228 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1787 u3 3),Z5596,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u116 Z2921 116),Z6368,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨(R Z4472 u102 102),Z7652,(R Z4472 u102 102),(R Z4472 u102 102)⟩⟩,⟨⟨(R u84 Z945 84),(R Z5331 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1990 7),Z5690,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,(R Z6788 u80 80),Z3325,Z3325⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4837 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1047 u5 5) u23 23),(R Z5355 u109 109),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2041,(R Z5722 u102 102),Z2041,Z2041⟩,⟨Z3382,Z6864,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z325 71),Z4946,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z5448,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2304 46),(R (R Z5831 u109 109) u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3616,(R Z7077 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z543,(R Z5033 u109 109),Z543,Z543⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5533 u93 93) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u55 Z2632 55),Z6124,(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3886,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3886,Z3886⟩⟩,⟨⟨(R u1 Z821 1),(R Z5254 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1845,(R Z5629 u109 109),Z1845,Z1845⟩,⟨(R u57 Z3021 57),Z6472,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4662,(R (R Z7760 u28 28) u92 92),Z4662,Z4662⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4857 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1118,(R Z5382 u109 109),Z1118,Z1118⟩,⟨(R Z2082 u102 102),(R (R Z5739 u102 102) u117 117),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3443,Z6924,Z3443,Z3443⟩⟩,⟨⟨Z387,(R Z4967 u93 93),Z387,Z387⟩,⟨(R (R Z1340 u92 92) u122 122),Z5475,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2412,(R Z5852 u127 127),Z2412,Z2412⟩,⟨Z3670,(R (R Z7178 u28 28) u92 92),Z3670,Z3670⟩⟩,⟨⟨Z606,(R Z5052 u117 117),Z606,Z606⟩,⟨(R u65 Z1689 65),(R (R Z5561 u93 93) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6212,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z4112,(R Z7474 u80 80),Z4112,Z4112⟩⟩,⟨⟨Z881,(R (R Z5288 u109 109) u117 117),Z881,Z881⟩,⟨Z1871,(R (R Z5649 u117 117) u127 127),Z1871,Z1871⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6580,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4744⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4887,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5407 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2207,(R (R Z5792 u109 109) u117 117),Z2207,Z2207⟩,⟨Z3503,Z6976,Z3503,Z3503⟩⟩,⟨⟨Z454,(R Z4987 u117 117),Z454,Z454⟩,⟨(R Z1391 u92 92),(R Z5493 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u46 Z2458 46),(R Z5872 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3775,(R (R Z7254 u28 28) u92 92),Z3775,Z3775⟩⟩,⟨⟨Z657,(R Z5211 u102 102),Z657,Z657⟩,⟨(R u106 Z1740 106),(R (R Z5581 u93 93) u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u55 Z2837 55),(R Z6300 u80 80),(R u55 Z2837 55),(R u55 Z2837 55)⟩,⟨(R (R Z4392 u93 93) u109 109),(R (R Z7591 u28 28) u92 92),(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨(R u84 Z905 84),(R Z5313 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1928,(R Z5676 u117 117),Z1928,Z1928⟩,⟨(R u126 Z3303 126),Z6732,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4923 u93 93),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u84 Z1226 84),(R (R Z5430 u93 93) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5812 u117 117),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3568,Z7046,Z3568,Z3568⟩⟩,⟨⟨(R u106 Z486 106),(R Z5006 u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1557,(R Z5514 u93 93),Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z6036,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,(R Z7302 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z746 71),(R Z5233 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,(R Z5601 u102 102),Z1797,Z1797⟩,⟨(R u57 Z2946 57),Z6384,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4500 u117 117),(R (R Z7692 u28 28) u92 92),(R Z4500 u117 117),(R Z4500 u117 117)⟩⟩,⟨⟨(R u84 Z997 84),(R Z5335 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5696,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨Z3335,Z6815,Z3335,Z3335⟩,(R Z4812 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4820 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5341 u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2016 71),(R Z5702 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3352,(R (R Z6840 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z295 u102 102),Z4931,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 Z1239 57),Z5436,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5819 u109 109) u117 117),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3577,Z7059,Z3577,Z3577⟩⟩,⟨⟨Z509,(R (R Z5011 u102 102) u127 127),Z509,Z509⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5519 u93 93),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6064 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3862,Z7340,Z3862,Z3862⟩⟩,⟨⟨Z770,Z5241,Z770,Z770⟩,⟨Z1816,(R Z5606 u102 102),Z1816,Z1816⟩,⟨(R u121 Z2956 121),Z6416,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4550 u102 102) u127 127),(R (R Z7736 u28 28) u92 92),(R (R Z4550 u102 102) u127 127),(R (R Z4550 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4845 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5361,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2053 u8 8),(R (R Z5727 u102 102) u109 109),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z3390,Z6892,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z330 71),Z4954,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5453 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5836 u109 109) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3642,(R (R Z7128 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z548,(R Z5038 u117 117),Z548,Z548⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R Z2665 u119 119),Z6152,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z4022,(R (R (R Z7446 u28 28) u80 80) u92 92),Z4022,Z4022⟩⟩,⟨⟨(R u65 Z845 65),(R Z5263 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5635,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z3032 57),Z6508,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4712 u117 117),Z7777,(R Z4712 u117 117),(R Z4712 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4872 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R Z5390 u109 109),Z1127,Z1127⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5744 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3469,(R (R (R Z6936 u28 28) u80 80) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z418 65),(R Z4974 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5481 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2425 u15 15),(R Z5861 u127 127),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3696,Z7203,Z3696,Z3696⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z5193,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u65 Z1700 65),(R (R Z5568 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2809 126),Z6244,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4240 u117 117),(R (R Z7502 u28 28) u92 92),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R Z887 u20 20),Z5295,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1888,(R Z5656 u102 102),Z1888,Z1888⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6632,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,Z4749⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z4892,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1209 84),(R Z5418 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2214 u44 44),Z5799,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3522,(R (R Z6995 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨(R u106 Z473 106),(R Z4994 u109 109),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5499 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),Z5976,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3789,Z7269,Z3789,Z3789⟩⟩,⟨⟨Z683,Z5219,Z683,Z683⟩,⟨Z1765,Z5589,Z1765,Z1765⟩,⟨(R u55 (R Z2850 u23 23) 55),(R Z6328 u80 80),(R u55 (R Z2850 u23 23) 55),(R u55 (R Z2850 u23 23) 55)⟩,⟨(R (R Z4408 u93 93) u117 117),Z7613,(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨Z915,Z5321,Z915,Z915⟩,⟨(R u46 Z1939 46),(R Z5681 u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3317,Z6743,Z3317,Z3317⟩,Z4794⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4825 u93 93) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5347,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2030,(R Z5706 u127 127),Z2030,Z2030⟩,⟨Z3359,(R (R Z6845 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z4937,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R u57 Z1248 57),Z5440,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5824 u109 109) u117 117),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3591,Z7063,Z3591,Z3591⟩⟩,⟨⟨Z522,(R Z5025 u117 117),Z522,Z522⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5524 u93 93) u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2602 116),Z6084,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3868,(R (R Z7356 u28 28) u92 92),Z3868,Z3868⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z5245,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1822,(R Z5621 u117 117),Z1822,Z1822⟩,⟨(R u121 Z2960 121),Z6432,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4634 u109 109) u117 117),(R (R Z7743 u28 28) u92 92),(R (R Z4634 u109 109) u117 117),(R (R Z4634 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4850 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5366 u102 102),Z1082,Z1082⟩,⟨Z2073,(R (R (R Z5731 u102 102) u109 109) u127 127),Z2073,Z2073⟩,⟨Z3422,Z6905,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z361 71),Z4959,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1320,(R Z5458 u102 102),Z1320,Z1320⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5842 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3649,(R (R Z7134 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5042,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5551 u93 93) u109 109),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6180,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4042,(R Z7453 u80 80),Z4042,Z4042⟩⟩,⟨⟨(R u65 Z854 65),Z5279,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5640,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z3048 121),(R (R Z6536 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4734,Z7788,Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4880 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R Z5395 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),(R (R Z5748 u102 102) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3488,(R Z6940 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z427 65),Z4979,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5485 u109 109),Z1384,Z1384⟩,⟨(R Z2449 u109 109),(R (R Z5865 u117 117) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3742,(R (R Z7228 u28 28) u92 92),Z3742,Z3742⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5199,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1706,(R (R Z5573 u93 93) u117 117),Z1706,Z1706⟩,⟨(R u55 Z2826 55),Z6260,(R u55 Z2826 55),(R u55 Z2826 55)⟩,⟨Z4286,Z7531,Z4286,Z4286⟩⟩,⟨⟨Z895,(R Z5303 u117 117),Z895,Z895⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),(R Z5660 u102 102),(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3201 126),Z6664,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4772⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4897 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1217,(R (R Z5423 u93 93) u109 109),Z1217,Z1217⟩,⟨(R u108 Z2222 108),(R Z5803 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3546,Z7002,Z3546,Z3546⟩⟩,⟨⟨(R u106 Z479 106),(R Z4998 u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u126 Z1541 126),(R (R Z5505 u117 117) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),(R (R Z5992 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3824,Z7280,Z3824,Z3824⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5224 u93 93) u102 102),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1771,Z5593,Z1771,Z1771⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6356,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4456 u117 117),(R (R Z7644 u28 28) u92 92),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5327 u93 93),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u7 Z1984 7),(R (R Z5686 u109 109) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3321,Z6773,Z3321,Z3321⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,(R Z5351 u127 127),Z1041,Z1041⟩,⟨Z2035,(R Z5719 u102 102),Z2035,Z2035⟩,⟨Z3376,Z6853,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z321 71),Z4943,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),Z5445,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2297 46),(R (R Z5828 u109 109) u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3611,(R Z7074 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z538,(R Z5030 u109 109),Z538,Z538⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5529 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u55 Z2626 55),(R Z6112 u80 80),(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3882,Z7383,Z3882,Z3882⟩⟩,⟨⟨Z811,(R Z5250 u109 109),Z811,Z811⟩,⟨(R Z1840 u44 44),(R Z5626 u109 109),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6460,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R (R Z4648 u109 109) u127 127),(R (R Z7751 u28 28) u92 92),(R (R Z4648 u109 109) u127 127),(R (R Z4648 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4854 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,(R Z5370 u102 102),Z1105,Z1105⟩,⟨(R Z2079 u102 102),(R Z5735 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3428,Z6920,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z367 71),Z4963,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z5463 u102 102) u127 127),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2403,(R (R Z5849 u117 117) u127 127),Z2403,Z2403⟩,⟨Z3658,Z7155,Z3658,Z3658⟩⟩,⟨⟨(R u108 Z587 108),(R Z5047 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u1 Z1666 1),(R (R Z5558 u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6196 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨(R Z4092 u109 109),(R Z7465 u80 80),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨Z869,(R Z5285 u109 109),Z869,Z869⟩,⟨(R u108 Z1862 108),(R Z5646 u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z3069 u127 127),(R (R Z6560 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R Z4740 u102 102),Z7834,(R Z4740 u102 102),(R Z4740 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1177 u119 119),Z5400,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5752 u102 102) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3498,Z6965,Z3498,Z3498⟩⟩,⟨⟨Z440,Z4984,Z440,Z440⟩,⟨(R Z1388 u92 92),Z5489,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5869 u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3756,(R (R Z7250 u28 28) u92 92),Z3756,Z3756⟩⟩,⟨⟨Z653,(R Z5208 u93 93),Z653,Z653⟩,⟨Z1724,(R Z5578 u93 93),Z1724,Z1724⟩,⟨(R u55 Z2831 55),Z6276,(R u55 Z2831 55),(R u55 Z2831 55)⟩,⟨Z4342,(R (R Z7588 u28 28) u92 92),Z4342,Z4342⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5309 u117 117) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5673,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u55 Z3231 55),(R Z6716 u80 80),(R u55 Z3231 55),(R u55 Z3231 55)⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨Z267,Z4901,Z267,Z267⟩,⟨Z1223,(R (R Z5427 u93 93) u117 117),Z1223,Z1223⟩,⟨Z2233,Z5808,Z2233,Z2233⟩,⟨Z3563,Z7024,Z3563,Z3563⟩⟩,⟨⟨Z483,(R Z5003 u102 102),Z483,Z483⟩,⟨(R u126 Z1546 126),(R (R Z5510 u93 93) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6008,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3833,(R Z7299 u80 80),Z3833,Z3833⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5230 u93 93),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1788 u3 3),(R Z5597 u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2923 116),Z6372,(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R Z4482 u109 109),(R (R Z7688 u28 28) u92 92),(R Z4482 u109 109),(R Z4482 u109 109)⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z5332 u93 93) u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1992 7),Z5691,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3326,Z6798,Z3326,Z3326⟩,Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4838 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1049 u5 5) u23 23),Z5356,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2042,(R Z5723 u102 102),Z2042,Z2042⟩,⟨Z3384,Z6866,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z326 71),Z4947,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1282 u93 93),Z5449,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2308,(R (R Z5832 u109 109) u117 117),Z2308,Z2308⟩,⟨Z3619,(R Z7079 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z544,(R Z5034 u109 109),Z544,Z544⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5534 u93 93) u102 102) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6128,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z4002,(R Z7417 u80 80),Z4002,Z4002⟩⟩,⟨⟨(R u1 Z823 1),(R Z5257 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1846 108),(R Z5630 u109 109),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z3022 57),Z6476,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4666,Z7769,Z4666,Z4666⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4858 u102 102) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1123,Z5383,Z1123,Z1123⟩,⟨Z2083,(R Z5740 u102 102),Z2083,Z2083⟩,⟨Z3445,Z6925,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4968 u93 93) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨Z2413,Z5855,Z2413,Z2413⟩,⟨Z3672,(R (R (R Z7192 u28 28) u80 80) u92 92),Z3672,Z3672⟩⟩,⟨⟨Z609,(R (R Z5053 u117 117) u127 127),Z609,Z609⟩,⟨(R u65 Z1692 65),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6216,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z4114,(R Z7476 u80 80),Z4114,Z4114⟩⟩,⟨⟨Z882,(R Z5289 u109 109),Z882,Z882⟩,⟨Z1873,(R Z5651 u127 127),Z1873,Z1873⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6584,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4745⟩⟩,⟨⟨⟨Z141,(R Z4888 u127 127),Z141,Z141⟩,⟨(R (R Z1204 u20 20) u23 23),Z5409,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2209,(R Z5793 u109 109),Z2209,Z2209⟩,⟨Z3505,Z6979,Z3505,Z3505⟩⟩,⟨⟨(R Z462 u42 42),Z4988,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1392 u92 92),Z5494,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2463,Z5956,Z2463,Z2463⟩,⟨Z3776,Z7259,Z3776,Z3776⟩⟩,⟨⟨(R u46 Z659 46),Z5213,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u106 Z1746 106),(R (R Z5582 u93 93) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u55 Z2839 55),(R Z6304 u80 80),(R u55 Z2839 55),(R u55 Z2839 55)⟩,⟨(R Z4394 u93 93),(R (R Z7592 u28 28) u92 92),(R Z4394 u93 93),(R Z4394 u93 93)⟩⟩,⟨⟨Z907,Z5315,Z907,Z907⟩,⟨(R u46 Z1929 46),Z5677,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3304 126),(R Z6733 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),Z4925,(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u84 Z1227 84),Z5431,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5813 u117 117) u127 127),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3570,Z7048,Z3570,Z3570⟩⟩,⟨⟨Z487,(R Z5007 u102 102),Z487,Z487⟩,⟨Z1560,(R Z5515 u93 93),Z1560,Z1560⟩,⟨(R u121 Z2548 121),Z6040,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3858,Z7314,Z3858,Z3858⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5234 u93 93) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,(R Z5602 u102 102),Z1805,Z1805⟩,⟨(R u57 Z2947 57),Z6392,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4524 u102 102) u109 109),(R (R Z7694 u28 28) u92 92),(R (R Z4524 u102 102) u109 109),(R (R Z4524 u102 102) u109 109)⟩⟩,⟨⟨(R u84 Z999 84),(R Z5337 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5697 u127 127),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3337,Z6821,Z3337,Z3337⟩,(R Z4813 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4822 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),Z5343,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2018 71),(R Z5703 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3353,(R (R Z6841 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R Z296 u102 102),Z4932,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u57 Z1242 57),Z5437,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5820 u109 109),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3578,Z7060,Z3578,Z3578⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5022,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1584,(R (R Z5520 u93 93) u127 127),Z1584,Z1584⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6068,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3863,(R (R Z7343 u28 28) u92 92),Z3863,Z3863⟩⟩,⟨⟨Z771,Z5242,Z771,Z771⟩,⟨Z1817,(R (R Z5607 u102 102) u127 127),Z1817,Z1817⟩,⟨(R u121 Z2957 121),Z6420,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4594,(R (R Z7738 u28 28) u92 92),Z4594,Z4594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4846,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5362 u127 127),Z1076,Z1076⟩,⟨(R Z2054 u8 8),(R (R (R Z5728 u102 102) u109 109) u117 117),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z3413,Z6894,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z331 71),(R Z4955 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5455 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5837 u109 109) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3644,(R (R Z7130 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z551,Z5039,Z551,Z551⟩,⟨(R Z1654 u92 92),(R (R Z5539 u93 93) u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u116 Z2693 116),Z6160,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4024,(R (R (R Z7447 u28 28) u80 80) u92 92),Z4024,Z4024⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5264 u102 102) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1853 108),(R Z5637 u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3033 57),Z6512,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4716 u117 117),Z7779,(R Z4716 u117 117),(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4875 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R Z5391 u109 109),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5745 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3470,(R Z6937 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4975 u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R Z5482 u109 109),Z1378,Z1378⟩,⟨(R Z2427 u15 15),(R Z5862 u127 127),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3716,Z7204,Z3716,Z3716⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5194 u93 93),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u65 Z1701 65),(R Z5569 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2813 126),Z6248,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4244,(R (R Z7522 u28 28) u92 92),Z4244,Z4244⟩⟩,⟨⟨(R u84 Z891 84),(R Z5297 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1893 u5 5),(R Z5657 u102 102),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u126 Z3195 126),Z6636,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4750 u127 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4893 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1212,(R Z5419 u93 93),Z1212,Z1212⟩,⟨(R u108 Z2217 108),Z5800,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3524,(R (R Z6996 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u106 Z476 106),Z4995,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5500,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2504 u80 80) u110 110),Z5980,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3803,Z7272,Z3803,Z3803⟩⟩,⟨⟨Z684,(R Z5221 u127 127),Z684,Z684⟩,⟨Z1767,(R Z5590 u109 109),Z1767,Z1767⟩,⟨(R u55 (R Z2851 u23 23) 55),(R Z6332 u80 80),(R u55 (R Z2851 u23 23) 55),(R u55 (R Z2851 u23 23) 55)⟩,⟨(R Z4412 u93 93),Z7620,(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩,⟨⟨Z917,Z5322,Z917,Z917⟩,⟨(R Z1947 u54 54),(R (R Z5683 u109 109) u117 117),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3318,(R (R Z6754 u28 28) u92 92),Z3318,Z3318⟩,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5348 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2031,(R Z5707 u127 127),Z2031,Z2031⟩,⟨Z3372,Z6848,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z318 71),(R Z4938 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1250 57),Z5441,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5825 u109 109),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3608,(R Z7070 u80 80),Z3608,Z3608⟩⟩,⟨⟨Z525,Z5026,Z525,Z525⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5525 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2611 u122 122),Z6092,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3875,(R (R Z7359 u28 28) u92 92),Z3875,Z3875⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z5246 u127 127),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1825,Z5622,Z1825,Z1825⟩,⟨(R u121 Z2961 121),Z6440,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4636 u109 109) u117 117),(R (R Z7745 u28 28) u92 92),(R (R Z4636 u109 109) u117 117),(R (R Z4636 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4851 u102 102) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5367 u102 102),Z1088,Z1088⟩,⟨Z2076,(R Z5732 u102 102),Z2076,Z2076⟩,⟨Z3424,Z6906,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z363 71),Z4960,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,(R Z5459 u102 102),Z1322,Z1322⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5844,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3651,Z7145,Z3651,Z3651⟩⟩,⟨⟨Z574,(R Z5043 u117 117),Z574,Z574⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z5552 u93 93),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6184,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z4046 u127 127),(R Z7455 u80 80),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R u65 Z856 65),Z5280,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1859 108),(R Z5642 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z3058 121),(R (R Z6544 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4735,Z7800,Z4735,Z4735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4881 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),(R (R Z5396 u109 109) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3489,(R Z6941 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z428 65),(R Z4980 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,(R Z5486 u109 109),Z1385,Z1385⟩,⟨(R (R Z2450 u109 109) u127 127),Z5866,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3750,(R (R Z7238 u28 28) u92 92),Z3750,Z3750⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5201,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1712,(R Z5574 u93 93),Z1712,Z1712⟩,⟨(R u55 Z2827 55),Z6264,(R u55 Z2827 55),(R u55 Z2827 55)⟩,⟨Z4292,(R (R Z7568 u28 28) u92 92),Z4292,Z4292⟩⟩,⟨⟨Z897,Z5304,Z897,Z897⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5661 u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u126 Z3203 126),Z6680,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4776 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4898 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1219 84),(R Z5424 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2223 108),Z5804,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3547,Z7003,Z3547,Z3547⟩⟩,⟨⟨Z480,Z4999,Z480,Z480⟩,⟨(R u126 Z1542 126),(R Z5507 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2515 57),Z5996,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3827,(R Z7295 u80 80),Z3827,Z3827⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5226 u93 93),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1773,(R Z5594 u117 117),Z1773,Z1773⟩,⟨(R u116 Z2916 116),Z6360,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4468 u127 127),(R (R Z7645 u28 28) u92 92),(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5328 u93 93),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u7 Z1986 7),Z5688,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3322,(R (R (R Z6783 u28 28) u80 80) u92 92),Z3322,Z3322⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5352 u102 102),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2036,(R Z5720 u102 102),Z2036,Z2036⟩,⟨Z3378,Z6856,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z322 71),(R Z4944 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),(R Z5446 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2299 46),(R Z5829 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3613,(R Z7075 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z540,(R Z5031 u109 109),Z540,Z540⟩,⟨Z1606,(R Z5530 u93 93),Z1606,Z1606⟩,⟨Z2629,Z6116,Z2629,Z2629⟩,⟨Z3883,Z7385,Z3883,Z3883⟩⟩,⟨⟨(R u1 Z814 1),Z5252,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5627 u109 109),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z3019 57),Z6464,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4650,(R (R Z7754 u28 28) u92 92),Z4650,Z4650⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4855 u102 102) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R Z5371 u102 102),Z1108,Z1108⟩,⟨(R Z2080 u102 102),(R Z5736 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3437,(R (R Z6922 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z370 71),(R Z4965 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5473 u109 109),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2404,Z5850,Z2404,Z2404⟩,⟨Z3661,Z7160,Z3661,Z3661⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5048,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u1 Z1668 1),(R (R Z5559 u93 93) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6200,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z4098,(R Z7468 u80 80),Z4098,Z4098⟩⟩,⟨⟨Z871,(R Z5286 u109 109),Z871,Z871⟩,⟨(R u116 Z1863 116),(R Z5647 u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z3071,Z6572,Z3071,Z3071⟩,Z4742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4885 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R Z5402 u127 127),Z1182,Z1182⟩,⟨Z2189,(R Z5789 u109 109),Z2189,Z2189⟩,⟨Z3500,(R (R Z6972 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z443,Z4985,Z443,Z443⟩,⟨(R Z1389 u92 92),(R Z5490 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2454,(R (R Z5870 u117 117) u127 127),Z2454,Z2454⟩,⟨Z3759,(R (R Z7251 u28 28) u92 92),Z3759,Z3759⟩⟩,⟨⟨Z654,Z5209,Z654,Z654⟩,⟨Z1728,(R Z5579 u93 93),Z1728,Z1728⟩,⟨(R u55 Z2833 55),Z6284,(R u55 Z2833 55),(R u55 Z2833 55)⟩,⟨(R Z4368 u127 127),(R (R Z7589 u28 28) u92 92),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩,⟨⟨(R u84 Z903 84),(R Z5311 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1925,Z5674,Z1925,Z1925⟩,⟨(R (R Z3234 u61 61) u64 64),Z6723,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4781⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4902 u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1224,(R Z5428 u93 93),Z1224,Z1224⟩,⟨Z2241,(R Z5810 u127 127),Z2241,Z2241⟩,⟨Z3564,Z7028,Z3564,Z3564⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z5004 u102 102) u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1553,(R Z5512 u93 93),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6012,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3835,(R Z7300 u80 80),Z3835,Z3835⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5231 u93 93) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u3 3),(R Z5599 u102 102),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R Z2928 u119 119),Z6376,(R Z2928 u119 119),(R Z2928 u119 119)⟩,⟨(R Z4484 u109 109),(R (R Z7689 u28 28) u92 92),(R Z4484 u109 109),(R Z4484 u109 109)⟩⟩,⟨⟨(R u84 Z952 84),(R Z5333 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5692 u127 127),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3328,(R (R Z6808 u28 28) u92 92),Z3328,Z3328⟩,(R Z4809 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4841 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),Z5357,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2044,(R (R Z5724 u102 102) u127 127),Z2044,Z2044⟩,⟨Z3385,Z6875,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),Z4949,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1288,(R Z5450 u117 117),Z1288,Z1288⟩,⟨Z2310,(R (R Z5833 u109 109) u117 117),Z2310,Z2310⟩,⟨Z3620,(R (R Z7097 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z545,(R (R Z5035 u109 109) u127 127),Z545,Z545⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5535 u93 93) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),Z6136,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R Z4006 u102 102),(R (R (R Z7434 u28 28) u80 80) u92 92),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5260 u102 102) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1847 116),(R (R Z5631 u109 109) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3029 57),Z6484,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4684,Z7771,Z4684,Z4684⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4868 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1124,Z5384,Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z5741 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3446,Z6926,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4971 u93 93) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5477 u117 117),Z1358,Z1358⟩,⟨Z2415,(R Z5857 u117 117),Z2415,Z2415⟩,⟨Z3689,(R Z7195 u80 80),Z3689,Z3689⟩⟩,⟨⟨Z618,Z5054,Z618,Z618⟩,⟨(R u65 Z1694 65),(R (R Z5563 u93 93) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2713 116),Z6224,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z4116,(R Z7480 u80 80),Z4116,Z4116⟩⟩,⟨⟨Z883,(R (R Z5291 u109 109) u127 127),Z883,Z883⟩,⟨Z1876,(R Z5652 u127 127),Z1876,Z1876⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6592,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4746⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4889,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5411 u127 127),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R Z2210 u44 44),(R Z5794 u109 109),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3517,(R (R Z6992 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z469,(R Z4990 u127 127),Z469,Z469⟩,⟨Z1393,(R Z5495 u117 117),Z1393,Z1393⟩,⟨(R u46 Z2469 46),Z5964,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3780,Z7265,Z3780,Z3780⟩⟩,⟨⟨(R u46 Z661 46),Z5215,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u106 Z1753 106),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u55 Z2842 55),(R (R (R Z6312 u28 28) u80 80) u92 92),(R u55 Z2842 55),(R u55 Z2842 55)⟩,⟨(R Z4396 u93 93),(R (R Z7594 u28 28) u92 92),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩,⟨⟨Z908,(R Z5316 u102 102),Z908,Z908⟩,⟨Z1931,Z5678,Z1931,Z1931⟩,⟨(R u126 Z3305 126),(R (R Z6738 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4788 u102 102)⟩⟩,⟨⟨⟨Z287,(R Z4926 u102 102),Z287,Z287⟩,⟨Z1228,(R Z5432 u102 102),Z1228,Z1228⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5815 u127 127),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3572,Z7050,Z3572,Z3572⟩⟩,⟨⟨Z493,(R (R Z5008 u102 102) u117 117),Z493,Z493⟩,⟨Z1566,(R Z5516 u93 93),Z1566,Z1566⟩,⟨(R Z2556 u117 117),Z6048,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3859,(R (R Z7322 u28 28) u92 92),Z3859,Z3859⟩⟩,⟨⟨(R u71 Z749 71),(R Z5236 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1813,(R Z5603 u102 102),Z1813,Z1813⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6404,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4526 u102 102),(R (R Z7733 u28 28) u92 92),(R Z4526 u102 102),(R Z4526 u102 102)⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5338 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2007 71),(R Z5698 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3339,Z6826,Z3339,Z3339⟩,(R Z4814 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29762 ok29762)
