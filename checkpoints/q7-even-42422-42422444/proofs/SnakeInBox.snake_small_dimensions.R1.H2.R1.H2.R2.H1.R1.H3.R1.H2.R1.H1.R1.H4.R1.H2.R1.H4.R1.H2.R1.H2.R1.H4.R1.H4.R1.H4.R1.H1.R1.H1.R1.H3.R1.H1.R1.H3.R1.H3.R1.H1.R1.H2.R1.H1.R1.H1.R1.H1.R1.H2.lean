import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24177 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486529178191163850776) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 8855419052257054507084) (lf 1433647) (lf 1433647)) (node (lf 48384216432660) (lf 1103489673596534846) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244315) (lf 130849266401328) (lf 3244315) (lf 3244315))) (node (node (lf 112710479093893) (lf 8855301941074556616748) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711590041) (lf 134703328296968) (lf 16711590041) (lf 16711590041)) (node (lf 6913040483) (lf 1071939182068416520) (lf 6913040483) (lf 6913040483)) (lf 774702708119928856)) (node (node (lf 7822230218758660702340) (lf 1026919678201331764) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 125908377215173) (lf 1130496975025029142) (lf 125908377215173) (lf 125908377215173)) (node (lf 7584210991) (lf 7010456379322219577356) (lf 7584210991) (lf 7584210991)) (lf 1035927978913873974)) (node (node (lf 6375596055) (lf 1008922871206674490) (lf 6375596055) (lf 6375596055)) (node (lf 1062963875027697860) (lf 138000118136868) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 991350) (lf 84667093221402) (lf 991350) (lf 991350)) (lf 136347495776267))) (node (node (node (lf 1597575) (lf 7822239228152575868956) (lf 1597575) (lf 1597575)) (node (lf 62126769446959) (lf 1035944469642133588) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865737) (lf 1130517868833275972) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 936856480538820676) (lf 3195179) (lf 3195179))) (node (node (lf 1302667) (lf 9150611975841031946284) (lf 1302667) (lf 1302667)) (node (lf 4362592311) (lf 1130488178260787212) (lf 4362592311) (lf 4362592311)) (node (lf 1099008066820260036) (lf 93461307244552) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 85771235573788)) (node (node (lf 18143619768329) (lf 8412580088802280210486) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027736546106338197510) (lf 134700509429786) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584202832) (lf 882782497476739084) (lf 7584202832) (lf 7584202832)) (lf 136347495383047)) (node (node (lf 10625756950164884652056) (lf 1117024657037197370) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14966989007) (lf 138004682096676) (lf 14966989007) (lf 14966989007)) (node (lf 7919747134) (lf 999892582073188384) (lf 7919747134) (lf 7919747134)) (lf 7822230218754297856024))) (node (node (node (lf 2483200005) (lf 9150503880653881835548) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 8855464099248444571744) (lf 12282388627) (lf 12282388627)) (node (lf 50033282596890) (lf 1130517869235929162) (lf 50033282596890) (lf 50033282596890)) (lf 3227975)) (node (node (lf 5570207763) (lf 7379562419573154644020) (lf 5570207763) (lf 5570207763)) (node (lf 4362469408) (lf 1103492968776024076) (lf 4362469408) (lf 4362469408)) (node (lf 2040039) (lf 107756837699592) (lf 2040039) (lf 2040039)) (lf 819749699509993516)) (node (node (lf 85232590957989897410068490) (lf 8486457137089800208438) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 58829979623499) (lf 1130514567479771162) (lf 58829979623499) (lf 58829979623499)) (node (lf 64877763379250) (lf 81368558338068) (lf 64877763379250) (lf 64877763379250)) (lf 1035937874518523976)) (node (node (lf 10773348927599370608674) (lf 9150566950839874437184) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12396716473473078771784) (lf 134705073340454) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 3260675) (lf 104459510726692) (lf 3260675) (lf 3260675)) (lf 918817891968040984))) (node (node (node (lf 106507) (lf 7379508371979579588652) (lf 106507) (lf 106507)) (node (lf 12282388631) (lf 137998641561608) (lf 12282388631) (lf 12282388631)) (node (lf 1008928926708908190) (lf 76968229961736) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3285391)) (node (node (lf 83417800140907063963435012) (lf 918833287144243252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 55530505150531) (lf 134700107087892) (lf 55530505150531) (lf 55530505150531)) (node (lf 58830449360938) (lf 666609712812425228) (lf 58830449360938) (lf 58830449360938)) (lf 1026919677798285323)) (node (node (lf 15944663597068) (lf 1116992771199942710) (lf 15944663597068) (lf 15944663597068)) (node (lf 44535388872717) (lf 138001460477984) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 765694405930991638) (lf 2007269) (lf 2007269)) (lf 123152416636939)) (node (node (lf 95669055742090) (lf 9150539933640156676168) (lf 95669055742090) (lf 95669055742090)) (node (lf 1728595) (lf 1103512761998884906) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 130849266401318) (lf 3162383) (lf 3162383)) (lf 8265042148516679974936)))) (node (node (node (node (lf 286731) (lf 1116976278525526040) (lf 286731) (lf 286731)) (node (lf 7449485359) (lf 9150611993433217990732) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 1103492972131467326) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277089) (lf 104459510792254) (lf 3277089) (lf 3277089))) (node (node (lf 7527046280383705464964) (lf 9150485875051465343020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2039961) (lf 134703730999304) (lf 2039961) (lf 2039961)) (node (lf 15369789635) (lf 999883785980035080) (lf 15369789635) (lf 15369789635)) (lf 864774695634010123)) (node (node (lf 10256524826167014998022) (lf 9150620987438333214772) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377182341) (lf 1130507970141470742) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927759) (lf 8781343810401557757964) (lf 7449927759) (lf 7449927759)) (lf 1116992771199516683)) (node (node (lf 14966579355) (lf 119853881704506) (lf 14966579355) (lf 14966579355)) (node (lf 1695823) (lf 138001460477988) (lf 1695823) (lf 1695823)) (node (lf 2056411) (lf 8191120065332397817882) (lf 2056411) (lf 2056411)) (lf 1117024658312331376))) (node (node (node (lf 1335443) (lf 900805692213379100) (lf 1335443) (lf 1335443)) (node (lf 1369155863667154990) (lf 1117009263874359380) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 53332287234073) (lf 1103512763743715396) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211569) (lf 1071971067906097222) (lf 3211569) (lf 3211569))) (node (node (lf 1433735) (lf 1116987273641803820) (lf 1433735) (lf 1433735)) (node (lf 4228341815) (lf 137998104821772) (lf 4228341815) (lf 4228341815)) (node (lf 65428391780391) (lf 5905891336) (lf 65428391780391) (lf 65428391780391)) (lf 981870486713761803)) (node (node (lf 48930482233365) (lf 7527172402059630149686) (lf 48930482233365) (lf 48930482233365)) (node (lf 40136939708425) (lf 134700509478938) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194349) (lf 909804096448970764) (lf 16175194349) (lf 16175194349)) (lf 954868683179196480)) (node (node (lf 1335331) (lf 8412616123096857378880) (lf 1335331) (lf 1335331)) (node (lf 16040845519) (lf 16844718118) (lf 16040845519) (lf 16040845519)) (node (lf 17249018081) (lf 104459510726688) (lf 17249018081) (lf 17249018081)) (lf 8855247886883911794712))) (node (node (node (lf 13221601413) (lf 8265123215508996046876) (lf 13221601413) (lf 13221601413)) (node (lf 3557179412) (lf 9150666047623862812768) (lf 3557179412) (lf 3557179412)) (node (lf 1126021967331868874) (lf 1130534361910591562) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195211)) (node (node (lf 12013707411) (lf 864790091615698996) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 137998105247756) (lf 5033730115) (lf 5033730115)) (node (lf 2040037) (lf 1071964470836232200) (lf 2040037) (lf 2040037)) (lf 1035922479140667403)) (node (node (lf 8043492070650799079562) (lf 8412697182392592056374) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 99740291179273090748661770) (lf 1130525562596212762) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 765693306419363860) (lf 2056439) (lf 2056439)) (lf 1035940071326973963)) (node (node (lf 10847144907794593103878) (lf 1035933474525855808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132505178579145) (lf 138000118186026) (lf 132505178579145) (lf 132505178579145)) (node (lf 3350935) (lf 114355115524132) (lf 3350935) (lf 3350935)) (lf 1035911484024504344))) (node (node (node (lf 1155211) (lf 9150395803058917769260) (lf 1155211) (lf 1155211)) (node (lf 12953510069) (lf 137999044263944) (lf 12953510069) (lf 12953510069)) (node (lf 53332689952801) (lf 909804095508938760) (lf 53332689952801) (lf 53332689952801)) (lf 83571943604235)) (node (node (lf 117108525670547) (lf 8486457135990288580660) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042086981) (lf 1130517865612050452) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 666609713886167052) (lf 15906676941) (lf 15906676941)) (lf 1080962874132037643)) (node (node (lf 10537353356) (lf 954868679756480570) (lf 10537353356) (lf 10537353356)) (node (lf 42336164282380) (lf 16844898336) (lf 42336164282380) (lf 42336164282380)) (node (lf 991351) (lf 882787996242837526) (lf 991351) (lf 991351)) (lf 1117015860944044043)) (node (node (lf 26941055131685) (lf 9150593976835685220424) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 134703328297008) (lf 14698586323) (lf 14698586323)) (node (lf 3293455) (lf 882798990151155754) (lf 3293455) (lf 3293455)) (lf 8855337958876459368472)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486276978811053899804) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243495) (lf 8855419056655101018196) (lf 4228243495) (lf 4228243495)) (node (lf 14899888278) (lf 134702925807678) (lf 14899888278) (lf 14899888278)) (node (lf 3309861) (lf 8781587032269226901566) (lf 3309861) (lf 3309861))) (node (node (lf 647199) (lf 9150539918246993887276) (lf 647199) (lf 647199)) (node (lf 32439015923739) (lf 16442392584) (lf 32439015923739) (lf 32439015923739)) (node (lf 1035953273856082082) (lf 114354578259976) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 981868290710913048)) (node (node (lf 12282175639) (lf 954863182198292534) (lf 12282175639) (lf 12282175639)) (node (lf 8412670170696942895236) (lf 1130514567211335702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131957436235982) (lf 76971719819276) (lf 131957436235982) (lf 131957436235982)) (lf 109960223064122)) (node (node (lf 53328528793629) (lf 1035951066443415610) (lf 53328528793629) (lf 53328528793629)) (node (lf 7449747535) (lf 16844898340) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 936833390257684506) (lf 2105581) (lf 2105581)) (lf 7822194189957278826520))) (node (node (node (lf 1089541) (lf 7379562406379015110684) (lf 1089541) (lf 1089541)) (node (lf 3959857203) (lf 8855464095949909688410) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601361141784) (lf 134704133701702) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326257) (lf 999913472794493008) (lf 3326257) (lf 3326257))) (node (node (lf 1695919) (lf 8043600170231632674868) (lf 1695919) (lf 1695919)) (node (lf 105565935550622) (lf 134699570036748) (lf 105565935550622) (lf 105565935550622)) (node (lf 135255904018658) (lf 114354578391048) (lf 135255904018658) (lf 135255904018658)) (lf 85771235967004)) (node (node (lf 10268885140) (lf 8855337975369133785142) (lf 10268885140) (lf 10268885140)) (node (lf 48933703852101) (lf 137999044444186) (lf 48933703852101) (lf 48933703852101)) (node (lf 17248952529) (lf 675621310113693716) (lf 17248952529) (lf 17248952529)) (lf 1026926274868150283)) (node (node (lf 2886000675) (lf 9150503900445091135552) (lf 2886000675) (lf 2886000675)) (node (lf 62128917192783) (lf 138001863180326) (lf 62128917192783) (lf 62128917192783)) (node (lf 17248821441) (lf 107758045659168) (lf 17248821441) (lf 17248821441)) (lf 7822239225953552613400))) (node (node (node (lf 188423) (lf 9150566931048665137180) (lf 188423) (lf 188423)) (node (lf 134152566751380) (lf 9150666049822886068324) (lf 134152566751380) (lf 134152566751380)) (node (lf 1826911) (lf 1130534362313244752) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 14161240211) (lf 7822320306140008218676) (lf 14161240211) (lf 14161240211)) (node (lf 5570650179) (lf 134700106809364) (lf 5570650179) (lf 5570650179)) (node (lf 1974473) (lf 111056580591624) (lf 1974473) (lf 1974473)) (lf 1080958476085461003)) (node (node (lf 1286173) (lf 9150566945342316298294) (lf 1286173) (lf 1286173)) (node (lf 8043708269824413548682) (lf 16844619808) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 693636810684973078) (lf 2056419) (lf 2056419)) (lf 1035944469373550603)) (node (node (lf 58827831877675) (lf 1116998268758081600) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085524113) (lf 138000118366250) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260681) (lf 107756837699622) (lf 3260681) (lf 3260681)) (lf 7379562404179991855128))) (node (node (node (lf 1155085) (lf 900814488306401324) (lf 1155085) (lf 1155085)) (node (lf 12953510041) (lf 16844619784) (lf 12953510041) (lf 12953510041)) (node (lf 53332220182560) (lf 81369766199304) (lf 53332220182560) (lf 53332220182560)) (lf 109960223064075)) (node (node (lf 117110136316053) (lf 981883681927544884) (lf 117110136316053) (lf 117110136316053)) (node (lf 97926681115941660810297348) (lf 1130534358286712852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999)) (lf 1116991672963498036)) (node (node (lf 2214846491) (lf 1116998268757737530) (lf 2214846491) (lf 2214846491)) (node (lf 114912724082829) (lf 138002668584992) (lf 114912724082829) (lf 114912724082829)) (node (lf 974903) (lf 999881586957139990) (lf 974903) (lf 974903)) (lf 1117018060974129252)) (node (node (lf 26391299309580) (lf 8855473093253559795784) (lf 26391299309580) (lf 26391299309580)) (node (lf 1728659) (lf 134703730999344) (lf 1728659) (lf 1728659)) (node (lf 3162391) (lf 104459510726704) (lf 3162391) (lf 3162391)) (lf 9150503878454858579992)))) (node (node (node (node (lf 1335429) (lf 810733701947621404) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 9150593983432754987092) (lf 16040452267) (lf 16040452267)) (node (lf 135254830104726) (lf 134703328313412) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260711) (lf 936856480001867844) (lf 3260711) (lf 3260711))) (node (node (lf 1187975) (lf 8855419034664868462636) (lf 1187975) (lf 1187975)) (node (lf 32438948806682) (lf 138004682096648) (lf 32438948806682) (lf 32438948806682)) (node (lf 6778798116) (lf 107756703219720) (lf 6778798116) (lf 6778798116)) (lf 83572212711448)) (node (node (lf 1253401) (lf 100062672142390) (lf 1253401) (lf 1253401)) (node (lf 12027628456416746422278) (lf 1103503964563554326) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1080995317645164718) (lf 7453250294686092181516) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 126452897726522)) (node (node (lf 53328528777241) (lf 1080990361923141690) (lf 53328528777241) (lf 53328528777241)) (node (lf 6375989319) (lf 138002668584996) (lf 6375989319) (lf 6375989319)) (node (lf 7986864191) (lf 4697931808) (lf 7986864191) (lf 7986864191)) (lf 9150359763266782461976))) (node (node (node (lf 4630585349) (lf 7822320292945868685340) (lf 4630585349) (lf 4630585349)) (node (lf 3959840787) (lf 9150621008329054142554) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 138003608223814) (lf 52232909840411) (lf 52232909840411)) (lf 3195205)) (node (node (lf 1204243) (lf 900818886352912436) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 1103489670241091596) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 936853181466918920) (lf 1892581) (lf 1892581)) (lf 810742494416699403)) (node (node (lf 50031738740763) (lf 9150503894947532996662) (lf 50031738740763) (lf 50031738740763)) (node (lf 396360752573235268) (lf 1130511268944838682) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 974899) (lf 693635709696950292) (lf 974899) (lf 974899)) (lf 1080969472745799744)) (node (node (lf 15235113123) (lf 9150539929242110165056) (lf 15235113123) (lf 15235113123)) (node (lf 62128917192777) (lf 134704133701670) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195139) (lf 5906153504) (lf 3195139) (lf 3195139)) (lf 8855256894083166552088))) (node (node (node (lf 1188963496369373188) (lf 1035913683316555804) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 65424633159703) (lf 1117024657037197418) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321435) (lf 1130534363252768862) (lf 15101321435) (lf 15101321435)) (lf 3318163)) (node (node (lf 29139004497941) (lf 900818888634728500) (lf 29139004497941) (lf 29139004497941)) (node (lf 15235326147) (lf 137998641790996) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 130849266401288) (lf 58830516477995) (lf 58830516477995)) (lf 98965375107124)) (node (node (lf 18143888187405) (lf 8855464076158700388406) (lf 18143888187405) (lf 18143888187405)) (node (lf 981897982089117834) (lf 138000118136864) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 999881586956828694) (lf 1859763) (lf 1859763)) (lf 119853881704455)) (node (node (lf 90068884532267570048622602) (lf 8043735289215570313288) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8855378520966094717072) (lf 134701583630378) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3195149) (lf 122052099489830) (lf 3195149) (lf 3195149)) (lf 8855301930079440338968))) (node (node (node (lf 9887797121270128132100) (lf 1116987273641410604) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16711606425) (lf 16442064904) (lf 16711606425) (lf 16711606425)) (node (lf 17181712606) (lf 82468069883912) (lf 17181712606) (lf 17181712606)) (lf 702645113813434392)) (node (node (lf 117110136283269) (lf 8486511179185817124916) (lf 117110136283269) (lf 117110136283269)) (node (lf 125908377182403) (lf 134700241027094) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929839) (lf 5682272791614206427148) (lf 62129856929839) (lf 62129856929839)) (lf 864791188308672523)) (node (node (lf 2080595991) (lf 109958276907066) (lf 2080595991) (lf 2080595991)) (node (lf 130306155323589) (lf 134706147213344) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 1071939182068957206) (lf 16577781943) (lf 16577781943)) (lf 1117019160485757030)) (node (node (lf 15839109290) (lf 9150666034429723279432) (lf 15839109290) (lf 15839109290)) (node (lf 48933972254741) (lf 16442392624) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 5906153520) (lf 3293463) (lf 3293463)) (lf 9150539907251877609496))))) (node (node (node (node (node (lf 286725) (lf 8855464059666025971736) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 9150566957436944203852) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1130511271360757822) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277083) (lf 882809985267433534) (lf 3277083) (lf 3277083))) (node (node (lf 112711552966797) (lf 9150449846254446313516) (lf 112711552966797) (lf 112711552966797)) (node (lf 1581209) (lf 138001863180296) (lf 1581209) (lf 1581209)) (node (lf 7181475939) (lf 882790193923571720) (lf 7181475939) (lf 7181475939)) (lf 83566776221707)) (node (node (lf 7822230220957885309060) (lf 9150611980239078457396) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 117111478853765) (lf 134700241125398) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960551) (lf 693631313126834188) (lf 7449960551) (lf 7449960551)) (lf 1080963975187660854)) (node (node (lf 6375858207) (lf 1117009263874179130) (lf 6375858207) (lf 6375858207)) (node (lf 1062963875027697804) (lf 16442064932) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121139288) (lf 999883785980084250) (lf 8121139288) (lf 8121139288)) (lf 136348770959466))) (node (node (node (lf 1204363) (lf 8043600157037493141532) (lf 1204363) (lf 1204363)) (node (lf 62126769446957) (lf 8855473099850629562452) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972287513) (lf 134703328460868) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244331) (lf 999906875724726340) (lf 3244331) (lf 3244331))) (node (node (lf 1433739) (lf 1035922479409578028) (lf 1433739) (lf 1433739)) (node (lf 4362592303) (lf 134699569905676) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 107756703236104) (lf 1892455) (lf 1892455)) (lf 864776894657298443)) (node (node (lf 48930482233367) (lf 8486367065097252634678) (lf 48930482233367) (lf 48930482233367)) (node (lf 1646665) (lf 137999044313114) (lf 1646665) (lf 1646665)) (node (lf 7584202800) (lf 882782498684698636) (lf 7584202800) (lf 7584202800)) (lf 136347495383051)) (node (node (lf 10625756967207516225564) (lf 7527172407557188288576) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16040730831) (lf 134701583253542) (lf 16040730831) (lf 16040730831)) (node (lf 7919616062) (lf 4698013728) (lf 7919616062) (lf 7919616062)) (lf 8043591147639215128600))) (node (node (node (lf 4630683653) (lf 8043735265026314502172) (lf 4630683653) (lf 4630683653)) (node (lf 819754100241744018) (lf 9150612004428334268512) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610245066907) (lf 134703731114058) (lf 122610245066907) (lf 122610245066907)) (lf 3293511)) (node (node (lf 1812127763) (lf 8043645206227906461748) (lf 1812127763) (lf 1812127763)) (node (lf 17181450430) (lf 1130514566540247052) (lf 17181450430) (lf 17181450430)) (node (lf 1892553) (lf 909834881834975240) (lf 1892553) (lf 1892553)) (lf 94561892663307)) (node (node (lf 120407194837147) (lf 8855392018564662329398) (lf 120407194837147) (lf 120407194837147)) (node (lf 58829979639883) (lf 1103496268250480666) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 81369766297620) (lf 2023669) (lf 2023669)) (lf 1035937872303685643)) (node (node (lf 10773348923200854310916) (lf 9150593972437638709312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 123709085573321) (lf 138003608223782) (lf 123709085573321) (lf 123709085573321)) (node (lf 3285391) (lf 1071961172301299748) (lf 3285391) (lf 3285391)) (lf 954846689523875864))) (node (node (node (lf 221195) (lf 8264952087519248678956) (lf 221195) (lf 221195)) (node (lf 12819292311) (lf 134700240912392) (lf 12819292311) (lf 12819292311)) (node (lf 1843297) (lf 765688905285599240) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 83418980732527781374738436) (lf 9150503893848021368884) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412161093) (lf 137998641971220) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177957) (lf 666609713080860684) (lf 16175177957) (lf 16175177957)) (lf 1035926879402246196)) (node (node (lf 17594132365324) (lf 9150666024534118629430) (lf 17594132365324) (lf 17594132365324)) (node (lf 43985633099844) (lf 134703328296992) (lf 43985633099844) (lf 43985633099844)) (node (lf 2007253) (lf 82469278056470) (lf 2007253) (lf 2007253)) (lf 1080987063388209163)) (node (node (lf 94569476931722) (lf 8412697192288196706376) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 1130534359763107882) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 7674701312056231444522) (lf 3211535) (lf 3211535)) (lf 8412616101106624823320)))) (node (node (node (node (lf 286739) (lf 9150666008041444212760) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 1117004865827848268) (lf 3154468903) (lf 3154468903)) (node (lf 134154714382484) (lf 1130514569895690302) (lf 134154714382484) (lf 134154714382484)) (node (lf 3178789) (lf 999903577189695550) (lf 3178789) (lf 3178789))) (node (node (lf 7527046286980976582794) (lf 9150503889449974857772) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1116998272919437464) (lf 138002265882632) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15369789603) (lf 2416181256) (lf 15369789603) (lf 15369789603)) (lf 900803497418096664)) (node (node (lf 10256632912558071889926) (lf 1080962874132480052) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8412670172896167502018) (lf 1130511268676403222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927727) (lf 765688905285763084) (lf 7449927727) (lf 7449927727)) (lf 1116992772475125814)) (node (node (lf 12819095703) (lf 1080983764853276730) (lf 12819095703) (lf 12819095703)) (node (lf 5436465227) (lf 134703328296996) (lf 5436465227) (lf 5436465227)) (node (lf 2105595) (lf 84667093352474) (lf 2105595) (lf 2105595)) (lf 7822122132363240767512))) (node (node (node (lf 1597587) (lf 981870486714007580) (lf 1597587) (lf 1597587)) (node (lf 1369155863667154988) (lf 9150666041026793046100) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 66526963769369) (lf 1130534361507938372) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244337) (lf 936859779073704010) (lf 3244337) (lf 3244337))) (node (node (lf 1695879) (lf 9150666019036560490540) (lf 1695879) (lf 1695879)) (node (lf 96111964126363120197550110) (lf 134699569954828) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 122052099227656) (lf 61029808136231) (lf 61029808136231)) (lf 981870490002604060)) (node (node (lf 48929945329673) (lf 7822320307239519846454) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933703852103) (lf 137999044362266) (lf 48933703852103) (lf 48933703852103)) (node (lf 17248952559) (lf 8781559983183671934988) (lf 17248952559) (lf 17248952559)) (lf 954868679756480523)) (node (node (lf 2617548835) (lf 900825485704495168) (lf 2617548835) (lf 2617548835)) (node (lf 1712209) (lf 134702925594662) (lf 1712209) (lf 1712209)) (node (lf 17249018049) (lf 999903577189629984) (lf 17249018049) (lf 17249018049)) (lf 9150395792063801491480))) (node (node (node (lf 13221666949) (lf 8486484144393913319452) (lf 13221666949) (lf 13221666949)) (node (lf 29140413874196) (lf 1035953265735155812) (lf 29140413874196) (lf 29140413874196)) (node (lf 1126021967331868826) (lf 134704133767248) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244363)) (node (node (lf 14161191059) (lf 8855301945472603127860) (lf 14161191059) (lf 14161191059)) (node (lf 5570601027) (lf 1130525561656688652) (lf 5570601027) (lf 5570601027)) (node (lf 1876169) (lf 111055641034760) (lf 1876169) (lf 1876169)) (lf 1035922481624170540)) (node (node (lf 981871590655615114) (lf 8486484158687564480566) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 99740291233317385788735498) (lf 1103512760925143066) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 8191120062033862934548) (lf 2023651) (lf 2023651)) (lf 112157300195339)) (node (node (lf 10847144912193109417990) (lf 8855473088855513284672) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 132506252353741) (lf 1103486373719425066) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178761) (lf 122052099637284) (lf 3178761) (lf 3178761)) (lf 83569997725720))) (node (node (node (lf 1269899) (lf 8855256905078282829868) (lf 1269899) (lf 1269899)) (node (lf 1499317) (lf 16441933832) (lf 1499317) (lf 1499317)) (node (lf 53332287299617) (lf 76971719622664) (lf 53332287299617) (lf 53332287299617)) (lf 94567060045835)) (node (node (lf 117110136283283) (lf 954862084163272756) (lf 117110136283283) (lf 117110136283283)) (node (lf 55531042021381) (lf 134700107235348) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676909) (lf 7010429357724455305228) (lf 15906676909) (lf 15906676909)) (lf 1116991671687872519)) (node (node (lf 86321998758028) (lf 981890277923356730) (lf 86321998758028) (lf 86321998758028)) (node (lf 43985633050636) (lf 134703730999328) (lf 43985633050636) (lf 43985633050636)) (node (lf 8121147495) (lf 8781532967083465801750) (lf 8121147495) (lf 8121147495)) (lf 1035953265466703883)) (node (node (lf 26941055131661) (lf 8486529204579442917448) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 138001863180336) (lf 14295916739) (lf 14295916739)) (node (lf 3326223) (lf 882798991359115306) (lf 3326223) (lf 3326223)) (lf 9150485864056349065240)))) (node (node (node (node (lf 1106053) (lf 9150359765465805717532) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 9150566961834990714964) (lf 7449468967) (lf 7449468967)) (node (lf 135254830104726) (lf 138001460691006) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162407) (lf 999903577189843006) (lf 3162407) (lf 3162407))) (node (node (lf 647215) (lf 8265123224305089069100) (lf 647215) (lf 647215)) (node (lf 34088820293674) (lf 16845045768) (lf 34088820293674) (lf 34088820293674)) (node (lf 1876069) (lf 5905842184) (lf 1876069) (lf 1876069)) (lf 1008889888475185176)) (node (node (lf 12282159251) (lf 981884780365168694) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172895966150788) (lf 1103496267982045206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436235950) (lf 765688905285812236) (lf 131957436235950) (lf 131957436235950)) (lf 119855827861562)) (node (node (lf 35736342749209) (lf 1117015860944044090) (lf 35736342749209) (lf 35736342749209)) (node (lf 5302214727) (lf 134703730999332) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 84668301492250) (lf 2007277) (lf 2007277)) (lf 8043555118842196099096))) (node (node (node (lf 872488965) (lf 8043645193033766928412) (lf 872488965) (lf 872488965)) (node (lf 3557187619) (lf 9150612001129799385178) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987383320) (lf 138002668585030) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244351) (lf 1071971067906162768) (lf 3244351) (lf 3244351))) (node (node (lf 7600842271574581133446) (lf 819754095341912116) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105565935485086) (lf 137998104920076) (lf 105565935485086) (lf 105565935485086)) (node (lf 16175128805) (lf 5905973256) (lf 16175128805) (lf 16175128805)) (lf 1116978478555529244)) (node (node (lf 1269787) (lf 9150485880549023481910) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 1103486372645683226) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731837136) (lf 6272568606372032331796) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1035933476472012864)) (node (node (lf 3422904355) (lf 8265096213702441074752) (lf 3422904355) (lf 3422904355)) (node (lf 53331750395977) (lf 16442245158) (lf 53331750395977) (lf 53331750395977)) (node (lf 1157561459784024256) (lf 1071964470836232224) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 8043600154838469885976))) (node (node (node (lf 319495) (lf 8412724189696705167388) (lf 319495) (lf 319495)) (node (lf 1499191) (lf 1080990361923174502) (lf 1499191) (lf 1499191)) (node (lf 6510338139) (lf 134705073340504) (lf 6510338139) (lf 6510338139)) (lf 3211609)) (node (node (lf 1220629) (lf 8265042163909842763828) (lf 1220629) (lf 1220629)) (node (lf 6644392003) (lf 134700106825748) (lf 6644392003) (lf 6644392003)) (node (lf 2040009) (lf 999910174259494920) (lf 2040009) (lf 2040009)) (lf 1116987274648551468)) (node (node (lf 18143888236565) (lf 8486511180285328752694) (lf 18143888236565) (lf 18143888236565)) (node (lf 927853687049044106) (lf 16441983008) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 765694402843901974) (lf 2056403) (lf 2056403)) (lf 1117009264881107028)) (node (node (lf 58827831861283) (lf 9150666030031676768320) (lf 58827831861283) (lf 58827831861283)) (node (lf 132506252353681) (lf 1130514568553513002) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293449) (lf 107758045659174) (lf 3293449) (lf 3293449)) (lf 8043645190834743672856))) (node (node (node (lf 42334217805837) (lf 981879282807029804) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711688375) (lf 16441982984) (lf 16711688375) (lf 16711688375)) (node (lf 141302345490641) (lf 82465519747080) (lf 141302345490641) (lf 141302345490641)) (lf 112159246352395)) (node (node (lf 99516339626117) (lf 8855419039062914973748) (lf 99516339626117) (lf 99516339626117)) (node (lf 117111478853827) (lf 1130488178931875862) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856929895) (lf 666609716570521612) (lf 62129856929895) (lf 62129856929895)) (lf 100059450884107)) (node (node (lf 2214846487) (lf 981894675969933370) (lf 2214846487) (lf 2214846487)) (node (lf 130305886871749) (lf 16442392608) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798647) (lf 936831191771381782) (lf 7986798647) (lf 7986798647)) (lf 1117018059967332363)) (node (node (lf 24741830492172) (lf 9150620998433449492552) (lf 24741830492172) (lf 24741830492172)) (node (lf 14698569875) (lf 138002265882672) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 107756837699632) (lf 3211543) (lf 3211543)) (lf 8043735262827291246616)))) (node (node (node (node (lf 1597573) (lf 9150395794262824747036) (lf 1597573) (lf 1597573)) (node (lf 16040583343) (lf 8486529211176512684116) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332425) (lf 138001863196740) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 107758045675588) (lf 3309863) (lf 3309863))) (node (node (lf 1302673) (lf 9150566939844758159404) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 1103463281961631756) (lf 1564735) (lf 1564735)) (node (lf 55531914428452) (lf 4697915400) (lf 55531914428452) (lf 55531914428452)) (lf 1116976279532273688)) (node (node (lf 18143619768341) (lf 1116992771199549494) (lf 18143619768341) (lf 18143619768341)) (node (lf 98531217785703672605851654) (lf 1130525562327777302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407076245678) (lf 8191120057635816423436) (lf 131407076245678) (lf 131407076245678)) (lf 7114014731)) (node (node (lf 53330676293661) (lf 1117019159478976570) (lf 53330676293661) (lf 53330676293661)) (node (lf 7449731143) (lf 16442392612) (lf 7449731143) (lf 7449731143)) (node (lf 7986733119) (lf 855777391849848864) (lf 7986733119) (lf 7986733119)) (lf 6715425574329711493144))) (node (node (node (lf 1409392645) (lf 8043681221830785957916) (lf 1409392645) (lf 1409392645)) (node (lf 12148170915) (lf 1080983764853407834) (lf 12148170915) (lf 12148170915)) (node (lf 50033349713947) (lf 134706147213382) (lf 50033349713947) (lf 50033349713947)) (lf 3227973)) (node (node (lf 1543675923) (lf 981883680853540916) (lf 1543675923) (lf 1543675923)) (node (lf 35738356162593) (lf 1130511268005314572) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712081639) (lf 104459510726664) (lf 16712081639) (lf 16712081639)) (lf 810742500255236140)) (node (node (lf 85231410240267290920763402) (lf 8043735279319965663286) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14027399365) (lf 134700509741082) (lf 14027399365) (lf 14027399365)) (node (lf 811091) (lf 7010456383720266088468) (lf 811091) (lf 811091)) (lf 1080969471201902603)) (node (node (lf 55528894275619) (lf 8265123235300205346880) (lf 55528894275619) (lf 55528894275619)) (node (lf 12396644407632502292552) (lf 138002668584998) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 3219847) (lf 114355115524128) (lf 3219847) (lf 3219847)) (lf 9150404799263056248856))) (node (node (node (lf 9740205143286557491204) (lf 9150620974244193681436) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 531458844581576742) (lf 134699569741832) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15101321423) (lf 666609712007053320) (lf 15101321423) (lf 15101321423)) (lf 3342687)) (node (node (lf 46731190542357) (lf 8855337974269622157364) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235375299) (lf 1103486372243030036) (lf 15235375299) (lf 15235375299)) (node (lf 60480320979018) (lf 1071978764487606280) (lf 60480320979018) (lf 60480320979018)) (lf 864790093561856052)) (node (node (lf 144131132739452940) (lf 9150611981338590085174) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 1679437) (lf 16442064928) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1071939182068498454) (lf 1728691) (lf 1728691)) (lf 119853881704459)) (node (node (lf 90068884532267569981440010) (lf 8265096218100487585864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8855446076609906966672) (lf 138000118513706) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3244301) (lf 114355115524134) (lf 3244301) (lf 3244301)) (lf 9150449835259330035736))) (node (node (node (lf 95118293082253) (lf 7379562415175108132908) (lf 95118293082253) (lf 95118293082253)) (node (lf 1581237) (lf 16844718088) (lf 1581237) (lf 1581237)) (node (lf 140752589668560) (lf 936831191234035720) (lf 140752589668560) (lf 140752589668560)) (lf 702645114081869848)) (node (node (lf 6641530511650192507012) (lf 1008905279691817012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 117111747322053) (lf 137998775910422) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584211047) (lf 675616915825278988) (lf 7584211047) (lf 7584211047)) (lf 864791193341919286)) (node (node (lf 4228112411) (lf 1080973869248479290) (lf 4228112411) (lf 4228112411)) (node (lf 114912724033677) (lf 138004682096672) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023607) (lf 765696601867157530) (lf 2023607) (lf 2023607)) (lf 1117019159478976523)) (node (node (lf 129753983303820) (lf 9150539935839179931724) (lf 129753983303820) (lf 129753983303820)) (node (lf 48384216547396) (lf 16845045808) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326231) (lf 122052099489840) (lf 3326231) (lf 3326231)) (lf 8855419023669752184856))))) (node (node (node (node (node (lf 548869) (lf 9150611964845915668504) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 9150593979034708475980) (lf 3288719399) (lf 3288719399)) (node (lf 134154714497220) (lf 134702925660222) (lf 134154714497220) (lf 134154714497220)) (node (lf 3178785) (lf 882809986475393086) (lf 3178785) (lf 3178785))) (node (node (lf 6346382602072256233604) (lf 7822320301741961707564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2040001) (lf 16442245128) (lf 2040001) (lf 2040001)) (node (lf 6778806339) (lf 84667093172232) (lf 6778806339) (lf 6778806339)) (lf 83572212318232)) (node (node (lf 1237015) (lf 1035926877456089140) (lf 1237015) (lf 1237015)) (node (lf 125908377247941) (lf 137998776008726) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960527) (lf 7453178237092054122508) (lf 7449960527) (lf 7449960527)) (lf 1116992771199516679)) (node (node (lf 10671579287) (lf 1026940568519524410) (lf 10671579287) (lf 10671579287)) (node (lf 1062962225558880396) (lf 16844718116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 991320) (lf 84667093270554) (lf 991320) (lf 991320)) (lf 1117024658043895920))) (node (node (node (lf 1335435) (lf 9150404801462079504412) (lf 1335435) (lf 1335435)) (node (lf 1369129474381430828) (lf 9150621005030519259220) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 66526426865689) (lf 138001863344196) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309867) (lf 1071964470836396100) (lf 3309867) (lf 3309867))) (node (node (lf 1695883) (lf 8855473077860397006892) (lf 1695883) (lf 1695883)) (node (lf 4362592287) (lf 137998104789004) (lf 4362592287) (lf 4362592287)) (node (lf 61029808365607) (lf 4697931784) (lf 61029808365607) (lf 61029808365607)) (lf 864776899690758172)) (node (node (lf 48929945346057) (lf 864791191127326774) (lf 48929945346057) (lf 48929945346057)) (node (lf 44535120453701) (lf 134700509462554) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129789599792) (lf 909804095509413900) (lf 62129789599792) (lf 62129789599792)) (lf 136348770959418)) (node (node (lf 10625756967207516225560) (lf 7822320312737077985344) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 14966972619) (lf 138000118136870) (lf 14966972619) (lf 14966972619)) (node (lf 7382745150) (lf 104458302767136) (lf 7382745150) (lf 7382745150)) (lf 8486313005409049673752))) (node (node (node (lf 4630814725) (lf 8412670146501176623132) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 9150621011627589025888) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 138002265997386) (lf 122610245001371) (lf 122610245001371)) (lf 3342663)) (node (node (lf 10134659219) (lf 8412580087702768582708) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 1103496267310956556) (lf 1597507) (lf 1597507)) (node (lf 16712081637) (lf 936856480001851400) (lf 16712081637) (lf 16712081637)) (lf 900814488306286599)) (node (node (lf 120407060603027) (lf 9150539923744552026166) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829979607107) (lf 1130517866014703642) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 909808493555646484) (lf 2007251) (lf 2007251)) (lf 1117002667811340360)) (node (node (lf 10773348927599370608644) (lf 8855464081656258527296) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 132506252353743) (lf 134706147213350) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293443) (lf 5906153508) (lf 3293443) (lf 3293443)) (lf 981868287690752024))) (node (node (node (lf 352267) (lf 8486313016404165951532) (lf 352267) (lf 352267)) (node (lf 16577454263) (lf 137998775795720) (lf 16577454263) (lf 16577454263)) (node (lf 53332690018385) (lf 882782497342062600) (lf 53332690018385) (lf 53332690018385)) (lf 3187075)) (node (node (lf 117108257235091) (lf 8043735278220454035508) (lf 117108257235091) (lf 117108257235091)) (node (lf 55530505183301) (lf 1103492969312894996) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177933) (lf 666609713215078412) (lf 16175177933) (lf 16175177933)) (lf 1035926877187244043)) (node (node (lf 86322065875085) (lf 900825483422728250) (lf 86322065875085) (lf 86322065875085)) (node (lf 360330306353922060) (lf 138001863180320) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 2007221) (lf 855766398478565398) (lf 2007221) (lf 2007221)) (lf 1117015860944044039)) (node (node (lf 95668988559498) (lf 9150566955237920948296) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107586579) (lf 134702925594672) (lf 6107586579) (lf 6107586579)) (node (lf 3244303) (lf 8191210146121038413866) (lf 3244303) (lf 3244303)) (lf 8486403077401597247512)))) (node (node (node (node (lf 548883) (lf 774704901707366428) (lf 548883) (lf 548883)) (node (lf 4228243499) (lf 9150666036628746534988) (lf 4228243499) (lf 4228243499)) (node (lf 16577716375) (lf 1103496270666399806) (lf 16577716375) (lf 16577716375)) (node (lf 3195173) (lf 936853182003937342) (lf 3195173) (lf 3195173))) (node (node (lf 7527046286980775231620) (lf 8265096202707324796972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638576115755) (lf 134704133701640) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007363) (lf 107756703186952) (lf 15504007363) (lf 15504007363)) (lf 918817895927611416)) (node (node (lf 10256632915856673923078) (lf 1116991671688314932) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 7822338331541218279556) (lf 134700241305622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 110620845065368920025317422) (lf 855760899175350284) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105557411708939)) (node (node (lf 14966579351) (lf 1117012562409111610) (lf 14966579351) (lf 14966579351)) (node (lf 5436465223) (lf 138001863180324) (lf 5436465223) (lf 5436465223)) (node (lf 2056429) (lf 882790194058133530) (lf 2056429) (lf 2056429)) (lf 9150287705672744402968))) (node (node (node (lf 1597603) (lf 1080949679992553500) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 9150593986731289870426) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 134703730999366) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260721) (lf 8781587038866296668234) (lf 3260721) (lf 3260721))) (node (node (lf 1433759) (lf 819754092120686644) (lf 1433759) (lf 1433759)) (node (lf 864796144030826654) (lf 137998104838156) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 531485236082262086) (lf 107756703318024) (lf 531485236082262086) (lf 531485236082262086)) (lf 1008892084880637963)) (node (node (lf 48930482233353) (lf 8265042165009354391606) (lf 48930482233353) (lf 48930482233353)) (node (lf 44535120453641) (lf 1130496975293464602) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194321) (lf 936825694213242892) (lf 16175194321) (lf 16175194321)) (lf 981890277923356683)) (node (node (lf 2885984291) (lf 9150485886046581620800) (lf 2885984291) (lf 2885984291)) (node (lf 53331750412361) (lf 138001460477990) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248952545) (lf 107756837699616) (lf 17248952545) (lf 17248952545)) (lf 819738698957897752))) (node (node (node (lf 1105927) (lf 981870487788011548) (lf 1105927) (lf 1105927)) (node (lf 3557064724) (lf 9150621013826612281444) (lf 3557064724) (lf 3557064724)) (node (lf 1126021967331803290) (lf 138002668650576) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178833)) (node (node (lf 10403111059) (lf 9150449850652492824628) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 1130534357749841932) (lf 5033746499) (lf 5033746499)) (node (lf 16712081609) (lf 114354578571272) (lf 16712081609) (lf 16712081609)) (lf 94565113888779)) (node (node (lf 981870491076804746) (lf 981884781439172662) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 113813212455107) (lf 1130534358689366042) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 909808493555744788) (lf 2023635) (lf 2023635)) (lf 1080976068271767563)) (node (node (lf 1400875) (lf 9150620994035402981440) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 1130507971483648042) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211529) (lf 104459510726694) (lf 3211529) (lf 3211529)) (lf 1080947480969297944))) (node (node (node (lf 1400971) (lf 9150404810258172526636) (lf 1400971) (lf 1400971)) (node (lf 16711606453) (lf 16844587016) (lf 16711606453) (lf 16711606453)) (node (lf 53332622901328) (lf 675621309442588680) (lf 53332622901328) (lf 53332622901328)) (lf 100064618266635)) (node (node (lf 117108525703317) (lf 9150539922645040398388) (lf 117108525703317) (lf 117108525703317)) (node (lf 97926090784102505085681668) (lf 1103503964429336596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906480301) (lf 666609715362562060) (lf 15906480301) (lf 15906480301)) (lf 1116991672695062580)) (node (node (lf 10537304204) (lf 1026926274868150330) (lf 10537304204) (lf 10537304204)) (node (lf 114912724082885) (lf 138002265882656) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 936831191234428950) (lf 8121147447) (lf 8121147447)) (lf 125351439925259)) (node (node (lf 24741897609229) (lf 9150611991234194735176) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 16442245168) (lf 1794259) (lf 1794259)) (node (lf 3195157) (lf 93464394514474) (lf 3195157) (lf 3195157)) (lf 7822338305145354944536)))) (node (node (node (node (lf 1138821) (lf 8043591149838238384156) (lf 1138821) (lf 1138821)) (node (lf 7449600047) (lf 8486511196778003169364) (lf 7449600047) (lf 7449600047)) (node (lf 16510501014) (lf 1130525565012131902) (lf 16510501014) (lf 16510501014)) (node (lf 3211559) (lf 1071961172301512766) (lf 3211559) (lf 3211559))) (node (node (lf 9961593105864873558022) (lf 8486484153190006341676) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 34088820293658) (lf 138003608223752) (lf 34088820293658) (lf 34088820293658)) (node (lf 55531981545509) (lf 130849265942536) (lf 55531981545509) (lf 55531981545509)) (lf 1035911486239457304)) (node (node (lf 12282224791) (lf 1008906378532044854) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172896167501956) (lf 1130517865746268182) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1080995317645164718) (lf 909804095509151756) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 119856096297018)) (node (node (lf 53330676293663) (lf 1117018059967332410) (lf 53330676293663) (lf 53330676293663)) (node (lf 6375989323) (lf 138002265882660) (lf 6375989323) (lf 6375989323)) (node (lf 140754267570412) (lf 8781587012478017601562) (lf 140754267570412) (lf 140754267570412)) (lf 8264916047727113371672))) (node (node (node (lf 1409359877) (lf 864776897476165660) (lf 1409359877) (lf 1409359877)) (node (lf 3557187603) (lf 1035947768177016922) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 16442392646) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 14026940557) (lf 9150404814656219037748) (lf 14026940557) (lf 14026940557)) (node (lf 864796144030826654) (lf 1103486371706159116) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711999717) (lf 882809985133166600) (lf 16711999717) (lf 16711999717)) (lf 1116978478823964700)) (node (node (lf 50029725442067) (lf 8043699250522946633782) (lf 50029725442067) (lf 50029725442067)) (node (lf 48933166948361) (lf 1130507970409906202) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 675621313871790100) (lf 974947) (lf 974947)) (lf 1035933474257109003)) (node (node (lf 6644129827) (lf 8486457142587358347328) (lf 6644129827) (lf 6644129827)) (node (lf 62127843418185) (lf 16844898342) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162371) (lf 111055641034784) (lf 3162371) (lf 3162371)) (lf 8412535036313332006936))) (node (node (node (lf 581639) (lf 8486529180390187106332) (lf 581639) (lf 581639)) (node (lf 34638307581975) (lf 1117019159479009382) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338127) (lf 134706147213400) (lf 6510338127) (lf 6510338127)) (lf 3227993)) (node (node (lf 29139004465171) (lf 8412616116499787612212) (lf 29139004465171) (lf 29139004465171)) (node (lf 13624713411) (lf 137998641709076) (lf 13624713411) (lf 13624713411)) (node (lf 1117024664420122824) (lf 114355115524104) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 1116987274916986924)) (node (node (lf 18143888236557) (lf 9150593966940080570422) (lf 18143888236557) (lf 18143888236557)) (node (lf 981897982156300426) (lf 16844636192) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 82468069965846) (lf 2056371) (lf 2056371)) (lf 1008926169741606923)) (node (node (lf 90067113590792198824411146) (lf 918844282260521032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8855446076609906966728) (lf 1103496269324222506) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3326217) (lf 114354578571302) (lf 3326217) (lf 3326217)) (lf 8412580072309605793816))) (node (node (node (lf 9887652997285959254020) (lf 1035922479140782124) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1499289) (lf 16844636168) (lf 1499289) (lf 1499289)) (node (lf 140752589668560) (lf 82465788182536) (lf 140752589668560) (lf 140752589668560)) (lf 131950455947275)) (node (node (lf 117108525670533) (lf 9150566944242804670516) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289283) (lf 134700240994326) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211051) (lf 8191020978444014092300) (lf 7584211051) (lf 7584211051)) (lf 100064886734902)) (node (node (lf 4228128799) (lf 1008916274136809530) (lf 4228128799) (lf 4228128799)) (node (lf 112713566560397) (lf 134705073340448) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 8781587010278994346006) (lf 2040055) (lf 2040055)) (lf 126450951569419)) (node (node (lf 130303739125901) (lf 1080973869248757832) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 134704133701680) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 107758045659184) (lf 3227927) (lf 3227927)) (lf 8265096191712208519192)))) (node (node (node (node (lf 1204359) (lf 819740897981153308) (lf 1204359) (lf 1204359)) (node (lf 130854635823274) (lf 8855464092651374805076) (lf 130854635823274) (lf 130854635823274)) (node (lf 66526963769429) (lf 1103492972534120516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 1071964470836248644) (lf 3326247) (lf 3326247))) (node (node (lf 1433745) (lf 8486511174787770613804) (lf 1433745) (lf 1433745)) (node (lf 35738356244535) (lf 1130484879725854732) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778552356) (lf 111055640756232) (lf 6778552356) (lf 6778552356)) (lf 819740903416971292)) (node (node (lf 13745439023113) (lf 7822284278442500816950) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736542807803314182) (lf 1103512760656707606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1974385) (lf 7453340366678639755276) (lf 1974385) (lf 1974385)) (lf 9329000506)) (node (node (lf 53330676293657) (lf 131948912394298) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449862223) (lf 134705073340452) (lf 7449862223) (lf 7449862223)) (node (lf 7449862207) (lf 93463186325536) (lf 7449862207) (lf 7449862207)) (lf 7084360455804573614104))) (node (node (node (lf 2483134469) (lf 8265042150715703230492) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 1117012562409242714) (lf 12148170899) (lf 12148170899)) (node (lf 51683154083914) (lf 138004682096710) (lf 51683154083914) (lf 51683154083914)) (lf 3162439)) (node (node (lf 1812111379) (lf 1008905279020417076) (lf 1812111379) (lf 1812111379)) (node (lf 4362584112) (lf 134699570216972) (lf 4362584112) (lf 4362584112)) (node (lf 16175128777) (lf 999903577189629960) (lf 16175128777) (lf 16175128777)) (lf 819749699241558060)) (node (node (lf 85232590831888008332066826) (lf 8265096208204882935862) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13960290500) (lf 137999044624410) (lf 13960290500) (lf 13960290500)) (node (lf 811059) (lf 765693303332274196) (lf 811059) (lf 811059)) (lf 1116998269764829248)) (node (node (lf 55528894341157) (lf 981890278997311552) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396716465226540220488) (lf 16442392614) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 3227907) (lf 122052099637280) (lf 3227907) (lf 3227907)) (lf 864774695634288664))) (node (node (node (lf 1188989884648439812) (lf 1116978477548781596) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 531458844581576726) (lf 137998104625160) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15101321375) (lf 675616911396012040) (lf 15101321375) (lf 15101321375)) (lf 3211631)) (node (node (lf 46732801155093) (lf 9150485879449511854132) (lf 46732801155093) (lf 46732801155093)) (node (lf 1613893) (lf 1130507970007253012) (lf 1613893) (lf 1613893)) (node (lf 60480320978986) (lf 5534689831825006821388) (lf 60480320978986) (lf 60480320978986)) (lf 864790088797028363)) (node (node (lf 17594132414484) (lf 9150620988537844842550) (lf 17594132414484) (lf 17594132414484)) (node (lf 44535388921925) (lf 16844718112) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 82469277958166) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119856096428122)) (node (node (lf 783720904639398026) (lf 8412670170690432434248) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8855446076609906933904) (lf 1103503965905731626) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260685) (lf 1071971067906097190) (lf 3260685) (lf 3260685)) (lf 7527172385566955733016))) (node (node (node (lf 112711552868493) (lf 8043645201829859950636) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482905) (lf 134702925594632) (lf 1482905) (lf 1482905)) (node (lf 17181712592) (lf 82469277843464) (lf 17181712592) (lf 17181712592)) (lf 774702707851493400)) (node (node (lf 7822122132367603810436) (lf 8855446060660679245876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 125907840344261) (lf 134700241043478) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856897071) (lf 693631310576697356) (lf 62129856897071) (lf 62129856897071)) (lf 900819990092513334)) (node (node (lf 6375596059) (lf 1117002666804314170) (lf 6375596059) (lf 6375596059)) (node (lf 130306155323533) (lf 16441983012) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 84665616826394) (lf 2039929) (lf 2039929)) (lf 131948912394251)) (node (node (lf 129753983303820) (lf 8265123241897275113548) (lf 129753983303820) (lf 129753983303820)) (node (lf 48384216547348) (lf 138003608223792) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162395) (lf 114355115524144) (lf 3162395) (lf 3162395)) (lf 9150566928849641881624))))) (node (node (node (node (node (lf 155659) (lf 9150620972045170425880) (lf 155659) (lf 155659)) (node (lf 4228259887) (lf 8855464088253328293964) (lf 4228259887) (lf 4228259887)) (node (lf 134154714497172) (lf 138001460543550) (lf 134154714497172) (lf 134154714497172)) (node (lf 3244321) (lf 936853181466984510) (lf 3244321) (lf 3244321))) (node (node (lf 7526974222789667537028) (lf 8486403088396713525292) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711688345) (lf 16844898312) (lf 16711688345) (lf 16711688345)) (node (lf 7181492323) (lf 84668301131784) (lf 7181492323) (lf 7181492323)) (lf 864774700399067160)) (node (node (lf 84022336846697872777953286) (lf 8855473082258443518004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747289221) (lf 1103486372377247766) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960495) (lf 8191048000041778364428) (lf 7449960495) (lf 7449960495)) (lf 1116992772206690358)) (node (node (lf 12819095707) (lf 1035947767908483130) (lf 12819095707) (lf 12819095707)) (node (lf 1062963875027648652) (lf 134702925594660) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2105593) (lf 7674611231267590848538) (lf 2105593) (lf 2105593)) (lf 1117024657037197323))) (node (node (node (lf 1597579) (lf 864776894657544220) (lf 1597579) (lf 1597579)) (node (lf 1369155862660497452) (lf 1080980466318524500) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 66526963769417) (lf 1130525565414785092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 114355115524166) (lf 3178801) (lf 3178801))) (node (node (lf 1302663) (lf 9150620983040286703660) (lf 1302663) (lf 1302663)) (node (lf 34638576148527) (lf 134699569938444) (lf 34638576148527) (lf 34638576148527)) (node (lf 65428391780423) (lf 114354578309128) (lf 65428391780423) (lf 65428391780423)) (lf 954848888546885643)) (node (node (lf 18143619751945) (lf 9150449851752004452406) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933166964805) (lf 137999044345882) (lf 48933166964805) (lf 48933166964805)) (node (lf 7583957040) (lf 76971720097804) (lf 7583957040) (lf 7583957040)) (lf 900825487650652224)) (node (node (lf 10625756967207516209176) (lf 8265042170506912530496) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16040714443) (lf 16442064934) (lf 16040714443) (lf 16040714443)) (node (lf 17249018097) (lf 936853181466918944) (lf 17249018097) (lf 17249018097)) (lf 810731502924365848))) (node (node (node (lf 10000375941) (lf 9150539909450900865052) (lf 10000375941) (lf 10000375941)) (node (lf 3557179428) (lf 1117015860944126048) (lf 3557179428) (lf 3557179428)) (node (lf 120410684874907) (lf 1130525565817438282) (lf 120410684874907) (lf 120410684874907)) (lf 3162443)) (node (node (lf 10403094675) (lf 8486367063997741006900) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 134699570364428) (lf 4765294659) (lf 4765294659)) (node (lf 1974501) (lf 107758045659144) (lf 1974501) (lf 1974501)) (lf 954857688331354156)) (node (node (lf 711654513434574986) (lf 8265123229802647207990) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 99739700883462732043010058) (lf 137999044771866) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 7453250299084138692628) (lf 2007219) (lf 2007219)) (lf 1026932871938015243)) (node (node (lf 10846928735012479320070) (lf 9150611986836148224064) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123709085556937) (lf 138004682096678) (lf 123709085556937) (lf 123709085556937)) (node (lf 3318163) (lf 111056580591652) (lf 3318163) (lf 3318163)) (lf 1026904284635545624))) (node (node (node (lf 614411) (lf 810742498040643628) (lf 614411) (lf 614411)) (node (lf 1107989974220161174) (lf 134700509380616) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690018337) (lf 76970511663112) (lf 53332690018337) (lf 53332690018337)) (lf 3219847)) (node (node (lf 99516339626131) (lf 8265096207105371308084) (lf 99516339626131) (lf 99516339626131)) (node (lf 55531042054213) (lf 1103496267847827476) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177901) (lf 6272559594774731063308) (lf 16175177901) (lf 16175177901)) (lf 98963160465419)) (node (node (lf 10537353364) (lf 918839882200645690) (lf 10537353364) (lf 10537353364)) (node (lf 43985633099788) (lf 16442245152) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023543) (lf 882787995034877974) (lf 2023543) (lf 2023543)) (lf 1117015861950873696)) (node (node (lf 1417261) (lf 8412724213885960978504) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 138001460478000) (lf 1745107) (lf 1745107)) (node (lf 3260687) (lf 8781505956480817807402) (lf 3260687) (lf 3260687)) (lf 900803495471939608)))) (node (node (node (node (lf 548899) (lf 7379472334386467536924) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 981901274113589332) (lf 7449468971) (lf 7449468971)) (node (lf 16510599378) (lf 1130517868430622782) (lf 16510599378) (lf 16510599378)) (node (lf 3227941) (lf 8191291221909447508030) (lf 3227941) (lf 3227941))) (node (node (lf 385055) (lf 8486457131592242069548) (lf 385055) (lf 385055)) (node (lf 34638576050203) (lf 138002668584968) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 4697882632) (lf 15504007331) (lf 15504007331)) (lf 954846692946640920)) (node (node (lf 10256632915856606773254) (lf 9150666023434607001652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412634141899923931268) (lf 137998776188950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192058031) (lf 76970511826956) (lf 132507192058031) (lf 132507192058031)) (lf 105562444922938)) (node (node (lf 14966841503) (lf 1026943867054456890) (lf 14966841503) (lf 14966841503)) (node (lf 6376005711) (lf 16442245156) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 909811792090808346) (lf 2105589) (lf 2105589)) (lf 7379472332187444281368))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548388380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 1026940568922259546) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210304249880) (lf 138002265882694) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309873) (lf 999910174259609674) (lf 3309873) (lf 3309873))) (node (node (lf 1695903) (lf 7084369478396991160372) (lf 1695903) (lf 1695903)) (node (lf 105565935550638) (lf 1130496974353940492) (lf 105565935550638) (lf 105565935550638)) (node (lf 531485236082262054) (lf 4698013704) (lf 531485236082262054) (lf 531485236082262054)) (lf 1026906486007955484)) (node (node (lf 10268893333) (lf 8412616117599299239990) (lf 10268893333) (lf 10268893333)) (node (lf 48933166964745) (lf 134700509560858) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177937) (lf 999876089399148556) (lf 16175177937) (lf 16175177937)) (lf 1008911876090232843)) (node (node (lf 3422855203) (lf 8855355995265201438784) (lf 3422855203) (lf 3422855203)) (node (lf 62127843434569) (lf 134703328296998) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248952513) (lf 936856480001851424) (lf 17248952513) (lf 17248952513)) (lf 7084369463003828371480))) (node (node (node (lf 73735) (lf 8855419025868775440412) (lf 73735) (lf 73735)) (node (lf 12148170901) (lf 1117018059967381604) (lf 12148170901) (lf 12148170901)) (node (lf 1126020317460381850) (lf 1130525566220091472) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244369)) (node (node (lf 12013756563) (lf 7527172400960118521908) (lf 12013756563) (lf 12013756563)) (node (lf 5570617411) (lf 134700106776596) (lf 5570617411) (lf 5570617411)) (node (lf 2040049) (lf 5906153480) (lf 2040049) (lf 2040049)) (lf 94567328989228)) (node (node (lf 981871590588432522) (lf 8855419040162426601526) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 981897982156300482) (lf 16441966624) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023603) (lf 855765298966937620) (lf 2023603) (lf 2023603)) (lf 1008922873824018516)) (node (node (lf 32438747504683) (lf 1080969471202246720) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353737) (lf 1130511270018580522) (lf 132506252353737) (lf 132506252353737)) (node (lf 3227913) (lf 1071961172301299750) (lf 3227913) (lf 3227913)) (lf 1116976278525132824))) (node (node (node (lf 1663115) (lf 864785690750566444) (lf 1663115) (lf 1663115)) (node (lf 1581239) (lf 16441966600) (lf 1581239) (lf 1581239)) (node (lf 53332622835744) (lf 81366008102920) (lf 53332622835744) (lf 53332622835744)) (lf 105562176487435)) (node (node (lf 117108257235077) (lf 8486484157588052852788) (lf 117108257235077) (lf 117108257235077)) (node (lf 97926681079912863791333380) (lf 1103512760522489876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080994217999302828) (lf 7453151215494289850380) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1116991671687872523)) (node (node (lf 1302559) (lf 105560230330426) (lf 1302559) (lf 1302559)) (node (lf 130306155323595) (lf 134704133701664) (lf 130306155323595) (lf 130306155323595)) (node (lf 974951) (lf 82469278236694) (lf 974951) (lf 974951)) (lf 1080989262411497483)) (node (node (lf 26941055082509) (lf 1035937872572366920) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 16844898352) (lf 1728707) (lf 1728707)) (node (lf 3227925) (lf 909831583300042800) (lf 3227925) (lf 3227925)) (lf 8412634115505134338072)))) (node (node (node (node (lf 1204357) (lf 8486313007608072929308) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 8855446078252865290324) (lf 12819226795) (lf 12819226795)) (node (lf 16510599318) (lf 1130534361105285182) (lf 16510599318) (lf 16510599318)) (node (lf 3227943) (lf 909834881834991684) (lf 3227943) (lf 3227943))) (node (node (lf 1187979) (lf 981879283881033772) (lf 1187979) (lf 1187979)) (node (lf 34088820228122) (lf 134706147213320) (lf 34088820228122) (lf 34088820228122)) (node (lf 6778798148) (lf 93461307228168) (lf 6778798148) (lf 6778798148)) (lf 1035911484024225803)) (node (node (lf 6715326495144419672198) (lf 1026920777309962294) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 56630151028807) (lf 134700241453078) (lf 56630151028807) (lf 56630151028807)) (node (lf 131957436039342) (lf 7010528436916257636364) (lf 131957436039342) (lf 131957436039342)) (lf 125351036928011)) (node (node (lf 35736342732825) (lf 126450951569466) (lf 35736342732825) (lf 35736342732825)) (node (lf 7449731147) (lf 134704133701668) (lf 7449731147) (lf 7449731147)) (node (lf 7986864223) (lf 4697915424) (lf 7986864223) (lf 7986864223)) (lf 8486276976612030644248))) (node (node (node (lf 2483101701) (lf 9150449837458353291292) (lf 2483101701) (lf 2483101701)) (node (lf 3959873587) (lf 8855473103149164445786) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905995) (lf 16845045830) (lf 52232909905995) (lf 52232909905995)) (lf 3178821)) (node (node (lf 13959831692) (lf 864790088797077556) (lf 13959831692) (lf 13959831692)) (node (lf 105015575691422) (lf 1130507969470382092) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504023753) (lf 104458302767112) (lf 15504023753) (lf 15504023753)) (lf 810742499986800684)) (node (node (lf 50031738724379) (lf 8855355989767643299894) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933703852041) (lf 1103489671180615706) (lf 48933703852041) (lf 48933703852041)) (node (lf 974931) (lf 6272586620770541846548) (lf 974931) (lf 974931)) (lf 105560230330379)) (node (node (lf 12013887651) (lf 8855392024062220468288) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192781) (lf 138002265882662) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 114354578571296) (lf 3187075) (lf 3187075)) (lf 8486322012608304431128))) (node (node (node (lf 1237127) (lf 9150611967044938924060) (lf 1237127) (lf 1237127)) (node (lf 65425170161703) (lf 9150666050922397696102) (lf 65425170161703) (lf 65425170161703)) (node (lf 12913153249393756454942) (lf 138004682096728) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277145)) (node (node (lf 46732801122323) (lf 8486403092794760036404) (lf 46732801122323) (lf 46732801122323)) (node (lf 14161584323) (lf 134700106907668) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 1071971067906097160) (lf 61030076604459) (lf 61030076604459)) (lf 98959939239947)) (node (node (lf 15944730714125) (lf 8486529194683838267446) (lf 15944730714125) (lf 15944730714125)) (node (lf 981896882577490058) (lf 134701583253536) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 82469277925398) (lf 1859795) (lf 1859795)) (lf 1035947767908483083)) (node (node (lf 90068884478223274941366282) (lf 9150503904843137646664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8265082710607389065360) (lf 1130517867088445482) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178765) (lf 5906153510) (lf 3178765) (lf 3178765)) (lf 8486367048604578218008))) (node (node (node (lf 9887797112474035109892) (lf 94565114003500) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 2039991) (lf 138000118136840) (lf 2039991) (lf 2039991)) (node (lf 15101313232) (lf 882787994900283400) (lf 15101313232) (lf 15101313232)) (lf 136348502523915)) (node (node (lf 117110136348821) (lf 8412724202890844700724) (lf 117110136348821) (lf 117110136348821)) (node (lf 125907840311491) (lf 137998775877654) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929871) (lf 8781316788803793485836) (lf 62129856929871) (lf 62129856929871)) (lf 864791193073483830)) (node (node (lf 6375612447) (lf 1026930672914726970) (lf 6375612447) (lf 6375612447)) (node (lf 130305886871693) (lf 138003608223776) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023655) (lf 999881586957287446) (lf 2023655) (lf 2023655)) (lf 1080990361923141643)) (node (node (lf 11611226252) (lf 1117002666804592712) (lf 11611226252) (lf 11611226252)) (node (lf 46734814781461) (lf 138002668585008) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277079) (lf 114354578571312) (lf 3277079) (lf 3277079)) (lf 8412670144302153367576)))) (node (node (node (node (lf 1335431) (lf 7084369465202851627036) (lf 1335431) (lf 1335431)) (node (lf 35737416622125) (lf 9150611997831264501844) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332377) (lf 1103496271069052996) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162411) (lf 909834882774548548) (lf 3162411) (lf 3162411))) (node (node (lf 1695889) (lf 9150593961442522431532) (lf 1695889) (lf 1695889)) (node (lf 4362592315) (lf 1103466580496564236) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 5905874952) (lf 15906676933) (lf 15906676933)) (lf 85765799510027)) (node (node (lf 48929945346069) (lf 8043645207327418089526) (lf 48929945346069) (lf 48929945346069)) (node (lf 12027736546106405347334) (lf 1130534358420930582) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129856716849) (lf 855760900920426508) (lf 62129856716849) (lf 62129856716849)) (lf 131948912001035)) (node (node (lf 10625612834976808796184) (lf 136347495776314) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 14027448523) (lf 134706147213348) (lf 14027448523) (lf 14027448523)) (node (lf 7919747166) (lf 93464394285088) (lf 7919747166) (lf 7919747166)) (lf 7379508360984463310872))) (node (node (node (lf 4630618117) (lf 9150485866255372320796) (lf 4630618117) (lf 4630618117)) (node (lf 12282388643) (lf 9150666044325327929434) (lf 12282388643) (lf 12282388643)) (node (lf 51683154018330) (lf 1103496271471706186) (lf 51683154018330) (lf 51683154018330)) (lf 3211591)) (node (node (lf 3422724115) (lf 1116991671687921716) (lf 3422724115) (lf 3422724115)) (node (lf 4362584096) (lf 137998105100300) (lf 4362584096) (lf 4362584096)) (node (lf 1974503) (lf 1071961172301299720) (lf 1974503) (lf 1974503)) (lf 819749693805658123)) (node (node (lf 85232590957989897477251082) (lf 8412670160794827784246) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1663051) (lf 1103492969715548186) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 855765297221861396) (lf 679987) (lf 679987)) (lf 954873081225707592)) (node (node (lf 10773132750418740527108) (lf 8855419045659984740416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12396716473473078771788) (lf 16845045798) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 3252619) (lf 130849266401312) (lf 3252619) (lf 3252619)) (lf 900803493190123544))) (node (node (node (lf 1188989885655097350) (lf 9150666010240467468316) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 531454995955236886) (lf 134700106678280) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14967070879) (lf 76967961526280) (lf 14967070879) (lf 14967070879)) (lf 3244399)) (node (node (lf 46732801187861) (lf 8265060178308352278580) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734143692867) (lf 1103489670777962516) (lf 46734143692867) (lf 46734143692867)) (node (lf 60480320782378) (lf 5682263784414951669772) (lf 60480320782378) (lf 60480320782378)) (lf 900818890580885556)) (node (node (lf 17594132414476) (lf 1080963973644107830) (lf 17594132414476) (lf 17594132414476)) (node (lf 44535388921869) (lf 134702925594656) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 82469277974550) (lf 2040053) (lf 2040053)) (lf 1035951066443415563)) (node (node (lf 783720904639398026) (lf 8855392028460266979400) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8855446076609772716176) (lf 1130525563669954602) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3293453) (lf 122052099637286) (lf 3293453) (lf 3293453)) (lf 7822320290746845429784))) (node (node (node (lf 95118293049477) (lf 864785693569187884) (lf 95118293049477) (lf 95118293049477)) (node (lf 2039989) (lf 138001460477960) (lf 2039989) (lf 2039989)) (node (lf 1859683) (lf 999881586956746760) (lf 1859683) (lf 1859683)) (lf 774702701744422923)) (node (node (lf 7822230220957885309074) (lf 9150593965840568942644) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 112713432342661) (lf 137998775926806) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584211023) (lf 6272586616372495335436) (lf 7584211023) (lf 7584211023)) (lf 981884783653765174)) (node (node (lf 4228112407) (lf 1117004865827602490) (lf 4228112407) (lf 4228112407)) (node (lf 130305886822541) (lf 16844636196) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121139288) (lf 855768595756744730) (lf 8121139288) (lf 8121139288)) (lf 136348502524010)) (node (node (lf 15839109260) (lf 8412697194487219961932) (lf 15839109260) (lf 15839109260)) (node (lf 46734747664404) (lf 138004682096688) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195163) (lf 122052099637296) (lf 3195163) (lf 3195163)) (lf 9150593950447406153752))))))
set_option maxRecDepth 524288 in
private def p24177 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe6c53b85c780663b0402e81c90b96003c2db863d06350f260c58ad91dee025c73b8ebf064615242a884b100fa042c10485891dce171c037839f06aa0f2477c81eb114b228c27a88a49df33b8c5568abf14ba3b541cd8ec09def0c8c2a485510962062c56c810b00fa3bc475f8ef31dce171c74ec39f1d39171e10485c71da70e5c1cd8c2e8b8f3b8c2c485c7176a2cf46178ed509ae185c4cb8a350b7e04e474f45c79dee3b5430d8ec10b8e2a2c3218ed29def16245958bb709ae0b344cb8a35063604e477ac6450b9302542e485ea9d83184c30d85b70b8e172c3218ec09de73bc40348ee30a921544258818b15b201f40858209174a2f4453b839b1de602d477a80b11d3a2f4c166831b0c7a190c2db85c70b96186c02e800303913bd60c58ad9165a3afc02b82b70166094c1d081cb17be185c0be8ea09de716342c585331ddd3bc60c582171d453bbe10485891d7e2cb45e88bd714ee0e6c28f8a37133204e4776c0950bc217942db85bf0b961904760cec100b93bae33186409dc3062c56c82b3056e0ae412982290c4e16dc2f08613012a072c7704ee98c3619643214ee79dc615242a884b10b1a162c2998ede9dcb294c4cc81d1044d3b8e029805517693b7e03282090b123b7c1c8851f14a628dc4cc81d1044e189c2db85e10c26025476a8ee182722caa76fcbbb18663b541cd861b0b8e190c18f4edd83923b6e0d481e49db3154c2a4840e9dab06c40e44ed3859a0c6a743c4ab1d0d3a7603485891d393b460e889989d0f0b34190410b80fa3af45d48213021605bc0c581871662018c768410b821601a45d4807d1daa3b645e481b10426014c7698ebd0426014c30b85bf0bca3a1c04a4ed9842e3a3276bc4ab06353b56031806516622f247348217005207922e1c053038e3a240d48bc9042e0792085c07d1d7a2ea41098053012e2acc73b80611792042c76a85c3012a0adc0518e8796ba05c40b98b311d0e2c1276ac1b10426014c2f285bf0c2e3b4e0e484ab17dd042e5d480971cee2f240d88ab300fa3af4109805304a6071c30b85bf0bca042c2e1c06102de0252085cba9012e39dc5e481b10426014c12981c70c32170c2fb86170b7e179455980611d7a042c04a4ebd87362fba085c10b15b22cc40b88b5c95b301ac743410b82de094c5d48053160a3af473480b9018e2b64085811f17f51b2e36785030d953b465ae8b8514f639fc5824ecf873630e2766c0590002041a765c0751d930894763c5d90c53199c3144ec59d8a02524e7c6630be9272e4e7850313953b162fa8ec38cc61792317c5c70c5d3b06002831a9d7f018c0328b2c9d7b2cc40bc8b049d772cb40bc8b009d1f19942f84e7f80a200dc0908e7d80b239be04a8e7f0b95180e3308602971b2e345388329172101f67478bff17422f1c0d58e7d00d239bc0f3858d03f2085c0f280291d4a2d340318eb9042e39f403481e5003e01f41c48e730166063c62c4eb9840a014c04a8e850bca0ae42df82af0c2e094c0e34e939d26184a75bc179020d3ad61128e59038d3ace33286129d1b0adc13782b29cfb39bc04bc58d03fd01f6737858d03fe39bc04d809d05662ffc15c809f012e079c2c4807d016a0d546288b7b15323124746804f00ce2f1c1028e7c9d63199431e4eaf812a39fc3024ead8b123aae035814a9cdf2ffc73b8be31cde07a45d04ea9812a1794753c5bf0bea0422752c1871cd13a5e08380590be23a4e33285ca9d23199c2f64e6f9cee39bc5f14e7780da3a42737ce93057239bc74b8e8f00ca3a8c04e80a3016208045e38bff00a639da751c263056d3a862df8e9f8bca025274ec37106a93a4e7498e6f9d2e3a3c58f8e9f0566085c5f18e9d0172030c7374e9f963e014474b8e8f05723a7c04e80a30162080410b8bff17c6019473b4e9f9d2e3a7a72bc06f1cad3a7e13782b69cef39dc5bd4e9d80a20abc15982530402043c5e385f90362071c74dc5c70c353a6624184da9d2f154c2a4818f0316106274ac61b012a171c2f44e9384c60aba743c5891d0d3a4610b81e09d1f2dec746c16f0b1205c40b98b4d163e3a2e0358e869d1306c40e34e87819a053a742c2251d070254740c6271cff19942f04e7d844a189c2db85e1012a0e3461e4e778b120894313862d0b6e170c2f08609012a39cc62c846108c6068c0a88e7702962d3209ec13d0bfe39ee2dd8e798bc6025273bc15102a605545788acd1ceb011c0424e73873230f2738c5690b4139be7348b4c9cdb15bc2d04e6b87560e02734c5891ccf01ac0a742b18aa6152420a42af856202b41574e65884e15fa17dc56305f61012731c56b0afd398609b815c9cbf15a42d14e5d8ae2168a294c19d057d0f962b183e701da101a1efc5290b29077610b81dc859710f424b84990a6e0b2c02284af03560f8c1f282ed002218dc33285b487ab0f5404f83de9cb715c4150825a9cb3184c33286269caf0e941ac4e55875202ca1dfc38b077d394e1d083dc9ca30eec727c63d1c9b19943264417882e15342084e4b88e61652724ca8b08722a52723c5b10b29390e03782d51c8539161d084609c870db41cf83508b0710ac2c14e418aa615142ca4e3f868210f271ec4ed0b290f461a0844087870f0c1e880b29c7715a42c044f981a2052227bc4f709f2025271cc2230a4d38de11b829d052538d61da83b91409) (ReplayFast.packedGroup 6 0x162538c06d042e07840f281e703523ae2525c58906aa16fc1ad89cb806601da32fc0531d12197c0e5481187923a22365c6630c2d17d630385c78cc6173a2dbc0531021129e26b8bb684b304840cf419180a217d2085c2590d962edc03e810b032216dc5d28065176a0e6c57f8209094e2d522dbc06f0b12085c0f2802d06b202bc746425980a61b2c0c8807d021608242c6858b0aa2152425889cb0b6e2e545c88a71073612ac2e385331732147c19689f11d82134c0e58a5704b216022e3ca711722014c2c48e9d1c862aa45c685c68b6f01f408586cb00a608240d585b7151607647698c2f03923b042ddc32f188916de03e810b03221b2c4e585bb0a06042c0d585490aa212c4029807d0412072430985b70b96292c543803700b2049461b4a8f85aa0e1a525c07d0736184c2db86270bae01bc0858589154a2a3c74e839f1c8629741aa8a8300c207bc01f8a4a951f01f408582090b1a162c2998a8f0a3e089c77281e71cee29da552c6130b6e175c2e580371d820164196832902422dc403785891d3a0e7c7218abb06aa01840f78a4b86b601e24e5c053041216245888afb14ca2c3c0d5839b09560724760832d06522c547218b0a8b77042c36589cb032216ec03e8aa514962f4c5db806d042e07840f282b303ce06a40b7818f030e311c5a0839d00c63ae2525c051055e094c03e82090b1215442a4806f0962292c058821706b22e945e8802b073612ac752877503963aec74a4a4b8aa6152452582b2954b16245888b0100de085c0f282b3005a02bc1ac49cb8d9606442c485bb13962c44580806f1701272e2dd86cb0322042c03e8589139601bc5528ba51703085c0f2802d06b209bc5a8c0af056d2a962c4806f00a208241378aa50162085c1ac8bd116b200ac162839b095605cc75283210c823afc7504aa58aa6152415b8a4b831e10624e5cbd3176e01b410b81e103ca079c01481a916da3a94137817316820adc031818f1d720e7462345bf8b1201bc1aa8abf06e230ca2ddc065032201f408582090b762bfc5aa84a707362ed22ddc10b00ca064403e82090b7607a457d8b5102e62e441cd85be914b38ec4e846cb80fa292c26b88a50d960e5c033810b041216fc0b985bb03d22d424e4c9c909f6272a2ddc1b100a616ea32ec28304ea0aba2dfc053041202542f085e50b6e16fc31386171daa19747444a4b914a01f41cb8067021608245258e7716b229dc0b98e7f170117d604a85e50b7e17d40874a5389f6089a525c58d03f2025c03481e7114a1b2c03e839700ce042c10b81e5005206a47528eb902e605e459148a58d9601f41cb80670322042c4528b0100da085c0f081e503ce00a40d48af71d4a2bcc0b88eb8914b019c10484d703622bec0f4850d03ae13ec31086298c52089a408c03500b11b2e5aa807d0216064457f839700ce0824253c17314ea39fc5bf41919de206420eccbb7095630ba0c8c19103162b6403e8ebf0d96129c3ac8811176e140c0ec48a39d8e01e22ecc6670bb1225e741822683b301f427d807d0b122ed41cd8ee3021608242c6858b113a089c31385b703b2225c51d80971d3a14ca44ec1e916fd204603e818b15b2064425387590d963afc408487583d22e52408c07d095606c4029810b041230bc40888750b77075c30f86210b6e16ec31386151d12094c15782b9044921d6281807c902301f4255810b041216342c581eb157e3a742998c330722147c28181b100a6162451d899d10ea04e42db80950c4e179411485bf0572185c15782531d11129e0c58ad9032201f42538759965612ac59e44a780fa1b2c0c5819102160a6c4088ad91d7e135c3ac8bb5094e168a3acc397041205f421c8bb50b121d64166834b1cf619220ecc5e10c3e076409c8094902301f40c8829b095220442d148758bc2187c04a813903b520460c8807d09521b2c26b8589087213ec51d84cf0b0228f2365c19100fa2e9432fc4ab17a1197612982af057213ec114450d80ca014c0d88ed509ff075c30a86670c410f26761861683a7014c76a419183162b6403e810b041216342c585510a9212c41e48ef30322074c0f484ff0d9614cc2638e9d0a1a135c5ca450d9da6019477189ef0a1a292c32e865f0b7616fc32486171daa2ed45db82cd06920b9424e44ff83d2019477182090b12265c0e88a3509fe204404a8139164d204677185e50b7e185c76a8b7e8d973b4452941d38b1a3bcc0e681f903223bcc03285490aa212c40c58ad9021601f42c6858b0b12225443a88a3114a074c26b85050a663a745db8b4102723ae20c8cef300ca3b8c2a485510962062c56c807d021608242c6858b0b12025c0b48ef9154a07ac44a887511463b84452881103a602c429981370d962cac591889d03223ae2552c065155a2a845528ed502e23a52365c5890d96225443a88a3114a204426b83cb026e0d545a04ef98b120e241c8839d07363b4c55f8c33187201bc1aa81eb08c20f2c4524ee18412162444a8875114613d47704ef39dc601f408582091de22e945e88a7707363bcc5578ee70b8d3bde2f086650bad3bce77b8ef114ee2f440348ef3065a0ca45eb8bcf016a0dec02480889def3bc453b8bd1012e3bcc773c32f17b521560f78226902f204440b81bd10a9265e27a899687933b8c03e810b04120c8c77b80971cee0f245578ba517a2)) (q (ReplayFast.packedGroup 6 0x186672c82288bef07945ac42a789e2042a087c2a7021e18b40c78b60821f2b541538f17021e2c8a2efc5df0c35043e12a8211018605bc027810f0bee198430c8e9695ab0a9c5aa49138542244a4e5c589123e0aa44b549198b3a2eb2153c2a7031e18b60828f148bbb013c79042a782de0a9c2ee8f1f17ce05bc15385dd024208442fc45dd854e3c5c601812116562eb406185dd123218b455642a79e2e300c09089cb16562eb42ee8aad054e18b60a8815315aa2e040f3804f17522dfc1038037044a0164300c5c70c550a9e78b8b2b180604840b780ad0142013c0cf86010c120a9c1478661174a18b40f081e7044a2ea22eecf171656018c601812102de02b4050804f02aa067c3008609051e19845d285dd03c2079c01980748c03030c031860093973c5c090816f009e095459a80c313963a9e0a88ea7033d272e12a89ca98070ae47708253055e3c6c12a8f271397272c60180371711300e78b8b35018604840b7804f00b6172c33285f102111c7605680a1035206c438e49cb86463ca460789cb18060cd46094f29866e304a4e5cf17166a030c031812102de02bc04d804f021217c433285d70c0a3ca40d0846307ae0d6c1bd89cb156d3ca604d80a102a6055456e8ab7008e0dec0434f279e2e094c1578255166a030c090816f009e054479381a11d4f3a9c3034f279e2e05a412982af04aa2cd4061812102de013c08485f10cca172c7928c130646118c057809b08d6303c19a83d706f6300a792c1211e47013c02f4f1b85723b8412982af05422eb2300c13b1d4e1802770c1211e2e05bc0278f1b16563b842f886650b962dfc790c03700b13c7e09082050bf13c76251851a9e37013c090816f1e363b842f886650b9604840b7804f0bf20164102803717093c6e0908f1702de17e41028b309e3308341018be69e2f062456c8f158a92154c20c4f13842a2f8a788c2bb04513c3e194831a9db711a41e04ecd815a028474481c71db62c0274bc0ad01423a240e38edb16b117e602785f90cb2186c0e3800b00063a5a2fcc04f0ba617e47664f0d873a39ca1e4c3c90395244e2c4829f12253c2e027812102193c26154870c9e0f2f9c12a8b048c4b19643124f05969a0a3c5f1463b8cc618ea781c0c515f53c0631a86449def3bdc04a4e4d812a0f0472685e09dff2f241478be69dfb17d40cf4efb8b8e176a770c0c3020d2c9e03281d48d9f1b3c04a4aa59cd2031c0b64919809e05cc0cf8107139e181a2efc6590bbd21fe2b48e648b93172432846cf8cc2179a32ec5e90129143659a8ad9161113fe08d8248839f08c4124414b8b12073c58886cf09fe2b6432e8be7161201445b08173029602b40578189182a14345e681e5005a2eb41ac8b89040a302c033839510fd143603282030a1a305c28b851d112e18a61cc8c068a1b0e74552414b95b219745848b6102e601445f386cf0b12053c0a580290056031c0b68919179a14343148c17154a0e241cb835918152a961018065012a178c333862103ae06c45d646298a92154c58583a9083114365f38bcd04060194058821d175a14340d884a303ae1444310851d0c51246656c8b0902e6162477281e5010602c4100821917120d5460b8c0b00ce0e5c43fce7f14fd1c760f28bcc8cbb2b642c5865d154a21fa32ec5550a92099c32e44ff96222cd427f89190cbb0ae438e865c9233162c5888b3509fe21fe1618aa089ff24645988b11166a081c0e782531656014c13784ff04322d34591817505761cdc742839b167921de43b829f10fd13fe0298b2d1d7e06c427f8e8895431c744b749199622162c16189188d9f1634036806903f61b3a492cb4d0b3a2d2248ccb2316222cac0298b31166a081c0e78175057625bc39b82251d0a0aa431583890cc6185c0e58b0b0a122d3238ec2a9053e249232ec2a11231073e0e785550a92197438e8ad915422f9c7708b2712dd3b862c582c29543162c77e8ad90aaa15245508b278542099c48c4aa183ce3b945e681e917111c7659881cf0cba2cd438e81e70b12162c770809d015a02c459381e903de2cb455081e3043200645a680890b3a2d242308efb133a088c77ec2c312dd3bee2c5858d079614ca77cc2290a3a1442770c1cf0e3a079c0f08b2d03d22c9a73ac51d0a2519767718ee10cba39d43e58b2315e604845344ee580d63b92779c187056d3b960f181e1005202b473441cf839e3bcc14c823704620a7c77288c904d62492779cef3164e07a45984ef385520a6c14f8ad90b162a941618924954b15542a48266839f0a5414b8239046e08c40e78aa514fe3b845344aa5954a2cd45b08ad9161204847794ad9830a2b62779cef3009e01642e586650c263a245d64ef180d616247784ef380d616240198035156e2b74778c0c702ca0532552c04f00ca3b8c7708ee5056602bc0b7818b031e2bcc5a48b230242041c2f885f70cca19842e585e7012a0e641ca838f154a2d02772c26f04f622ca771c21b02153b860c38ed18216086c7464ec3846e3aee15482949d73086c1d18ea38a5a145a2f6c5ed0cce1732750c231052939267248a689d070e8c0594e7b840608145d24e7787322ed273ac18b1d452e360638ea49703026c0508e749623042c10d8e8d015e2c2e28d84bf0a2d2bee02b818b04c6045a55dc231048d2aa6332861e954b16fc58780330242) (q (ReplayFast.packedGroup 6 0x13c5f78ee103ce078c01481a9038e2e4412982550bba2c3c08c81169dc308541128edd85762da2252c06d03c207940f381a90bca198c30b85e10cca182c10a804f172200dc0df81c9038e08bc2524ed3842a018c0bd804f012a179433186170c82305c5db81d90392003c1904c1780c6013c04a85e50cc619041668c171da60c6276bc5e10cca172c0278b7f006e0174769c32f177d305e166804f012a17943318641182d1c76027871c9d9f0854031817b009e02542f286630c822f4c5d28bd1009e3a1a766ced917b6312427b829b0b2e05ec031804f012a17943318641187a3a8e1668ea3065e315a751c04f06312f6e7398e8117b53a5e12a85f89d0339dc6178bd107162afc6194e7787260e345e98abf188139ce103821117512f6e1d4817b00c6013c04a85e50cc6190430b8bdb1cb32f4461382191e39309e0278bb517a201b410c8edc97b70ea40278aad059a0c8418c84a3065e146c10c8bda955b2f4c55f8aac8323030c12a81908e3b12ac16941b580c605ec1478c59041e309c2c48c39073601bc02780950bc219942eb8bfd036a39346278e9d073e1c745654e4d8b1616341d5851f0a66140c4ce4c278b1230e4194832d184e390c6274c1789560c8238ec1eb0e3a12a242cc4f509f6265c09b8858980701f460b4629809e30f43148c2a895300cc03c44a5895212942a04ba1809e3a22311c5c70c450f3603783a70b120d6401083cd0a2d2e560278b3105a52dc61c5804f059a2dc25bbc04f16e30cb418d4b659d12184c7608b558cca128c3138aff0a252cc62518b1f8a5a1442584c58900de0d6401083cc95ef01b40f2801f15ed0a460f58290879b162403783cd06a92bde2c6806d03c22bdc0594b05801a0c6257fc51d04510f361e680b295ef02d40ff4af380da08640f2802d0b120e9c1ac4ad589460b4a55fc3a304323a8a556c04f18820cb45db8211172a20a604a803710512a865668e9d18a1294e58f8c1701860a3c0a049c9987a2da427b839102aa16fa2f5c5eb012906ce26b843b0366076a48cc0951053178433285cb00b91c761ad83548b33013c0908108836716640d9434b89ae0d2a319c20d1e2518b62288f148c5300e4194805c8bef11a472645c982aa20a21a2c20d051e00340078141068a076a0dac04f1dd906ce0da81b30a8113de7698c3d07263122155c5e101290a4615d828f10dd043e78b816f015e02b402782ab09ee062c14885170a3a18cc0878b2b16aa2eb45e18e7700c602542f086650c4e3c445d4410f815a0a4415580a1009e043c2e48b7717fa0aec31681a9036207945ef45c98c6602bc05682910a36128c78b816f0142013c2c485c90bee18a40f2802d03520d641698067168118a675f8b2d03620b4a2fbc3991679172631980af015a0a4428d84a302de013c03185c90bee0b4c1cc8b688bef02b405081a9036217da2e4c063021e18cc05780ad0522145c28e816f009e18a42e4809505763a041144629815a02841cc8bef057618b40d481b103ca2f422e4cf171662018c5ae863302de013c2e480af015a0a4428b851d0a5a2fbc5fb8469065a0f02087c633015e02b4148851b094613dc0c582ab021e05bc027850d0e3a3054031862905a518ce27b818b0c6608441028be68c6713dc0c58bad040e2ea2148c4f703160a442cbc597042608545d64597978e084460b429185563c5c0b7804f05222d345bd8c591ce6018c04a85e10cca172c5d085dd025a315a148c4f703160aac78b8291178630545a4859717be0a3c767859717be06c478b8b4900c605bc05780a1009e162404a85e30bca199c33186210c82076c26b8c4706b230e416282d509563c3c61345979e2e2d24031816f015e02b4050804f0b12079401681a906b2311c1cb82d3095630e2148c4f703160a442cb89190c66062c2ce871c8c670e740b7804f00c602542f086650c4e062c169859d015a02845e68be703c2079c529459789ee062c78b859d16690a462c584f703160b0c1ce8f1702de01941488b2b166a2c8c59881b105762722168c59d17990a461ce816f009e018c04a85e50cc6185c32085e30cce19242f086650bae13dc0c580af01421624148835506b20d6c16282d105aa0eac74e8597154218cc55f815514952a860318bb1155a00e40aa80768c67013c2f4c4ab1da9165e0278b5516d22d942558f0e85a30284057858909ee062c1ce816f009e018c04a85e30cce19241488359058a1794331864105a22d545b88b69065a3b5a168c4f701421624057818b073a05bc0278063012a178c333864905220d541ad85e10cca19342ce8c0f180e11a419683ba8523018c1ce85890b3a302c21c84d713120d2c148859705a113de1558f1485a73a540e442d185a20b4c2a042ab821e06340c78b0915ee0aac15d8b048557043c0c68aff09ee063c5848211015e02b402782ab0392128c28d8b1f09562c3a27bc0ad014206a40d881e516010aae027810f031a063c5848f1715e62bfc1558063042215542a4826702de02bc056858b0c36184c32c86650bd2189c78382c304522a8428e84f70a2e2c7a155c21102de02b40508ecd0c26185c33286630c4e18cc155828f160207840f382251609186630c81ca9393084c02780950bc2179433286630c4e185c11481c90a3a13cc25189c88c5b081405780ad0a36145c251851d0392) (ReplayFast.packedGroup 6 0x306c4e48c37066a20ea31fc63f101f199c324480d88fa1182322c06f06a916ee027832d0b75190e58281408c630e3c61c461f809e02542f086650b96017400182d28c3316745e345bb86320c7c16282cd132e076462442a7809e178c2f286670cc617fc3208319027305ec09a8063001a0b340a0828f155904d609a82a7027104d609a813918060d3e10d810f1d1904e609c8135180d083e087804f04360acc15b85170a360ae4129851d09462fbc30c8bb48273083c09a8063009e04e4601839b1146083432086630bca02540b8810b16c104e609c8589021e083c09a8201069e0e4c30f832f065216ec609806f06b2086c16a85171612308230fc20f027208041a783931db216240878461026a04cc2c6861f0146086c10c8c0f17ce302c5e68e9d06aa2adc0fd816916c20f1c0aa81eb101d187e100810f009e145c28d851d094614b46078bf70c3e0acc18e82b90c61080610085170a5a2eec1028bf6869f04e4087820f026a013c1a7832f1826086c15985170a360ae428e84a30a5a187c5fb83210c63191411486350c61187e16282cd132e31021a7c20f00c6013c1a7843b812a17842f286650cc6172c320843b06310d3e09a81711616086c5b04139865a0e342c48ed9021e083c2308463026a018c027861b1806083430f8139012a20b41a7461f8a921544258861f10e9186e196838d009e2034100821b04322f345d681b10c360c6416282cd132e302a30dc63d0c86199432c864d0c360f040e4851d09461442406c38d0a2e146c28e84a31019228e1cd804f11460b14166899703b216ec18f49978b1225ee037835891470e6c027831906420cbc2558bbe90eb0e6c4cb880d863e393c1e0434f873616242f085e50cca198c326864107760c6418f835b058a0d3c0ec420f826a3b641d4820f0216301a107c1351db20ea41d0820f0216303a107ced907520e842c5858d0a6604d4601880d041e0cb41d2838900c604cc02785510a9212c443a84d7105a025409c83cd09f6267243ac04f17e6076476f482d8bca198c320832d009e20b242cc0950bca198c320832d105b0b3418c480d9db20ea41d0858b0b1a14cc196813518060e941c480b1014a04cc2a885490962076c0f081e7059604e41e6861f895639345d443cd932e2662165c20d00c6013c60b8bf30a3e225a106c20904262ea20edc04f17922e942558eee83670e846194135879a083414781b3026a21d403785891db20e941ac82d51836043c23082c506aa0d6c19f81cd08a2018c099858d176a20b42788bef03b616fc03881eb03f62da40b481551019076e0d88039009e0ccc02e85cb0b9a199433386130c3e18e40e481db05de121c165482d80de16241d28355026615442a48c3d09620e442df8c3300e20f2c4e4816910b220b243ac1351db206cc1e6838d0b9301bc2c483a506b20b54162802b0042043c2308355051e073414d858b0b1a21d474e83cb078e07ec16185c90c6625ec438822312c91726099816917d62acc5ae83290b9121d61068063021e013c5dd8c21036200e4194805d0b9619942da861300223a2405e80c304a62ba458a812f022d04d62c48ed903660e94037835905aa0b141e6820d02f6018c02780950bca198c3208875176a06cc03785891db20e941ac82d5021e11841aa835b058a0f34106806302f6013c04a85e10cca19342f286630c8221d460d80390bc6199c2dc85d708c606c40088135149630dc19b83ba90eb013c18c8633865e0ca461241b39db206cc1df8c2f1db20f340d983bf051e0d0c14d858b17de2da416182bb12dd0efe2c4810f07121184231817b009e0e4c2dd8b6d188a04b45f982bb068b017c2fa81a483670f34106817b00c6013c04a85e30cce18841a283bf036630ba1dfc345185e162476c810f0c66118423183cd041a018c0bd804f012a179433186170bc6199c31085e10cca1934147829b0b162ed40d881db068230f441885110a3a0efc61983cb0586259c1508e889063013c56a419182f6018c0c84633875230f21a2c3cd041a018c0bd804f012a179433186410bc6199c3108ed908a20d140d985bb06320b3c21e443b800a01720d9c28f041a018c0d94345879a0834031817b009e02542f186670c420a3c1a28bb717e606c443a81d4868b0f34106806302f6013c04a85e50cc619042f186670c4217fc0e6829b1db20d1421d86331062087418c8321065e128c288852d189920c6027863306320c8419784a30a36315a319c3a10752314221dc04f1d990f360bd8ed900c6162421d806f074a0d541ac835b005a0b541e684a515e6078c0f38633187a2fbc60d8391007216fc4518ee08c670e6c1c68c2b154218a401c8efb00f112960378589074a0d6416a810f08c20d5414d81330b162f445e7838d06522f5c74e83c7155e05a45ac82c302aa2f2415d8830879b16241d2806f06b20b5416280210536013c1e68af30b2e02542f085e50cca198c2e586410c5212945c88bb4894b013c18c8321065212ac5d843cd8b12043c1d2846108c601bc1ac82d5058a0d541ad804f17a22f3c25283290c7a190433286630c9a17941dd809517ae08041e6863288773b645ed84f708753b361968318894b013c773831888773b347678ed3185e05ec0318bb5087608540278095094a02a45c8c06d0bca198c30b85e10cca189c2e58215021e)))) (q (q (ReplayFast.packedGroup 6 0x2f34601806d095628d416981a909ea078c0f38896836b04e40ed8063009e165c04a8ed7026a023c09c82010a92154425881db00c6013c2cb80950bca198c30b85e10cca189c0ec810f036a08340368af7013a083c28e88970452079c48981e304a606a40e3420f8a92154425881350b12083c25583bd0455083e09a808f0402018c02780950bc6199c32485e10cca172c2c486291c863124166833b042908362c48be30cbe12ac1548986836b04d404781390402076c031804f0b2e02542f186670c92076405280b1074206d40f2820d03c106d65f182d1036908062a48551096216242c5858d177614cc62884ab077a28da09cc08f03b6018c09c834b04023c6410782a7175a06c45ca42a780c6013c04a85e30cce18842ff808f0696076409a828f0282002c0ea81e916fe013c04a85e50cc6185c2f086650c4e3a2441882a11df1083e04781db00c6013c1008f19012a179433186170bc2199431381390696076409a8bbb181e06c4744883104a614444898afe8403076c09c8c07011e076c09c834b03b2018c0278207012a179433186171cb1076e0bd817116c104e609c81db1e32076409a8063009e02542f186670bfe18841008bad051e0504005889d03a908062f286630c2e0e8c0278b311da9076e78c81d9011e2eec60781b102f616ec0f48b9882730764047813500c6013c2c4820f07462afc1008bcd02f602540ed85e306460ca43338bcf0bfe19242968e430272145c556809d042b0d1c1ad83d8841f07640478bbb17ae303c108806d043207940f0817b041b06a40f385ba83b3076408581d9011e3ae45fb41d997de2f9c0bd8063009e07645ff8215012a17943318641011e2ffc5fb82a70742228a0eccbef17ce05ec0478bf7157e2f24106832f17f5023e047838901260e341c88c3d041e07641c8838d071630f43188389026a16246038c2f00de0d6457984a505aa0a3c60d8333139107661c68391187a0e2428b821917a2144409a8589180e0a3c4c583af098625ca047c3cd0756162c2c681d90a66023c09a82ca8b870a7c11445bb80c6013c04a85e50cc6185c09a8e85038e094c48942cb8aa2152461e84b105950f360478bee83b3023c0ec8bef079a083c1028bb4879b043c10d82b704a6018c02783a9176a30e4102817d14e202544088bd083b3023c4ce808f180e023c5f784f1026a018c0278589040e02542f186670bfe0f3414789890282002c2dd8987090e07622ddc83117690f36031804f011e2fbc10380950bca198c30b8e59026a018c02780a501620ea44cc8bb5180e084404a85e10bca199433186270c2e0f3425185130a3a225c11481e7122607841298e8917a10f365da804f1daa309a0ecc56f0959023e1d581350b1215442a4858b0b1a0764299808f00fa12c4165822b175212ac1dec4f51469023e1d5858b0b1a0764299808f026a018c02785510a92165c25883bd012a05ec60182cb17cd0ef62f286630c8216ea165c51f04550a9e5f38bff0b3a2ff20ecc08f065a04d42c481d90436145c28d84bd097638ec4f241d9811e043c2c481d902f6266423084630c3507661968063009e076478c843a841b018c0278f19012a179433186410bc6199c2ff81cd026a3bfc32141d983b208347398205175908360ec808f065a018c027809503b62bcc10c8f1d10e9076e031804f012a179433186170bc6199c2ff85e10cca189c2e58135174a2f3430f805d0946000400185110282071c28e829d045107665f38bc915e60a9a047c32d075604d42a885490b1616340478533096208340ec817b180608ac28f81db17cd08ae2c48a3b0a0628da0edc04f1752170c2558ec083b3023c085808f041a076c0e68063009e02542a4855109620eac2c5858d0a660cb4165822b17862eb45e383a5051e20b40ec83cc85970734106822b0c322eb2115c063009e02542f186670bfe178433285cb026a04cc30f805d095600046018f05028108362cb820d00f9076e2c680b1014a04cc1d5832d011e076c0f081e503fe079c0168063009e02542f085e50cca198c2e5864d0c8208ac1de82cb1d4631221dec32d0b120d5c1ad8375077a147c31441db8a921544258858b0b1a14cc0ed8be284572ea45c28bff03561c72047c0b1065a043c02783a90456023c0be899917862ff415982b70572094c2e78b6517bd173e05880a503ca07840d481e71d6908ae11581cd0b9e39ec1058ba88b9f08ac08780b110520adc12983a700c6013c04a85e50cc6185c2e78ba1176d173e031804f10b108ae058810f10520acc15c83a7014a0cb4031804f149607840f38aa115aa08145db8b7f006e01742e585cf0cca198c31e862b16e208ac2518e7495ab013c5f98b85059a00dc559c05d0b96199431e8318954302c4052832d021e0acc15c8a4b03c2079c02780950bca198c30b8e850b87043c05882b704a602942e18ba89497013c5e48ba5040a025430f8b550bc12726268897290530e9c1968063009e0a9c5d68be71712081441442a7865a018c0278e73054e025227bc4f7187106ce0d989c9180e167461c49c9987a0d2e1d18c32836b04d40318c5917be06d462382cd069526760bd8c06933305ec0be8c1490eb179433186410bc6199c2ff8b7116ee04e460543c98792025227bc5890712043c2308135026613dc619806f06aa3a7472183c702d2) (q (ReplayFast.packedGroup 6 0x4e60e681388b3305cc2cc45bb82e63c7a254c06109510176027805c80b3013c02c405b809e016a0e3c053038d01e6030807883af01940eb414180c6050218ec05506390c6e02a831a80eb018403a434980ce0d2218cc05506310c8602a8320863f015418f41cb80a6072a084c05102110436028810c820f0144083434780ce0d1a03bc06100ed16e61db83628897198c22545b58cc619522cdc6630c1d165e33185ee8557199415544378cca10da286c6650c8d13e631a865a89ef18d432844d98cb21842253c6610cad129633086088893199c22444a18cce18e2227c6670c1900462e28010889b1704008444b8b7a0042224c5b9002110de2da80108457013c115440b8186014475b413b82e204ea0eec06d03b90d460378350811b01a4046408980d20222128c56504a10d4e037835286af01bc1ab41e580da07920efc06d03bd078603681e083c701b40f144078ac6101a204c589089510162c4844c879b162422743c98b12112208bc057022d021e0348086810b01a4042408b80d2022a1dfc56109410ef62b1840a8703158c20243598ac610221aac06b09f105260358148828f01ac0a3414d80d605321a7c12f1e050d2e0048a94868b0024549434380122a1a168c00915050b2e0048a74854f0024532429184363a0a147c5730a810a36274859484573bf402c413b80c602f40a9813a842b11ac19b8344841f13b40fc420d840e0aec11242018b6238f20edc4ed070106d623083ed089d052e33285fc812b01840f7803d00e9002e04a814f00ce04cc0a58ad9001215542a4858b14fe29ec532820700a205fc1618a6d00160aec77281e704ce3a141a181b48017019c56c800914f62994536805102fe0aec0058a610176046c0ed8189152a0e5475441db80122b6453280511d4e3ab2005c00914ee29ec2c4858d1de2031c52e81fb1cd207ac43b887d031221bc26c800b1529025604a81c9801229a204ac095021f002453f409580122a2c087809482f7002453640959ce6002453a81c902f6018c0298397012a1794331864100123a1c54341c980122a620d4c0530391043e087806d043207840f381cd027239cc0bd80630346002453a8a6d00a60aec742410f821e02bc0568b0a821f043c0a7c009151504d62b7859e821f002453a858b0586043c1d18e730b1204d42308463029e06a414781a3001216245368a93057625bc4b5834112ce0dec1e38a8312ca0c9c54341a9801229da0a7c0530b1a07ec0b4814f03460024536829114b9068e0048a7a829f05ec031858917922abc5ac81550576068c41a88330c120d0c36741358b160b0c004858914ee29ec5368e49051e04d2087c5890b163b641d4880c811f3bdc03c405f903a0a84413400b8b360a3410640098012042c1a7800980122eb400580090a1a017c0b98b6080bf0024005850d166a1624035810f029e031c56e811d0b6e172c33285f10172013c084400980be002c02780090122023c1d2899705620b1416a8ad916722cf4319803915650026739858900be01bc005810f00122cf45da8ad9029e031c0ed400980be1624037810f0a92154c0048ad9029e00ac1ac83a50831002673982010016013c5a68b2b0eb20e6c0d4899705aa2ce4194861f1d8200240e442018016043c02783a715e6265c01582d51cd22ce459e8b2b1d7e2cb401c832900ba172c33285e10c26025476a838d09462c7c5a241d58576067a02fc05f040207520edcb0f03b62b8a106c4370a81017e02f820195b20ac20edc255023a17e202fc00b16820b341c9800b168e002c027832f063218f433285cb00be04b459141d98bce02520eac00b167906a61d2800b124904fe75885ca811f05fc0c18b1b15b22d22005c08f0216002c047838904362c2a09ac2bb12d5023e0478c07011e06a409f81350b12162c14782c31dba25aa047c1d5035204fc0058389026a04cc087858907260e640478c15181611845b0806f1d3a390c1aa83c702d22adc31981551075023e00583990726023c09a828f03b217241df41d9839a16242c68c471d3a07ec56581eb10e5075609f808f181e30cc005808f07260e6462085c9189d06a65f3813f03522fba0d9c913139506a6005808f07260e645f985c917f904fe005808f026a04fc78681a903660e6c27b41b58576272a0d9c5890b16300c1618b7b18ae0aec09689cb04ea1f4a0d4cebd17fd04fe0058139179a2f441cc8e77094a2f7a09ccaf31d01002e005810b069e002e0ed81d900c6013c09c8597012a17842f185e50cca199c33185cb0c4e17fc3108617027e06a46038135011e06cc2cb81db00c6162414789890282002c0ea81eb0b7e06d42538bc6836b076c0318135051e050400080b90b121c4c087804f1d123b5402c82530402046408b8a52835304fc603813f176a04fc0ed8063009e04e42cb80950bc2199431381d9026a06d40d48c3d0403162428184fb0b8626220dac13f17a106a603680950bc2199431383c905a6094c0d4891303c6079c112413f811e076c031804f0272165c04a85e50cc6185c2f186670c4217fc2f086650b96076409a8201036a04fc1478bad0bd2300a09fc5490aa212c409a80630b12262438a8141027e261c00580bd02a2140c0ea8af10c52079c0f5804b159a02d404241b58a9204e42a884b10b2e076c0ec813500c6013c2c481b5175a) (ReplayFast.packedGroup 6 0x6e2355c1370eb91a96241849884bb02840378a610e1e028c543825d0d560adc03786ff05521a76034869d14e234fc0ab8d0c8d3b01a40358a7484bb02845438a610e1e028c034806b15160ab412e869d0df604dc14f8a7484bb0aa408286a50ada08dc12e4a7594ea35fa547c237026e3aea545c0a100460a0c08b46a5846e04dc14a425d8d4a0a7412e4a878046028432d406f80de01ac541c3ed079912a677d84a894ff15942ca4a6180d201ac0b445278756149a387c70f14c21c92387ca7f0db21bd411780230142045c082856d05061c3c12e4a7f8046028413e811694eb34ec0ac8d0094e3054c0aa8cea8e1f1c3c15086f494c3008c0508289022d292e088898987ce10520dcc1d1052506de0db81b90ab910de02981ab086d228e1cb82cd09560c8241dc4ab063d20b6489897a872b019c1ca82aa904f06ac0df477b80ae105a3bbc3e7104d1dd6241849a8ed7088c15e475f99e6049466e475783d22c9a3a8c203040a344a3a4cefb00e91836021860c8bdb0cd41fc805b0bda038a067c0cf1ccd1d0e0288ea88dcb06b40f68b268af312342bc855c83af080c0d681e903ad1b2628f82288d2f05cc762810c86ef061c10b82ac862b074427a8de68207120424c40ff8206005c07f42fb89ea16820f8c1f1062a1d5c031806700c220743a888a305f60e045308748862b162403380650eea0c5426f8776862b38ec3bd855f0b4e20b42ca41f5816a0f6a0f8ce3b0ef607d42d4875f03e21d443a1841b0b4e1ddc1dc898908da1144140c575081d07d618a875f05021b240fa80d30e8638ec3bd855f03e21d444b787570b121654275837705ce1daa0f8c1f10c8d0c5618a82810d910c560f88e3b0ef6157c538876b09d61654525855307021d42140c74303e207d40698a750ed60c541408750862b228c1c042819c761dec173840106ca108c37282810d2d07c618a81f10ea20c1441d4a71906a1dd20f8c31503e21b2427682dd03ea034c3a18a4b06ee1d7a525ce3b0ef6157c2d4896f0eae21662c4859483e31d0c0fa80d305ba0c540f8875106ee1d7c71d877b07fe0f8c53487568e6b169c2ca4377883610020f8c3050ed60d943728e3b0ef6018403281f104f61cd426782230eed0d96030806503e706f40f943158e920b74033806106d107d64cc88590ebe0d940fa8377149613b4185c30b00360c521bbc1f50e8626643a888590ebe106c71d877b0abe01841bb8a77159216542d38777077234b41b683d486ef07d43a189990ea221643af841b1c761dec2af8067188a29fc2ca87490b4e0ecc1ea8e2a83eb1d0c4cc87511c761dec0fa82e714e107d63a189990ea221643af8365083638ec3bd855f00ce01840328c251c3e348c6f581f50b2a169c3bb83b91c420dc41ea43658e8626643a888590ebe106c71d877b0abe019c03086c914ea1dac1738a83184a387c69183650b2a16ac2d387350eee088c1dc852686cb019c03083770e920ecc1b24a8394ea1dac3a189990ea221643af86c9083638ec3bd8a83037a09fc3724a8380ce01846888dc700920dd418a4a7f9c761dec2af806700c23114694859506f6169c71583b90eed29ee05a808894ef01241ba82d5061929d671d84c90ef529c6264876a94db08bc12348599c761dec2d489990ea2157c0338063103a1d5c2c488590b2929a62ba83ed08b2103a42cc74313321d44033806110b21d24171836894cb0fa42034a6185ba0da214bc29f052d2276030806511392976041816c94a715ec20c4a4b89d2138c3a488310eed28ee20e857e946b16c423a49cb8b5a16524e4c5ad079e11f24cec22f054209724ccc3e7080d137e27a84de931325bc1f68756930f0b741c0497388a610fa451c06300ce0f841f488a292df018c033881c92cf085c159428d8ac20a324b2c5af0b29122e2458489005d24961f483c892270fb420448a388821d5a44ec22303e121de06f816090eb158c2ca486f84620a6242cc4e910771dd441a876a9063019c0308830906b019c032882890630edc1b3415f80c601840cd815e905b019c03284e30ed61dd4414c48309c1209e07b8406903b0f8c2204811842e3bca406c049010d1d663228a8f12f51c7618d813f827e017238ac15900e91c4e09f805a8d9f199c6fc83351be5199e194832f1be9199669584ab1a49198e0c280cd028d0e16276838486ab110c1aa4661813e027428b465f830a196e09781168cb30aec0ba822a820f05fc12a81068caf0fb422c83c88cab172c02e4651810605a2326c03700b9192678083188c8f0f9c1c046438356177474981c68c830e3c155463d825e03ea31cc18d022d18d6240849a8c6700cc02c4621831e1882318c3e705f518a616383188523062c02b82908c470ea43044621843639522cbc5970bb5187e19b846b1e46186e2fa81a08c330d8403b461788d60682309c5310a5e1652308c2310525183e11b82948c1b0fe40714609843614622ffc253055917f62e3805c8bf315942af828a8be3031408b40c382f2030c08445ef85720ab22f4c5c700b1179e2e58e8f0b311796311805c85af0b6416b855c8bc7086c15a45c5807a07bc2e245e185ca173e1da83628817048420545c99dd20c6a10ac04f042917160308eca811f018404742d380a60b4a2e1c0551d8117060b98e7e8b7f0e3c76d45bd840e3c420c8c2110321))) (q (ReplayFast.packedGroup 6 0x7ac04742b180ae0ac2335c32316160de41bd836d06b621fc3bd834b0d7a19ac0d18e4a8cd70ae40ff8b390152015c026801f03be19ac3a88b4916b2326c63a8c9f191632740b98b5507263aba5acc03d1d9201e25aac12302e606925a4c205040632823a8c057009a319c62f8c6918ba1d440b983931d092ce6054801f03ce077c0f58c6103d2318a35ec32316160de41b6887f0ef62ce472546b78d6e09d401186bc83d707ac0f78c96968b2d1c58784d4967302a405382b300152c2e01080130ac615841884b0983d6023a1b7c0ab013214bc1b783d895c736b41968dae955b14e4124487f86961a1657b8e3b0ecd14c66eb8b0b1ba90d2e2318b090d0a31c4231834b1612001c19180ab013214c46668a8515c51a162318af7000e109c20d84290ea61a6c1f2846f05062ce2298c0070a6211ba2a5c5570a961052298c0ab01320c8c5848aad07ba14c4342834b10fe2d142b18612968b00740098a7f020121fe055809906462c2455683dd0d6a2bdc43f8b45084e106c3a94b4599b232a425584bf168921fe57b80ed050621fc59cc6b303361cf2556c00715ee02a40538057194e31ec66a842708361d4c582857b155a1c1a584cb39065e16145844b1584223a5a584cb39065e001c1918af70156026458a83dd1bb6372401b81ab1bfa08145a4869b00b2190c14182750b962c2475981a89693015c6b981211b752c5659c832f0652001c1918af70042004c25f8779162a2d242638311160a159c2cf4b499c421ad47124b15865e0c8c1a584ab177a2c546ed4b3996722bdc5a48427083610a43a9869b01e22c14376857b00461c1a5a4c00706460d2c05580991c4e30d45714b478aee2c125a2c5850ef12ce60038af708da109c20d89990ea52c5634285310b29165e0ac859695932b246c081571a1d2b260ac81531a0519b6263830e800f2b2419b8b15000d16660908d34875b015c6aa811d1a810d1e02b8130821b15a42cf400795920ccc19b8347075a0c8c57b80070b0a1a6a003c0210026386c6dc80070cda0c42003c0571ade05cc6eb801f0926371401b85dd0356172c2e68e8f089e166408681c3000e09540f385c11c12082c0ee8dec8cdb375c02b8d6f0152029c582857b0cda0a0c56ec2b51c112b261a38ac908d6323a564c347199d228e22284608d2f3bd4190434787720d1c1958af70b0a1e1231fc1ab15910d1e1d983ad06560cb434b85af0a562ce45a28ca907da10d431f844519b20d1c668463f8152029c02b8cdb083212ac2bd8577056a2b743804347859a228c31f8346968b0eb4195832d0d2e16bc2958b391226029c054805718fa32a45788c870af6064415a8cba967302ac0538057009a00842308cab18fe336c1098b391912018c0bc85eb1e0225ec4518cd2967300740538e668d2f1a5c192832d0656331a59ac2cd068d1a5e010801306461a5c26383108d2f0c8c593856306961652336c04d04aa08443368696869702ac053858908c20d2a369c6d30dda06f43b84b31837a1272593c0210026139424f830e8b2f01dc2cb80e28e3b003c001871c964712842e64b1f8042004c24f8310963713ac2ca4b1580ae0cb46b781211b712c3e2ba8b0496170cac19b8ca49613029c02b8d731c4e09542558e0d0bc638ca578c0ab014e015c5788460960b015c4c44af795ee1dea57fc56f09f6167a57bc0ab014e015c230857515e30fb420a4685815602643424ae9813202ac571c61307b92b7602b8c7f04aa32f256ac2a11cb92b3626483108d6b02ac04c86b495970c64002805a9593081416945c38b8606a255fc2c7064e0c6255bc1ab0c9f084c0d445fd8636024c0d443bb877617f4327464b87160d741a382ed0c76192a559c2091d3d110e2218e66828310e40a042db87de0b6c2ae4aad84a6095415b8cb8878711d43bd83c29543020c27683829533065c15f4a9580f605a24e4c021002616b423e89c907960c3a549c3e70af61572545c2e7150f120c24b407d80fa086c289408982d2059c023808894eb120424b4a618af6103a387c4f3090e136a0fdc4ed010607ea385c2a1057d1bee024808c8deb15cc24385408db308dc363c2a903711b061da85208d770ee429046b58a5a0f72358c3b708d91a1629783dc8d030ba424b425d89c61652037c41d0b090056037868504ba1b0413d86bb05061a0411b80150d8e1aae06e8248802b298400a899882ab08bc0aa4023845e092200ac023002a1a86141827b01f501be03786858d0a1bd234cc57708291a16141827b0d0a1b641178a610d42055606c824880df2984141827b014201bc0aa81d10d6119ee0de8aba82ab19ec011801501f601b40aa8d3d1a66048c6a441558cf601b40aa8d53023e367a0aac11b02523582037c0230506005413d80fb014201a4035815503a201bc35a86fb19f233f408d869880df0a0c13d806f0046005407d815503a21aaa37dc1eb02b235f235ac06900d6337c0f58d3882ab01b453a86b502aa055c69e46b594ea01a40368ce702a6342a355c6ab0d611a7620f83e307f90ab624181d10682138212ec06900da07da050ca8b0df6097453080230142045c05182ad0d3a0a2435a469d825e1a7237dc70f0df61c3c0508023022e097414382a90e1529d6034806d00d633fc6bd81591a6d1bee154829f0df529c62b685808ebb074426e46ff846e) (q (ReplayFast.packedGroup 6 0x2440038687014e007400f8151009a051c564404d81221a1c003801f02a2015c6aa80bb01a60eb46cc85b70b963a3c08385d30c5e081404c8013010a079c15f8224803f015c6aa80bb01a60eb46cc85b70b963a3c0838da50b9a113c74885d9006a0c8c07183f5003e36dc0268dad05c60b7c03b8d0f1b2e10dc033867306e236d2026c02100260c341ad837b00ee343a00fcd9906460084009801f07560ccc57183111b2e124c0d581c303ce07a40ee8d9c800f1a1c02b8343009a001c0b98d6d066e35ba003c6870122049c02b80071baa35b405d8396800f1a1c0488127006a13e423180068b2f05cc115404d86860244053801d02a2054c02681471b21013600e8151014e02443438333028e01321cbc5e70b6d01360a98151024e026402b804d00262b246c28d511b1a021c0b983751b1e019c1c58d8b0b6e08147374343872e05cc02b81771ae22c343438091024e0d0c06983230b2e392c3a781310c3605b433c459780ae2c341a1832315d10e5e3438091024e00d419180ab013221fc1eb83dd06b6184c1cb86b701a60c8c02b856116162c3460c8abd02da02ec0ac859705ce1aba1cbc0ab01320c8c1ee83d7024e015c02683710d6e2c3461680670a5a2fb461d83970001184e055809906460f741a18bb30c2521fe3438091024e00d443f85e98bd2181a43fc4630d0e024409381a10e9f0244343874f02b20c8c43f866f1a420cd4693487f957a0d0c725877a8e9f054c0a880a701320074009808706f60dc43a7865702911d3e6c683351b251a1e0488687199d001e23480068d9f056403b46b78686184a343c68708361b3c02b8c79023e034c053801d02621adc3498c85082e11640a446cf8d0e0fd41fc8cc100ae31e408f80bb0d9e034c0b646cf86460084009830d194a015c63c8a7706f6332c6668067071632bc102874302e6323a35bc05718f2047c0698c8f0262054c33c468780ae31e408f80d30cfb04c44cc868e8cd71d3c21387528c371644055809906fa19ac1ec45eb8a5a14622ddc2550b7513e630d805880f307bc03c44578bd613e422b46758356071a336c4fb054239b2333c55b0a9e106224fc19b08e10246048834b88a21dea000c20505561d0c2e5800100b107ae3378594812307ac1a5809110fd0b4e0d882d286df06f4126409186460ca419785ff01220dbc24f45ff9616308a1b7c32f0652002419180ab0152026402b804d003e16543378d691ba6199c309836f040a36c41ec8e1f02e60d6c276837d0726077c691866d1bd5127e1978329065a00241918c4b1c421654593849f168a2c7a1a5c87f03d602441a5847c83a7082c0e9434b83d6015c2ff8d6f1b7204841a586751c3600e402c80571ade36e40b981211bae02a405385d1094a069415c8df90b760aec1298adc8ceb17fc1d582dd067119be055809906f22c9c1ec45ff83d60cd443f85ff0cde19d233bc57b149519d60048c190c2519be26389c88bff07ac19a887f01220d2c19185ff1b5a1b3c02b8d6702e6048460c8dd1013202ac1ec80090b76094c12a8e030cde0ae40d285950c0e0df42e386331a4119be6e882051832026405583d906b6002405480a7009a007c2f18e1d0b2a0dbc276837d1c2e077c69083971bd219b60198b088bff026419180ab07b221fc0f5809100122c2c1bc8594812302441d785ff08e637ea2ffcdf7066e37e21d7c32d065e37fc2398dfc812316b419180ab0132015c0268091065a0ca419783af0a62388c7188d7707b2372c6de835b06f600dc0b986b71a5d14c62d880a9014e015c2398dbb1ae616ec1298255056a38321d7cddf08e6376a048c0911bb211cc2984091812208141d78dc5024a0cdc2ff817f1d2d17fe2d485b10152029c33782b51cbe09d434d4091840a0ebc2d485b10152029c04885ff1b72049419b864304a6095415a866e8bff08142e08e3b0ced0ebe02b8d6f1ae20cdc2398d6c812308142d485b101220ebc2ff86750cd917fe2d880a9014e19f46dc81251d2e190c2ff866e8cfb015c6aa4675840a16c405480a700ae0aec33782b504a616ec321812d1add19be70384731c1519b671d873c875f16a42d683af1c761e120f5c87f00ae07ac33a8ccf0a62333463c8c9b035611f42d885ad0b52323c65781230cda19f415d866f075e1ce233ec0a9014e32dc13a82b48ceb19f466a838d193e11f465481ab00ae31f405480a7009a16c42d685a9192632cc0b982050cde32ec15a8253038e1b2c74f86770cea147c738466f840a05cc02682550576071c3378e948cfb02a40538057065631ec23e85b10b52324465881230cda38ec39e82bb04ea0ad465c466d8d0e1a6c15d8e5e83d707ac04c832301560f64336867c8d7b1164721467d85622ce4309466d81320c8c05583d90042004c336466b802629ec273859483d721fc3bd82b10646015c3358b3903d631f46498c9f198e05cc0228cb30cfa392a35bc205035607bc0478079062e176c36581a88cfb32a41028ccf06b602a4026801f06de13b41be8cd103be31ac1c986bc83d721fc3bd866b167211cc15880a900ae007c5a48c79191e048c657859509da0df40ef8c6703d619f413e86b696930c8c02b832718ee32340b98cad1c96328c1028c9906b602a4026801f06de13b41be8cc303be31941c981eb007a023a59cca910ea32a141938a808d7b) (ReplayFast.packedGroup 6 0x13725cac5710b3d2e465c88e0f08d636aa5c8c46708ca369a5c4cda91c1a11a47094b8585aa0d4a5bfc42d06852c2e2148b0a95e70d045794b7b89ea14825bbc4fb0a412dc671d8a2c96db38ec50c4b699c7628fa29ac4f509b614d42d04b6589f62d86111852296bb0b541ab4b5988a6168a24dc1bd09352d564a88b4d87ea226a5a4c02312a92ce61828646930f120c1f389868937092c59c849a968f0b945434b4580960c3a5a0c0d300452cf62bb855c930f261c24b4b3985ba034c1ac4b2d8046034c2034b2b85420af209ac50302692c9e171841b00e92c7e1e78476962f0ba41ff4b1589a22362586ce3b108d2c2e0ce8470961306f435243f5837a29b20f6c2e910520da40f683f495e7121c28184da95d301cc1b44ae389061a0256ec39f074e14ca566c39f06a514fe06f83ff8a7e0ffa564c2a11cbd2ade6808d090b3a341a549c5b108f1292e0cc8470944f158c42c4a23800e1d12393c0070e4d2886014802b03ca02c44bd474d815a02bc3a649f581a6073a4f8c13310dd2726015801b0201228e117824a90ff157c2d48594907715c415085a0904f15dc25846938b5a1a4a3bace3b10b91db671d899e8ecf037c0e7474f874e08643a6c1e5005a25ea3a5c577081d1d2615088b28e8f2ab42c0474387c60ffa39fca2709f6288239ac4f50a0627c238ec4f50a06288a38aca4708a628f2373c0df00451b862298e5c8d9f157c39a46cd8b5a11ea35bc18702d10ebe14f8994870f0ebc4fa42ff85fe0e1a35ac53d04911abe42f80df14551a5627d8e6c8d270f2c23d469181be0922346c0df04991a1e00386de8cfb106c20e89f68cf338ec4864673800e1cfa337c3b908e105760cd815c8cd7134427c466985523a8232fc65f08ca11ac5ba43fd87fa14fe29f82488cbf2dcc2348c528cb7106c20e88dc8c9f107420f87aa8c970b24325462d85ca29d203cc03d00f105060be81408bff158c54945f3806e209a2f5c39b107500ee01d87148bc7041431641eb831207aa071c18901c5177e01d86ce8b37063c2f144ef819a197a1b3c06300ce2d0459e8065165a2cac5798b4d0aa215242f9414d8b1205340158eab015e25ec0c3800a81a3062406843658b360d9c2ef836506b617ac277859b06ce17fa30dc4ab08e517fe2ff85de8bd717ac2efc06100ca1df42ef84e303e61db2309c06300ca21ba2ffc06700ca12fc0f885fb890e13822f9c4ab096207c2277c4ef00ce01942708487097207c22f5c4eb09ce179e41a876e8bbf1df427386cc86cf166c2db806706ca1644030883106ce1d841d5847c88830eac23a43e180c6019c1f083e908821d521b2c06700ca0d9427184e90b871d2c26f874c86cb0d943a384e50ede16dc3b6436586ca177c27685c28bbf20d436645c3906a1d2a2dbc06700ca137a2cdc59b0dd2138c37388350dc1166e373859b03e220d425c86e08b371b9c033870e8a83031400b802b13320c42298c127006a196228ac2c70639144e05a808a8a2307a410644f9874e086428a44738e3a170a221c18f08c10fd61748774875f13ec27a89ee862f00cc18b40d181a2110a1d6c1ab0422071a1cbc3e908110d56247802e868715a42bf43178e920162186c0d1088e399a16fc263102107ae1d288a283bb033457d41a1818a098432d41498a2202c428940918ad61602010c22f0a810026255864e800f02ac04c8057064602440038009054e0524197803506520cb46af8d691ae6008467d8d6303420f5c35a835b1af212ac6ae80790bbe2ada0d0c0570012001c0488149065e0c8c153832d1ae60ca46b4866f162e0d2c7258d768293015c069832318fa0cac1938c7b18ee19bc0d0877b00ae298c1538e4a821315dc26a410781a62662071c445029102ee0b9874280432c2c0714009820e001c010832d065e00246ed834b1c6211f4003832d065e14c41d74009820e0244010811d000e0ca419780bb01a6015c098834b0012266422c868f0d2201d61f183fa80130c8c003832f065217fc004809101a6388c03a80e3000e024401a832f1bbe34bc7178061059a16dc2e584371b95041e083802101220474069805715ee07aa083c021000e0cbc2c24021800e041c193832b02123314048811f01a60c8c0ee82df0042004c4cc8acc85bf034c02b81eb82621a6a0eec1070122047c0698057084219f2084c091020e042400341a193322bdc335841b08421d9a084c11f064e02ec069832300ae04c420b82b105be11cc0f58c8d02e604242f985fb139e17647808607034207720f5cb0b03d50b7e3498af7084e1a6a0eec32701a60c8c05580a9077a328c34784210d36077434a84ab0bd633220eec0ab0132128c25d832107b20014166835b0d9e330c1b88c648343015c20b83270646029c0108013062e1a545a385770d1e105420d842103421a6c0a88153096a0d541888c82820f024405d800701a60c8c02b8107192604c40b981dd071a0c5c1c98cd50d2a04246688b470be601d434785d9198e0b8c021868d0d9e0dc463541dd820e02440698057026219a46498173195202ec65982050e85041e048811b1925038e33780ab01320dec1eb89cb07b1021605d810880eb0084009836d1c862994186401f83de06ac10285c5003e0ae42ed859b0d96209c0e3824504a60a2a00fc1ef00e9001e003801f1b4501360bf8b14803f))))) (q (q (q (ReplayFast.packedGroup 6 0x2c940f78b2e878b00d402d85d1094e158c2188a710f150c6607182c505aa0c641c68c3e82230a0c26888d107a6163c5fd8111078a14cc059850f08f114ce2c7847588ba11e21e2c58f08b60f1423a450f88a214cc278850f021a157c5e445338b1e164c29988d108b2034c22e81311d16059c2b1856107960c2c62b8e3b18b3157c2b1856513c2237406f883e92330a6c48c4c5798ae30641978a8098af0c9c19a8a848223150c2a28415022202821e9c3d311a3134446843d38b1e0f4a468c5650abe158c32d80d304ea234c14188d1026204144ce4c538abe15943d5842311b90f0e22d83c290a71eac0de8804908f211c06e881a908b15842b18845083a214a5fdc5430a8a015c20a4b91900e037448448218ae20aa42d0417d989a38da0bcc17902e205f46ac4233846609222e2c2bb040e1712300c6010bb91e2e3c5827510412e2649e82d500152e161f389990702012c31e4b2d9332012c1c04af7855208dc149448589ea1372201c3a908050b860f7800f000a18542ec844f00f2070c24282e1092d074e0eb84f303a51af60238a7a8c370e6c30d4607843207922f4c5e91642056454f45e982ae054c551400987360b1c19380088a5f06c41cd80088807086c28b42658d7a0fcc13282b78ac6391a132c6070bd226642d8847908fa0b0c201852f06f20e841ec809d031e0adc132841495930cec23e46bd8b6211e435e847c8bd316c44cc847900e20634062804b025e18e4134845901f63a2c0b441a78bd2069a2a6c17302421532300c6010449273e2d882c29233114472f46078676304a2dac6070b6a10ba31ec0c50c790c6e16683930635223604d80af07b11e561cf8b848ea701cc3cc41478312051a394c06500c633fa37bc02d0056090c16b46e3831a39121a9cb911711097e16a835280a30144029825e8db716440fc468f89ce07e2042c9cf010917d62fa8795083a1e4232ac891113e107c3cc45f58856109444645ed839a18422bfc5af0585159e72b840e83eb0dc40fa444d8592011422642b5809e2462071c393059a0c62066c0cd01c502a601a85ec814f0b1c19383f905d901be2ba80a700de1a14054841d056a1b6c394857b13322d0437b42b5815215ec2bb877b08a22b240488700815301bc2bf877b08a215ec56a8706814f01bc2b3857f15ee02ac05480a70af615dc51187070ef20ad41508e091b9a12ac70a84d10a3115fe2ba873c8acf159c2bf4583873606ac004454d833e17d402d406f8aea01bc2a686ed0aea15ec5fd87068a9b01bc2bb857b0a9a160c0488b2d0e01160e04886e280df1a1432a8583050601bc34745838d0a19542b385828cab15d434280570ea619541a3869b083e166232ac01d00260a0c0804437806e10dc32a4c51846e0a7412d4c4f97b631360e681f88d930824364438581060e122e4c5a908f1002625585c9001102b605680af0a2d24b608984148f5b0a7c3d648d3925a234a35bc6b712cd31260258100988f07444374c4583a20a5a620c45912252c460f482bc954b0a7c14a43f39622002a0a2c14507e518662ca8aa502d100fe01f8618971b0614066811685630ac40b4816d00d600a40638b8d0096002c16a802e86af0d5c24482d5077d16666208d430b3231c2620cc3d18fa049c6ab4c3d823604746494217842e079261ccc3910d100a601680290b12399c75280af127b265c005492d927a109c4964af195e21dea28dc21b0a3526762b8899c98770a7c15f4c3386a60f32204c14308112b7656e8644925b24ac496841d1265269e61989a6987322fc0e8890c848308ec11e802e847f08fc1204c379112227c20d88908483090401747e18fc21f7c21589da8fc3109420e87e09793167c2d2856f13360a7c4e6400180a600025d2c3e9079a059453249a792e20aa449348e791ce2e945e48a1892d30a7c2d148d391a62512468c8d1135a26e420d89c291a32344210841d134d24764b482a9123930ce150829f1235294e08a8a52985f0a7c14940c98192032c2ae4c2b853e1a5245bc3b318550fce1f98408915f22bc15488b698570b8c20d8e208eb316b41e5847c869b0e0c3ac834d1cad1e3e6158421084a1e3a615c885085a1e42613c5a3184b114423c4c21882a18e42074c1b85ba191a60bc09d01360ad2603c2e9180d0f4e1e9847c982b22ac0de890e982716c423e4c0f88a21102605c2a10ed5301e17389d68d4b13cc3524c03890e13725ffc4071682256a1aac5770aba12341aa4bfd85ea0d621a1c42b0685175e28685d68d4b1a9429181e917b52fee117810704912fde22885a283db0d040f64bf3876e11c2507c41f01ba0ff24ecca0f09ea1aec26989d897df03741264beb84460b025f3c4f517b52ab655685a2893306f4123c2470a7a12625edc48309b92f5e1f287a697a303740114bcf82ce05a45e6c04702012f2621489e08f2706743c94bc7867e39aa593cb2714152f0e024816a977f0ecc5854bbb89ea20ea5dbc22309ea148a1a9c3a506a52ed61db8b7a858306741604bb18266034c0b34bad81ba1faa1e8c3e307a1239e4738ba49753107421084250fc1239e20f842313d1234e4aa841b126523465d489b28cb7196c46e88ff083623b232dc8d30cb6109c46848d391a610844734ba9884e269249ec93d084224b25d2c7ff0fd6106c3fc4ba1800e1a2a5ccc48709e6) (q (ReplayFast.packedGroup 6 0x6a410d8425094633ac31183af19ea339c19284f919dd086e278821b084a33aa166c2cd06410c960bb839484ab05dc1d3405b825a016a108c3250c5105be12a83ac8003316c676821119d6061c66f8063031e33d40c58cdd07a633940b78399000233a2108cce9078a0fe466e8ce1031a33d40b782bb042206942338cf284230fe466e818519be018c0c68cf519ca0844029816f0c0a0aac1cc8cec884b14842de43f9878a339412a82110c86338a1e9c18b0ebd0f16679812d19c10e2e1c582c906910eee749805c875f080c0f485ef0c010e9e1c785f686c705d410382aa83973a4c0e54361840a0e3402a83a9074e33d4677806719c205dc74f8eeb01c60cac67942d380ca0b4a109c213065a186a1afc36d0f290c7e62d82df865e33ca035cce102e205dc0ba8cdf19ea33ac5c6811918b633cc676832f00d63bac2e38aca80d718ac67282df19ce33b45c68c5b19e60cbc08c806b00ae0c7c67b86210b360ae467482290a3a198218fc52f0bd6001438943198632331c1968e2086330c941948cd4862f239c3f08ba9085a109c3fa42f1875e271a176c2ed12420aa44b642ed85420a7c48b42c5824a04ac0968d3085232e5c5c58361154d0a3e53c82bb14f9095e4dc883701be233211ac5f50ca906ee523841f145102f602485610ac60b5405e419f8f5a1eba0a3c3e7167904c627581fe82230b341c98320802b09bc00a40ed89ce1b3a070c3cd028e0f2206bc0ed14b9035611a80d5049103362c7847c80831ffc1db87f0807723b417488e28013010400483f90076037471d855f0ac220145438808807715842af85650076314c48184c314ea242201dc5650842109401d879e817f38ec47640a988de167429040a7837a040a020c009014e157c2b18040814f04a40958a6a808338ec3fc403b8aca157c3d584c3006302443d2400985060022006c335066e307a004c009006200ec088800d023215842af8c5700b6172c7588eb309aa128c0208bb3171e2fb4049c1ab008708140d440418a2a0c7c18e8baf0126003c0d4403b801a00ec2b1856106160dec1ad811900820cbc02c8b67157a17342ec85de8083158c2b0830b06f60db41ad811900b6172c2e68eb10bb20d7c2ef83168077158c2b0830b06b604640208337007629dc1b180e08077164c1c180d30a86163c2af85630aca1514098847d02da196c62c803b081e107406685e91071010608c800d00b217342ec85630ac20c2c1ad8c31065e2e5c5fa83bb00f22b1201dc9db01be20f2018c009006229bc08885610abe13542518a7314f208140d581a90c3a3c045408a8518ae1452018ca6f022200242b0855f09aa128c2b1830b06b629cc53c8205035606a430a861d0bb23c0403c8a5b00922a142b0856300620c9c1958a81151a0dec18540318ac2158c28a831d15020b1418840098012003601a804114dd002608c811101a604c413a80a1007600c4004833d0ac2158c024832307760c4c070800d08d630c454687130631003608c811101a604c413a80a1007600c400484c3067a15842b1804906460eec18982c50abe163c23e85651c7628643b48765086623fc5218a450ca6035c22481bb0205002619180b5067600340218008801b2a045b18baf17d23064102861b0a6230a41488c0080130fe40048a8517da2e3c5d9805b040a06ac32185cb0b9a02a475984a1001a030405f81a905e21204147400987f202d4163800906b60dc417680a70c6e016c75880e31511002612b805b14d629cc5378a790356002454b8291074629f41ed81750576118c2da819e84af172c2e88eb1094e2afc217838908c60f6a018c0d30076130c13a813101420c8c0888119078a02d419d803116ce2d8c5ad8b5314d62d3c1fc8043040a06ac004864300b62de42e88291094e2d7c21882570b0100c60a8832302a600c41ad866307a5029e2e585cd1d6212840538c1901c63072053c3f9014e0bb41648c2c87a72cdc5338b3b0086029c591805a806302d42c98513010e079c0fc80310cc62cdc5948b2503560f4c02d8a6687a7172c2e98eb10c5e0f4c0718b3f09f200245a543c5822209d401d84c302a20c8c08c85610ac6164c19e804901c2054c1dd880d0df60c4c04e809f03ce07e416283c5006a016c2e585d31d6218bc18c83d397da2cec106837718090f165398a6f150a160c28c8a96877703841ad837506c62a345448a8508d60e3472880e286c700d402d85cb1d620d8c0718c3108d60e2c1dd4363985a30fc235838d0775038602485610ac62d9c535803500b6172c75880e306322dac05ec375062500ee08c832301c200d402d85d1094e17342ec85cb1d6200ec05e836302b20c5e5b380e316d502f601a8323017a0fe471d8430817b02f418b836386460d7e56080e315790c5e03b8095062d02f61918b9301c602f218bc32317d22fc419d80e306be30c2070c0d302da15842af85930aca29ac52d84c302b229bc0ff8a79102e07bc0488812817b2af45c7809517d900ee19f80d302da04c42a1854500760334207403b82320c8c01a805b0b9a3a442ec858f0bd200ec05e80e10c1a11f41d5831706c601da18bc33b157103862f48119064600d402d85cd1d22034c2ec803b017a03840b683c507f20f4c18b8ab915460cec0b8861f15890c5e598831687a715842af884510ad00ee5908a9f0076) (ReplayFast.packedGroup 6 0x4cc2964057800e0d2c232874100ae10b2232c34b09a6130c02b8778885b1304261874480af0d2c21680570ef6152c2288464885b18343bd84511cbe0a7c38c434b812218841a584d10f0a187c3b8842d0efd1886269834a885b13cc2168520869702440038a2304fe09dc37e834b161e19ca1a5c68706962f445d0461f8122132c2648a22853b0a745888e36869709d4003834b0c3e0a243a2461f800e0d2c53886fc8c3729b437642d381060b4a1a5c34b0c1a015c20b845115a90d2e1a5861b00ae152c232870115fe1344381461b85121c1a037c0f100dd185e2d684e714fd1836306872700ae1dec2a584510c2e134c39e461788ca2bfc399446588ca209a306c73909a21c9a302c04b178517a62f485208bef01cc00045f580c2019c682418185d20daa0bcc10502e605e40c08d828bdf05cc30b43c18722147c1e04125824a36fa2f5c04f04120e6c73e43dd813602bc1ee45e986ba136a02cc035024e01622efc06504063a7a2e2c189074a39a401589968b6b073c417459d80f23b1c42a445d88ba294a2cbc12318d915a64fa899880bf017c14f82a9103d092e12587f301be1e8a208c3e7082114ee14d8ea08a6714cc42380db01b223b2299c7f90f1a037c3d5452f85420a7c456452d853a183a28cc19b1875143e11886aa80df01bc58244fd87da244c331841082a7054c61d44f1853e3a82077c2a91cb9039607280ef005d12860b98f0a828f158c0a3425982e6096224fc39316690e2e1ae838a863f16bc18f4211871a0842233c03300b907d61cf81f48883139c0ff437580c21ca218cc3e7165906160c28e8a821b04345e44215825a085208fc11f1879012602482d506ea0c3a109c21306320cbc19583271989084e1098441066a0cc466644419c320cdc66042138426386a06bc0d70cf110ee2368bc7087910be11084fd0a45035e25080d711c210bc4758323088223ec21d83d5116e1324185442f81ae13c423384a1088223ec470890b076e10bc464849f177e2f5c40c446f89ce21d206bc50f11d6134c46c844108de23ec21788c909e2242c1dc8b0b1c721e9c06b886689e3132448084d311b212ec482848109e2125a287c4c91202134c46c82e708ce13661fd853b092d11be267890b103210bc464844111f6119c24f83b90941119e22088fb0aea119c26688d90852106c3d388eb07ce0f945c2841488cf242c22088fb08ce23c42298aff08dd128626988d888cf134c22088fb11b210a420d87a711d629941f68575025e1052217c4a111d6143c1f384d911b2110447d8285121a1464485863111c20edc217874b08cd1286287844111f6107420f84a08a1f0a14287452b88a611b228cc51909b22c5228cc4cf0a1f1614486425d8ac20972278c2dd05ce191c47544d9888223ec213842909431284486442f88a215a4217446589e20432181c30306b110be217846489430a1c3d3446592162bfc482844111f6128446c8e6508c912864858aff09862412220ce3b121a0a1446482771166110422887491cb911ce2768874888311042d4867888df1304482446796ee2412220c67909821104482842f16ee242a232c4c11219117e2b08b1a8893139c723443b898a12ec480862d120910c62b189ca885f133c33c42138426389a204c4eb03f10fe61fc8a570a0629621fcc4f509f62952170c1ab00a607bc01e80610c2a0b842ec844f0892025406a81be87bf117c20443d3891e07921afc4590cae0d7c23b42d9882a031461041a189021a020c6c3e713320e04025830f00560b6416a840f082a06340978afb022e068400585fe878b0f141e983f908c6107461b84c307be229a216c3ab067a109616e8a7487f313041ef84d3110d0f7e27d852108ca2bfa1e9c3c5110a134c44884c3111e13ec5bb846502190f1623183230836109c1dc8c3709822ddc44743af85ce10021c2c50318050ace0908596827f0e9415940e3865204fc071432183a22e6218fc4e7144d021e0238086863b1594120893d0ab908062a1854904010c1e1db852085bf0c1c1ac42d389da07fa159c2d512f5092e125884301b22392125c0db01ba205210dc8ab113e0edc44542198312399a109c3190666333a105c20b05a5055e11881bd188e07440f981570495071e77182b2836313ac1df419f85ba0cfc1c2418380de2bc20bfc38f03060aaa0acc37516b902de0cf82a105521ef2035c1590b89003e1b88a7b00362b32002c371011500066768ce919ca081403585cb1d623acc18f8001000a06a4007831c800302dc000406b98b633cc197864d19c500060008cec800b12ac002400198b60b7c0008cf119d233941028c5b0c36001610d8cf6800333a4672820518b600041098321065a0e3467b847309460014673806d043202cc02b8cdd02fe01ac03386710cd633ba0bfc17f036233aa002cce518b633a4102838d065a11cc251821319ee0c84002851b19d506c654e8a9b030233d4311852b07bd01ae027843a800b33940d88065071a316c1968ce9040a013c21d838d18b60cb46748ce5040a01ac0e3861d1d66172c02e80050c9101ae0bf8cdd19d23394102825300d50e9e0d5803700ba070c1b0c4d90ba50c9601b83ba864333b4672836119ee084c62d421b99ca33a4670852d09e20eac0008053040a316c67181ab19e604b432185dd04a6172c2e98eb30c5e))) (q (ReplayFast.packedGroup 6 0x216a075ca99105d039e13e827f1c76036c00d87cf0f7620143cc84bf015a201a06dc01b04fe09ec71d892712e208dc06d868f039a0a4a06dc27b04fe38ec4e3888312e2006c4e8848303a2137428184bf1399028e06d827b04fe38ec4d3801b0146291c4c989550dfe227c273817c8147036c13d827f1c76269c00d827d0146039c34781cd0a5238dc3dd40e781b609ec13f8e3b134e14a413f827d1c76028c40487990db21eea051c0db04f609fc71d89a704fa028a06dc27b04fe38ec00d89d1124e25c406d85831105036e4d389270dfe25c2051c5290f9d02664e8885d02ba291a00dc01b04fe1c1a02cc9f713ae0d044f2401b8972026413d8e3b04fe0fe415789a70292006c02c8dc303ce0c8c1228dcf197e00dc1b0805c80b338ec4d3805901461a5445589d312c62684056c29d0205028e4e68a5712ba302c45340998986006e13f84d50132006c13e80a304a208f42ac854f0ab612c405681170829028e2b2824f01ee03cc07380fd004e0b541f983ee813309ec71d827f055e0d2c4d380a280bf271c11188a080b3228402c89c70542256a02cca510ed6271a00dc05904f609fc13e801b13320d2c157805f01320c2c051409984a208b411d8099041e181c24640998696017c27e8e3b054d006e13e827f04f6198c00d406d901213d4405401b80360abc1a5805f0145016613f84d5094609fc13d827d01b601b418b83450b660914157834b00b2054453f8e3b134e37346f88dc11976007c68f837d06fe0cca02cc2af00be37346f88da91b8232ec10281ab006e06a430a8eb305c2113c2e58d1f037e01642ee81e71a9e04845c085f11ac901b62d982af00da0c5404c406d80da090412883e7055e159412780eb01f238ec03689a7021e0d5206dc27f04fa0f5406d83170616060c2c286a10e02388206dc577031902963ef82f50fc5006e00d80fc8147028c06d86ec8147380c65a832f1c0901b671d80a3014a01b2153c2a70d662a2c37d40db866a0c9c65b405f80be1c2c17680db016d01b628b806c862b38ec4d3810e80db01b415787830daa1c943c489a70629071653a8a8714a9070638e873e8007070400181c48dfb1bf445041838616060a210c4f514550ebe71d89a685db0bb43858421075d1c063808703143d1c1e13d870689fb116427e47079c760fe44d38e6d0e0d10864d384210e17247414f82a112211c1e71d83f9139a20ec4ae470385c60b9c504470185ca0b9c4fd46fd8db2293a37dc6fb11211b4e71a86d28df728a40dc898286670ccc65d41839c76060a376ccbb06523822221c68b0886105a370c2e914551b7e71d83f88d67215c5198995151e256a153c6b312c105c60b8817303922b6415343339c1a0ccc70243118f1e22442118798805700ac188418387aa060a369c9f913ae0edc4f446b390ba267c5478a3c870f1cd41c346ab9c761faa350ce35141a28ac45b8a4886c30d842f940fd80960c4200dc02b003603f234dc1ab05c2010a34bc4e910e90ece1d98a0c8d1702c45a8468787f22082342c2e709b10d1e2c4845e847f0d1c11f85fe8cf30fa433582d507990b3e02a82cf0d2d054e2788153039d19ce16e836a8ce301b403481fc86bf0d7c323405785ca015a0d8c347036119ae1f48c33072d185e2c486168cc715dc1f386288cc315944e5465b855e043a2fac0630be9007e019801e8cab15d40c640e38072038a320c1770c811136033844c8863139c218448d8aee156425842418ab6093c120431380960c4a16fc2e705ca1fb2120cbfd0476123416f82408bcf179c3be46538f6a0a843ea46498ada15ac4ab464392a610744a044e389c615844b2418b831e062c20b463785ba2ba2307c4510c1d0a6609b82988c530b644cc461f81fe00021f8c3f10c3d18862758e4688bb0f9c22e461f8af624b2306c1b703f10f7e1f683de891f2cb4017448d81f21832003c48f0aae123400384068c370c6418786468c1f0cfc492460d81d600ba1f7c3ef06a914b60cb870a887710ec71d893312fa14b42c1caf70aff073434742659332191c06982648a970aa4370452d93ee1b64444434b9c7614b44f489ad12fa24cc154857116b2168c4f284510696244a296ce3b087616b44be8933055215c4613448b853615fa132c26502c111961548e5d08a2183c0998396887738ec4fc893312fa208427a89f6884b13d462743db836e078a072ca7b08f9001e00380e486ab001c1aa431d800e0c721a3c007091509060038240847f001c11f40b3800e02ca017c007005d0d0e26087e485eb0ba43ee418393f2275c03789e9076e388203ac07505ba10ea055cbb11d4102662b28e3c80df278460389ec80af0ba44d2401d85ea0e02003c057050a001a009c2c70b05001e21280070306015c2d88a9312320b0a003ca23084a004c00380570156026426884c3099609bc3c287790e0e186c36982d307b62a4c2288afe8027109402b80130d661bb400e869b04de0554383401d8506015a009c0570026119413783430b01004e212806f003a004c07d899880df01bc1a3442584f6015a1a1c56d0ad6130c38040079c76001c1a1833d0ee2130c21287788687132c003c0071826015a037c057003a004c350400794461194003806f0d0a0d0c345446580ae001c339828304f62e8436f80dd039e1c42216c451152501be03789988697) (q (ReplayFast.packedGroup 6 0x49664a81251ab50bfe06e83fe8477006c474420386b229d45048a3315e6293a0d6c203035a1d5a05bc4d70aea02dc1e6823b08a2114c17f87c4847713f43e684d7098208ea05bc4d709a602dc3e384c909ad02de28b801b00620d0c05b81bd06de127406982dd05ce0ef43e140b7816e135a28bc3430f821f2c5a387c7098e09043e644fd899e135a145c01b0515135e71d87ce816f135c276887f04ee0a1405b865a89af0d0c260879714ea135c16e86470f21135e1738a7509821e5a258c5ed03f10d0e1a187e688eb114c2d243438d560a1435584750ade0d0a23ac7d108ea0bd427a85a1053e1efa254c4cf05e911d626786aa87d305ec34b439d85422cac1ce82be83ab05d40ea43a58b120e92002c0b50009016e19a805a877738ec487431186460c421cbc0dd162d08f611e8250850f00dc1dd82de847b132471d84c712fa15a44be89e104620bd41228249047a12e41ac8c2b050626b2139c153135909461f484cf07d20944497847504e626a2128c475135238ec4f685ab09521144128847513520a1c254845104f623541cb8977026619a2128c25108f2279a143c475135209ec46a89dd1c7627b41438bd10fc512a6077897688eb12a449782f508ea19b44f5439d845e20ec56a8a6d1cb60e740bb863e88eb38ec23a44a99c7609dc4f64475898227b21f4ce3b13d905761f484b101ae11d425488f7090613d46278a8709da057446f44b1899e23f223ac475096223f406b88f9095223dc3528862896338ec26088fe895338ec26488fe88eb38ec26788fe87d338ec47f435d9d3214841ae8496879b0f3471d8992879b09dc26084c9131e134c4ba8991003622f448a8a7505ba0b9c1d78b4107790dce1f483cd06e619e2059c47501650a9e153886c87871bdc5a24031878600c426082770f361e943d482850cda1e72018c031099e1eaa018c4bf0061124626b80d6891f1e8453687b081f303e4404448d8ffa284c21189e488af006c46e43f38a06035a1a8c35111690fbe3f887530f190fae43c829f11050a9e153895a87ab0074247419f89ea067a1e2c5330c3d031e2b08620808f011c063816501f50f0e71d87aa82d7020c0b581fa83af075c01b85e4875f0ebc1e189b2875f2db41d782b907aa0f1450b43d5899e2db21e2c9b3185626021e1c28516d90ece02783351cde016a1b1c5bd06c6189a02dc03900b50e3e0278177071e177c2e38f22833f120c0cf43af898228521aac1e1016224f20b5c16b039a27c216dc29f05b505ee27585530a9215442aa85890972131c0a483550216002c0ac81fe82e305c40bd43a58e9a39a21acc35913350df62bf861086b30d641bc89cd053e02ac1be437f8a6e2d621bec85b06f2054c4e6437993360de452b84c706f90de628e837886fb0de452a837d144a13445268a8b13e50df61be837986f21a1c4ae437d86f20df42d784e7063e0e9456e83af06fe29121d7c5631c8e002c345851b02150e961bf875914890dfe1bc895d06fa0aa42b8831f16b228e21bec8a706f2257452a86d913350de6138835906f2073c4cd437981a609a45c8899914490d8635a84dc86b3006c48443558ac20efc2c6855c86a3209406f89448697006c06b43338bae01da18ace3b12c50c0e71d85328497092c43442f585ea38ec4fc42ff87da103a17ac27705ea0a243f442f59262006c46d8bd10046041c4ef419981b2066473042ed935a0a7c4be42e180aa019c1c98e9e85bf081433a42db89ea14d42d2843909e10b3e4f88a82854f06f415342c5855e002a158c1bd0c690a9e00d88b482531e640e887ce823f1164549402b8b320b14015811f025231ca015c2c50b2e31ba00bc01700550a7616d835084ff214c3cc427d874a1182020c041101509ae0e68b9881670f0c059408b8f321fc407f8533011617dc3c6407587c601d2128c45313c5093e42e80df1451092e44880df1025090627a86c0833f2a1c0cf84da847b2eb446e423b95fe1f2207ac0f50c0a0d6211cc0f5060508b61dc8b76843f1b4c52483b313f1020604082fe8417304c1bc837b0562391a0c1c183186902ae05581ce83db0d3c0ee8166838f15dc20c8557104d06fe2be85810ada161402884c311a5064e3f787f705c61f8a052c2df014900761f5801c831b054412541838652308a0bec81102d1057627a85e8827b13ec360411787320b3a087c6370c8d03f62548632804f16b442c4025804a009c24840f98ffa0d043f8405180a21612079ca4310ae066c4e3401b84d6006a075c3c5113d01be380806e81cf1b8450640db9b7e378466c8d791c0216ec70a40ad838e002a051c6490b0101462c0856b0ada190a00dc01b098e09ec028827f075d0146051827b055e006c02884e701e5014613f8e3b01b6028c13d82af0036039c075815101e6139402889390e0a246c384895b10da258415f819303a20af45ed81b91052087c2828239068204f46224051803609fc71d80e701b6147407c86fd057e064c11b8571057a16842d18209073a31440288af700ca082c056889681f3006c13d82af014603ac07984e504fe38ec07380db08c6267c4ca887912fe0afc0c980f90e421c8c4cf8571057a16842d1821f0a0a115a07cc1ed0eee260a079c10f0cc103ae07380db04fe38ec0758a99104903ae07380db1c76006c13f84bf01d62a644098857015a) (ReplayFast.packedGroup 6 0xa2016c00f0192018c032869f052e1a8a014c04914d21d82007c00f0f020264007c0c9014209dc007802900ce0b14157802d00b21b0c37982a101061c7c1118dee8107019c03285a704ba1c5c414871a80b30454016c06300b1003e031802d001e01663868ec30df1003e0078451005a016456a86f2805b00a400d8083005a1b0c30986b881071c3430986dc805b03dc0078451099e016438f8223058209e4341400f81ee019401680831b42003c386819d0d0609e415786f305423792007c065010600b400780611a3605946a580b113321cac05a82af0df20aa46f240b584da09e436e80dd0d1102c6041805992d215bc02c40838162003c067802d016a0abc04140b581ea09e413683650d9e07d407b857506a6061c05a40cf801e00b42ba806100ca02c468b82af030e09e405ac30d03ba104a058c0b104ee02ba058c2a11e1102be37c829f0de5020e0328d9b0106378c23480f6805b003c014855f1dca036c223857507b5003e014800f03c2078c058802d1059020e1cf81f506e202d426683d680b313040f8400f80c601946c4802906ea018c032800f1b0e03dc2348d7a8053016401480af0bea06140418416815f020c02c8029019e0b4c032806106ea2abc05740cf80b21d3c067896701b6020c014806300c22ada067c0590e99020e0148083031205a2041c059005209f42ba855f00ce018456185f5019e03442ae846100c2019c0328d1901620ea41e981f10cca345202cc2d30b1203b4014806300c201940848083022633fc35b80591a01044e2c480ed0212020c014806700c201940a181131a32259c68e805980b220c414f871e8213018c032870d10de006c36e40f78e5e020e0318065052e0f32014c06700ca00a42d38109010603da08ac06300ca0a5a077c06300ca03ba089c1eb088e0a02057c1850abe15d43338419053a02bc18641098ec2137c3b140f780b2018c032883101df1cec14b871e80b3019c03285c28053157c01480590b29028607780290141036e3a68a211ccd00a6033806100ca16241b38029155e036c561402986ce00a42c4808301ea085c0f2800b0162191207ac36715b2019c0328b0117a6178c2e28bde81df16a4033806100ca02841b38ee5155e2f4c74e85c508f5028600d80a081d3133c264876e81b728841d240c9850a0122059c14d06cd02861b2887e813320d43b984c70b6e1e1a04bc4b503e101a625d81f080b3006c1b2404980361bbc3098722805f2b9c56b851f15dd00761268abb0f9e03744c14007803a11dc00e8025000e2ce405184c713322234208812f0be100760038025098e114471d89a70b4615c42d2809712c1001e323802f06be001c349813f00b1001e017835f09da191c051800700920db41a68476800f0094051802f0132028400e8069055e116c16284ed09aa02cc003828a816715dc18c899907ce158c064831d02290286017864706f611da04cc025058a00bc27685630706392c32380a3004a104423c85410b16028401784ed01460f9c2b183d509aa15dc2a7408796920572017c02513320a2c097802f01460f9c34c844109a9016601282c50861012e42089b103362812017c9990c8e00941458015025e021c60b809f01a6028c1f382dd00922e2434c8417005e116471d8202805f105c22883e70d32027c04d8015036a04cc71d8359026a026200ac3e7080e0f9407780250516012c1f383810146044c07b80ef004a158c00a86f705f2042200ac025002a02cc1f38381022603dc07480f50146158c0178059036e0b4c20483c280b3044c0518059018e080430d4059809615dc0a483e7016600941c080a307ca03bc06d840d0be2244c0b4865107ba056471d83f906f2087c7168cd71c52016425540db809615dc0a480b3014603bc0a380af07be0f744bd8651031638ec1fc821f1c5a335c06d8e2900b30cbc02c414787ce02cc1c081470cd60dcc04181fe828f00942218577082e012c0a480b3152a028c08980ef1cae394c0da8aa1071238ec1fc821f1b2a35d470881911bb9012e1f2811301de0094025828a822b00941f385630aee051c306824282270f9401283e70a920b62077c3e5004a0f9c2ba862881670f9401283e7171a02cc2ba8414816726640b281f707ca0094145899902ca2044161859103fd02b623980a308be1952051c4c31c76028c269864705ba0712051c4d30c8e0c0400d802507ce028c5ff8902812f13d44d080ef12c5012e2d7846e804b19dc24482610af60f9c2b18113009601a401280970ab9012e1f38a610af60f9c20a83e7009609bc0fd811504ee122431889990eee191c1798113047203a401785630af6097c05681b701a6098c16e81f70d1e1b6c5d2807b02920874059842b040507ee4cc83e7165a14da089c4c3009726640898489009613b41f382610b1a158c2bc861a82271224025827709ce1352025c04b0af62622025c671091209842bd83e70ac6044c323804b05aa0b5c187802f036e07ec29bc01b0a6d0b562c4855305aa159a2a9cafb0015153e0db81fc89130c64130817b0bfe1224275867107e208fa29bc3f101f509862bd83e704c21052215c7470b0a00c4215815c8a532aec05b4299839a0a6228dc49d01fd05f60be81f68957389c71984ab1bb5145e00d83ba89fb35ac66481211b650ef60b683bd00e219ca24ec3e705b1)))) (q (q (ReplayFast.packedGroup 6 0x29a04ec09d00ae07e2053c9ab185625e204ec14304a2029c3628157029e047c01084cf05ea03b427d85230d2a10bc07a82a51d360272010c56f0902008441d80230542267415f80c10a16142408d80b0814f09440538157829e006c430811f099e2d9417a414f823e0a1443d814304a2006c05388c081db120427d856f095a0e6457f4057823e16340a780ed05ea13ac02b801b01ae13d427688cf02ae09420a7c13f00ae006c46088b910c20a7c0a3876b05e9015e0a78057027e056c08f84a900ae057c08f84c1110e30ac438415f96c206f455d84f512f1056e24c887a82b313d40abc48306b9015e08f8277023e163407682f509da04fc02b892913aa2eec4d1405780ae0a2408f40578686047c2c680ed027e055c0ac815f02b6015a0afc13f02b60bfc048415b82520bd20acc3971255055e08f849309da19520a7c14304a10536260811e828f133c08f41438992047a09fc285023f38ec08f4135853e02aa08fc11f08ad04a6336800e823f04a441f811f12fa0bb4055412992fa047c13941238642016208fc26f0875045e25c840904d60d6208ac1ef0449044e1278248821f2aec4cf41098b6a206a07cc995037a22fa07bc4270836284a07ac56f09f6120408182df095d024607a827701ee26d404889b70e161a5207bc4c101eb38ec4dc4091897e26d42678091137102b60ba820703aa129405640c782f6031a007c00f073903be007836281d3003c1d940db801e045a068c00f0bd5033e0078ab28197003c32040c9801e05fa05dc00f04a902d600782b48167003c21b40b1801e02ea056c00f03b102860078e78813f003c155409d801e1972008c00f00210266007844a811b003c44b408b801e1702041c00f1d0901b643e8793112501a626088ee80cf29d4279870f0dea14841fb864a80931a4450940418b1e0b0c2fc401d90be13d442e400b80320074405800b00822dec404401d80d2002e005880900921f6c00e85af00ce20142598359090e140c1f4812909b9019e00d8031001601243ed801d016e08c427285af1012120c0338e4109360b4c3cc40679012006c018800b00921f6c00e80b704621e340ab8799063e1ff414c820e803b202400d8031101601b400e8805161214845438e990f320eac050401d9672002e00d80990116202c00d8031010602dc11888090f3201243ed8067067e06e414d800b09c609fc00e408b8106202409480b7003600c4437813317320d640b38bcf018a032c34c408380ce020c16980f90812073426b8067067e006c1678030810720143fc880915c60b4c3f8406781060734404808b1016131c033408b81060734404882917320164402408381061fe400c868f0116201410781f70fe20104038818081171024041c8090252202400d808304fe1384243805880cf20a440240198036019c04b80ad01f202c43cc83ef016614cc07f808b078a027404f808d0c8a00646a68d4503be07a46a340b381621e6403380ad01f2025c3c6810f0fe102c603380ad01f21ff43f880970f1a01243ed80b10166201405a84e71016028c2f08342816b0adc0a680b7026e0722059c4eb018e0d5c0a740b1812e006c04cc0310a66073c26b409780921f6c2d8809701320d1c00d80310f32202402487db016e08c40dc80af85360b0a04cc0670fe2202402487db0ffa02643fc83e3085a38fa04cc06701f2025c263880b0fe2191c16e83010b9e0d0a04bc097183601243ed801b0062026409980b70a76273a04ccc4100ce1fc407c809902d201c41b440998266019c07c87fd00921f6c2d88098812f025c069880500ce1fc43fc82e9015e01243ed80670036025c4e484590cae2b3451a40af8e861ff204bc80900ce1fc40b38133012e00543fc80ad07a21ff2056c049023e1f6a04bc1670266202400d80310f32311c26b4067803600c403382d30f3202b404b8804815b01243ed80670b62158414684e90aa2082c1df406789ae019c00d81cf0061028619f82dd03b5025e33d80b68107006c294803080d3131c40287f1097e0d64268862d0685019e00d80d3133214ca032c0d302d5018e276842480c33a64307859e8093012426b405989720d62024c01b006201240a9878c80930a7c00d80ab006100b6471881b00e621a2014c125024604b4640400f9c76006c014800f005a018c030810702c100a601480590092006c35c404980b200a403286d1099e0122032c059005a00a4031806100ca19fc0cb80d902b5019602c8029009209e435f84c10cda07c202cc05900920184032889d03e603a202cc01b0092133c44e86e8801f003c064806300c21a8c36e88770e5500a602c80670052020c03483af00c601840b080d307c2101a034c96f0ea9019e02485a90052019c03280a10bf6025c03440a180c6019c3ad8099984a10fa034c06700ca137c2fd80690bcd020e02c800f0d5a01242d48029001e1aa4059806300ce207405686a680b300a4007806300ce01644b986a880b3057c01480c900c6019c4b9872c805301240148059099e1df202cc029005a0124064805901de020c262815f00ce019441487308107018c0328083052e1cbc30b86dc81071b5c30b83cc80b3019c032861300b220a438b40598052184c263871e805300a4016815f01920124031806700ca1c3439b853510de0aa4057826d0db900a6033806509be) (q (ReplayFast.packedGroup 6 0x10c15c826f04520c5431585c70c9a017401a88a2808700f4000800d007e01342af80430bf2094c1438b97169e0154035ce3b13a50156102804f01760aec72f855f0b1e002c0ce847d1491010e01e8001001a00fc0268205023209d479185cb0ba618bc113806b00aa2dbc2de80430abe15941dd8eb308a211dc536855f0aca0eec2b08563037a024c50e8a51148215cc51d4055807a0004006803f009a081408c8f230ba618bc11485cb009e015403b80c9057d01de13a806b040a046479185d30c5e2b541144055800200fc01e800d009a081408c8f230ba618bc02780bb0b7a0152035c55f06290156000803f007a00340268043840a046479185d30c5e089c0f3855f0aca158472f8042809b2ee45a9804d009601742e585d30baa3a3c31784f70b7a16fc5d58bc100aa09d42cd8bc504120e441e086c9032a02d202ac5f904a6098c2508afc809b2d4c02b858f05720b0c025805d0ba6175431784f70d9216fc5e28bc10986188a025c03716f9010e5288c150abe15941dd856114a2010c02583f501d9012e01a836e808715842af810314a100fe01f8001151a163c2af847d152229ac2358e3b149100fe0068057007a000454684c30a3e052454b400d807a00042b0855f064600345468a73007e2a0453784d50356128c021869b0c3a296c78080bd150a2a241c682cc807f00040068a8d06622a42006c001007e012c0068c4a809700fc19185610abe000426a84a318622ee401e8b9701261a6c30e8ac51e0202f40888c3e807f0cb419b8c34807b00045fa8a79007a1744252855f007e012c0268151014e04bc5fc8b030bde2d6a026c04b00022fd453c8ba7007e158c2b280ff17ea04bc5fc8b0316b601340b982bd0429012e56b800917f100fe01e85cd0bb200fc56b812b17f100fe08c85610ac615944e480ff02a2012c5588033007e01dc5f4835b0625012e08c85630aca2f340628b5b02422c0a01ec03d0c9a2e0a01ec33717f100e60008a8d17722fd45cb83250125004e2b0855f0aca012c4e34005973e2e1c3118b9c800301541918001000a2e6c19d8c2301322ef461a85430a8a004c0358c54800b001402a8079067600e4191805d0b963ac4759808b064600f45f68ba717d20b1c047403d8646024c01e8515175d022e1918b8f0a2a2e2a03cc00100f2150c2a28415094638ec00480010abe0fe41a78aee80f3128c2a1854500d7188c2074005800a150c2a283a1081d001602a833b00020c8c2618609000a2a5a02ac5610abe015c26a84a300aa2a443a88a6f14f215842b1830b06f60d6c52d80790bb61b2c0498a7280ab15842af84d50946015c2b0856300d6022c02a403d97da024c5d940018002130c01e40998646128c5488c35067600dc611805d058e172c7588eb3177a023e0d585fc807b000425185610ac6015c035803d152201565fc8c350652308c185837b158e1a6c5de403d80ae15842b1808b14f229f4542820700aa0c9c540830b06da0dec1ad8a8914b60e4c01e81ef011e05d4535408b80ae15842af85630b260cd41978c1917da0c2c1bd835b03fe2af40f780fd02320c42035ca6f171e0cbc5cd405b884228a2000c00100a3150c2a2840e800b2a045428a6f002629ca000c0f500720eac2b0855f09aa0c8c02d806b00020f1c002805d0b9a17442e985d9094a18bc045835b0b1e0b0c03c809900a22d8c5b38aa306e2038c5b540999802301455a837101c63022028c12d0ac2157c2b1856502ea0aec1068659034a02440a8841d01e6012e0de88cc800b157c2b084d5078e0d6c1918039150229ac53e8a8514de0a3c103817500a201541638a5b06e22a241c982e101de02840418eeb0c76203c18d82ef0d4a0d22000c0390ac2157c26a832300b601ac002800100962a045358a7d150a29bc1478055058e29cc0d580b30c561b2c04c83ad02de02e41298a63025e18e2059c207041a04540f386bd14b5012e2af856109aa0c8c1d5805d0ba618bc025808b971e2e1c5a781750b7a04b40688520809715842af84d5064601742e58eb30b1e0b0c0258b5f16a60a1c0b7825315ea04bc2fc404b8ac2157c26a832300ba174c31785d1094a172c747812d0096300460282c717560a1c10280b304a602e42fc812f160e022c0618393166630242228218809704b42b0855f0ac6081c0ba82bb0cb20694048811502a2118c20e80e901e6012c24a868080d72e6c5488c11186a2dcc103817500ba02d42e9839b072618bc62a8c430a2213e45ec400580122e6c5488c1116e6081c15d806b0a62049c3008005158d03a66008ab90cb20834002c15103ce144a000c03915a22b7c5708adb159e297c575820702ea0aec09680e90c0208ac1c981e703de054457280050001016e2c782c317d229e45fc8b5b17ca2e0c02d85cb1d662e9c1d6816f04a62c0c2fc8009025e2b5a01cc0391502011453740518ac6157c2b084d50646164c03881ef00f216740ff85db0b8e119c548823501d609d402840f58ac2157c19d84d481db08140e5805c807300e401b8b8a8183032c2e540b1934213d44cf40a79c76002a04ec29f08a610f45ac84750a7212441494057823e015c25a80570926006c04e823d11ad015e128811f099e0bd4053809d00ae053424c8887084a27ba053c11f0036027426088d6813b04fc251814705ea0e1c04e81cd1806) (ReplayFast.packedGroup 6 0x240238037001a001c0048e3b009628cc021804901b20dbc44d404b801a002471d84c7147e010c4e08197009203640238b391406058c0388073113613ac51e81fd0492073429e84848093006c0048048808f002400d804700932dfc47a40478232010c00d818d00120c8c71d848d07fa284a021c00916fe2142004c00d001220cc260884b099e09dc427866d104500260048999003604642ba82770a35002602180d9008e108c13b84c9049208bc0044047808609dc0aa893a8087006c13b88b1001a006c461852d102900fe010800e806f00fc2678036807f003401f8e3b138100fe5b88e3b131a006c01f8519102900fe71d815310a100de01f8037131600344df8519109d00de006801b006e01064b58833118608c40e7869101a626640484037807e0104415829f1c7600dc42840418336010415f8033077202a2020c19b187638ec4c6403f8036057400683cd1376054c424403d91e6130433688ee807313044a54037909a13d42d0856f0982212a019c4d300ad00361428e3b0026003400d88f510a2263411880250091004e0098a3f131a00cc01ac4c7146500ce44d801f803619ec47a40139136006c47a8013146628f425c835906422632009c1bd15762632006c01b050a38ec47a8951003e28cc5a6800d00ae028c009400d801a38ec142801f146600cc51e84f50d82018c5014033850a38ec00f8a33005f006c47a84991135004e71d82850036004c47a401f9c760a1425c8359001a25444c684fb1041005e2658057027a0162006c285001a2da2009c85112a21b9c509400d9c76004c00682851466005c2738285147a12fc627850306b1005e1428b5480270a1471d84c7147d003600d82851c7623d2004c685129100165008a3703422842000c00509a20002002c009001a015c002832f066e000400b83cb186100260068057000a0cbc2a18545082a00242b1855f062e04bc5704005801a004c00f8a63000a00240978a5e803f04142a185450829004e0068057151a0cac542400d9522015c2b085630026003200bc0570ac2158c006c30b0019004e02b800d186a15842b1801700ae0cb41ad80510002150c2a28c4b07960db41bd8c43158e00cc20a86e3086a038424f81510665003662b8182800b29e4000855f0ac6164c2b2800914be03145e68a5b03fe29bc0f7823506220f3c02b400389a2015a000c00d007e000400f81191e46174c317828304ea010c02b803d019a00bc2618003006a001428f855f0ac615940098225040a081c5e28bab037e021c311865e802738ec0094005801a007c13a8283000203340178003006a00fc08c8f230ba618bc01e8bb90072081414382250ae616040094003801a015c261802f003e000401f81191e46173422785cb0086013c01e8223000a000c5dc8287004617ca001c03d00860004006801f019a09d401f81191e46157c017804f0b9638ec11085650006021c1d88195013d000e2af800d00ae130c000801f007a010c01f81191e461734227802f009e172c0028037000638ec1ac8b5300960a1a001c2230006070c0d78248800b08845a78b970576147c0658004806b157c2b28041119a228c493402f8002003402b801f019a00fc08c8f230b9614341418275008600f42b0855f098600bc0208359006a2d4c5a78287008e017c025c00d003e010c01e85730a3e00fc08c8f230b963ac42408a75042212b2023c51f16f22d3c2c981e703f20e9c0e684f9090213745b5838b092d00d606680350083158c0df40358abe158c2b28359006a095c3368350806b034c08c8f230ba2129c2e5858f02a211f40b38531006a0ddc608846b086500d628f8035178a2eac5d18623071e2f0201ac59303f2157c1ac851f1552013c10280cb008200d4002404180822f2a01ac2870ac600d42af859303ae07a40d683a71122227c075821b046e01d4033404197c2188c5ee402f801a00fc0698001003e046479185cd089e172c759814b15520a0c13a8043007a2ee45b78b971c7600bc0a881670a6230341bb8bd503a61482017cb970abe158c2c9856504ae088c15d824b0be630340fc8377168612c409d401f8086000401f800d00ae00f42af85630aca007c01a84c3005e2ee45b78b97024e0a1c005825305160c0c0df82b902a2118c0d3402f806a01742e5804f0b1e157c2b185650a3e00bc5a98b4f16f20814143825300820c0c0f68623011611ec08e81bf001500be2af8127014d007e0218001007e003402b803d0abe158c2b284c3003e2d4c0258b7d15a6017407f85cb0b9a054474785d9012a2aac5e68047018a2ca457e840b024229c4005401f80f2013c2b18565040a007c07f802f159e2b4432682870b96094c06580410c462bb200fc20500f2147c02b85430a8e163c2af85630b26159400f8b4f173e2b4404782c300822e1c13381750576031410a8bcd02023124040829100aa398c4d8408f969e013c0f6862315f22e740608f24803f0544102804f0abe15943268287003e172c2e885d304a61294317828b00820ae40f6822503d2022c12c8b7915462d5c27c862316d62dd41ca8acf008e05e2045caf5163a032c3118b1880f3157c2b1856517722dbc5738b9701fe00dc143815104a60a2c02082b903da153458940778986015a02ac55f009b38ec1ac40438abe15941dd8001007e003401e804d040a))) (q (ReplayFast.packedGroup 6 0x36c00580bd0972035a070c4b90079036e0048c0300990366172805681af2f6c01e406d846208bc036405f8046017a068c1330809010e263803c801f16bc2738043001d017600589870079002e00d800b00ba22943ba80d702a61db202ec34b001622943b6829f00b9033625c804c80b738ec02d403d9c7600f2058ce3b0161032e71d80f8819338ec08440c79c76048a062ce3b022d00b671d802c803b38ec00e40879c76021a061ce3b054d030671d83ea817b38ec61c40bb9c76305205cce3b0d5d00ee71d803a816f38ec10f40b59c76039a059ce3b04ad02ae71d86f0815338ec37540a39c7625c2050ce3b1385027e71d89fa813338ec44540979c76238a04ace3b1361024e71d885e811f38ec466408b9c7622fa041ce3b1169020671d889080fb38ec455407b9c76227a03cce3b110501d671d897e80e738ec43c406f9c762682036ce3b123501a671d898280cf38ec39240659c761c8202fce3b10d9016671d8836807338ec417402f9c7621a200cce3b1035003671d8a2a801738ec0178005133e002c42e800d145200e45478960801b0064051800c807338ec4cf800b10ba1d9c13480d680170d2c71d802f000a00640008a470e2a00e452c899f0a9625840e7803501a6282c1db86b1077a06ec138800a807338ec4cf802f000a00642d784c7007a00e442e8001008611bc00b8a471452282c174801b01ae0bfc2a5800b04e2258201cc34b1c7600bc0028039133d003671d802f00b2291c00685af00ae001400c804308de005c5938a2880b338ec00c800d04f6035c4cf802f000a000442e8039826e122c750400d9c76267c13d80d7046200e442e8059148e044c71d899f005e003202cce3b0072267c017846300b100e671d8a5900ae00bc00c8001148e1c541dc846d0cfa0054514402f9c7600e4017801b00be035a017ce3b133e00bc13d8019006a035a017ce3b003200bc52c80390002291c514899f14160edc00d80d700ca01c41b58181007a132c023406593ea05b201cce3b0032267c012846512c1006671d801b01ae22a400c803d037a043a00cce3b098e296413780390031017e12781cf133d017671d80ab133d016671d8a47000a21742a589610036035c0cc82750015015671d88ab09ea22a2004c009077501460a28004809f1014002404b87920012023c2e300ad010e2c681f90b16079c15c81a30596014c10281710586042c09c80828003031c00a8283139e07b4142826f05a6010c71d830b00de0b44000817d00f6011c1ec8c12808f0a1422d8a350746071c26a4043952611444e7829b1cbe0a1401e8283012e16c426889cf152607b40a882b90806006c0158ac90986034c1fc804309fa04940148d7905d60acc66c40439306073c476400d801a001201ec04b138e011c01e804f0086002a027c04b0506271a025c03d05720bc44ca80ab02a6215a021c85701b2010a024c4e50b5e003a023c04911420ae4023895b0036240c1178a4f0d8e2652024c01b0506002c4818015143e0374021402f8b5e00ba023c26f138d010e0e78994805f139c017403d8036240a01cc9610552267a01bc213067a015a01ac065039d00060008448804f0004013402f8002216200bc0011c79004e0008618801f00042ca400d826e0992002c00d002600140078013000a005c48f857112d60aa417d89bc80270a14006400f899e26fa002c01b000a00340348005001a133c4798695000a0a7c45d400989ea035a002c005007e00d2002c00d000a09e40068009099e253a004c00d007200244a3800d09f6134c35d8056801300342e484cf098211444a78aff1295001600284990069001601e8005001e002400a803500260ebc17f82e905a627f2009c00f001200540068013005e2764508402f941e00f200fc42900ad003e00282b900da30ec4394005800a00bc44a801311321a5414f8872800b007c00b800d09a6000400685a90572001471e81b30cb5001602b8037001a133c02b80050542253c49a82411299001600686550982001434a800f129500de01b8a2f13fe010c27382411461010e4a482a109622612020c29f06f900f60048135016d00de1698008806b007c0048135130900be260800c803f1324006401784ee0032009c4cf001b38ec009800d1406005c5198009005e0ba400f402f802e28cc5438a3c803f00545094017898e28fc0068017140500360068a3f006a002400f82d31135007e00f898c801b00240068a3305a600dc17b84e9060a0bf416e8a3d09ea226c28e898d03a200bc25c814900fa0d545f1402f80ae000427a802f1c8e270414f81b90a72168201bca3d09ea0024169889b006e11fc3ae898c806f003451984e9077d00be5098a2d077203dc116866f07f6148423681770a02036c19c40198d2a0162006c009005e067c51e4009801238ec00688510032054c4c64021876a015a004c2890011006600d80091c7623d413c88b1003200f400640199c76006c26788f5098e38ec00484cf1466214400c86771426037c1ff800385ce000a00cce3b099e00344a880190946003a00cc00d098e38ec519895100420d62006c00d00360102004c00900861fec71d8037099e0062021c01b001a002401887d3008604a43d94043801238ec01b8277003100ce1738056801338ec02180090065010e00689c110a2065c61d898c8013) (q (ReplayFast.packedGroup 6 0x1dc228804b00a2132c06d4015883e03a2008c005001a01a40018001079a001c01e801100ea003c5bb804d009e11b4228801508a60cfc054401585d216e2008c2d3000900360028035000a000c0008283000e1474053850f075e016c183809e800b000c002800d003a002c00c8011000e147400680c70029007625c8025000d0066008800702a201a403983cd00ca0274052847108da03b4228845500ee012c19f800b09ea14d426f8525015a07a45f7401189960032007c3cd076e01d2006c01f007a06f403980070a3a0204001850f014e09c406180551041001e0018007001e00440068081012601a2006c011001a000c06e80e88023000c00d80c50036022c0018007001e0044017400d800e006c001800f001a00bc045801904e2004404140198036001c004800d02ba02fc00180a701ce1a74200806309c6012401d803c80230aa4043400d80be000a004c0050005001e28b806f001a01ec0378009000e00d428b4007800e00f4037801b077602ec55d400780120b4c25c804d000e002a004c00d001200f405a800300360eec14180ee8013002c004808908110026066800780fa0e140e8806e8007000c00380090a2e02e40e7806e8013001c004801b0081002600180070042004400c801b001100660218007053e1694228801b00310046005801d09ea037c1268029053e0a8c03286910a7e035411983610a7a011426d82c9089a004430186250dca14e443b81410b3d00a62d085390d2100760058039003a0a7c27882db0a6a1694099833f00510086034801b0122001c5868153017d001e00d800b0042001c02c8097026a01d202cc05d007a056402c405d80b20084035800700ba025c03a8099046213ac6268c2e80bb13d402e85208043001c02c8091012a002c27a806d0a422ed41d58021014211dc25b8451021901b6571803c80d701ac003809500b203640518abb037a035a035c00b176e0162003c01b00d601b401a800680db002c035805900da01e4047848301c1023e035805909ea1d7203cc00b06420132036c00b0006015402c806b00f2006c01782db018201dc29a833f017a1692035c00300b20b4c03980b116c2028a02cc0030a2e000c035813500dd010e00d808a8007000c26380f48007006c001808f014601b4001805900f20244169804301290166001801b011e024c0514041811e024402c87670145000e00d800300d202fc02080810127131c079404385d2010a001c4c7000600f2043c2370372002a03dc767012501b605981ce80bb132c010404f89860272014c451009d00965bb804c803f091c01e401580fa029403d40138c8e009416e80f51332131c59c801f004a004c14580250026005400f805d009a15bc01480f101560094069801300d901761f38698803f00940748005004a017413d8029016e034c0098087003e292c0644029804a131c1f280a7002a12e436f814900510056323830506120052044c4b9039a03aa00ac013025e13bc2f8809b003618f400a80888157023c0718bf70031017626184cb07ce0e04012804d05ba0344012c9990aea004c144849c80270174264826f063226641f8805d1672009402e8677003603ec26380d301ee191c22e82f9002602ac11f40138b1a162c072801281ef009433b80a701f2006c07b80fd011e05741dd819d003e2fca07ec1cf00e60f340518beb00dd03e6265805d84ee017207bc097039e01d207ac00b150e00f2079c67b007903ae075804c81df0bfc05340ed813a14aa075c00b0dbe300a074c283014d039e0ae864f017d038e04182a1011d036600d808e81af00f425c84cb009a00845bb40af8036001a02fc26f00d900165498285003600140578006800b0a1413780d7000a131c01e802b06de017a002c28501ae131c01e80d90036025c017800b000a0ab404540af88a200ac2d880af15590366228801b050a00ac4e7829b031e3b4402485a50012073c05840d7850a09bc06b801b010600ac03640d780360a1422880d700122e5206bc02b004501b60368248815702ac0e7806681a329d401e4027804e064a015c2850036041c0158283060500ae137828301a6059c5c682850056029a062c26f010502f6228804a805300a40928d7902423362016c00901790066003802f00320eec3b5829f011500660038019098e00f4062802d012e2c7c06c836b07561b32062c007005e006406283bb0446149c23b40c58d26006600c808a815301dc0254019803214640ae40578846015a052c3b900ad027620d8056800b1164002407787da0012031c5890009018626480c4804f124c052400780c20eec045806309ce002c1f9804d000e001401380610776003c03185070a0a023c14f81e70152057461d82bd032a0232003c0610776003c047829f000e05741bf809c800f01841dd800f01ae00f400380bf097a2a2c02b406380c20eec007808f01ae00f403180050116002c14f85a11d3214e42d284391549018e00580610776003c04780d7007a022c14f8e990b420cfc068406181ae00f428e80630016002403b804d0ade29d40738061007503462d2853908a2034414a407781c601da073c4ed189d038e28e800901ae00f40058e99067e1b045438b7b012e0b741d581da80c7002c06b8005007a13d474c834100c6025a06dca770361035e26383bb018a002a05ec0bd0016) (ReplayFast.packedGroup 5 0x12006c0058005002600040038003001a003c01f80108027003c00e800d0002004c4008bd112ad004e00e800d000200cc00982ff0f6d004e001803f001900460098940800f004c50d4003800a004c01e8001001a003c00e802517a2009a000c0130016003c00680010012000c00a8345000e00444ac8943090200cc34082b1126e005c4354011800e00541a280030002002c0068011003200d41fa8017003d0046009800d0022001c00a80030012002c0108a1d140e037402384008043004c00380030902006401e868100750066011883a8023001c0018028800f004400c8009000d00460098019002a0d1400480010016003c00e800d091e1fdc0de8a7500221e4200cc037001a008c0058019001e30ac41d89168033004c005800f007a2f4401040158006002400c80570052002400c8057000f002c007801d002a001c34a40298016003c00e800d005e1ee200cc0130006003c251803d0032250c0e0883a8033004c01e800b001e00dc336893e801b00140148013001a002411d801d00ae00c2006c00d001e000c0028019007237c4015802910ca088c4834029801e0064014402b801e006401c8dcd1b8206ac6f882051976001400181e70be6182c75981a90046052470a4029804639b2006c00d02ba0104001802b000a00b45bb8c0f15fd0036009800b005200f40068013007a0074018841f00161364014402f900600fc0174023801e008c28184fb0006257a011c0230a060d2a011c50909f6142c02480230542010c02980448047012c01184fb001200cc02780570099013e20080dd009b0074001802e8097004c01e404987ea008e005802309f60122011c2a1057a14240258053133a08bc01182a1057e05cc27f8085019d012e1178e5a8093000c01a4045933a0afc15e81730119010e11782a10ade096a01bcb7714ea0eac16e8036800f001c32940018b0e0002020c5a9000100f600380908077001c4d74039800e0aba01ac007138900be00387d8805b001c463402b800e232a014c0071189009e00387d6804b001c4914021800e248200fc0071101007614480008033001c29788ae802b00cc53a4011802e009a007c27700010036004803280171324000400989a60002003c2850001001626080008007133c000c01300360004003851d005a02bc000c001000601cc004800700d2002c030803d17ce07340fb820f00e201d4007818080030014001806900021a3401c4005800600241e68007048a032c2658004800708c4124802b00050016052801c8003001c0018005000200341e6806700d200441698131001e01fc00a852b08da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24177 : (runProg 6 (evenMask 217) (s24177,get4 s24177 0) p24177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h92 h93 h94 h99 h107 h108 h110 h116 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u43 := (R u107 Z2189 107)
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
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s24177 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4889,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,Z5729,Z1129,Z1129⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6570,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3445,(R (R Z7729 u88 88) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z291,Z5244,Z291,Z291⟩,⟨(R u92 Z1436 92),(R Z5998 u68 68),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u57 Z2509 57),(R Z6763 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3984⟩,⟨⟨Z490,(R Z5404 u117 117),Z490,Z490⟩,⟨Z1752,Z6188,Z1752,Z1752⟩,⟨(R u63 Z2834 63),Z6923,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4350⟩,⟨⟨(R u7 Z723 7),(R Z5544 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1971 u110 110),(R Z6356 u82 82),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7300 u80 80) u99 99),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4956,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1191,(R Z5779 u117 117),Z1191,Z1191⟩,⟨Z2256,Z6612,Z2256,Z2256⟩,⟨Z3519,(R Z7808 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z324 71),Z5301,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u63 Z1560 63),Z6040,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2611 u82 82),(R (R Z6806 u68 68) u83 83),(R Z2611 u82 82),(R Z2611 u82 82)⟩,(R Z4068 u93 93)⟩,⟨⟨Z551,Z5437,Z551,Z551⟩,⟨(R Z1791 u43 43),(R Z6234 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7009 u99 99),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4413 u93 93)⟩,⟨⟨(R Z780 u8 8),(R Z5584 u93 93),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u71 Z2012 71),(R Z6400 u82 82),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7431 u80 80),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,Z4789⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5010,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1277 121),Z5840,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6656,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3645⟩,⟨⟨(R u1 Z396 1),Z5340,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6078,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6856 u68 68) u99 99),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4196⟩,⟨⟨Z625,Z5468,Z625,Z625⟩,⟨Z1879,Z6272,Z1879,Z1879⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7075 u80 80) u99 99),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4494⟩,⟨⟨(R Z886 u20 20),Z5630,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z2055 u8 8),(R Z6438 u83 83),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z3323,(R (R Z7535 u82 82) u108 108),Z3323,Z3323⟩,(R Z4815 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5196,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 Z1370 92),(R Z5960 u68 68),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2451 u127 127),(R (R Z6717 u68 68) u82 82),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3823⟩,⟨⟨Z461,(R Z5369 u117 117),Z461,Z461⟩,⟨Z1718,(R Z6142 u99 99),Z1718,Z1718⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6886 u80 80),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4291⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5504 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1937,(R Z6316 u80 80),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7234 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4659 u117 117)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5670,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2083,Z6490,Z2083,Z2083⟩,⟨Z3382,(R (R Z7629 u83 83) u108 108),Z3382,Z3382⟩,Z4842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4899 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1139 7),Z5741,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u110 110),Z6578,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3472,(R (R Z7778 u99 99) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z296,Z5256,Z296,Z296⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z6006 u68 68),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u121 Z2541 121),(R Z6776 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3999⟩,⟨⟨(R Z515 u43 43),Z5410,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1758,Z6200,Z1758,Z1758⟩,⟨(R u63 Z2842 63),Z6931,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4363⟩,⟨⟨(R u71 Z746 71),(R (R Z5562 u93 93) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1977,(R Z6368 u82 82),Z1977,Z1977⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7340,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4724⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4967 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z5784 u117 117),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2260,Z6626,Z2260,Z2260⟩,⟨Z3546,(R Z7826 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z328 71),(R Z5308 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u63 Z1566 63),(R Z6048 u82 82),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2631,(R (R (R Z6814 u68 68) u83 83) u108 108),Z2631,Z2631⟩,Z4091⟩,⟨⟨Z559,Z5443,Z559,Z559⟩,⟨Z1822,(R Z6242 u83 83),Z1822,Z1822⟩,⟨(R u116 Z2905 116),(R Z7023 u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4430⟩,⟨⟨Z811,Z5592,Z811,Z811⟩,⟨(R u71 Z2023 71),(R (R Z6408 u83 83) u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3302 126),(R (R Z7457 u80 80) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4796⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5029,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5850,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2342 u110 110),Z6672,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3663⟩,⟨⟨(R u65 Z421 65),(R Z5348 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R Z6088 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6862 u68 68),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4235⟩,⟨⟨Z647,Z5482,Z647,Z647⟩,⟨Z1894,Z6284,Z1894,Z1894⟩,⟨(R u121 Z2954 121),(R Z7114 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4535⟩,⟨⟨(R Z940 u20 20),(R Z5643 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2068,(R Z6452 u88 88),Z2068,Z2068⟩,⟨Z3328,(R (R Z7557 u82 82) u108 108),Z3328,Z3328⟩,(R Z4821 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5206,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 Z1421 92),(R Z5968 u68 68),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2463,(R Z6725 u68 68),Z2463,Z2463⟩,Z3895⟩,⟨⟨Z473,Z5377,Z473,Z473⟩,⟨Z1729,Z6152,Z1729,Z1729⟩,⟨(R u126 Z2815 126),(R Z6890 u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4303⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5511 u93 93),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6324 u80 80) u99 99),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7268 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4667⟩,⟨⟨Z1077,Z5691,Z1077,Z1077⟩,⟨(R u121 Z2115 121),(R Z6502 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3388,(R Z7660 u99 99),Z3388,Z3388⟩,Z4846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4932,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1146 7),Z5765,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z6586 u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3495,Z7790,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z315 7),Z5275,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1464,(R (R Z6014 u68 68) u108 108),Z1464,Z1464⟩,⟨(R Z2556 u117 117),(R (R Z6788 u68 68) u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4018⟩,⟨⟨(R u107 Z529 107),(R Z5421 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1762,Z6212,Z1762,Z1762⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6955 u82 82) u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4374 u93 93)⟩,⟨⟨Z762,(R Z5567 u93 93),Z762,Z762⟩,⟨(R u7 Z1987 7),(R (R Z6376 u82 82) u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),(R Z7378 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4774⟩⟩,⟨⟨⟨Z35,Z4979,Z35,Z35⟩,⟨(R u57 Z1242 57),Z5825,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2266 u43 43),(R Z6634 u99 99),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3551,(R Z7843 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z332 71),Z5319,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6058 u88 88),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2665 u83 83) u99 99),(R (R Z6834 u68 68) u88 88),(R (R Z2665 u83 83) u99 99),(R (R Z2665 u83 83) u99 99)⟩,(R Z4108 u117 117)⟩,⟨⟨(R (R (R Z594 u68 68) u80 80) u108 108),Z5451,(R (R (R Z594 u68 68) u80 80) u108 108),(R (R (R Z594 u68 68) u80 80) u108 108)⟩,⟨Z1829,(R Z6252 u88 88),Z1829,Z1829⟩,⟨(R u116 Z2921 116),(R Z7038 u80 80),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4447⟩,⟨⟨(R u1 Z823 1),Z5606,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2038,(R Z6420 u83 83),Z2038,Z2038⟩,⟨(R u126 Z3306 126),(R (R Z7464 u80 80) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5034,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5860,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2401,Z6688,Z2401,Z2401⟩,Z3696⟩,⟨⟨(R u65 Z431 65),Z5353,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1677 1),(R Z6114 u82 82),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6870 u68 68) u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z4243⟩,⟨⟨Z652,Z5486,Z652,Z652⟩,⟨Z1919,(R (R Z6296 u80 80) u82 82),Z1919,Z1919⟩,⟨(R u121 Z2958 121),(R Z7181 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4571⟩,⟨⟨Z1032,(R Z5648 u117 117),Z1032,Z1032⟩,⟨Z2074,(R Z6468 u99 99),Z2074,Z2074⟩,⟨Z3355,(R (R Z7605 u83 83) u99 99),Z3355,Z3355⟩,Z4826⟩⟩,⟨⟨⟨Z247,(R Z5223 u93 93),Z247,Z247⟩,⟨(R u92 Z1426 92),(R (R Z5976 u68 68) u82 82),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z6744 u68 68) u108 108),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3927⟩,⟨⟨Z482,(R Z5393 u117 117),Z482,Z482⟩,⟨Z1736,Z6168,Z1736,Z1736⟩,⟨Z2825,Z6896,Z2825,Z2825⟩,Z4308⟩,⟨⟨(R u7 Z707 7),(R Z5519 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1954,(R Z6332 u80 80),Z1954,Z1954⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7275 u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4686⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5699,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6510 u88 88),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3422,(R (R Z7701 u88 88) u108 108),Z3422,Z3422⟩,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4948 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),Z5772,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6602 u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3503,(R Z7798 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z319 71),Z5289,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6028 u68 68),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z6798 u68 68) u82 82),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4036 u117 117)⟩,⟨⟨Z546,(R (R Z5427 u93 93) u117 117),Z546,Z546⟩,⟨(R Z1787 u43 43),Z6222,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2876 u127 127),Z6976,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4402 u93 93)⟩,⟨⟨Z771,(R Z5578 u93 93),Z771,Z771⟩,⟨(R u7 Z1995 7),(R Z6384 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z3229 63),(R (R (R Z7416 u80 80) u83 83) u99 99),(R u63 Z3229 63),(R u63 Z3229 63)⟩,Z4782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1254 57),Z5830,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,(R Z6644 u99 99),Z2310,Z2310⟩,Z3633⟩,⟨⟨Z387,(R Z5328 u93 93),Z387,Z387⟩,⟨Z1606,Z6070,Z1606,Z1606⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6851 u68 68),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4191⟩,⟨⟨Z615,Z5462,Z615,Z615⟩,⟨(R (R Z1839 u52 52) u164 164),Z6264,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u57 Z2941 57),(R Z7057 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4458⟩,⟨⟨(R u65 Z856 65),Z5615,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2047,(R Z6430 u83 83),Z2047,Z2047⟩,⟨Z3319,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3319,Z3319⟩,Z4810⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z5047 u117 117),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1361,(R Z5869 u117 117),Z1361,Z1361⟩,⟨(R u107 Z2428 107),Z6708,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3756⟩,⟨⟨Z452,(R Z5359 u117 117),Z452,Z452⟩,⟨(R u65 Z1695 65),(R Z6128 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,(R (R Z6880 u68 68) u108 108),Z2738,Z2738⟩,(R Z4260 u93 93)⟩,⟨⟨Z663,Z5496,Z663,Z663⟩,⟨(R Z1923 u117 117),(R Z6304 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7199 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4633 u117 117)⟩,⟨⟨Z1047,Z5664,Z1047,Z1047⟩,⟨Z2079,(R Z6478 u108 108),Z2079,Z2079⟩,⟨Z3373,(R (R Z7615 u83 83) u99 99),Z3373,Z3373⟩,Z4835⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5233 u93 93),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u92 Z1430 92),(R (R Z5986 u68 68) u88 88),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z6757 u68 68) u99 99),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,Z3974⟩,⟨⟨Z486,Z5398,Z486,Z486⟩,⟨Z1746,(R Z6178 u82 82),Z1746,Z1746⟩,⟨Z2829,Z6901,Z2829,Z2829⟩,Z4319⟩,⟨⟨(R u7 Z716 7),(R (R Z5528 u93 93) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1962,(R Z6346 u80 80),Z1962,Z1962⟩,⟨(R u121 Z3059 121),(R Z7289 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4702⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5705,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2151,(R (R Z6518 u88 88) u108 108),Z2151,Z2151⟩,⟨Z3428,(R (R (R Z7714 u88 88) u99 99) u108 108),Z3428,Z3428⟩,Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4891,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),Z5730,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z6572,Z2171,Z2171⟩,⟨Z3446,(R Z7769 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z293,Z5245,Z293,Z293⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z6000 u68 68),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u57 Z2512 57),(R Z6771 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z3995 u93 93)⟩,⟨⟨Z492,Z5406,Z492,Z492⟩,⟨Z1753,(R Z6190 u88 88),Z1753,Z1753⟩,⟨(R u63 Z2836 63),(R Z6925 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4358⟩,⟨⟨(R u7 Z725 7),(R Z5549 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1974 u110 110),(R (R Z6358 u82 82) u88 88),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7304 u80 80),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4958,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,Z5780,Z1197,Z1197⟩,⟨Z2257,(R Z6614 u108 108),Z2257,Z2257⟩,⟨Z3521,(R Z7812 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z325 71),(R Z5303 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u63 Z1562 63),(R Z6042 u80 80),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2613,(R (R Z6810 u68 68) u83 83),Z2613,Z2613⟩,Z4071⟩,⟨⟨Z553,Z5438,Z553,Z553⟩,⟨Z1818,(R Z6236 u80 80),Z1818,Z1818⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7012 u108 108),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4415 u93 93)⟩,⟨⟨(R Z782 u8 8),Z5587,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u71 Z2013 71),(R Z6402 u83 83),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R Z7437 u80 80) u88 88) u99 99),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,Z4791⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5013,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1282 u93 93),Z5841,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2334,(R Z6658 u108 108),Z2334,Z2334⟩,Z3649⟩,⟨⟨(R u1 Z398 1),Z5344,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z6080,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6857 u68 68),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R Z4199 u93 93)⟩,⟨⟨Z629,Z5470,Z629,Z629⟩,⟨Z1885,Z6274,Z1885,Z1885⟩,⟨(R u121 Z2949 121),(R (R Z7078 u80 80) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4495⟩,⟨⟨(R Z887 u20 20),Z5636,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2061,(R Z6440 u83 83),Z2061,Z2061⟩,⟨Z3324,(R Z7538 u82 82),Z3324,Z3324⟩,(R Z4816 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5201,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 Z1373 92),(R Z5962 u68 68),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2454,(R Z6719 u68 68),Z2454,Z2454⟩,Z3854⟩,⟨⟨Z462,Z5371,Z462,Z462⟩,⟨Z1723,(R Z6144 u99 99),Z1723,Z1723⟩,⟨(R u126 Z2809 126),(R Z6887 u82 82),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4294⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5506,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6318 u80 80),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7244 u88 88) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4663⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5681,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z6492,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,Z7655,Z3384,Z3384⟩,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4901,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),(R Z5748 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6580,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3488,(R Z7779 u99 99),Z3488,Z3488⟩⟩,⟨⟨Z297,Z5266,Z297,Z297⟩,⟨(R u92 Z1443 92),(R Z6008 u68 68),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u121 Z2542 121),(R (R (R Z6779 u68 68) u80 80) u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4002⟩,⟨⟨(R Z517 u43 43),(R Z5412 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1759,Z6204,Z1759,Z1759⟩,⟨(R u63 Z2843 63),(R Z6934 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4364⟩,⟨⟨(R u71 Z748 71),(R Z5563 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1981 7),(R Z6370 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3195 126),(R (R Z7346 u88 88) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4971 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5786,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2261,Z6628,Z2261,Z2261⟩,⟨Z3547,(R Z7833 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z329 71),Z5310,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1574,(R Z6050 u83 83),Z1574,Z1574⟩,⟨Z2632,(R (R Z6815 u68 68) u83 83),Z2632,Z2632⟩,Z4092⟩,⟨⟨Z561,Z5444,Z561,Z561⟩,⟨Z1823,(R Z6244 u83 83),Z1823,Z1823⟩,⟨(R u116 Z2909 116),Z7026,(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4431⟩,⟨⟨(R u1 Z814 1),(R Z5594 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2030,(R Z6414 u83 83),Z2030,Z2030⟩,⟨(R u126 Z3303 126),(R Z7458 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4797⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5031,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5853 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2344 u110 110),(R Z6674 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3665⟩,⟨⟨(R u65 Z422 65),Z5349,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1668 1),Z6092,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6863 u68 68) u99 99),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z4236⟩,⟨⟨(R Z649 u93 93),Z5483,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1897,Z6290,Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z7115,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4539 u117 117)⟩,⟨⟨(R Z942 u20 20),Z5644,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2070,Z6458,Z2070,Z2070⟩,⟨Z3351,(R (R Z7561 u82 82) u108 108),Z3351,Z3351⟩,(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5219,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5970 u68 68) u80 80),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2472,(R (R Z6727 u68 68) u108 108),Z2472,Z2472⟩,Z3907⟩,⟨⟨Z476,(R Z5378 u117 117),Z476,Z476⟩,⟨Z1732,(R Z6154 u108 108),Z1732,Z1732⟩,⟨(R u126 Z2816 126),Z6892,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4305⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5513 u93 93),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6326 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),Z7271,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4675⟩,⟨⟨Z1079,Z5693,Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R Z6504 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3390,(R Z7663 u108 108),Z3390,Z3390⟩,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4935,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1148 7),Z5766,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6588 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3498,(R Z7791 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z316 7),Z5285,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z6016 u68 68) u108 108),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2560,(R (R (R Z6789 u68 68) u80 80) u108 108),Z2560,Z2560⟩,Z4022⟩,⟨⟨(R u107 Z535 107),(R Z5423 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1763,Z6214,Z1763,Z1763⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6959 u83 83),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4390 u93 93)⟩,⟨⟨Z764,(R Z5570 u93 93),Z764,Z764⟩,⟨(R u7 Z1990 7),(R Z6378 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),(R (R Z7379 u99 99) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4776⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4983,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1244 57),Z5826,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2267 u43 43),(R Z6636 u99 99),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3609,(R Z7845 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z333 71),(R Z5323 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6060 u88 88),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2693 116),(R (R (R Z6835 u68 68) u88 88) u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4114⟩,⟨⟨Z599,Z5452,Z599,Z599⟩,⟨Z1831,Z6258,Z1831,Z1831⟩,⟨(R Z2928 u88 88),Z7041,(R Z2928 u88 88),(R Z2928 u88 88)⟩,Z4450⟩,⟨⟨(R u1 Z828 1),Z5610,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2041,(R (R Z6422 u83 83) u99 99),Z2041,Z2041⟩,⟨(R Z3315 u127 127),(R Z7467 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1341,(R Z5863 u117 117),Z1341,Z1341⟩,⟨(R u63 Z2404 63),(R Z6690 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3726⟩,⟨⟨Z440,Z5356,Z440,Z440⟩,⟨(R u1 Z1678 1),(R Z6118 u83 83),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6871 u68 68),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z4246⟩,⟨⟨Z653,Z5489,Z653,Z653⟩,⟨(R Z1920 u117 117),(R (R Z6298 u80 80) u83 83),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),(R Z7190 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4582⟩,⟨⟨Z1041,Z5650,Z1041,Z1041⟩,⟨Z2076,Z6472,Z2076,Z2076⟩,⟨Z3357,(R (R Z7608 u83 83) u108 108),Z3357,Z3357⟩,Z4830⟩⟩,⟨⟨⟨Z267,(R Z5227 u93 93),Z267,Z267⟩,⟨(R u92 Z1427 92),(R (R Z5978 u68 68) u83 83),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2488,(R (R Z6749 u68 68) u80 80),Z2488,Z2488⟩,Z3931⟩,⟨⟨Z483,Z5394,Z483,Z483⟩,⟨Z1740,Z6172,Z1740,Z1740⟩,⟨Z2826,(R Z6897 u108 108),Z2826,Z2826⟩,(R Z4315 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z5524 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1956,(R (R Z6334 u80 80) u108 108),Z1956,Z1956⟩,⟨(R u57 Z3033 57),(R Z7283 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4687⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5700,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),(R Z6512 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,(R (R Z7705 u88 88) u99 99),Z3424,Z3424⟩,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4950,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1175 71),Z5774,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2253,(R Z6604 u99 99),Z2253,Z2253⟩,⟨Z3505,(R (R Z7799 u99 99) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z320 71),Z5290,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z6799 u68 68) u82 82) u99 99),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4042⟩,⟨⟨Z547,(R Z5429 u93 93),Z547,Z547⟩,⟨Z1788,Z6224,Z1788,Z1788⟩,⟨(R (R Z2877 u117 117) u127 127),Z6979,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z774,(R Z5579 u93 93),Z774,Z774⟩,⟨(R u7 Z1996 7),(R (R Z6386 u82 82) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z3230 63),(R Z7425 u80 80),(R u63 Z3230 63),(R u63 Z3230 63)⟩,Z4784⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4994,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1270 121),(R Z5832 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2313,(R Z6650 u99 99),Z2313,Z2313⟩,Z3635⟩,⟨⟨(R u1 Z389 1),(R Z5332 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1614,Z6072,Z1614,Z1614⟩,⟨(R u116 Z2697 116),(R (R Z6852 u68 68) u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4192⟩,⟨⟨Z620,Z5465,Z620,Z620⟩,⟨(R u116 Z1856 116),(R Z6266 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2945 57),Z7059,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4459⟩,⟨⟨Z873,Z5625,Z873,Z873⟩,⟨(R Z2052 u8 8),(R Z6432 u83 83),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3320,(R (R Z7479 u80 80) u108 108),Z3320,Z3320⟩,Z4811⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5049,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5954 u68 68),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u107 Z2432 107),(R Z6713 u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3757⟩,⟨⟨Z453,Z5360,Z453,Z453⟩,⟨(R u65 Z1704 65),Z6134,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6882 u68 68),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4262⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5497,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1924,(R (R Z6306 u80 80) u88 88),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z7201 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4635 u117 117)⟩,⟨⟨Z1049,Z5665,Z1049,Z1049⟩,⟨Z2080,(R Z6480 u108 108),Z2080,Z2080⟩,⟨Z3375,(R (R Z7623 u83 83) u108 108),Z3375,Z3375⟩,Z4836⟩⟩,⟨⟨⟨Z287,Z5235,Z287,Z287⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5988 u68 68) u88 88),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6759 u68 68),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3976⟩,⟨⟨Z487,(R Z5399 u117 117),Z487,Z487⟩,⟨Z1749,(R Z6180 u82 82),Z1749,Z1749⟩,⟨(R u63 Z2830 63),(R Z6913 u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4320⟩,⟨⟨(R u7 Z719 7),(R Z5529 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1963,(R Z6348 u80 80),Z1963,Z1963⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7295 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4703⟩,⟨⟨(R (R Z1126 u88 88) u94 94),Z5715,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6520 u88 88) u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3430,(R (R Z7715 u88 88) u99 99),Z3430,Z3430⟩,Z4880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4892,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),Z5736,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6574 u99 99),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3469,(R Z7772 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z294,Z5248,Z294,Z294⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z6002 u68 68) u99 99),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u57 Z2515 57),(R (R Z6772 u68 68) u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z3996 u93 93)⟩,⟨⟨Z493,(R Z5408 u117 117),Z493,Z493⟩,⟨Z1755,(R Z6192 u88 88),Z1755,Z1755⟩,⟨(R u63 Z2839 63),Z6926,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4361⟩,⟨⟨(R u71 Z742 71),(R Z5560 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1975 u110 110),(R (R Z6360 u82 82) u88 88),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7325 u83 83) u99 99),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,Z4722⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4964,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5781,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2258,(R Z6616 u108 108),Z2258,Z2258⟩,⟨Z3524,(R Z7814 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z326 71),Z5304,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u63 Z1563 63),(R Z6044 u80 80),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2626,(R (R (R Z6811 u68 68) u83 83) u99 99),Z2626,Z2626⟩,Z4072⟩,⟨⟨Z555,(R Z5439 u117 117),Z555,Z555⟩,⟨Z1819,(R Z6238 u82 82),Z1819,Z1819⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7016 u99 99),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R Z4416 u93 93)⟩,⟨⟨(R Z783 u8 8),Z5588,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R u71 Z2018 71),(R Z6404 u83 83),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z7454 u80 80) u99 99),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,Z4794⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5015,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1288,Z5845,Z1288,Z1288⟩,⟨Z2336,(R Z6660 u108 108),Z2336,Z2336⟩,Z3651⟩,⟨⟨(R u65 Z415 65),Z5346,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,Z6082,Z1659,Z1659⟩,⟨(R u116 Z2703 116),(R Z6858 u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4205⟩,⟨⟨Z632,Z5471,Z632,Z632⟩,⟨Z1888,Z6276,Z1888,Z1888⟩,⟨(R u121 Z2952 121),(R Z7089 u82 82),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4506⟩,⟨⟨(R Z890 u20 20),Z5640,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z2064,(R Z6446 u83 83),Z2064,Z2064⟩,⟨Z3325,(R (R (R Z7548 u82 82) u99 99) u108 108),Z3325,Z3325⟩,(R Z4818 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5203,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 Z1374 92),(R Z5964 u68 68),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2459,(R Z6723 u68 68),Z2459,Z2459⟩,Z3866⟩,⟨⟨Z470,Z5374,Z470,Z470⟩,⟨Z1724,Z6146,Z1724,Z1724⟩,⟨(R u126 Z2812 126),(R Z6888 u83 83),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4295⟩,⟨⟨Z683,(R Z5509 u93 93),Z683,Z683⟩,⟨(R (R Z1946 u46 46) u166 166),(R Z6320 u80 80),(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7261 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4665⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5685,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2102 57),(R Z6498 u88 88),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3385,Z7657,Z3385,Z3385⟩,Z4844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4923 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1143 7),Z5750,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2234 107),Z6582,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3489,(R Z7787 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z298,Z5270,Z298,Z298⟩,⟨Z1458,(R Z6010 u68 68),Z1458,Z1458⟩,⟨(R u121 Z2547 121),(R (R Z6785 u68 68) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4006⟩,⟨⟨(R Z518 u43 43),(R Z5413 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1760,(R Z6206 u99 99),Z1760,Z1760⟩,⟨Z2848,(R Z6937 u80 80),Z2848,Z2848⟩,(R Z4371 u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z5564 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1984 7),(R Z6372 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3197 126),(R Z7370 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4749⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4976 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,Z5821,Z1235,Z1235⟩,⟨Z2262,(R Z6630 u99 99),Z2262,Z2262⟩,⟨Z3548,Z7836,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z330 71),(R Z5313 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1600 u93 93),(R Z6052 u83 83),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z6831 u68 68) u88 88),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4095⟩,⟨⟨Z564,Z5447,Z564,Z564⟩,⟨Z1825,Z6248,Z1825,Z1825⟩,⟨(R u116 Z2910 116),(R Z7027 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4439⟩,⟨⟨(R u1 Z817 1),Z5596,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2035,(R Z6416 u83 83),Z2035,Z2035⟩,⟨(R u126 Z3304 126),(R (R Z7461 u80 80) u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R Z4799 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z5032 u117 117),Z88,Z88⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5855,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2345 u110 110),(R Z6676 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3689⟩,⟨⟨(R u65 Z424 65),Z5350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),Z6100,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2709 116),(R (R Z6864 u68 68) u99 99),(R u116 Z2709 116),(R u116 Z2709 116)⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z650 u93 93),(R Z5484 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1898,Z6292,Z1898,Z1898⟩,⟨(R u121 Z2956 121),(R Z7122 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4543⟩,⟨⟨Z1023,Z5645,Z1023,Z1023⟩,⟨Z2072,Z6460,Z2072,Z2072⟩,⟨Z3352,(R (R Z7601 u83 83) u108 108),Z3352,Z3352⟩,(R Z4823 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5220,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 Z1424 92),(R (R Z5972 u68 68) u80 80),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6731 u68 68),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3915⟩,⟨⟨Z479,Z5380,Z479,Z479⟩,⟨Z1734,Z6158,Z1734,Z1734⟩,⟨(R u126 Z2818 126),(R Z6894 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4306⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5515 u93 93),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1951,(R Z6328 u80 80),Z1951,Z1951⟩,⟨(R u57 Z3022 57),(R Z7273 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4679 u117 117)⟩,⟨⟨Z1082,Z5696,Z1082,Z1082⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6506 u88 88) u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3413,(R (R Z7669 u99 99) u108 108),Z3413,Z3413⟩,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4944,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1149 7),Z5769,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z6592,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3500,(R Z7793 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z5287,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6020 u68 68),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2570,(R (R Z6792 u68 68) u80 80),Z2570,Z2570⟩,Z4030⟩,⟨⟨(R u107 Z538 107),(R Z5424 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1764,Z6216,Z1764,Z1764⟩,⟨(R Z2874 u117 117),(R Z6965 u83 83),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4392 u93 93)⟩,⟨⟨Z768,(R Z5575 u93 93),Z768,Z768⟩,⟨(R u7 Z1992 7),(R Z6380 u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7391,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,Z4777⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4987 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1245 57),(R Z5828 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,(R (R Z6638 u99 99) u108 108),Z2295,Z2295⟩,Z3613⟩,⟨⟨(R u71 Z364 71),Z5325,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1604 u127 127),Z6066,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2694 116),(R Z6848 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4116⟩,⟨⟨Z606,Z5456,Z606,Z606⟩,⟨Z1833,Z6260,Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R Z7049 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4451⟩,⟨⟨(R u1 Z830 1),Z5612,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2042,(R (R Z6424 u83 83) u99 99),Z2042,Z2042⟩,⟨Z3317,(R (R Z7468 u80 80) u99 99),Z3317,Z3317⟩,Z4807⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1358,(R Z5864 u117 117),Z1358,Z1358⟩,⟨(R u63 Z2409 63),(R Z6698 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3727⟩,⟨⟨Z446,Z5357,Z446,Z446⟩,⟨(R u65 Z1692 65),(R Z6120 u83 83),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2713 116),(R (R Z6874 u68 68) u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4248⟩,⟨⟨Z654,Z5492,Z654,Z654⟩,⟨(R Z1921 u117 117),(R (R Z6300 u80 80) u83 83),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),(R (R Z7195 u80 80) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4623⟩,⟨⟨Z1044,(R Z5659 u117 117),Z1044,Z1044⟩,⟨Z2077,Z6474,Z2077,Z2077⟩,⟨Z3359,(R (R Z7613 u83 83) u99 99),Z3359,Z3359⟩,Z4832⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5230 u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5980 u68 68) u83 83),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6750 u68 68) u82 82),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3963⟩,⟨⟨Z484,Z5395,Z484,Z484⟩,⟨Z1743,(R Z6174 u80 80),Z1743,Z1743⟩,⟨(R u63 Z2827 63),Z6898,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5525 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1957,(R Z6338 u80 80),Z1957,Z1957⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7286,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4695 u117 117)⟩,⟨⟨Z1112,(R Z5702 u117 117),Z1112,Z1112⟩,⟨Z2136,(R Z6514 u88 88),Z2136,Z2136⟩,⟨Z3425,(R (R Z7708 u88 88) u108 108),Z3425,Z3425⟩,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4952 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5776,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2254,Z6606,Z2254,Z2254⟩,⟨Z3506,(R Z7802 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z321 71),Z5293,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1554,Z6032,Z1554,Z1554⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z6800 u68 68) u82 82),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4064⟩,⟨⟨Z548,Z5433,Z548,Z548⟩,⟨(R Z1789 u43 43),Z6230,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2878,Z7003,Z2878,Z2878⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z777,(R (R Z5581 u93 93) u117 117),Z777,Z777⟩,⟨(R u7 Z1997 7),(R Z6390 u82 82),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z3231 63),(R (R Z7427 u80 80) u99 99),(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4786⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4995,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1271 121),(R Z5833 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6652 u99 99),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3642⟩,⟨⟨(R u1 Z392 1),(R Z5333 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6074 u99 99),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2698 116),(R Z6853 u68 68),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z4194⟩,⟨⟨Z621,Z5466,Z621,Z621⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),(R Z6268 u99 99),(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,⟨(R u57 Z2946 57),(R Z7070 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4462⟩,⟨⟨Z882,(R Z5628 u117 117),Z882,Z882⟩,⟨(R Z2053 u8 8),(R (R Z6434 u83 83) u108 108),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z3321,(R (R Z7483 u80 80) u108 108),Z3321,Z3321⟩,(R Z4813 u93 93)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5052 u117 117),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5956 u68 68),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u107 Z2434 107),(R Z6714 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3820⟩,⟨⟨Z456,Z5361,Z456,Z456⟩,⟨Z1712,Z6136,Z1712,Z1712⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6884,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4263⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5501,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1925,(R (R Z6308 u80 80) u88 88),Z1925,Z1925⟩,⟨(R u121 Z2964 121),(R (R Z7211 u82 82) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4636 u117 117)⟩,⟨⟨(R Z1070 u93 93),Z5666,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2081,Z6482,Z2081,Z2081⟩,⟨Z3376,(R Z7626 u83 83),Z3376,Z3376⟩,Z4838⟩⟩,⟨⟨⟨Z289,Z5239,Z289,Z289⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5994 u68 68),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R Z6760 u68 68) u108 108),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,Z3982⟩,⟨⟨Z488,Z5400,Z488,Z488⟩,⟨Z1750,(R Z6182 u83 83),Z1750,Z1750⟩,⟨Z2832,(R Z6917 u80 80),Z2832,Z2832⟩,Z4322⟩,⟨⟨(R u7 Z720 7),(R Z5530 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1966,(R (R Z6350 u82 82) u83 83),Z1966,Z1966⟩,⟨Z3071,(R (R Z7296 u80 80) u88 88),Z3071,Z3071⟩,(R Z4711 u117 117)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z5725,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6524 u88 88),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3441,(R (R Z7723 u88 88) u108 108),Z3441,Z3441⟩,Z4881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4896,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1137 7),Z5740,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6576 u99 99),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3471,(R Z7777 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z295,Z5253,Z295,Z295⟩,⟨(R u92 Z1439 92),(R (R Z6004 u68 68) u99 99),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u57 Z2518 57),(R (R Z6775 u68 68) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3998⟩,⟨⟨Z514,Z5409,Z514,Z514⟩,⟨Z1756,Z6198,Z1756,Z1756⟩,⟨(R u63 Z2840 63),Z6929,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4362⟩,⟨⟨(R u71 Z745 71),(R Z5561 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1976 u110 110),(R Z6366 u82 82),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u116 (R u92 Z3115 92) 116),Z7338,(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩,Z4723⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4966 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5783 u117 117),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2259,Z6620,Z2259,Z2259⟩,⟨Z3545,(R (R Z7823 u99 99) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z327 71),Z5305,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1564,(R Z6046 u82 82),Z1564,Z1564⟩,⟨Z2630,(R (R Z6813 u68 68) u83 83),Z2630,Z2630⟩,Z4083⟩,⟨⟨Z557,Z5441,Z557,Z557⟩,⟨Z1820,(R Z6240 u82 82),Z1820,Z1820⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z7018 u99 99) u108 108),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,Z4422⟩,⟨⟨(R Z784 u8 8),Z5591,(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R u71 Z2019 71),(R (R Z6406 u83 83) u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3301 126),(R Z7456 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z4795 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5019,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5848 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2339,Z6664,Z2339,Z2339⟩,Z3661⟩,⟨⟨(R u65 Z418 65),Z5347,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R Z6086 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6859 u68 68) u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4216⟩,⟨⟨(R Z646 u93 93),Z5481,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1893,(R Z6280 u108 108),Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z7112,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4531⟩,⟨⟨(R Z938 u20 20),Z5641,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2067,(R Z6448 u83 83),Z2067,Z2067⟩,⟨Z3326,(R (R Z7553 u82 82) u108 108),Z3326,Z3326⟩,(R Z4820 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5204 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1393 u83 83),(R Z5966 u68 68),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2461,(R (R Z6724 u68 68) u99 99),Z2461,Z2461⟩,Z3868⟩,⟨⟨Z472,Z5375,Z472,Z472⟩,⟨Z1726,Z6150,Z1726,Z1726⟩,⟨(R u126 Z2813 126),Z6889,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4299 u117 117)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5510 u93 93),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z6322 u80 80) u99 99),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z3018,(R Z7265 u99 99),Z3018,Z3018⟩,Z4666⟩,⟨⟨Z1076,Z5687,Z1076,Z1076⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6500 u88 88),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3386,Z7659,Z3386,Z3386⟩,(R Z4845 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4925,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),(R Z5764 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z6584,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3491,Z7788,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z314 7),Z5272,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1461,(R Z6012 u68 68),Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R (R (R Z6786 u68 68) u80 80) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4010⟩,⟨⟨(R Z519 u43 43),Z5415,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1761,(R Z6208 u99 99),Z1761,Z1761⟩,⟨Z2858,(R (R Z6939 u80 80) u99 99),Z2858,Z2858⟩,(R Z4372 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5566 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1986 7),(R (R Z6374 u82 82) u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),(R Z7377 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4977 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1239 57),(R Z5824 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u43 43),(R Z6632 u99 99),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3550,(R Z7837 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z331 71),Z5314,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6056,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R (R Z6832 u68 68) u88 88) u99 99),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4098⟩,⟨⟨(R u92 Z575 92),Z5448,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1827,(R Z6250 u88 88),Z1827,Z1827⟩,⟨(R u116 Z2916 116),(R Z7031 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4443⟩,⟨⟨(R u1 Z819 1),Z5605,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2036,(R Z6418 u83 83),Z2036,Z2036⟩,⟨(R u126 Z3305 126),(R Z7463 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4800⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5033,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 Z1317 92),(R Z5858 u117 117),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2346 u110 110),Z6680,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3691⟩,⟨⟨(R u65 Z430 65),Z5352,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1674 1),(R Z6110 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R (R Z6865 u68 68) u99 99) u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z651 u93 93),Z5485,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1918 u117 117),(R (R Z6294 u80 80) u82 82),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2957 121),(R Z7141 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4562⟩,⟨⟨Z1025,(R Z5647 u117 117),Z1025,Z1025⟩,⟨Z2073,Z6464,Z2073,Z2073⟩,⟨Z3353,(R Z7604 u83 83),Z3353,Z3353⟩,(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5222 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5974 u68 68) u82 82),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z6733 u68 68) u80 80),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3923⟩,⟨⟨Z481,Z5392,Z481,Z481⟩,⟨Z1735,Z6166,Z1735,Z1735⟩,⟨(R Z2821 u117 117),Z6895,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4307⟩,⟨⟨Z705,(R (R Z5517 u93 93) u117 117),Z705,Z705⟩,⟨Z1953,(R Z6330 u80 80),Z1953,Z1953⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7274 u99 99) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4683⟩,⟨⟨Z1088,(R Z5698 u117 117),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6508 u88 88) u99 99),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3415,(R Z7699 u88 88),Z3415,Z3415⟩,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4947,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),Z5771,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6600,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3501,(R Z7797 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z318 71),(R Z5288 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6026 u68 68),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z6794 u68 68) u82 82),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4031⟩,⟨⟨Z540,(R Z5425 u93 93),Z540,Z540⟩,⟨Z1771,(R Z6218 u108 108),Z1771,Z1771⟩,⟨(R (R Z2875 u117 117) u127 127),Z6973,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4399 u93 93)⟩,⟨⟨Z770,(R (R Z5577 u93 93) u117 117),Z770,Z770⟩,⟨(R u7 Z1993 7),(R Z6382 u82 82),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z3228 63),(R (R (R Z7404 u80 80) u82 82) u99 99),(R u63 Z3228 63),(R u63 Z3228 63)⟩,Z4779⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4989,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1248 57),Z5829,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2306,(R (R Z6640 u99 99) u108 108),Z2306,Z2306⟩,Z3632⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R Z5327 u93 93),(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6068,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2695 116),(R (R Z6849 u68 68) u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z4190⟩,⟨⟨Z609,Z5461,Z609,Z609⟩,⟨Z1836,Z6262,Z1836,Z1836⟩,⟨(R u57 Z2940 57),Z7056,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4455 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5614,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2044,(R Z6428 u83 83),Z2044,Z2044⟩,⟨Z3318,(R (R Z7469 u80 80) u99 99),Z3318,Z3318⟩,Z4808⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5045,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1359,Z5866,Z1359,Z1359⟩,⟨(R Z2423 u43 43),(R Z6700 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3729⟩,⟨⟨Z450,Z5358,Z450,Z450⟩,⟨(R u65 Z1694 65),(R Z6126 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z6877 u68 68),Z2735,Z2735⟩,(R Z4259 u93 93)⟩,⟨⟨Z657,Z5494,Z657,Z657⟩,⟨(R Z1922 u117 117),(R Z6302 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z7198 u80 80) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4631⟩,⟨⟨Z1046,Z5661,Z1046,Z1046⟩,⟨Z2078,Z6476,Z2078,Z2078⟩,⟨Z3372,(R (R (R Z7614 u83 83) u99 99) u108 108),Z3372,Z3372⟩,Z4833⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5231 u93 93) u117 117),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5984 u68 68),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z6756 u68 68),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,Z3967⟩,⟨⟨Z485,Z5397,Z485,Z485⟩,⟨Z1744,(R Z6176 u80 80),Z1744,Z1744⟩,⟨Z2828,Z6900,Z2828,Z2828⟩,Z4318⟩,⟨⟨(R u7 Z714 7),(R Z5526 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1960,(R Z6340 u80 80),Z1960,Z1960⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7287 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4699⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5703 u117 117),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2145,(R Z6516 u88 88),Z2145,Z2145⟩,⟨Z3427,(R (R Z7713 u88 88) u99 99),Z3427,Z3427⟩,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4953,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1184,Z5777,Z1184,Z1184⟩,⟨Z2255,Z6610,Z2255,Z2255⟩,⟨Z3517,(R Z7804 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z322 71),Z5296,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u63 Z1557 63),Z6038,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u116 Z2598 116),(R (R (R Z6802 u68 68) u82 82) u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4067 u93 93)⟩,⟨⟨Z550,Z5435,Z550,Z550⟩,⟨(R Z1790 u43 43),Z6232,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2888,(R Z7005 u108 108),Z2888,Z2888⟩,(R Z4411 u93 93)⟩,⟨⟨(R Z779 u8 8),(R (R Z5582 u93 93) u117 117),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R u71 Z2007 71),(R Z6398 u82 82),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z7430 u80 80) u108 108),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,Z4787⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5000,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1276 121),Z5835,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6654,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3644⟩,⟨⟨(R u1 Z395 1),(R Z5338 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6076 u99 99),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6855 u68 68),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4195⟩,⟨⟨Z623,Z5467,Z623,Z623⟩,⟨Z1871,Z6270,Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R Z7073 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4474⟩,⟨⟨(R Z885 u20 20),Z5629,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2054 u8 8),(R (R Z6436 u83 83) u108 108),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z3322,(R (R Z7485 u80 80) u108 108),Z3322,Z3322⟩,(R Z4814 u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5054,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5958 u68 68),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u107 Z2440 107),(R (R Z6716 u68 68) u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3821⟩,⟨⟨Z459,Z5366,Z459,Z459⟩,⟨Z1714,Z6138,Z1714,Z1714⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6885,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4266⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5503 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1928,(R Z6314 u80 80),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7223 u83 83) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4655⟩,⟨⟨(R Z1072 u117 117),Z5669,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2082,Z6484,Z2082,Z2082⟩,⟨Z3378,(R (R Z7627 u83 83) u108 108),Z3378,Z3378⟩,Z4839⟩⟩,⟨⟨⟨Z290,(R Z5243 u117 117),Z290,Z290⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5996 u68 68),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2507,(R Z6761 u68 68),Z2507,Z2507⟩,Z3983⟩,⟨⟨Z489,Z5401,Z489,Z489⟩,⟨Z1751,(R Z6184 u83 83),Z1751,Z1751⟩,⟨(R u63 Z2833 63),Z6920,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4340⟩,⟨⟨(R u7 Z722 7),(R Z5540 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1969,(R (R Z6352 u82 82) u83 83),Z1969,Z1969⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7298 u80 80),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,(R Z4714 u117 117)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5726,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6532 u88 88),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3443,(R (R Z7727 u88 88) u108 108),Z3443,Z3443⟩,Z4887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24177 ok24177)
