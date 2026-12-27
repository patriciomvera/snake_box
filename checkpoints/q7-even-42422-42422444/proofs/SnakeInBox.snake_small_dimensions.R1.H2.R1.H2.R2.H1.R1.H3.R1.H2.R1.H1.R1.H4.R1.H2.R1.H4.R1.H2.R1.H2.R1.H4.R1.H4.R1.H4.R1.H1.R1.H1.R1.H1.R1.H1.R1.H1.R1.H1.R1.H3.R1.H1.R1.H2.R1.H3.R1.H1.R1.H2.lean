import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828887755554860) (lf 57349) (lf 57349)) (node (lf 1062944631225090188) (lf 1103500665894404116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510321693) (lf 1044919782925172762) (lf 6510321693) (lf 6510321693)) (lf 3391797)) (node (node (lf 385035) (lf 12885770304) (lf 385035) (lf 385035)) (node (lf 12953575583) (lf 8559982879317617229832) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643239) (lf 8191327236412815376420) (lf 128108608643239) (lf 128108608643239)) (lf 3506539)) (node (node (lf 5972959253) (lf 1026932873683042380) (lf 5972959253) (lf 5972959253)) (node (lf 1044953874766045320) (lf 666609715228344332) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 974947) (lf 8560262132181328658494) (lf 974947) (lf 974947)) (lf 8456454155)) (node (node (lf 6778298403) (lf 1035953265466703962) (lf 6778298403) (lf 6778298403)) (node (lf 14295916691) (lf 7453250299084138692628) (lf 14295916691) (lf 14295916691)) (lf 141303889002688) (lf 1008892086894460956))) (node (node (node (lf 873787397950750852) (lf 1008900880974135340) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11745452199) (lf 1103500666968145956) (lf 11745452199) (lf 11745452199)) (node (lf 1843297) (lf 855780690384781344) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 2214731789) (lf 109957203279944) (lf 2214731789) (lf 2214731789)) (node (lf 140750441873584) (lf 8191093033839028895752) (lf 140750441873584) (lf 140750441873584)) (node (lf 66527500755017) (lf 1071957877524906022) (lf 66527500755017) (lf 66527500755017)) (lf 3187075)) (node (node (lf 18143888236557) (lf 1008922871206723668) (lf 18143888236557) (lf 18143888236557)) (node (lf 130305886871693) (lf 909804095509102604) (lf 130305886871693) (lf 130305886871693)) (node (lf 135256306630866) (lf 8191327260602071187536) (lf 135256306630866) (lf 135256306630866)) (lf 1008892084880736284)) (node (node (lf 10846892702916925472774) (lf 126458870415456) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 134154915848340) (lf 1044916484390289428) (lf 134154915848340) (lf 134154915848340)) (lf 3326221) (lf 105559156588584))) (node (node (node (lf 319495) (lf 1026915281496997932) (lf 319495) (lf 319495)) (node (lf 105564995960976) (lf 134705744511044) (lf 105564995960976) (lf 105564995960976)) (node (lf 140752589619408) (lf 972891874627551264) (lf 140752589619408) (lf 140752589619408)) (lf 3539285)) (node (node (lf 1204243) (lf 136352864600136) (lf 1204243) (lf 1204243)) (node (lf 97926090784102505085681668) (lf 936849886690279432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080077512) (lf 1071957878195994672) (lf 136355080077512) (lf 136355080077512)) (lf 10469212171)) (node (node (lf 2214846487) (lf 136353669906516) (lf 2214846487) (lf 2214846487)) (node (lf 14966989007) (lf 8191264172823892541452) (lf 14966989007) (lf 14966989007)) (lf 206716307161192) (lf 900805695837372444)) (node (node (lf 57727649128457) (lf 136354877866086) (lf 57727649128457) (lf 57727649128457)) (node (lf 66526963769429) (lf 7674584207470803320854) (lf 66526963769429) (lf 66526963769429)) (lf 3326235) (lf 1117009263874179112))) (node (node (node (lf 1400971) (lf 116561118134336) (lf 1400971) (lf 1400971)) (node (lf 135252682408102) (lf 6493920521460625080328) (lf 135252682408102) (lf 135252682408102)) (node (lf 13134568226422340206628) (lf 7969786163542802956324) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3375461)) (node (node (lf 85771907383428) (lf 1117004865827684428) (lf 85771907383428) (lf 85771907383428)) (node (lf 57730333810761) (lf 8781587002582412951560) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676909) (lf 936859785516154954) (lf 15906676909) (lf 15906676909)) (lf 13422911560)) (node (node (lf 53330676293661) (lf 15301640278) (lf 53330676293661) (lf 53330676293661)) (node (lf 123709085573325) (lf 999880487445200916) (lf 123709085573325) (lf 123709085573325)) (lf 1007707) (lf 116558702215196)) (node (node (lf 11068532859376786292772) (lf 1103500665089097736) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136354006204616) (lf 8560145016600784257046) (lf 136354006204616) (lf 136354006204616)) (lf 3522857) (lf 125352782102568)))) (node (node (node (node (lf 286731) (lf 918828889097732140) (lf 286731) (lf 286731)) (node (lf 3288719399) (lf 1103500666028621846) (lf 3288719399) (lf 3288719399)) (node (lf 1826911) (lf 792723697592205344) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 1302673) (lf 1116998269160849472) (lf 1302673) (lf 1302673)) (node (lf 1564831) (lf 101164196823048) (lf 1564831) (lf 1564831)) (node (lf 135805324288167) (lf 828755801064947750) (lf 135805324288167) (lf 135805324288167)) (lf 3309935)) (node (node (lf 1261056275651919880) (lf 112158642618444) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 99740291179273090748661770) (lf 8191020978444014092300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007699) (lf 972891874627551300) (lf 1007699) (lf 1007699)) (lf 15301640203)) (node (node (lf 6778363941) (lf 125352782102618) (lf 6778363941) (lf 6778363941)) (node (lf 51133264076821) (lf 855785094202769428) (lf 51133264076821) (lf 51133264076821)) (lf 3318163) (lf 85770363551772))) (node (node (node (lf 1409392645) (lf 1116987273641639980) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 134701315031078) (lf 16040452263) (lf 16040452263)) (node (lf 53332555800657) (lf 104465953177632) (lf 53332555800657) (lf 53332555800657)) (lf 3195211)) (node (node (lf 3288473609) (lf 109959619199048) (lf 3288473609) (lf 3288473609)) (node (lf 1728707) (lf 828753600028393480) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 8560145025396877279270) (lf 66527500738601) (lf 66527500738601)) (lf 3416479)) (node (node (lf 10478164982626875818004) (lf 1117009263874228308) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1062963875027697804) (lf 828755799320117260) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 8560289168072744091736) (lf 2023543) (lf 2023543)) (lf 1116978477548240924)) (node (node (lf 11745419427) (lf 123153758896224) (lf 11745419427) (lf 11745419427)) (node (lf 1777753) (lf 8560226080294565445652) (lf 1777753) (lf 1777753)) (lf 3293455) (lf 112155958018088))) (node (node (node (lf 79791760605864921497911300) (lf 94566456573996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 20669939748) (lf 1103503968992739416) (lf 20669939748) (lf 20669939748)) (node (lf 7181492323) (lf 1071978764487606304) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 14161191059) (lf 8265096220299510841420) (lf 14161191059) (lf 14161191059)) (node (lf 13826064578) (lf 1071957875511640072) (lf 13826064578) (lf 13826064578)) (node (lf 109412288176133265261609002) (lf 7969930285327948841008) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 327691)) (node (node (lf 6375596059) (lf 125351037190230) (lf 6375596059) (lf 6375596059)) (node (lf 16040714443) (lf 6493929535256949604372) (lf 16040714443) (lf 16040714443)) (lf 136905775325369) (lf 8412634117704157593628)) (node (node (lf 10994466657705893576714) (lf 1032298) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8120901717) (lf 828753600967917590) (lf 8120901717) (lf 8120901717)) (lf 3490077) (lf 704552))) (node (node (node (lf 80999653353768227677749252) (lf 105561572687936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711688377) (lf 8559955857719852957704) (lf 16711688377) (lf 16711688377)) (node (lf 128108474425509) (lf 936849888569327652) (lf 128108474425509) (lf 128108474425509)) (lf 3506533)) (node (node (lf 116558702747780) (lf 112157300310092) (lf 116558702747780) (lf 116558702747780)) (node (lf 12101532530700077006856) (lf 8560289124092278980616) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826438324327) (lf 972891881070067792) (lf 69826438324327) (lf 69826438324327)) (lf 1117004867103031372)) (node (node (lf 1335331) (lf 126452293746774) (lf 1335331) (lf 1335331)) (node (lf 123709085556881) (lf 6272631656766815633428) (lf 123709085556881) (lf 123709085556881)) (lf 208915397443676) (lf 1026906483659030556)) (node (node (lf 97318390292621) (lf 1103473177566429196) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909840411) (lf 7674755344256643710998) (lf 52232909840411) (lf 52232909840411)) (lf 3375405) (lf 136347495776296)))) (node (node (node (node (lf 1204357) (lf 954857684774584364) (lf 1204357) (lf 1204357)) (node (lf 7449468971) (lf 16443179040) (lf 7449468971) (lf 7449468971)) (node (lf 69825498701903) (lf 972867685371379744) (lf 69825498701903) (lf 69825498701903)) (lf 3375425)) (node (node (lf 1433739) (lf 8412634141893413404744) (lf 1433739) (lf 1433739)) (node (lf 175926223028256) (lf 972852292208558088) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577847527) (lf 8560081975002093977638) (lf 16577847527) (lf 16577847527)) (lf 3252619)) (node (node (lf 10404098780955983101962) (lf 116554273046612) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1679437) (lf 7010438364923710062604) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 1044953867785797700) (lf 679987) (lf 679987)) (lf 16643981323)) (node (node (lf 125905692565637) (lf 136347495776346) (lf 125905692565637) (lf 125905692565637)) (node (lf 12544200349672429731860) (lf 972878684514615316) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3178761) (lf 918828887084204072))) (node (node (node (lf 9463472261) (lf 11543461932) (lf 9463472261) (lf 9463472261)) (node (lf 91880723694654925561987088) (lf 134701986119728) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12986944728738600452128) (lf 122058139484192) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244369)) (node (node (lf 5436219409) (lf 123158724870216) (lf 5436219409) (lf 5436219409)) (node (lf 55530236715075) (lf 7674611221371986198536) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835916005) (lf 972878685991010346) (lf 136904835916005) (lf 136904835916005)) (lf 3539325)) (node (node (lf 86322065875085) (lf 9150593983432754987092) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436465227) (lf 101164465553420) (lf 5436465227) (lf 5436465227)) (lf 8523800679) (lf 94568469331996)) (node (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973401685) (lf 738672804677025814) (lf 5973401685) (lf 5973401685)) (lf 3408153) (lf 112157300195368))) (node (node (node (lf 13422952585) (lf 7822320312737077985344) (lf 13422952585) (lf 13422952585)) (node (lf 12819308711) (lf 5460866824533992112136) (lf 12819308711) (lf 12819308711)) (node (lf 15504007363) (lf 747687702660694052) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 1220629) (lf 116561923440716) (lf 1220629) (lf 1220629)) (node (lf 15436726466) (lf 999873890375729160) (lf 15436726466) (lf 15436726466)) (node (lf 1941613) (lf 8781695110963702595632) (lf 1941613) (lf 1941613)) (lf 1026915279751708683)) (node (node (lf 12819095707) (lf 8456454230) (lf 12819095707) (lf 12819095707)) (node (lf 1712209) (lf 8559964871516177481748) (lf 1712209) (lf 1712209)) (lf 136904835801273) (lf 9150503880653881835548)) (node (node (lf 11745452195) (lf 1103463281693196296) (lf 11745452195) (lf 11745452195)) (node (lf 8120901705) (lf 7674638250666331865110) (lf 8120901705) (lf 8120901705)) (lf 3162407) (lf 7114276904))) (node (node (node (lf 112710479126669) (lf 1116998268757950528) (lf 112710479126669) (lf 112710479126669)) (node (lf 1556634) (lf 6493929528659879837704) (lf 1556634) (lf 1556634)) (node (lf 1099005867797004452) (lf 7674701308757696561188) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457383)) (node (node (lf 10604437650) (lf 8412724216084984234060) (lf 10604437650) (lf 10604437650)) (node (lf 14027399305) (lf 5682263784414951669772) (lf 14027399305) (lf 14027399305)) (node (lf 110621361574202983892762670) (lf 1044953873154637912) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 704523)) (node (node (lf 11208532131) (lf 16643981398) (lf 11208532131) (lf 11208532131)) (node (lf 1008921229322190992) (lf 7674584206371291693076) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17181868268) (lf 1026906483659063324)) (node (node (lf 130303739125901) (lf 1103464382010146836) (lf 130303739125901) (lf 130303739125901)) (node (lf 104576584816600607743361050) (lf 8781650060673777647638) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522861) (lf 136347898544168)))) (node (node (node (node (lf 1335435) (lf 954857686116761644) (lf 1335435) (lf 1335435)) (node (lf 11879702699) (lf 134705073340448) (lf 11879702699) (lf 11879702699)) (node (lf 15034212510) (lf 101166210138144) (lf 15034212510) (lf 15034212510)) (lf 3522881)) (node (node (lf 1695919) (lf 8265096218100487585864) (lf 1695919) (lf 1695919)) (node (lf 141300197695665) (lf 6493992579054663139336) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 936849888703545382) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 10671579283) (lf 116555346788436) (lf 10671579283) (lf 10671579283)) (node (lf 51132458688581) (lf 828747003226963980) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007251) (lf 8560226109981379395658) (lf 2007251) (lf 2007251)) (lf 918820090991149084)) (node (node (lf 125355399856260) (lf 136347898544218) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311307530389) (lf 7674701299961603538964) (lf 119311307530389) (lf 119311307530389)) (lf 3178765) (lf 1026915279751708712))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 118759604838488) (lf 106114751783085) (lf 106114751783085)) (node (lf 1153045214564909264) (lf 1044939574134423584) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391829)) (node (node (lf 11879456905) (lf 125357748158536) (lf 11879456905) (lf 11879456905)) (node (lf 55530505183301) (lf 8560081958509419560968) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117020816129425608) (lf 936849889374634032) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441023)) (node (node (lf 86321998758028) (lf 126458065109076) (lf 86321998758028) (lf 86321998758028)) (node (lf 7449731147) (lf 7453340366678639755276) (lf 7449731147) (lf 7449731147)) (lf 2040055) (lf 864776898818342940)) (node (node (lf 57727112241161) (lf 136354743648356) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526426882121) (lf 1044917583901622294) (lf 66526426882121) (lf 66526426882121)) (lf 3162395) (lf 116554273030184))) (node (node (node (lf 352267) (lf 918839884214009920) (lf 352267) (lf 352267)) (node (lf 16577405095) (lf 5534689829625983565832) (lf 16577405095) (lf 16577405095)) (node (lf 59930430971973) (lf 828755800930730020) (lf 59930430971973) (lf 59930430971973)) (lf 3440993)) (node (node (lf 696341) (lf 1008918473160179788) (lf 696341) (lf 696341)) (node (lf 44535120437257) (lf 8560199052099731406856) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 114361557975108) (lf 7315693645) (lf 7315693645)) (lf 12885426187)) (node (node (lf 14966841503) (lf 15033172054) (lf 14966841503) (lf 14966841503)) (node (lf 12396644407632502292496) (lf 101165002129428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9187586568371679461560) (lf 8265096193911231774748)) (node (node (lf 26941055131661) (lf 1103478674856214536) (lf 26941055131661) (lf 26941055131661)) (node (lf 136904298930377) (lf 936849887629803542) (lf 136904298930377) (lf 136904298930377)) (lf 3309863) (lf 15033172008))) (node (node (node (lf 112711552835717) (lf 1008911878103760960) (lf 112711552835717) (lf 112711552835717)) (node (lf 1432179870104141854) (lf 8781325793804024987656) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 61029942616103) (lf 936838887815807012) (lf 61029942616103) (lf 61029942616103)) (lf 3359083)) (node (node (lf 2214780937) (lf 1008918475173527628) (lf 2214780937) (lf 2214780937)) (node (lf 128107668971721) (lf 6272559594774731063308) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040706222) (lf 972881979022803006) (lf 16040706222) (lf 16040706222)) (lf 125351037190155)) (node (node (lf 15235080355) (lf 123152416637018) (lf 15235080355) (lf 15235080355)) (node (lf 5839167571) (lf 7010510426915794632724) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902398014) (lf 8412724189696705167388)) (node (node (lf 130303739076749) (lf 1103478675661520916) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241869901) (lf 7453250302382673575962) (lf 6241869901) (lf 6241869901)) (lf 3260721) (lf 900814489246040108))))) (node (node (node (node (node (lf 90117) (lf 918828888023990316) (lf 90117) (lf 90117)) (node (lf 1062946280693858444) (lf 1103509461987557396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6241820749) (lf 8560226083593100328986) (lf 6241820749) (lf 6241820749)) (lf 3424565)) (node (node (lf 647199) (lf 105561572851776) (lf 647199) (lf 647199)) (node (lf 12953575599) (lf 738665108095631368) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 8560262117887677497380) (lf 16040927463) (lf 16040927463)) (lf 3539307)) (node (node (lf 5972860937) (lf 126457528238156) (lf 5972860937) (lf 5972860937)) (node (lf 1663051) (lf 7453151215494289850380) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 8560289153779092930622) (lf 974931) (lf 974931)) (lf 15033171979)) (node (node (lf 3020234789) (lf 125351439925338) (lf 3020234789) (lf 3020234789)) (node (lf 116562394103954) (lf 828759098391920660) (lf 116562394103954) (lf 116562394103954)) (lf 3187075) (lf 125354795368476))) (node (node (node (lf 1089541) (lf 1026915279752052780) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 1103509463061299236) (lf 12819226795) (lf 12819226795)) (node (lf 53332690018385) (lf 936845484885409824) (lf 53332690018385) (lf 53332690018385)) (lf 3408201)) (node (node (lf 3288473613) (lf 1008916274136924232) (lf 3288473613) (lf 3288473613)) (node (lf 1597507) (lf 8560027915313891016712) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 7674701309857208188966) (lf 66527500754985) (lf 66527500754985)) (lf 3219847)) (node (node (lf 15944730714125) (lf 1026937269984641108) (lf 15944730714125) (lf 15944730714125)) (node (lf 130306155323533) (lf 7453223273088327909388) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040053) (lf 8560262142076933308496) (lf 2040053) (lf 2040053)) (lf 1026906483658653724)) (node (node (lf 88859811084653856798556166) (lf 1035951068054077536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232775720983) (lf 7674755343157132083220) (lf 52232775720983) (lf 52232775720983)) (lf 3162383) (lf 1026926274868150312))) (node (node (node (lf 1122313) (lf 126455380754476) (lf 1122313) (lf 1122313)) (node (lf 105564995944592) (lf 1103500669920936016) (lf 105564995944592) (lf 105564995944592)) (node (lf 6913040483) (lf 1044949469739221024) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 1812111379) (lf 13422805064) (lf 1812111379) (lf 1812111379)) (node (lf 97926681079912863791333380) (lf 972878683709308936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030211084363) (lf 7969849220534656024624) (lf 61030211084363) (lf 61030211084363)) (lf 85770362912779)) (node (node (lf 4228128799) (lf 14228111444) (lf 4228128799) (lf 4228128799)) (node (lf 16040730831) (lf 8781559983183671934988) (lf 16040730831) (lf 16040730831)) (lf 206716307161176) (lf 918820091662532636)) (node (node (lf 10920688686960707141640) (lf 15436071014) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6510288981) (lf 7969732112650693017622) (lf 6510288981) (lf 6510288981)) (lf 3375389) (lf 123151745466408))) (node (node (node (lf 1663115) (lf 105559156768832) (lf 1663115) (lf 1663115)) (node (lf 135252682408086) (lf 828743704423596040) (lf 135252682408086) (lf 135252682408086)) (node (lf 13134550210374361710628) (lf 8560081973902582349860) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391845)) (node (node (lf 116558702747794) (lf 112158642454604) (lf 116558702747794) (lf 116558702747794)) (node (lf 48933703852041) (lf 8191327221019652587528) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906480301) (lf 972888582535184458) (lf 15906480301) (lf 15906480301)) (lf 112156226453515)) (node (node (lf 6509830161) (lf 1117018059967332438) (lf 6509830161) (lf 6509830161)) (node (lf 123709085573321) (lf 1044916484389994516) (lf 123709085573321) (lf 123709085573321)) (lf 1007725) (lf 954848891365916700)) (node (node (lf 11068532857727317475340) (lf 1103509461182251016) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 136354476007624) (lf 909809593067536406) (lf 136354476007624) (lf 136354476007624)) (lf 3195179) (lf 15435874344)))) (node (node (node (node (lf 286739) (lf 112161729380396) (lf 286739) (lf 286739)) (node (lf 4228259887) (lf 1103509462121775126) (lf 4228259887) (lf 4228259887)) (node (lf 53332690034775) (lf 101166075904032) (lf 53332690034775) (lf 53332690034775)) (lf 3277119)) (node (node (lf 1433745) (lf 7822338331533634011208) (lf 1433745) (lf 1433745)) (node (lf 1581121) (lf 74771354353672) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 828759099599880230) (lf 15638257831) (lf 15638257831)) (lf 3342703)) (node (node (lf 1261056276323024904) (lf 136353133035596) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 927853687049044106) (lf 8559955859918876213260) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007667) (lf 999913472794427460) (lf 1007667) (lf 1007667)) (lf 868363)) (node (node (lf 6778298373) (lf 15435874394) (lf 6778298373) (lf 6778298373)) (node (lf 48933972254741) (lf 101165002424340) (lf 48933972254741) (lf 48933972254741)) (lf 3350935) (lf 136349911810076))) (node (node (node (lf 2483134469) (lf 94566456410156) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 1103496269055787046) (lf 16040583343) (lf 16040583343)) (node (lf 53332287299617) (lf 12348588064) (lf 53332287299617) (lf 53332287299617)) (lf 3342667)) (node (node (lf 5435957257) (lf 1008916274136957000) (lf 5435957257) (lf 5435957257)) (node (lf 1859779) (lf 7674593206973476683784) (lf 1859779) (lf 1859779)) (node (lf 57731139051561) (lf 936839987327434790) (lf 57731139051561) (lf 57731139051561)) (lf 3441021)) (node (node (lf 10478164982626875817996) (lf 8412724220483030745172) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129756131049612) (lf 7453250294686092181516) (lf 129756131049612) (lf 129756131049612)) (node (lf 8523817079) (lf 8781695136252470034526) (lf 8523817079) (lf 8523817079)) (lf 7527046286976412385308)) (node (node (lf 15503515811) (lf 136354475212896) (lf 15503515811) (lf 15503515811)) (node (lf 53332287348821) (lf 8781587009179482718228) (lf 53332287348821) (lf 53332287348821)) (lf 3326223) (lf 112156226453544))) (node (node (node (lf 9664798852) (lf 136350985551916) (lf 9664798852) (lf 9664798852)) (node (lf 20669939732) (lf 1103509466550960216) (lf 20669939732) (lf 20669939732)) (node (lf 15504023779) (lf 6494001601647080685604) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 10403111059) (lf 8412670172889455689804) (lf 10403111059) (lf 10403111059)) (node (lf 126457663258818) (lf 909801896486141960) (lf 126457663258818) (lf 126457663258818)) (node (lf 109412288176133265261412394) (lf 8560226095687728234544) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 1138728)) (node (node (lf 4228112407) (lf 7114276950) (lf 4228112407) (lf 4228112407)) (node (lf 1827023) (lf 7010438369321756573716) (lf 1827023) (lf 1827023)) (lf 141303956185305) (lf 8486421093999130017820)) (node (node (lf 90068884478223274941366282) (lf 136347898544234) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769417) (lf 7010510428015306260502) (lf 66526963769417) (lf 66526963769417)) (lf 3522845) (lf 136347495612456))) (node (node (node (lf 81000833945388945089052676) (lf 1026926274868363328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16644571321) (lf 675614713043927048) (lf 16644571321) (lf 16644571321)) (node (lf 130307766132901) (lf 972878685588357156) (lf 130307766132901) (lf 130307766132901)) (lf 3539301)) (node (node (lf 1237015) (lf 13690945612) (lf 1237015) (lf 1237015)) (node (lf 99135754527527676485861384) (lf 8781650052977196253192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438324303) (lf 999913478834339920) (lf 69826438324303) (lf 69826438324303)) (lf 14227767307)) (node (node (lf 2617548835) (lf 868438) (lf 2617548835) (lf 2617548835)) (node (lf 123709085524113) (lf 6493992585651732906004) (lf 123709085524113) (lf 123709085524113)) (lf 2105589) (lf 10469687324)) (node (node (lf 130304007577771) (lf 1103478675124649996) (lf 130304007577771) (lf 130304007577771)) (node (lf 104576584825608357357961290) (lf 7969930271034297679894) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391789) (lf 8456585256)))) (node (node (node (node (lf 1335429) (lf 954857685043019820) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 134704133701664) (lf 4228243495) (lf 4228243495)) (node (lf 69825364451415) (lf 999889283538255904) (lf 69825364451415) (lf 69825364451415)) (lf 3408193)) (node (node (lf 1695883) (lf 112163608428616) (lf 1695883) (lf 1695883)) (node (lf 175926222913568) (lf 1044909887320227848) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911015) (lf 855785095410728998) (lf 16040911015) (lf 16040911015)) (lf 3375481)) (node (node (lf 10404368998033136959498) (lf 1008922871206690900) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 44535388921925) (lf 675616914483101708) (lf 44535388921925) (lf 44535388921925)) (node (lf 13651140118577370775602) (lf 1071975465952673860) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 16644137080)) (node (node (lf 94569074278532) (lf 8456585306) (lf 94569074278532) (lf 94569074278532)) (node (lf 12544182333624451366932) (lf 1044936278552674324) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3211529) (lf 954857684640038952))) (node (node (node (lf 10000343173) (lf 1116987273641672748) (lf 10000343173) (lf 10000343173)) (node (lf 11215841098488869093392) (lf 1103496269726875696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12986944727638820388896) (lf 127555697704992) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293521)) (node (node (lf 9731940489) (lf 9150593976835685220424) (lf 9731940489) (lf 9731940489)) (node (lf 55530505150531) (lf 828759097586614280) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608659657) (lf 1044936280029069354) (lf 128108608659657) (lf 128108608659657)) (lf 3359103)) (node (node (lf 86321998758028) (lf 1008922873220038740) (lf 86321998758028) (lf 86321998758028)) (node (lf 6376005711) (lf 909828289194442764) (lf 6376005711) (lf 6376005711)) (lf 8523800663) (lf 7822284264148849655836)) (node (node (lf 57727112241189) (lf 15301689444) (lf 57727112241189) (lf 57727112241189)) (node (lf 53332287348809) (lf 792716001010778134) (lf 53332287348809) (lf 53332287348809)) (lf 3424537) (lf 13690830888))) (node (node (node (lf 1138699) (lf 900825484362317888) (lf 1138699) (lf 1138699)) (node (lf 12819308695) (lf 630578719186059272) (lf 12819308695) (lf 12819308695)) (node (lf 15504007331) (lf 7674593222366639472676) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 1946329107) (lf 9150539935839179931724) (lf 1946329107) (lf 1946329107)) (node (lf 1646665) (lf 1044909887320522760) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 936853188446388286) (lf 7315742821) (lf 7315742821)) (lf 11543085067)) (node (node (lf 14966579355) (lf 1026943867054456918) (lf 14966579355) (lf 14966579355)) (node (lf 53331750395977) (lf 828747003763834900) (lf 53331750395977) (lf 53331750395977)) (lf 9445854497302812360920) (lf 918820094346887196)) (node (node (lf 783720904639398026) (lf 1103472077786349576) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709622493385) (lf 7969786155846221561878) (lf 123709622493385) (lf 123709622493385)) (lf 3211559) (lf 737320))) (node (node (node (lf 112711552868493) (lf 105561572720704) (lf 112711552868493) (lf 112711552868493)) (node (lf 12752076954) (lf 7674521149379438624776) (lf 12752076954) (lf 12752076954)) (node (lf 1099008066820260004) (lf 7969849213937586257956) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3506535)) (node (node (lf 2214780949) (lf 1008918473831350348) (lf 2214780949) (lf 2214780949)) (node (lf 15638143177) (lf 666609712812425228) (lf 15638143177) (lf 15638143177)) (node (lf 16040902862) (lf 1071975470918910040) (lf 16040902862) (lf 16040902862)) (lf 8456421383)) (node (node (lf 11476967587) (lf 1032278) (lf 11476967587) (lf 11476967587)) (node (lf 1008921229322158224) (lf 7969732111551181389844) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 69826438225983) (lf 10469720092)) (node (node (lf 97318390243469) (lf 134700106776596) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584825607806998102042) (lf 738675003700281370) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178801) (lf 864785692495446060)))) (node (node (node (node (lf 1335443) (lf 116559775957036) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 134705744511008) (lf 11879702695) (lf 11879702695)) (node (lf 123160269275294) (lf 936839987327189024) (lf 123160269275294) (lf 123160269275294)) (lf 3547567)) (node (node (lf 927837191354318986) (lf 116561655005256) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 106115624272048) (lf 828752500516749320) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500755045) (lf 972878685722574886) (lf 66527500755045) (lf 66527500755045)) (lf 3473785)) (node (node (lf 711654513434574986) (lf 14227783764) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 42336231399437) (lf 7453178237092054122508) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 8560289160376162697290) (lf 2023651) (lf 2023651)) (lf 954848888546983964)) (node (node (lf 1026915284114751620) (lf 8486529217773582450784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 134154915848402) (lf 7969849205141493235732) (lf 134154915848402) (lf 134154915848402)) (lf 3195149) (lf 11543085096))) (node (node (node (lf 11074183301) (lf 1026915280154820652) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766673) (lf 134705745166440) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709958062288) (lf 118753161936928) (lf 123709958062288) (lf 123709958062288)) (lf 3424597)) (node (node (lf 14026940553) (lf 9150611991234194735176) (lf 14026940553) (lf 14026940553)) (node (lf 55531042054213) (lf 8781442887394336833544) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093924) (lf 972878686393663536) (lf 136355080093924) (lf 136355080093924)) (lf 3473791)) (node (node (lf 10537304204) (lf 14227947604) (lf 10537304204) (lf 10537304204)) (node (lf 7449862223) (lf 7969849200743446724620) (lf 7449862223) (lf 7449862223)) (lf 2023655) (lf 900805693153017884)) (node (node (lf 26940786647049) (lf 15301853284) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973401673) (lf 1071939182068498454) (lf 5973401673) (lf 5973401673)) (lf 3244315) (lf 1008922871206674472))) (node (node (node (lf 614411) (lf 112163071557696) (lf 614411) (lf 614411)) (node (lf 16577405079) (lf 666607513789169672) (lf 16577405079) (lf 16577405079)) (node (lf 59930430971941) (lf 828759099465662500) (lf 59930430971941) (lf 59930430971941)) (lf 3490145)) (node (node (lf 5704491029) (lf 1026932871938097228) (lf 5704491029) (lf 5704491029)) (node (lf 57730333745221) (lf 7969930263337716285448) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693613) (lf 118759604551748) (lf 7315693613) (lf 7315693613)) (lf 105561572507659)) (node (node (lf 2214830097) (lf 1117015860944044118) (lf 2214830097) (lf 2214830097)) (node (lf 12396644407632502259728) (lf 855765297221861396) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 9445854496202495295672) (lf 8412670146501176623132)) (node (node (lf 24741897609229) (lf 134702523547656) (lf 24741897609229) (lf 24741897609229)) (node (lf 1117015867454554312) (lf 1044936278686892054) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326247) (lf 1117015860944044072))) (node (node (node (lf 112711552966797) (lf 125357211287616) (lf 112711552966797) (lf 112711552966797)) (node (lf 1432213954964602910) (lf 828747002958528520) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 13208400242012188368994) (lf 1044925280483311652) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3391851)) (node (node (lf 5972959255) (lf 1026932872340865100) (lf 5972959255) (lf 5972959255)) (node (lf 119311039013001) (lf 6493920523659648335884) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407076245678) (lf 1044939574134472766) (lf 131407076245678) (lf 131407076245678)) (lf 7114276875)) (node (node (lf 15235113123) (lf 15033172058) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 7674593213570546450452) (lf 6107603027) (lf 6107603027)) (lf 17249018081) (lf 1008892085552283676)) (node (node (lf 792728653582860428) (lf 134702523645972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6241869853) (lf 101165405077530) (lf 6241869853) (lf 6241869853)) (lf 3309873) (lf 900814489514475564))))) (node (node (node (node (node (lf 286725) (lf 8265060173910305767468) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 1103472078725873686) (lf 1433647) (lf 1433647)) (node (lf 6241820701) (lf 8781650062872800903194) (lf 6241820701) (lf 6241820701)) (lf 3473717)) (node (node (lf 81605370723245044590002182) (lf 136352327729216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953575583) (lf 747672307484590088) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777063) (lf 8560289139485441769508) (lf 131407277777063) (lf 131407277777063)) (lf 3162479)) (node (node (lf 5972959241) (lf 13691076684) (lf 5972959241) (lf 5972959241)) (node (lf 58829979623499) (lf 7674512144379207122956) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 936859778536783940) (lf 974899) (lf 974899)) (lf 1117015860944044039)) (node (node (lf 55528357437477) (lf 15301640282) (lf 55528357437477) (lf 55528357437477)) (node (lf 1744981) (lf 7010555462912068419604) (lf 1744981) (lf 1744981)) (lf 3227907) (lf 126454307012636))) (node (node (node (lf 872488965) (lf 94565114232876) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 1103478676869480486) (lf 16040452267) (lf 16040452267)) (node (lf 53332690018337) (lf 972874282441244704) (lf 53332690018337) (lf 53332690018337)) (lf 3490121)) (node (node (lf 5435957261) (lf 13422477384) (lf 5435957261) (lf 5435957261)) (node (lf 5033730115) (lf 8781388844198808289288) (lf 5033730115) (lf 5033730115)) (node (lf 57731273269289) (lf 7969849215037097885734) (lf 57731273269289) (lf 57731273269289)) (lf 3375485)) (node (node (lf 18143888187405) (lf 116555346821204) (lf 18143888187405) (lf 18143888187405)) (node (lf 129756332400842) (lf 828753600296828940) (lf 129756332400842) (lf 129756332400842)) (node (lf 2007269) (lf 8560289163674697580624) (lf 2007269) (lf 2007269)) (lf 1035913683047612444)) (node (node (lf 10847144907794660253702) (lf 15033253984) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12618104422856315822162) (lf 7969930269934786052116) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3244303) (lf 12885426216))) (node (node (node (lf 4899086345) (lf 11543593004) (lf 4899086345) (lf 4899086345)) (node (lf 417827) (lf 1103503968455868496) (lf 417827) (lf 417827)) (node (lf 7181475939) (lf 999917870841004064) (lf 7181475939) (lf 7181475939)) (lf 3424599)) (node (node (lf 10134659219) (lf 1117002667207360584) (lf 10134659219) (lf 10134659219)) (node (lf 15503794371) (lf 999900281473581064) (lf 15503794371) (lf 15503794371)) (node (lf 61030076604459) (lf 8560145030894435418160) (lf 61030076604459) (lf 61030076604459)) (lf 6040125451)) (node (node (lf 6375612447) (lf 1117009264277127252) (lf 6375612447) (lf 6375612447)) (node (lf 1695947) (lf 675621310113693716) (lf 1695947) (lf 1695947)) (lf 206716307046488) (lf 918820091930968092)) (node (node (lf 10920940892388331913224) (lf 1117019159881777254) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 66526426865737) (lf 8191093041535610290198) (lf 66526426865737) (lf 66526426865737)) (lf 3391773) (lf 125351037157416))) (node (node (node (lf 1155085) (lf 105560230510656) (lf 1155085) (lf 1155085)) (node (lf 135252279607446) (lf 7674512142180183867400) (lf 135252279607446) (lf 135252279607446)) (node (lf 13134568224772871192612) (lf 8781442902787499622436) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424613)) (node (node (lf 116558232961156) (lf 1008918473160212556) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729796874249) (lf 8560262102494514708488) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307430383788) (lf 1044946176573243466) (lf 130307430383788) (lf 130307430383788)) (lf 112157300195339)) (node (node (lf 6510092321) (lf 125352782102614) (lf 6510092321) (lf 6510092321)) (node (lf 123709085556937) (lf 1071938082556870676) (lf 123709085556937) (lf 123709085556937)) (lf 1007709) (lf 85767947468828)) (node (node (lf 11068532859376786243596) (lf 1103512759717183496) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52233044189259) (lf 936831191234412566) (lf 52233044189259) (lf 52233044189259)) (lf 3244331) (lf 126452293746728)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150503889449974857772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 134701180551200) (lf 7449485359) (lf 7449485359)) (node (lf 69825498701915) (lf 909817289648668704) (lf 69825498701915) (lf 69825498701915)) (lf 3309887)) (node (node (lf 1695889) (lf 918844280918343752) (lf 1695889) (lf 1695889)) (node (lf 35738356162593) (lf 909801896485847048) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911075) (lf 7674638259462424887334) (lf 16040911075) (lf 16040911075)) (lf 3482023)) (node (node (lf 1261056276323008520) (lf 13691240524) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 927853687049044106) (lf 8781316788803793485836) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 1044949469739221060) (lf 811091) (lf 811091)) (lf 1138794)) (node (node (lf 88255274378863047984037892) (lf 126452293746778) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132995510293) (lf 909828289731313684) (lf 51132995510293) (lf 51132995510293)) (lf 3514795) (lf 10470015004))) (node (node (node (lf 4630618117) (lf 1026915279752085548) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 1103509463195516966) (lf 1450033) (lf 1450033)) (node (lf 12986944728738600517712) (lf 114361557975072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178833)) (node (node (lf 3288604689) (lf 13422510152) (lf 3288604689) (lf 3288604689)) (node (lf 14161633475) (lf 7969741112153366380552) (lf 14161633475) (lf 14161633475)) (node (lf 66527500509225) (lf 7969930279830390702118) (lf 66527500509225) (lf 66527500509225)) (lf 3473789)) (node (node (lf 10478164980977407000588) (lf 8486511196778003169364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 129756332400780) (lf 7969759128750899150860) (lf 129756332400780) (lf 129756332400780)) (lf 8121147495) (lf 774704903854850076)) (node (node (lf 126455515504802) (lf 15033417824) (lf 126455515504802) (lf 126455515504802)) (node (lf 48934106603593) (lf 8191327227616722354196) (lf 48934106603593) (lf 48934106603593)) (lf 3227927) (lf 1008918473160097832))) (node (node (node (lf 109960827576452) (lf 11543756844) (lf 109960827576452) (lf 109960827576452)) (node (lf 169328146415636) (lf 1103512765085892696) (lf 169328146415636) (lf 169328146415636)) (node (lf 15369789635) (lf 828753601907441700) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 14161207443) (lf 8486457149184428113996) (lf 14161207443) (lf 14161207443)) (node (lf 15436677314) (lf 936823494653018120) (lf 15436677314) (lf 15436677314)) (node (lf 109412288167125515646877738) (lf 8191327243009885143088) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 918828887084204043)) (node (node (lf 6375596055) (lf 737366) (lf 6375596055) (lf 6375596055)) (node (lf 1958095) (lf 7674521155976508391444) (lf 1958095) (lf 1958095)) (lf 141303956185273) (lf 918820093004709916)) (node (node (lf 11745468587) (lf 16644030584) (lf 11745468587) (lf 11745468587)) (node (lf 6510288969) (lf 828759098526138390) (lf 6510288969) (lf 6510288969)) (lf 3277089) (lf 123151745499176))) (node (node (node (lf 81000834017446539126980612) (lf 105560230543424) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819194011) (lf 6051207670890045292552) (lf 12819194011) (lf 12819194011)) (node (lf 1099008067021611234) (lf 1044936279626416164) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3359079)) (node (node (lf 10256777031044682629126) (lf 1117004865827717196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14564335817) (lf 8781695088973470040072) (lf 14564335817) (lf 14564335817)) (node (lf 13503516619794991923246) (lf 1044949475108126800) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 6040502279)) (node (node (lf 2885984291) (lf 136347495776342) (lf 2885984291) (lf 2885984291)) (node (lf 1008921229322191048) (lf 828752501322055700) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2105581) (lf 85770363387932)) (node (node (lf 95119232770189) (lf 101164466003980) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584825608357357961242) (lf 8560226081394077073430) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440941) (lf 16643981352)))) (node (node (node (node (lf 1597573) (lf 8412670155297269645356) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 134704670638112) (lf 7449468967) (lf 7449468967)) (node (lf 69825364418639) (lf 1044925280483049504) (lf 69825364418639) (lf 69825364418639)) (lf 3440961)) (node (node (lf 1433759) (lf 954873077937373256) (lf 1433759) (lf 1433759)) (node (lf 106115691389105) (lf 1071931485487104008) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781927) (lf 101166210383910) (lf 16577781927) (lf 16577781927)) (lf 3408249)) (node (node (lf 10671595675) (lf 1026937269984608340) (lf 10671595675) (lf 10671595675)) (node (lf 51132727140427) (lf 7453160222693544607756) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023669) (lf 1044957166320730180) (lf 2023669) (lf 2023669)) (lf 1032203)) (node (node (lf 125355869642914) (lf 16643981402) (lf 125355869642914) (lf 125355869642914)) (node (lf 12544200348022960848916) (lf 1071957876316946452) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3227913) (lf 94564040146984))) (node (node (node (lf 11074084997) (lf 8412724198492798189612) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132681342992) (lf 1103500667773452336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 141302345490641) (lf 104458168549408) (lf 141302345490641) (lf 141302345490641)) (lf 3342673)) (node (node (lf 11879456909) (lf 1008916276150272072) (lf 11879456909) (lf 11879456909)) (node (lf 55531042021443) (lf 7674638242969750470664) (lf 55531042021443) (lf 55531042021443)) (node (lf 136904835915977) (lf 7969903260431649685546) (lf 136904835915977) (lf 136904835915977)) (lf 3383707)) (node (node (lf 10537353364) (lf 125358553464916) (lf 10537353364) (lf 10537353364)) (node (lf 7449747535) (lf 936849886958714892) (lf 7449747535) (lf 7449747535)) (lf 7986798679) (lf 8412580074508629049372)) (node (node (lf 26940786663433) (lf 1117018059967381604) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526963769431) (lf 936831191234117654) (lf 66526963769431) (lf 66526963769431)) (lf 3490073) (lf 1117004865827602472))) (node (node (node (lf 106507) (lf 109964048269376) (lf 106507) (lf 106507)) (node (lf 16577454265) (lf 7453115184498247565320) (lf 16577454265) (lf 16577454265)) (node (lf 1035953273856082082) (lf 7969741127546529169444) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375457)) (node (node (lf 237589) (lf 954875279644983372) (lf 237589) (lf 237589)) (node (lf 48933703852101) (lf 7674755336560062316552) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742797) (lf 972881985465417790) (lf 7315742797) (lf 7315742797)) (lf 11543863340)) (node (node (lf 12819095703) (lf 1035951066443415638) (lf 12819095703) (lf 12819095703)) (node (lf 101553310987325458780586000) (lf 738671705165398036) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445854497302812360888) (lf 954848888681562140)) (node (node (lf 1417261) (lf 1103473177297993736) (lf 1417261) (lf 1417261)) (node (lf 136904298930389) (lf 855785094336987158) (lf 136904298930389) (lf 136904298930389)) (lf 3227943) (lf 1026943867054456872))) (node (node (node (lf 95118293049477) (lf 8412724209487914467392) (lf 95118293049477) (lf 95118293049477)) (node (lf 1392794) (lf 7969669054559328321544) (lf 1392794) (lf 1392794)) (node (lf 1099008067021611172) (lf 8191210142822503530532) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211625)) (node (node (lf 1543675913) (lf 123158993305676) (lf 1543675913) (lf 1543675913)) (node (lf 14564270217) (lf 6051198665889813790732) (lf 14564270217) (lf 14564270217)) (node (lf 16040902830) (lf 1044957171689521246) (lf 16040902830) (lf 16040902830)) (lf 8456421387)) (node (node (lf 15235063971) (lf 136347898544214) (lf 15235063971) (lf 15235063971)) (node (lf 1008921229187940496) (lf 6494001592850987663380) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 14093884496544902529118) (lf 1116978477548650524)) (node (node (lf 130304007577765) (lf 1103472078591655956) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510321755) (lf 101165404782618) (lf 6510321755) (lf 6510321755)) (lf 3211569) (lf 8412580083304722071596)))) (node (node (node (node (lf 1597587) (lf 954857687458938924) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 1103473179177041956) (lf 12819243183) (lf 12819243183)) (node (lf 123160269275294) (lf 909820588183601184) (lf 123160269275294) (lf 123160269275294)) (lf 3178821)) (node (node (lf 1187857) (lf 9150539933640156676168) (lf 1187857) (lf 1187857)) (node (lf 140750441922744) (lf 7674584199774221926408) (lf 140750441922744) (lf 140750441922744)) (node (lf 57731273498697) (lf 999900283486847014) (lf 57731273498697) (lf 57731273498697)) (lf 3506553)) (node (node (lf 1286173) (lf 1117009263874195540) (lf 1286173) (lf 1286173)) (node (lf 44535388872717) (lf 765688905285763084) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 8781650089261079969866) (lf 2023635) (lf 2023635)) (lf 85767678656540)) (node (node (lf 125355869642884) (lf 125359358771296) (lf 125355869642884) (lf 125355869642884)) (node (lf 1098997070630109332) (lf 8560145015501272629268) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244301) (lf 1116987273641295912))) (node (node (node (lf 73735) (lf 125355869110316) (lf 73735) (lf 73735)) (node (lf 105564995961004) (lf 1103509464806129726) (lf 105564995961004) (lf 105564995961004)) (node (lf 140752589668568) (lf 127550328700960) (lf 140752589668568) (lf 140752589668568)) (lf 3473749)) (node (node (lf 14027202705) (lf 126457259802696) (lf 14027202705) (lf 14027202705)) (node (lf 55531042086981) (lf 101164197117960) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542600) (lf 999900284157935664) (lf 128108541542600) (lf 128108541542600)) (lf 3506559)) (node (node (lf 1302559) (lf 1117009263874359380) (lf 1302559) (lf 1302559)) (node (lf 14027448523) (lf 8560145011103226118156) (lf 14027448523) (lf 14027448523)) (lf 2039929) (lf 900805693421453340)) (node (node (lf 57727649128485) (lf 1117018060370149476) (lf 57727649128485) (lf 57727649128485)) (node (lf 8120901719) (lf 828752501456273430) (lf 8120901719) (lf 8120901719)) (lf 3277083) (lf 1026937269984591912))) (node (node (node (lf 1155211) (lf 918839885556187200) (lf 1155211) (lf 1155211)) (node (lf 12819161239) (lf 6051198663690790535176) (lf 12819161239) (lf 12819161239)) (node (lf 57731139018789) (lf 792723698934480932) (lf 57731139018789) (lf 57731139018789)) (lf 3514795)) (node (node (lf 117108525670547) (lf 112157300277324) (lf 117108525670547) (lf 117108525670547)) (node (lf 48933166948361) (lf 8191291192222633558024) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 122058139484228) (lf 7315497005) (lf 7315497005)) (lf 109960491614280)) (node (node (lf 4362346525) (lf 123153758814294) (lf 4362346525) (lf 4362346525)) (node (lf 12396644407632368042000) (lf 936830091722489876) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1040507) (lf 8486457122796149047324)) (node (node (lf 26941055082509) (lf 134699301765128) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159866671304) (lf 7674701301061115166742) (lf 123159866671304) (lf 123159866671304)) (lf 3408169) (lf 15301640232))) (node (node (node (lf 6346382602072256233604) (lf 1026926276613275712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1581247) (lf 693629113969360904) (lf 1581247) (lf 1581247)) (node (lf 131407277777123) (lf 7969930278730879074340) (lf 131407277777123) (lf 131407277777123)) (lf 3441003)) (node (node (lf 5972877321) (lf 125358016593996) (lf 5972877321) (lf 5972877321)) (node (lf 128107132035209) (lf 828743704692031500) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407076245678) (lf 7969930293024530235454) (lf 131407076245678) (lf 131407076245678)) (lf 737287)) (node (node (lf 1017906985415508131) (lf 1117015860944044122) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 6107619411) (lf 7969741118750436147220) (lf 6107619411) (lf 6107619411)) (lf 17249018049) (lf 123155772080156)) (node (node (lf 1062946280693907620) (lf 134700107071508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510321749) (lf 936849887898239002) (lf 6510321749) (lf 6510321749)) (lf 3326257) (lf 109962706092076))))) (node (node (node (node (node (lf 155659) (lf 8412634126500250615852) (lf 155659) (lf 155659)) (node (lf 3288719403) (lf 134702523662358) (lf 3288719403) (lf 3288719403)) (node (lf 6241755165) (lf 747687700647411744) (lf 6241755165) (lf 6241755165)) (lf 3506485)) (node (node (lf 1187979) (lf 12885934144) (lf 1187979) (lf 1187979)) (node (lf 1564847) (lf 792708304429383688) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 8781695104366632828964) (lf 16577798375) (lf 16577798375)) (lf 3285391)) (node (node (lf 1261056276323024916) (lf 1117004865827848268) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 99739700883462732043010058) (lf 7969660049559096819724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007715) (lf 1044946171204288580) (lf 1007715) (lf 1007715)) (lf 15301640199)) (node (node (lf 6778331173) (lf 1117018059967332442) (lf 6778331173) (lf 6778331173)) (node (lf 51133264076869) (lf 7674638249566820237332) (lf 51133264076869) (lf 51133264076869)) (lf 3252619) (lf 10469851164))) (node (node (node (lf 4630585349) (lf 11543429164) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 134702523793446) (lf 12819226791) (lf 12819226791)) (node (lf 53332689952801) (lf 999895880608120864) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)) (node (node (lf 2214731785) (lf 1117002666804428872) (lf 2214731785) (lf 2214731785)) (node (lf 1663171) (lf 6494001586253917896712) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 8191210143922015158310) (lf 66527500738633) (lf 66527500738633)) (lf 3391869)) (node (node (lf 10477894764999764770828) (lf 14227816532) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 114362968260748) (lf 7453232280287582666764) (lf 114362968260748) (lf 114362968260748)) (node (lf 2007253) (lf 8781695128555888640080) (lf 2007253) (lf 2007253)) (lf 10469310492)) (node (node (lf 10847144907794593103878) (lf 1117015860944126048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215151126) (lf 8191291198819703324692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260687) (lf 13422362664))) (node (node (node (lf 4899282953) (lf 1116987273641803820) (lf 4899282953) (lf 4899282953)) (node (lf 417811) (lf 1103509466014089296) (lf 417811) (lf 417811)) (node (lf 6778806339) (lf 1071975465952673824) (lf 6778806339) (lf 6778806339)) (lf 3490135)) (node (node (lf 10403094675) (lf 954875277229064268) (lf 10403094675) (lf 10403094675)) (node (lf 15503843529) (lf 1044936277747367944) (lf 15503843529) (lf 15503843529)) (node (lf 109412288176133265261609034) (lf 936845484885573680) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 327687)) (node (node (lf 2080595991) (lf 123151745499222) (lf 2080595991) (lf 2080595991)) (node (lf 14966972619) (lf 6051207677487115059220) (lf 14966972619) (lf 14966972619)) (lf 136905775456441) (lf 8265060165114212745244)) (node (node (lf 1400875) (lf 16643981418) (lf 1400875) (lf 1400875)) (node (lf 5973385289) (lf 8560027923010472411158) (lf 5973385289) (lf 5973385289)) (lf 3440925) (lf 7114244136))) (node (node (node (lf 42334217805837) (lf 12885606464) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682260630) (lf 7969660047360073564168) (lf 135252682260630) (lf 135252682260630)) (node (lf 13134568226422339960868) (lf 909828290805055524) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3457381)) (node (node (lf 954848892909928580) (lf 1026932871938129996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57730333745161) (lf 8781623031379431981064) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1071967774337515594) (lf 1957999) (lf 1957999)) (lf 13690830859)) (node (node (lf 87046201075363972919820304) (lf 15435874390) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912724066449) (lf 6125057704176870785044) (lf 114912724066449) (lf 114912724066449)) (lf 893021) (lf 1008892084881113116)) (node (node (lf 97318390292645) (lf 1103463281961631756) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133398212635) (lf 1044917583901917206) (lf 51133398212635) (lf 51133398212635)) (lf 3309867) (lf 868392)))) (node (node (node (node (lf 1138821) (lf 918828890439909420) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 134701314785312) (lf 3154468903) (lf 3154468903)) (node (lf 69825498701911) (lf 936838887815544864) (lf 69825498701911) (lf 69825498701911)) (lf 3350935)) (node (node (lf 1302667) (lf 8265060189303468556360) (lf 1302667) (lf 1302667)) (node (lf 175926223028272) (lf 936823494652723208) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007335) (lf 7969786164642314584102) (lf 15504007335) (lf 15504007335)) (lf 3359091)) (node (node (lf 1269787) (lf 1117004866230616140) (lf 1269787) (lf 1269787)) (node (lf 113263322349706) (lf 6272568601973985820684) (lf 113263322349706) (lf 113263322349706)) (node (lf 811059) (lf 999917870841004100) (lf 811059) (lf 811059)) (lf 16643981319)) (node (node (lf 125905692565667) (lf 868442) (lf 125905692565667) (lf 125905692565667)) (node (lf 12544200349672429731908) (lf 936849887495585812) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3383707) (lf 864785690750451752))) (node (node (node (lf 4630814725) (lf 94565114265644) (lf 4630814725) (lf 4630814725)) (node (lf 35737416605737) (lf 1103509463463952426) (lf 35737416605737) (lf 35737416605737)) (node (lf 12986944728738600517664) (lf 118759604551712) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211601)) (node (node (lf 5436088337) (lf 109959619231816) (lf 5436088337) (lf 5436088337)) (node (lf 15235375299) (lf 8560036922513145774088) (lf 15235375299) (lf 15235375299)) (node (lf 13282196222757367775272) (lf 8560226090190170095654) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3506557)) (node (node (lf 10478164982626875768844) (lf 123159530176596) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1695823) (lf 7453277316283856453644) (lf 1695823) (lf 1695823)) (lf 8121147479) (lf 8412490002516081475612)) (node (node (lf 26940786663461) (lf 1117015861346893920) (lf 26940786663461) (lf 26940786663461)) (node (lf 66526426882133) (lf 8781623037976501747732) (lf 66526426882133) (lf 66526426882133)) (lf 3277079) (lf 1026932871938015272))) (node (node (node (lf 13422895236) (lf 1116987274044571692) (lf 13422895236) (lf 13422895236)) (node (lf 20669825044) (lf 1103512766159634536) (lf 20669825044) (lf 20669825044)) (node (lf 15369789603) (lf 7010510435711887654948) (lf 15369789603) (lf 15369789603)) (lf 3473755)) (node (node (lf 14161240211) (lf 954875278302806092) (lf 14161240211) (lf 14161240211)) (node (lf 15436726472) (lf 972852292208853000) (lf 15436726472) (lf 15436726472)) (node (lf 109412288176132714901618730) (lf 8781623053369664536624) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 94564040146955)) (node (node (lf 10671579287) (lf 136347495645270) (lf 10671579287) (lf 10671579287)) (node (lf 16040845519) (lf 7969669061156398088212) (lf 16040845519) (lf 16040845519)) (lf 141303956054201) (lf 112160655638556)) (node (node (lf 11611234467) (lf 1103458883646619656) (lf 11611234467) (lf 11611234467)) (node (lf 8120967257) (lf 7010555464011580047382) (lf 8120967257) (lf 8120967257)) (lf 3227941) (lf 125351037190184))) (node (node (node (lf 95118293082253) (lf 12885639232) (lf 95118293082253) (lf 95118293082253)) (node (lf 1556650) (lf 6124994647185017716744) (lf 1556650) (lf 1556650)) (node (lf 9003074085041039229092) (lf 1071957877390688292) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408231)) (node (node (lf 10671546515) (lf 112158642487372) (lf 10671546515) (lf 10671546515)) (node (lf 15638077641) (lf 5534689831825006821388) (lf 15638077641) (lf 15638077641)) (node (lf 13503584176538181550126) (lf 999917876880851032) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 7114244107)) (node (node (lf 2886000675) (lf 8456585302) (lf 2886000675) (lf 2886000675)) (node (lf 941365585509941392) (lf 7010501419716539875348) (lf 941365585509941392) (lf 941365585509941392)) (lf 2007277) (lf 1008892084881145884)) (node (node (lf 130303739125925) (lf 1103509461450686476) (lf 130303739125925) (lf 130303739125925)) (node (lf 104576584825608357357895706) (lf 8781623039076013375510) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457325) (lf 1032232)))) (node (node (node (node (lf 1204363) (lf 8486457131592242069548) (lf 1204363) (lf 1204363)) (node (lf 7449600047) (lf 118755510911008) (lf 7449600047) (lf 7449600047)) (node (lf 15034212558) (lf 792724797103849504) (lf 15034212558) (lf 15034212558)) (lf 3506497)) (node (node (lf 1695903) (lf 954873078205808712) (lf 1695903) (lf 1695903)) (node (lf 141300197744825) (lf 6125057697579801018376) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870068535266394278) (lf 909828290939273254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424633)) (node (node (lf 10537361555) (lf 1035944469373567060) (lf 10537361555) (lf 10537361555)) (node (lf 44535388921869) (lf 7674521151578461880332) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 1071984262045827140) (lf 2007267) (lf 2007267)) (lf 774704900767809564)) (node (node (lf 1026915284114751620) (lf 1032282) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544200349672429617172) (lf 855765297624760340) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3293449) (lf 1008900880973791272))) (node (node (node (lf 10000375941) (lf 1008900881645305900) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132681310224) (lf 1103509463866605616) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 141302345441489) (lf 972881979022753824) (lf 141302345441489) (lf 141302345441489)) (lf 3375445)) (node (node (lf 14026940557) (lf 8486529204579442917448) (lf 14026940557) (lf 14026940557)) (node (lf 46734412161093) (lf 7969786148149640167432) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835899593) (lf 8560289142783976652842) (lf 136904835899593) (lf 136904835899593)) (lf 3408255)) (node (node (lf 10537353356) (lf 9150611997831264501844) (lf 10537353356) (lf 10537353356)) (node (lf 6375989323) (lf 1044936278015803404) (lf 6375989323) (lf 6375989323)) (lf 16712130791) (lf 105563585773596)) (node (node (lf 57727649128487) (lf 125352782151780) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510288983) (lf 972859988789952534) (lf 6510288983) (lf 6510288983)) (lf 3522841) (lf 116554004594728))) (node (node (node (lf 221195) (lf 918839882871832640) (lf 221195) (lf 221195)) (node (lf 12416508055) (lf 7674476113383164837896) (lf 12416508055) (lf 12416508055)) (node (lf 1876069) (lf 8560036937906308562980) (lf 1876069) (lf 1876069)) (lf 3408225)) (node (node (lf 5704491029) (lf 112156226535500) (lf 5704491029) (lf 5704491029)) (node (lf 57729796874309) (lf 7969903241739952013320) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 111063023042628) (lf 7315742765) (lf 7315742765)) (lf 105562445135936)) (node (node (lf 14966579351) (lf 123152416637014) (lf 14966579351) (lf 14966579351)) (node (lf 12396576851988690042896) (lf 792714901499150356) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9445854497302812229816) (lf 954848888949997596)) (node (node (lf 26941055131685) (lf 1103475376321282056) (lf 26941055131685) (lf 26941055131685)) (node (lf 136903762026697) (lf 101165136642070) (lf 136903762026697) (lf 136903762026697)) (lf 3260711) (lf 1035951066443415592))) (node (node (node (lf 112710479093893) (lf 123158187999296) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564735) (lf 8559964864919107715080) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8560145024297365651492) (lf 1892455) (lf 1892455)) (lf 3309929)) (node (node (lf 5972877333) (lf 9150593979034708475980) (lf 5972877333) (lf 5972877333)) (node (lf 15638012041) (lf 6124985642184786214924) (lf 15638012041) (lf 15638012041)) (node (lf 131407076245678) (lf 1071984267011932264) (lf 131407076245678) (lf 131407076245678)) (lf 9329164374)) (node (node (lf 11476983971) (lf 1026943867054456922) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 828753600833699860) (lf 1728595) (lf 1728595)) (lf 14093884496544902529086) (lf 85770363420700)) (node (node (lf 130304007577741) (lf 1103473178103300116) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241869909) (lf 828753601236353050) (lf 6241869909) (lf 6241869909)) (lf 3244337) (lf 105564659515436)))) (node (node (node (node (lf 1597603) (lf 94564040491052) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 1103478676735262756) (lf 16040468655) (lf 16040468655)) (node (lf 14966964382) (lf 101166881308704) (lf 14966964382) (lf 14966964382)) (lf 3195205)) (node (node (lf 1140957193) (lf 954873080621727816) (lf 1140957193) (lf 1140957193)) (node (lf 140750441922736) (lf 7969732104954111623176) (lf 140750441922736) (lf 140750441922736)) (node (lf 57731273498665) (lf 1044936279760633894) (lf 57731273498665) (lf 57731273498665)) (lf 3539321)) (node (node (lf 18143888236565) (lf 116556688965716) (lf 18143888236565) (lf 18143888236565)) (node (lf 114912724082829) (lf 101164465258508) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 8781695125257353756746) (lf 1859795) (lf 1859795)) (lf 85767947091996)) (node (node (lf 1368103) (lf 9150612004428334268512) (lf 1368103) (lf 1368103)) (node (lf 134154714497172) (lf 936830091722784788) (lf 134154714497172) (lf 134154714497172)) (lf 3293453) (lf 94566456066088))) (node (node (node (lf 188423) (lf 9150611975841031946284) (lf 188423) (lf 188423)) (node (lf 97318457409680) (lf 134704670638148) (lf 97318457409680) (lf 97318457409680)) (node (lf 140752589668560) (lf 972888576092618784) (lf 140752589668560) (lf 140752589668560)) (lf 3490133)) (node (node (lf 936845489248239752) (lf 13422641224) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 55531042021381) (lf 909828288926007304) (lf 55531042021381) (lf 55531042021381)) (node (lf 136355080093896) (lf 1044936280431722544) (lf 136355080093896) (lf 136355080093896)) (lf 3539327)) (node (node (lf 2214846491) (lf 116556689129556) (lf 2214846491) (lf 2214846491)) (node (lf 1712335) (lf 7969903243938975268876) (lf 1712335) (lf 1712335)) (lf 1693419988264484952) (lf 109961632350236)) (node (node (lf 57727112224777) (lf 15435907174) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287332425) (lf 7010501420816051503126) (lf 53332287332425) (lf 53332287332425)) (lf 3293467) (lf 14227767336))) (node (node (node (lf 1269899) (lf 954868679890862144) (lf 1269899) (lf 1269899)) (node (lf 104465954029718) (lf 6124985639985762959368) (lf 104465954029718) (lf 104465954029718)) (node (lf 13134568226422340206660) (lf 7674638258362913259556) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3539297)) (node (node (lf 117108525670533) (lf 13690912844) (lf 117108525670533) (lf 117108525670533)) (node (lf 57729259970569) (lf 8560226073697495678984) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676941) (lf 127555697705028) (lf 15906676941) (lf 15906676941)) (lf 109957203165195)) (node (node (lf 6509830173) (lf 125351439925334) (lf 6509830173) (lf 6509830173)) (node (lf 114912858317001) (lf 972858889278324756) (lf 114912858317001) (lf 114912858317001)) (lf 1007723) (lf 954848890023739420)) (node (node (lf 11068262641749675245580) (lf 1103496267042521096) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136354476007636) (lf 7969849206241004863510) (lf 136354476007636) (lf 136354476007636)) (lf 3457321) (lf 1117018059967332392))) (node (node (node (lf 7527046280383705464964) (lf 126456722931776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953575599) (lf 7674539163777948139528) (lf 12953575599) (lf 12953575599)) (node (lf 15638257891) (lf 8560226089090658467876) (lf 15638257891) (lf 15638257891)) (lf 3457387)) (node (node (lf 2214764553) (lf 9150611993433217990732) (lf 2214764553) (lf 2214764553)) (node (lf 128107668906121) (lf 7010429357724455305228) (lf 128107668906121) (lf 128107668906121)) (node (lf 1007735) (lf 8560226103384309628990) (lf 1007735) (lf 1007735)) (lf 737291)) (node (node (lf 1351717) (lf 123153758814298) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 6494019607249497178132) (lf 14295916739) (lf 14295916739)) (lf 17248821441) (lf 9150593952646429409308)) (node (node (lf 1062946280693907596) (lf 1103496267847827476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510321741) (lf 936833390257668122) (lf 6510321741) (lf 6510321741)) (lf 3375413) (lf 7822338316140471222316))))))
set_option maxRecDepth 524288 in
private def p25918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36348800c8b9f1a442e7465d8d423882313c6a10d09186e35086268c33186c30c46098c3618222f8c61b0be1178630d85e08b97186c2e545b78c3616da32dc65d0cb5194632e86508c8f1974323463f8cba18fa312c65d0c49172632e85c88cff1a3433f46718d1a19c2333c68d0ccd144e35a85128cf31ad433c460f8c1e1a2a31ac60f0c69194e32986888cef194c33b45cd8d0e173230fc6a30c3d15a635885688d571abc2b446a78d4e15a2347c6ad0ad1161635585688a271a3c289400d8b0a0032061c13f018537fe2b08dfe8af315742bc4dad8a6e36b26c5c0611b15156e291855a9ac7148c6b14d578176355a03fc05d00fd11be292846e861b018c18641d380c2074a2a9c5230aa501f602e807c88db149423644758a4a11d2238c52508e111ce29284728743149c1d0439d8a4e0e721cfc527073d155629185548ab3148c2ac45578a46155a69bc05f1a6d046e02f811a9ad30a9c6b44d5f806a357a088c4df0ae1030e02b80c3023e04422f7c68d0bdd393e27181fc9c9b082c056828d0461392e27183248c1b194c306481f881e207a315c60f0c5516e635085b89c93015405181dd005601a2723c2011c8b02d41204e43830e353a720c0891c7f023420f4dbf817236fa71ec0351afd169e01a804c810b169c0424e3b818a03c26e1c0130095168e0188dc28b0702142c185a29c570d347154e39817a1642314c6a30c51164603082190135001601e80850b461a842c88049000a067271bc341013538d605a8e30861f018c1874e338fc61f9c27487ee9c63086c04d4e2f85b20d52716c08d013208fa715c22909f138a61a0841e804b00940364e27811a09022d2c5a50109389611284f88b4b16942ca80488b5716ac0424e238112025411f460b810a169c343860b04f138862d180849c3f025c23b82d0833b06740d14e1d84ee099a70dc097012a13e270cc28d046d385e24984fc9c2b1a1c3054e13843a0982708c0c51c1f03c40aa82609c1b0314705c15701e1188634886209c1305cc0ff4e07853e09aa6e9cdd3010907b601c81ed1c0b05cc0c94e039be60a4a6fdc6091bf6150a6edc03b1bb5380629e826a9bff0fd41be840b07d937e604a8df8839301640e44dfd845e0a4a6fdc61b0d3d37e604482409bef00cc6bf4df5812a03c26f7c0b51bdd179e31a860f0b41167e2f386530b3d37ce34b86148b17162c31a4df184a20a7a6f7c1f3047d37b62a08deb8ad21a5435486a68bbf1a342ef4de9811237026d5c37b07920fdc6d5458d8b1a18fa6f3c52b0a81192e354864a8d2f1a6434b45a98b5202126f2c6470cba1af231cc6a90c7115e6299840f0af1378e1a184f88d671ad43598da29bc30bdc0264ddf8686026a6e7c0b31b9d377611584f89bb705c40c94d7d806a35f22eac6910ba9165634885949bb300cc17a804e8bf700fc04285fb01d917d61248da10a81178e2f185f50465166e351859a9baf36ec119458f8b1e15e22c3c58f1b45069604285a50b0e17540d24dd58d46178a6e5c0411b95374e2d186a10b31374605181dd0465373e02e803100f9162e042858b0b5537362d280849b9705bc0d14dc980d208c46e3c59b0beb1a8c2fa4dc18066012a2d6c6910b5917ee2d686910b4916262c485fa8b7b1a1c2de4953830e254a2e8cdc10ba137161a3841e9b8702cc02545af8b5e1a1c2eb4dc18d4216426b3c0631acd17662c485d89b7f00c40254dbd8d6e19ee354867a833b176404285890b5106560ca8013033936ee04285f30d42168a6dcc2271b6f05c40d64db5802a007c0c94db38a6215dc2c7c6b30b1e1a9635285689b630d2c20f466d8d26163c336847a9a7f14ac69f439b8a4e0e6a6d7c1790a4136b629183d7096a154a6d5c3910c7e150c2c6c58d0d3936a629385709b4f10040af842e9b4b01c41964da38a56364a6d0c6950c031aa43004d9f845a0a3a2c1c5830c5a0d5a6cac099083910c62b484311b2a1a9a6cec5390a4615f413485569b3705d40104d9982ca0a426cbc6391b2b1aa432b4d938aba15e26b5c24b0c0715a46b586028c771a6431d46498c921ad42e145b58b1a16d26c8c6371b1f1ad432446438d6a190a6c6c6990c05115600d801d08a9362e11081d29b13137c1924d878a7e196621683758d2e1a6432c436d86da02341ba4d858a4a0e6a6c1c17304e93606138827500c205cc11181d29aff02e40254d7d85fe013a6bdc2a7061535e60318345054e0c3a6bbc8fd1216126c481455b8af6156a6bac0e1003606626b9c2330ba21a842f94d7188fe121c2904d6f812600826b6c5690cca35ae34c86aa82eb05d42904d69868a0b226b3c347061d359606483829ac714dc2ac4d618a46156a6afc0b90099357610f84fa8617018c1a2830a886b10d42b8441986820dcc044841a882f106404b84169aaf0cfc6ab4d5b867e0bc41654d59867e0bc41644d5785e20dca6aac569051e1a9c35486129aa70fe42b0830509aa0fac6a8c5690c921ad435244cb8ac2135418284ca9a9f15042308d4d8d2a198e35486629a9707846a4c5690bde1a343564d4789c615c26a2c56107f20c141f84d4387ea0fb26a0c0c9019e04d269fc5410aee34f63498d3b8d6a1aca69cc52f077a150a69bc0cf023534d649783af12b134ce1bf8381004134c628282489a5f135c3f34d2d87ea1584205837d07d5) (q (ReplayFast.packedGroup 6 0x3f2e2368fc98a3e0e7a7e3c1dd00d93f16225846c9f871a6c2a2458b853215c21acc58b06b106860b581a09f8318241274fbf8a5e150a6d0c5411b42092a7dec16f0339372e1078dca9f771acc6f34f7f835e3dfa7dccad50636295a797c3f71e5d3ede282824a9f6b111426984609f17112c2374aaf9f162aba7d9c4c1097e3ec622584729f5f18041274fad8a2214141d24fab8a5615d27d4c4e300f60cb27d3c51d04cd3e9634a8fa38c0209227d0c6390cae3e7e1fe842e8b270b0c30f8592962f136c58b4f9d87ea163a7a5c53904d23d2a7cdc4e10ae13e6606c83969f2f06bc0d88ab69f2b3ce41244f938a3e0e6a2d7c1a70b5e03b27c8ca7301e6299276cced90ca93e3e1478f8d8c321afa7c5c1af15713e2607c80ff16993e1e0da81b118b53e1627084749f07036476a4f8185fe01427bfc20903393df628f817c9ef7053c0784f7982d608540d14f778736039269fcd3f0c613da60188f689eeb0d341654f73891636da27ec08d011613f27b8c3e9022501a610380689edf00fc0a685a89edb0abc2904f6b841e069a7b4c0b300993d9e6f985449ecb0da421f464f8cfe193a324c0f104cd04ae324812a9ec715fc2b846b18d620c027b0c033009d3d7e29c84bd0aa53d761eb839a9d8f0aec76383930a1a14442328f3904953b1e31e86410cce18247634f5b8a1e09327acc44508bd3d5e28185051e4d3d562b6829e9ea714ac29f4ebb85763aea767c3fd1d9d3d4609b8135006e01fa5f2c44b17c93d3e2b6832d086e0e6a7a6c3f5081a0faa7a5c57d0aa917462e880489e9332cc59b81d9197d3d1e32183a69e8b101406b8f2a97cb12cc2364b17830a119a589cbe5162e0c4c5894be5862e0c6c5f24f439dde10ba7a0c36508813cfe1828d2c96a72d645a9812115f937ee6fd824a9e7b0f4c1cd4f3b88c23ce633386049e6f11142304f35860a131a799c30507d53cc61e18f2f86f60e42796c0d102713cae1bc83b107213ca618284cc9e4f0e44792c24b1e4718243204f2180ba017c09b4f1f801e00640c94f1d86fa351278dce7504013c66347866708bd3c5e33f84c89e2b07fc048808704811c36007801903311b5638684d70da93c4e20683ec9e2316341c84f0f8122021c11f4ea79d4e1612786cec3071d3c2e29f86950cc61a1428384609e1308840bb81ac9e0f086c6db4db38aba135c2748db29e0b14840bd82749e0702f41b84f0186260c7459c4eff8a6215da77ec34d059d3bee10c823e9df30cfc1b74ef7894e22f277ac4a1093622e2359c6b30d2535366a685409de711142324ef1862e0c4c58041cb898a072a034c1d900d1167e01d80e480d301a42cf81c89ddf196c3554eed80c2088c04d4eeb8c260a42774c4511dcf14ec2904ee5813202340d6801300993b261a28ec89dc71324770c277038e09ba121c1f7016a01fa11ec243011608f276fcd8d0c293b7613e826e9db701ec09d4ed99a7615d276bc44308c13b561bc83ab07213b3e1bc8ece9da7103c2bc842f1da3196c35e4ecf875615e41c8863b0d713b362be857081d314ac6d540e381d200440714ecb9d660e6a27dc34f09f53b2615382ca9d8f093428784649d8b02dc03f4ec38c7e1aaa760c40d1d7f0fd42174ebd89a63a2275dc6390cc6117c286838e87e7104c1f94eb9881e0ed42174eb78afe10e275ac68f0cfe1332759c51f08d917a633c85e89d6309dc1384eaf8b921aaa756c40d07dd3aae34e85429d531934753c63b07213a96161861f0c5d3a8e29281109d4305942194e9b9d36092a74fc0df073d3a76227844d00413a162008e849d3714142a14e9986a210b274bc3c10722034409d4e7d87ee39f26f9cdf305213a5606d812c9d270ebc7434e918cfe1a3a747c56909fe150a746cdeb0a7d3a2e0b981d29d13016c02c8e7e9d0f37ac2a14e8580ae01540b0812a9d0737fc3268e818d2e150a73fc445099939f61bd83f09cf7016c19c865c9cf300440c94e778076066273ac525033139ce01380a903820b7c0244e7189c60caa737c08d011613e2736c0a5005a0c7403642fb85f60142735c0bd047d39a61a0841c8923007406482d1091b123424885209ccf096c732c2ab055214822e8c5d10345398e23b82cc9cc30cfc1654e5f802203c272ec37b07d5396e05e82409cb30ccc32e4e578d12395600d80e09ca70d2c1684e5186960b3a717c1551c7538861a582c89c330c740354de9867e0b226e4c48305a135d62a884c083f307e42b84297852e15c26a1cd83032534fe2ca80488d6b00d402546b1867e0b42357c5690d5b186414846a9829219722f1c33506ad072e10381d702da178c0e546a78d56196c21646a3818a37a407846a1814600ac0ee80551b910676020819c834b01040d2458f8aba163a34cc0ab1c5d1a461058e188b0f15742c3468d8aba34fa345c03b1ae9009602a80248d1300ec0c94049807a0122267c55f099d13362af84cc8993157c26444c78abe131a1f9c56107e50fbe2b083ee87d715841f541a180820682036c05500d9072e02c81ca8227015c089406980aa01a2184c05b0611069e02081a6834701040d140ed807e03b2183c05b060d01ae02a806a8aeb15742ba43f18ac20fc21f6c56107d91a1e2b08d428aef15742bb46458d3219122d9c6990b65199634c86648d0b1aa435345eb8d5217aa2e2c6a90b89) (ReplayFast.packedGroup 6 0x1034835511787fe0fd447347978312061c3cb5115881a4352889cd8b0c91444629d84530a411e760c481870f391dfe209840d12b51dd63ba897d07f61dfa3bac3f508021dd2887c047021944366c5826e92ff09d413882238446074a477c97f07ea0ffc477497f91f20fe44bf48f191e20fe44bb510b8a56442a881c4d3088a440a885c52f12a143e628890f8a2130fd438f5107838e3ad2882c27704e5440e2958e430f9944062c290f99b1a43e412650ff9d0e406e2c28505203543f60c187d4a1f742dc77950f981a20e7a79dcf3b049d43de143826ea1eb101c39050f380760e7a878c40d0c9a1ae47568da3a082368a877c5230a721482813d02703a543b60c490c6a1d734b448e50e98d561944696891e9a9b134c6a68f58a1cf0df448e4dbda13e36f486a50e589b61a12871c3f721c51e3e0c481870f1d438e15e8d90a107420c29f50e187ee100c47350df87ee3fa286ec0d920f5409e22790269a63182469850db857a3c3286cc6650c29435e35e90d589d214c42ba50d386f63c32868c1851a9d23961fb840307fa2392867c3af12b9433606c904ca197071c10050c983124232863c1830f7943160e38e7ea18716146c690a0a1833b7413e853904d242a285fc1870f3d42f620785748cdb12841dc866d0a8542ee338847aa1731124274847a9b3f09dc6cf50b79e72093a85ac1651ddd42ce20783a4a163360423950af8a760992856c6191bf9429e85386aaa15709dc2c7438d8a861a5433186011de60e341274edf9dbe093a854cd8b04c1429e31f8ff29e4b3c947f950a5821e04a240bc55f0ffe205c26a90a29edb0ab47b64fc19f8215a2851c68f0cfe427a850c189049d201e2698806a13f112427484c6907709f413848099076136c26c8808907720ec26e88fa900f135c26a8806a13b0f0406d904ca137058435750998cd219ac304863f21320932826cf57209942662888394a12f061c76b5095867a0c32849c0650405417e30386090c7e15a428483949f4340041ca4ec3881e3e8476a43979d860e5a4cfd05f133d42462078f428d5b1ab435f508f851209ba846c55f088a134c845cd6d08c1422615680cf1ade0c3a843cfff0e11421619e839b06fe0c3a841c6950c9634b2840c33d06e541fe046830ea0fb152c17c83e2a0f740bc2a150799a660e6a83bc0dd004141d620983eaa0e714cc209858e9da33b4421650718aba3bba837c30f067a0cb2836c15f0e6941ae20789489d0314ac740467d8cfa19947ac50699f6611d27f2c52f1fc93f3e7e78292a0cf007400a80e49d2f0f0474b8544a0cb0344125506386ce026a830c5230af615c2701ce030a8536ae06c8daa9cff134c73f505f8756258a82ec5110491416e08a8136a0b30abc1874e978d2a18e474b50578c7e19a282ac64f07e13a463528eb51b1e3a4280fd01f0d71255e1d78956a0a70f14458505184c6413e0a780cb023541362a1904b8d2a400e30086392005412628883909f4b3e942a250478aba405a822c2770aed3ede34285850d2a36347db8540a08734b44b9504184ee40fe0878270a07b05840974fc589623f1281dcec3072940e62a88a88997b36341274c1f9972307c2138cbca06f13a445e503589d22682819c4e9127140c6206840f122140be7d78694a05b0dec7a64d9186f639f46c8838e8b0702c42c14e438952390a32acd8f0ca940ae00a81989d9b148c766437586ea1512814c6b30a85133e22484e9099d409e0b98472a04b125c25a82c8a0470d941ec84388d7719fc35d8576a0430644239501f8d2e379a80ec78b01b6250280dcd8d049540660bf824ea02f1a1434a8de6a02b0eac4b64eb58abe3ad2809c55d0d0a1a547a95011872e403e791824ea01b0584094500b82c22212804c3bf07820eac4534a4989a6267250cca49084610ac50c500789a624d2802c277053d3ffe2af84d31ffd400e1c890018a22092a7ffc4451d693fa62ae852b1d0d37ae6f58544949328542138a489fcb0ed47434f1b8ade3c6a034c0a300d108de058823689230d342484fc789a63fa27c1c02b1f8d3dc61fe8f829e630fdc798414982923dc277bc49b1ded38660528e189df302f477c43f386fa0fca756c3f51d591a4605686909f9b0cc47f2402980523f32779c4d31de53dee0658f7a9dab0ff476a4de181723782012c09f00493f8e2408fe29ffb054c69b4ffb87ea0ffc3714e918a1a0fc2744c70b1d12157c26886d30d1e015402c85ef03c6060c3644e898abe134427087091d223a227fcc18903c53fde1cf8ff581a2093a7f9c0d91e553fc61ea85569fdf127c0c284db1dad3fb600d801103313dae0b78f6a9fd700ec07349c587ee2712659cce519ee13146594fe9857a3bca77acef5136613644824ef589aa134c47e49c5880a100c3a248bb8a6a14bc29989c4916f22ec77a88b69fcf114c0104fe5854a0c4c1834f7589063dd26c5c1771b151cbe01782d708ba0b0a27ac4f50306061c39744f58e2e062439144f389e6026427a4fe38a36145c28f8daf043606b27f0c3b1076e0ef44984fdf80a2013c0468fdd802a0b222e7c4d908bd06362ce85cf03193f6e1fb837b071d3f662ba8d3d0a853dfe0b58f7e9faf162c1354eef9dde10ca7eac19308e53f4e293852307b53f4621b85709f9f196c30b4eab8a5e191e1d286471d553f3609280a100d5))) (q (q (ReplayFast.packedGroup 6 0x3634874913d0a0a14b44c6844b1dc544f64c98e86a1d341dc7f4495787ca249a490c8c907ca24844ab89469d270f248664805a04e43a440283e5118e3a4a771c545227a092275ac44b08e13a4e1e08e93226e0dec2b086ab0c7e19441c880d1026a043c41b8dff1a8a25ba749d13707820dec2b086ab0c7e19441c880d1026a043c41b8dff11c5255e2978e92900b0f944638561100a1aac328895706f63b8c1828d45021e09d40e38eb50a1e450c6b54ee391f23fa41d788d89b6736cc27484491dc5255e4d483e5118e20144ab8fe8a1d3463447283e510321584463918f060a4414874518f8ac224fc295840d0d56163c328827704e2043c6ff8918a31b0f94468518b82ca0a4a472c3e5125d231e47288c6a27b05fc89e5189877e462232cc6590a8520668c584dd09aa20628c5c8cf09ae1ffa8c4c2b721a539f641b8e7d121e0c144e5497986f63512464c5610abe25e2463c8c907fe0fd446348c991920fe44904f138a063c3244cc52508963b9a445c88b07fe22624c9c55f13253a3e74786090492142c2828e86906f0dec7894805906e135426b8804906f23cc26e8836a30f142c1245185889e11348b451839276135c40d518188da11d42278192a2ff137c00a807720dd24ce1e78932a2fb0fdc4bd517b889e25fa8bcc22f051d45de128910ca2e70de47864d9187ee3642829c01b01c9161e00d83830b0d40268299009079e3f8448e5053a2ee414c8b95177922624c41dc8898a2eb017c00c897ea2e722cc1d6895aa2e3103c206894ca04f137c7ea9026a2df03c412f50279d46160426f906f00ba01dc76e902703a245a27eac01f002a11347ea516d873615b4759516b876e253a8b4c02122cf045c4bf5165877a0f444515163906637fc4145161889e05f28afc5610d4a363c6ff83f110ae0c14432515d8ac2157c4c851578816354a747c69f1d1d41be837832aa2a302dc1b94eef8432074a765c6a51b1e35121f2c41707c9301618291048b0f1494227852087cb161c1f286f79392135c42643e58b0e0f948a88c0511de265c76583a90742037c77783a90736147c1bb85610d4a363c1db88e312ea1bdc6a28d33079a043c6c188a9096e11c2777c3b712dd3b2e4e48ecb12e615843528d8f225e37fa765c9730ac21a946c7840b1a5a3d0c182816510b930168a88d7909be0cac8ab8c0507ea158426f8d8906a21aac777865b1d96102c8ae8ecd12e945760b28868a2af01dc02e8ea309be455c4cc51519392454447783cf12e6157c894515381a243fa89bd13709aa135c405514f86a622b285ac3cd2169400680083ec9b7b0ffc7f446d5889213a47718efe8b0f0f946bc858722a6456c36a8801931e135c41846d589a214942b8914f01be1b542b3840d1b7a11b4239854b03260e6c6c1817306ee043c098826f07da0cac13b8651226e1af426a84d70af220028adc9c709ae212a8acd15909aa135c4065159908e13744835153a2a6161c1f291590aba23ac4ca83ff0d4a253469d90b0a2b335e426f832b00ee017475184df132a455e6de914f08e604c46a151538b0e0f946bc840d07ea157435286ab1a76363c32d8ecb22a6441486a83051216240c22584b111be11c46ff810f1b01454e1fa855d0d4a34ec8a95155896215628a9c9c712d642c68a485789d97137c6c4832b06a210b4602c3a907360e8428f81312161161e1f28d790a4a14f42c384d10ae216047658c0520ef44dc26a88ea980b1344602832a9d971344765458787ca45442c388eb07fe25341da8fe88b0f10341fa855d0ad21a942c386091b1e41da8a8cd790a7a137c751832b0b02301603b84df18093b2e206852b1d961a5434986010c9634ec6c9907784ee419481f8686a0cb0ddc288906487cb26b41f2897a8c9309f43244dbd8a3e113c2269077073d0f9e0c1824887cb26941f28d7907ce44b42ae88f5060a0fe435289591b1e41d21f3c4df06563a8c89683e6980b017441d8edd0262409c1cf81d11a650f9e2ae89ab1f8a256427990351342104c6de90d50d6e1a141f38c050262453e1d0839f0a963aca1f2c3e5225b135c41c509f86ee0e6a1f2cd7922a244b429584df06563b2c2ae86950d2619ec3428d3b09be0f94225914f08e50f9681a89a11f560f9484f51518a7a1604751912d8aba44b41fc88f4a25b15a47f49047225a18241d484990a3e0e8423880d12031453e0f68edc9d97150c2a083a909323b2a8a6c497069a0b228a5c4df17c9452613b9144a20b0fd42af86a51b1e1a3c33f840d1d5a3d34087850d0a0613342c781c72209410e8218996a0cb41941cf5147821e0fc283ac37d20e9451629c9112997b32f42f64f2d882625624c9c55d0ac2264a2f7c5850d1e36342f7824d03c60194796514381a204d2869c56121a54506342861305253b0e1d58ec2a27f112c89ec49908e1444e138826f022a045c889513b87fa0fd4492511989be11ca096d119025942a676e827d215144e62078da6a26f241426e8844a26b10041ff874ca267057c7a151319366129c45f512f821e20ea896c39f073603441d490fea25726cc26d8844a25314bc74350ffa1fe13fc2858dfaa24f379c892cd4f0d2a143c7d14f958a0a3e52891c03700f9448632884d90d55447e8178544a23b057c094511b830e093a88cc5c70b9636342b4850b04954036200900ca0d7) (ReplayFast.packedGroup 6 0x219600d916690af25ec1fb892e90131eb41fc87cc80ef01dc09d47ffa06a26b23f5c189217d01c686080708f8f102c4b94071877e01c43e39117100e264c3ff880920d61fac3428c050d6e42c44af47eb900e1fac46d4809920226dc40489648fff26244a4906b0fd714cc85547c7877e01c47c783f5100e264c42b88650fd630142b486a50be2363c3ff8883038e1f1c4128869831221a23ffc3f50d0a1adc85847eb87ea264c3528d8f0fd6212479f882a8fd70fd44c986a51b1e15a42f887ff12de06246ff810f04ea1fac0e38869845e0782432c80710ae0fd44328993100e1a1435b8868a22b0fd43528d8f0d0a1adc8954869a162237a432c9932229215e4c9886910ae0fd460286850d4a219435b8d8f225715e48208dfe90af10341fa88570a660df42c7904122bd3e3e1df8071132621bc4cb8f8f07fe201c3428613228a09dc6cc4f8f91ae200c8a282770f5615e41178f8ea22b0fd4471840b1e85220e20683f504de09d413b810f0b1e140c34348738202093a434c85d10d221cc404888280e30efc76c8070a1d70f0c06c90498b0a35ac31d90489db344ac26b84d3107932f68a48d928d5b3b642174071997a01c408790eb222a0fd44a68165228a09dc3568578a22b264c3528d8f22e244543438503215742ac8a25115929a3d0e0b283b71e8543ae433886f1bfe194435e90b0997b01c40878cbd13261a946c7901b932e37fc4b945ef831217ba40fc40d103d32f61fa899680e30efc038915700e204d4068827104ee264c1df901a80e325fc13a817b00e243ba35dc6bb204901c64bf801f00e21474166813501a225fc13a817b1b16071c00f801b0a46453424c8cbd012e03c413281370a9a01942b884d103c621143cd8831030e4452812c445099132f6712902480e304d44bf801f00360e0c1cc851d01a209c413b8275038e264c1df8d7900e20d7c192832709a215b40328553093232f480dd0eb20d6406c1fa8984a037406c2c750eb90fa21044c490eb0fc132f64c981e3109a32f435b8663227620bc1fa8684a27744ec79b407192fe007c1388275051201c28b9c4e9108532f62bc882683c7062465e81e29e0b3c144bf5157a256135c41e501587fa40528a1c1892277061c3cd45b78b6e197a88ac3f5211944162b0855f130543ae1fa88c89e2f1a3c2228f16a1d3093c30085b0a1af0d247b6830ea0c70d7c8314eed89321182038c30f1dda01c41b38326a1a70e5482b8f58a18b062441850b58576434a6c8c6690c4a0baa31ec305057a3f6c6c8863d021e19fc8628274a15b0af48b9480986fa455a403c807101141de73282d09f8f157c6b68fc6a0a704d409b9043806e0392816c3c70762228a69ec5431a7a15da741c52f1d05409e3098dfc9e5b03cc21748e987be1ac2464c165215a15a2463cd8f07d917960b28f428b0f004c82943bf8bca161c1df8f4a87cb15842af88e8877f17942c388c907ca15f475188c7096e12c489b89930d0a1adc796902720860efc4568c0511850efe1df902ca087250c6028926a05b0d4c2b486090d0a195c216902d056e434c78688310fa614441f3502da062250a813c93b117e46244c74f2d920a24344759115120536ce1a9889a90270d4c85a45879b66161a3ffc3052085161e40988c90bca1ffc4c9913707ca231c35286790d56194434286b70b0e043c7968f31932e1b544c54f2d92f244142068837060a435446647ffa2fe137c3ff918092f337fc4718979123d204e3ff88c9102617926d9c5e50a6e112c1f2852521de161c08b8e650705350e128826e903b112c40bc4df08d9204e1f2913b1326205c89b85870d56043c409481789be45fc8ba918508d9204e328893b131e20dc4e447ff87ca350c4638f2d0bca12c446490270abe44dc35586510ffe204c4868979132d204e816881c8fff157c35586510ffe36cc87447ffa05a205c3ff83051025350e2f28ea30a9a152c25b8f2d096223241f28d43021e3cc26a1d17f1a853cc6798856723061bdc40084d7106e1034421865121ad3cc62af907707fa1aac3288f31109a43a61fe883710613cc611e8db3110e1fbc79888c29b67157c1fe86a50cf21aac3288db3106e262a83bd015103640b64a1855f0d4a19e46d98938a02b0fd44934f2da02a44dc46483e512763cb4813c10f22f617941f29026a02b23241f285e51d46153449d854b096e4052813c97f21de006c00f8382a02b08f442288810fce22fc798c22f077e32ea796c99307fa1aac32889c907fa20dc4c74f2581b23c92464c9ad119226941f28f2d125d161e29c897f003e161a796c97b11ea0dec7968d529cfb43544d048c9a2fe23246a1c4df22f6350c23948e589e63192464ce7d11ca2694464912d0d561944087897b135a0dec79683ec9cfb45f447249a7811a10724c6c6850d6e15d2498c3470619201606c8f308bcb409c2f2899507ca231c4028931131a0dec4d383ab22ba4564355865111c20c148168974934f23dc4d7877f1aa5263680a89a692af211c13882771b26141412481830fd124c640283e5118e45748ac86ab0c7e0dec1c880d10ca226ac73e8921821e04d2402c3e5118e45748ac86ab0ca224c449e88d3060a43aa2f2d027100a24820b6c16d001a17940e4492187ca231c83b892112ae0f94463898c9dc715b423a498da0ee0f044c985850d2e)) (q (ReplayFast.packedGroup 6 0x133618184cc86470454078826f1b1609ac12f417b871201ac1ea90b1064615b421b817b0a521aec0388829073d01c68ae8070905301ac35d817b021e0f541bb90b1132a222448546bb9af20c92294c06b07120f548ae90b10a4e034406f83990d7610c429480719322272c4b68071120d14a61c4806b07aa4574858858f0a5110c68ba84308b1f163c0c48829106601c44274529857e093c2c286050cce3cdc6bb83f9132905ee13b806b07aa42c4293897f04ea04d40bd81c7073214a429046bb873204c47a74323a2ea0e2403585270ae213941918289050e1aec13a83bf073e04c421f8dc5064d1aee143827700d60f548588527038e09b40e98f050a53444429489c7139a1aec27489c0864701ac1c485270ae213941cc8135022a04ec6d88322927f14741cd480d877e11022c7c58f101921a662c8c6f098a319a034c02d00d1131e22284c6893b12744e0482391c214cc4344805894e12a43d343ed8026039409d438987da3b644c98823100a0e244e490df131d2016426852b10090e260c48e8f07ee442c1c44823924e250c323891a900b20c41fb8e868d733e9428785ee8c9f15742af893e8c7b249c1fc88d0864715c4191843e8b1f06143da43ed8b1e201c327915d1282208c35c83ed22ba260c31e88049307243c4c488e080e30fe4038493d8c1241722c7c58f1305231e49e896d139626244c84575918e1a92264c533099215d24c4c3f700e1260e4e6915d216225044ca83f70c8b01c44b8458f8b1e260c1fb8943123614cc209837d0c8a246c2998cbc9307265c035857b22ea249c4a6853306f24514143828904ee0efc21f84090c8a364a4c0c6290c5d257e29b895e9253107c1b084408b1f01ac76c858f125224844c090b50ac201c44524981a16a230a4afc57b07b2255e25a8552925315844a18071123524862bd88d387b23d022c7c06b1db2249c8a28277132615ec4cb894d0a660de42c78f0d08120aec81188ac9047208c1fb83f911a5208e494840311d9207e15c84ab162d201649e90db120d1ae64a790ad11d9193e03584e520c10fb61bd90e6877f0da41b0809a80e3104c1f6406b80d641ac0358071077e193c4da88050d720fd44c14805876a257a35cc3bf00d6193c4af83bf00e201ac32789b50a5e441476c8e868c9f193c03583bf0d72159c1fa8989129214ac1da85430d2a1a4c33d8d3b0daa15e44c082770a76444a35cc64f00d60efc35c84d71082208c416881f0a560ed440246b98c9e157c03583bf1fca2582327c3bf00d640d21f7c4c70c9e0fba035c06b0d722692444c55f07f23b2a441cf9508c11ae626986b9088a220c2958e4300d6440c3e183bd0c8f104c1be852b0c8d220e03589ac88a311447f346b980d63e3a322c6b90c8a0e921f6c37d0d5641cc3288277207e0fb2438c4d30abe06242c28d8d0cca3cfa434c6431a760df420983a71b2620be0758e1c9057104c33e44c99bca0e9a035c06b079e1322412c24f01a20e82402c37d105d132640284c900d60efc1fa85611056209476c91289057136c7e14805899201ac4158804905f19f42a1482b89a60fd47f44805899201ac26983f50ac220142698fc2900b44a4415479586f619f634a86930c9634ec6d183ec8ceb24846ff40c3888a134c06145f18a5640a22f7c67d08c113ae2bc8e810d71132603589970a5613ac41784d3088a1322275c06b079e06244cb806b0a56150c34a86930c02190c1248511129a14ac85944c99c861e52218cee9222245a2183cf470d250afe6c68ff680d70afc1fa856100d601c48588865060e3b7441d8d8b021e0454324851d08621034355865122c61a1c0c48511220110c61fa856108610c1e15f83f50ac201ac03890b10b0a1a946c78307081a220c0e384c9021e458c343818906ee43e2264c5610d0a1adc138827720e6364c2f78828860f01c415f83f50ac242c4183810f00e20fd42b090b108631a946c78dff12e90c1e138888904ee15a430c8d98857f01c44ca41e1876a3a0a061c4a921a101ae03883bf137201c44d58071109619d485583fd00e242c48ae880500d626443528d8f225e20da035c071216220148ae811d1dba071c860818907fa1a3c3338ef3057e0ad415d86a50cf2363c2b486090be211147ff84c91ff2078427580a300d616642d085b90c3618d41838357081a20dc21880c3049d20161fe915d1332161431d88048ceb01c4858915d0cea213c4199115105119d603890b122ba42ac1fe86a51b1e15a430486850d6e19d44e58991081a20dc08789568ceb01c485590b1139a43048ae83fd0d4a19e434286b70daa1a3c3338d8f0ad217c408e90bf021e20dc438818921923bcc15d82bf0cea071c13782770af2253a33ac18910d23fe40f084af014601ac2cd8674a17f01c485589cd2162457485f50c187fa06247e350bf87fa09d40e386850d6e09c413b8579129e10342c785ef8a0a17ba858c4db09a6211a855c071128141ae1df899ca06b01c44dc502581620d5a7e1c1891d1d19f63338fc2871b19f48124389871a0e1c1c490fa9f1f01c44d54f3f9de60e2c1274c05857a0aec44946bf838e1332038c071077e1afc4ce48dba21a098235fd0c10d7d21ce18290748d7f01c48a2827710ee25ec4d6883903122564299837d0826364c35b86b90d7e180432286190522093c43980f3074d) (ReplayFast.packedGroup 6 0x284c212842b148908de0588236899714ec13343ef87de0c14265850d20a90fbe26a830507f20fba0c2c1851f69407e156830e9fef149c4b6c26104ca05544b680f09fcf06244414f33839e09d2648c1871105315e270846e955f315c5578aa298af315c0da81b118c5315e62b81bb1921361e122824a8d430a3410586a09ae705c473b44b98a56136c25c407f8a5e102c6c34031806201fa5fac0391d892f0e0f5823c82470df4799411f9786048c08f40a383ba028c6b94bd389be11d25e1c125023d164e28e8260813f009c152831b0b26027c0244b1f867e0b3a2e7c2b90b9d2c6620286848bf315ec1ea85528b9b0054026411f963e047c58c412382462fd224dc49b0b9a1fb224dc5f90fba126c3f145f9894612a44d845cd9372127c4e0418d895626e2015c02b03ba063471f416782ce17342fc4a7194e2041407c8bd294e33f9c5384a6d94da04145e14fe781f62ada536ca9f01f629b212cc1ad04b236ba7f2c177090a06b27f1c089012e0dba6ddc3d51b39344e2c88edc96932d246898a60846f08346dd823685f702ec17d4fd9806a06640c98fc389c211b27d5c57b08813e9622584b108dd3e5601980e49f1f0d1415382d090f33e3c43c815f0e713e3e0b2815d0f013e1e10f8e271ab93c1e7f18f0708e510b619d8335085913c619d84f091073e1c28088829f0f44942a04f8381b610148264ebf88163afa1abc33106ad13ae1da84ea9e173c2c28084ff21153d9620390469eb315ec1ec85529ea71f9c7a7c4d50f653d1e0e6806a8b4b00f42d2472f86261cba71bc1591c6d0886030822101352d2607f80f916912f0e07c8bc29e473c8c76a4f3f89c22f9279bc3df14e93c461ff86849adb35b42e74f0d81ea03cc5494ef99e2214fa779c4e11f9211ca765c49312d108de10682369ce301ec73844c789a6131a741c57f087d3a0627190209cf3134c7ac4e3f81463e0a70ec2ef1df1343e2708d0e9c3308ec11c809a9c1f0fe42c24dfb806601326f9c3d3087931061898c409bcb37cc2a04dc581aa37ea6dec161080210ba6d8c9c709aa242a359c6b31ea5368e76e827d03ce0a7a6bbc05d00c60caa03fc0b300fd359e226846c9a7b02440104d1381fe03cc538488f8a36098a36ec3bd07a21b72445c88b07fa100c4474d0f889e063c2374cf7827604dc063859e9177008408b82708d7322ec35c46a7881e1a9a65fc37f073d32f626a8dbc98cf017c030827498b333e468785731a2500b60168e18976f006c73c4b4f889a11ca53aca7516be299c07c8b4e94eb312453a80ff176d312607980f5152130be156830c97e3383c132497d8a3e11ca4a7c77f129e103c4be4b17958632ec0da8c9a95d7089c0d649cb86960b2a4c8cc4915d603e45f8498999aa33bc2b98cf290270ffc409485390a62a6c7c38c4c93070f3c8b2496d84ca231e066852090a7231c4294969845206b249fc52b1a7924a62958fd89233326c63581b11585231e0dd81af155122765638cbf036a327a438c07b0651219666a8cbb051a30ba42fc0d916bd214e6458f87156521464618353121920ce06485209053036476146478c8e322c0dc8ab290470fe4839481180de04da406c52f11c51ae629689688c8f06dc0e08aa88c8b407c7d5458f8c8a0f1c2c7464590be0eec42845ef8c8a17ba2c7c3b110a5030e03883a9018601ac2188ed90b1e0e2429485ff100a12e22ffc9730772230a2c7c06b00e20ea406184310b1e23041dd89708b1f01c41d488328647062479d40c39db201c4061858f0432264c46340c380e217fc19180c30c8a0fdc4384645875e2532061c52901861efa2ffced90b1e17fa10cc3c9043117fe2af8941132a0fdc32289cc8bdf0ef4488458f80e245d4035857b228a0a2414383a91019066e0cd83c70762229a272c941076225c21c4c3bd07a21fe2191c3c9077a20420f1c3c903c508661de891883c70ef448d419b923a0eec44e407180d60e2429380710afe15c4272806b00e215fc76e883b04fa045414f8219047e023420f8f6480e3066c0388ed903c611148a185ee83c7066c76c81e300e1066e038838903363b6419183a101a2163c29590ff20f6062441883f91015163e8a9890d07f2265a294c52b0a5e25ca191c0710712066c0358431064513362098d5288630d941cd837f088215b41928d670875066e0cd838900d60f4c76c8071086244c40f1c1e30d7112e60c491268863111419185450bde1a4c0c48d3b073e147488982770fd614ac6c988310826209a191c4a7114a22b432388c283370e2403583d300e2066c89880d1223e078e0c4884483371114038853d071201ac1cc80df07a63b64293819b0bde0624035839901be0f4c293843109e612e41358cf722e621320cdc4311ded05ee0e384cc80e320a476c81e300e20e240bd83a110523b648ae81e30712163c432817b00d6034406f8529021e0454078832318d6066c0b8893f04c90c8e8ae824f0bfe18242b4839b06ee14741919177132a0fe4411452984e204dc1448ec500fe38fc21d41e3871205ec1d0806b07123b64414817b01a2078c08a81310a520e6c427c37f20dd14a62b6852883c709d409b81c700ca078c425482980d64184272857b02f620a2419c06b20c213942bd8829a28a0a24294c92908790c8e4cc8889121d05ee035817b07120f54432832304e1)))) (q (q (q (ReplayFast.packedGroup 6 0x83e1a68149040a385a0a4c20515ee085458684f915ee0854586834916060d3c58485a5160a083c57c821315fe03041368af107d205242e0862b1f9a2c022d2c215161a000c1a18e38834b0cd41a88b032226069426282a521fd0ce619a82171b99079e00180f0834b0b0c1a88b0322260cc41aa415b869a000c10f8c6722ad04f610480ad02d6068c2e985d90c3e04f458483331ede054602d9124827b0d347288d690592120c5818b0105461cbc58540a7843e377a040c0bb00a1002671082a913ce3ba4728400780060814106915715f500160d981b715ea357c57d40038006294400282d30349000e0028003160a0b64580400580062c1400283331612055c5778af3000e03e4528400780062c1400283311606001c58382f51ad1001e0018b05000a0ccc584815715de03ec579400580062c1416181e715e60014528800915fe0554577800700062c1416185af15ee04f404480fb160e0bd42d390fb15ea3dfc57d4009800a294404b808916a6056a003c003160a0b0c2d78af7012e016c02b808116062bc4153814f02a2054c5778aff1612001c1d182c905ea2c1a002caf3000a015c578814f1fb900160018b050586079c2d78af7027a002458581b9014e0012161c0af15e5079e23b8003160a0b0c5288af30b4a0bdc17a8b0b16022c1c21583391f1e000c58285af15ee010409e80951606444c15283550c6218b4310865d0e5e083c1048af515f22bec0b981e703a5169604b82ce858711dc0018b050b5e2bdc020813d012e387c6e182cb1d920a8c5818b0100b63bc401391491b9a169431081b905862bf458584571ae9387e2d78af7014f084c0534dc388ee45242d78af7027a0bcc5858b010372009c2d2833980b6458a001c5af15ee000c52883391616387c57d91151b86000c1788a509c3f000c52882f10b5e2bdc19c8b0b036e370e0018a510112169c19c8b0b21a23f8c5e987dc8673000c52882fd034b022402840a79b862bfa001c0031616002604b83392291000e00180a715e5000e2d78af70372387c09e80091606016c7158003161a370c57f8213034a11dc77e4dc382aa370a7eec0f915dd38ae17691489c3f387c58483371606002600491489c3f055c6e1d16715dd1c8e0568af28b5f44ac6e18e2b15de00fc04a9145035a16bc29d848f15f62bf4586820d15e602b4391813d012e279c1288aff0a421a442f98e7b203e2c0a6e1ce2b161a000c5284b5385ea3f740264723a25e1c8c392d16714a11c8e3918089091603ac58585af15f606f435a8af48e47022404a8dc30359067610b8d5a82b72c1c57980fb15de2bf48a98b072292294457980fb15de053c578805702660224025803515ea04f4109816b16a62c2c86881b31c3e06740ad87231d6a1c9270fd14914a2022402580151c3d2d4e0828b5314a1000e0019149960e04145794003812e000c585833995fa154417982c9197e0f82001caf3020a2bf4583833900062bdc8b3914886730cd419c8b05160600261768d68800706e410a813d15e6029c0048002a2cf03e45794d5b9f7a2bfa2d7caef0172457c028430986620a94184400b85e217346ad400985be2c02003c14b007e001c6e685fb0baa002c0d34007800e00242d7516583ae08ca8b1cf8f1605449e1168351017e449c8afcaf305ea03ec58351578172026a71cc209041e2bec71c8af89ab30a9c6ac515384ae2bda8a4c25715dd3f9610282070412083457c8af71fca2c328a2c17115ea370c0bcc17902ee2be40bf808d01722bec0fd81d722760bdc585847121a206f43cc513b803e0b22898c0b106b544be577912b84ae2bf2894c347203d3ef61288afc9d5301647de4dd7815a051411144ed84da2be46e585db0c1e13b42628d791605088e23c81b70446016402b8af904da2bc2111c209008206746eb816902de07541118af8800711e40018ea8a24f2bbc2e8c25315f9000e00180090ba144966b48b02a22b06cc71e8af49c9b0bdc87d4b5385ee01420b3ce4d051a050c0b3480f89b61364407492b87920f3c495411f823e2d4a5a2c0fd020604145a25113a2262e8c18d8b04a2270c741898b029a7f02ac69f8356a2070054165510186260d5c26290ff8c5e18a4184435786260d5a754c21503720012625c52304d627ea3e2c7bd0fbe0ebc3e24aaf869a0b4244ec52304d6276a323c64711392a9e1bd8ea907d52a5e5578aa718962a5c5578aa718962a6287ec78f0f452a9e55781bd037e06cc5534a97836e2a5a7e7c1651f9e10ba87dc0b900a1233620284071199222626a8888a1f33acc79e50ed87a60e82873c26b04c5076e0ed81d916d5426e200909a989706e40e081bf1895437e26f8d76a1b7100c85350d195ea117458050c9810e003c025408f8126023c20e50c1848207ea85fc3d7074142d62548187205e379a7e4cfc9223142ce2af84d5080e1a12858c567192312a4648484f909e3d72810c4e1204142b6227818f223141f629284e10ae201ec7d48e71210a10dc837907d1acd42ae12380d3049541562929054a11738f4150506b8a46149c06c8940a0bb0b645204fa39f46143c23148359c62125a3cbc79721fa20d24a9c9530f8541560f98194a06b143c1245023a06a149429390230f2540d6292852721d940a629285230981408e0c388149fcf136c7f34a458412068a509c3a91432) (ReplayFast.packedGroup 6 0x28e0d780a2828705140a186b28bf7019c2038d4903c917ce1e883bd079222522edc4012265176685b8ed6844f098c13282270009175e60c8bc901f22aa22adc3d50ab517460c384618d1e15a4333860908c1170626d81890cc61804230d03508c1042e01f803d021516be1fe90ea8b57020c24b45a9876a3efa2d2cc0511360ae446840e587a603922c4c0d501b21cca283cacd062e2b2a278cb1317c513be73282c889db1614283845e893b0af48694495818e046a231ce6505990fae0c384a91e750d6e20686ac86b310bc32a83ea8693453c4754345929e26ba020c041068a129c25089b0868b12744dc4225830e0894127433b86760d1454381b1182d0d160dd81af15090cee6048a83036a301a19cc035009d0cbe74e847085870abc18542798cc618047ad846084c3134c78b423790763b7413e80cb1e12099a119c44b096611c2114c15d1ecd089679c84628427101410942239b16132a109c0d71d4d083e00e801501c1081606c80d50ec1079e06c80d50ead07267f081c907920f3c48941c99fc207244ad41cb86ca0cb20e4cfe1078624720d3c8eb09b226120d2c40d12b1068e4bd9171132d05e628e826282df15fc14e415b8a7205667bd826282a31384239414986fa20aa09fc159083904f6271806a818302dc03e40af89c621c2041c51b04c101360578e58808322dc77b88c0801702d40f48efa801336d4168400383ce2bbc0018724800f009c16c8d3e800b36bc0d6400382a22c2c0028b0d02b62bec00180bb160a002c57a81bd15e6002431985890d222bfc003834d224e0b3a005c00702a22c2c0028b0d02b62bec001808b069a36dc57b81b7001218cc2c4820f15de457c1674009800e05445858005161a056c57d800301762c143918009155d001e0a88b0b000a2c340ad8afb000602ec582872318ce030423b849315ee08240db80070bee17f42ea8635034605a40b58af5006a0084004c2a716022c0c16b8356800f001c57c8005161a056c57d81511616124c57b81b7041211dc00180bb160a1c8c5798691041e08cc57f8aef03aa449c004813d15e9002601a8e04800f0014586815b15f60544585849315ee06dc104847700061c8c5798dcb0baa17dc1078aef028205247544003800a2c340ad8afb069a05445858c6715e6000c04d8205045208941158af715f22bfc0db816f000e11dc0d185d50bee1a42003caf3000a2c341158aff0286089457c805902b62bec0a88b0b04522bdc0db8041040a1c8c0038b050d2217cc32e833116060a9c557400582a22c2c63380c1000a11dc23c8af71e122be40038b0505860cd40058af5006a05c46db802101160a8c153800916022c0c169910080170544585800508f22bdc23b800b011605e40d6400b82a22c2c0028477000e2c1419a82c308f22bdc7848af90422319c579800300120b4c17a8b01160e10ac1ad81a50c660d142c48e3115f606f48b24009809a3b9488140078176002a002c1511616001c19f8345160a2c0c0048afb000a0b1c6af8b01064e3bc475a90d105ae2242002c00702a22c2c19f8b0500122bec0418af306962c2421389a108760bd40028ee515ed020e3f1834516060cfc582815116160b1c6af90d1064e3bc475a87ae8013001c1a28b0300b62bcc1a58b09028a0cfc582842705860cbc10680090d8e3bc41ac4009845a023404c8151161606dc0de8af715ea072c16385a6800f05445858c67018200240038afb036e06f457b8af5006a05c401082ab1fb1001e00481511616319c0038af3000602e42c891571c622be410e8af700b205bc57f8041000a050c1788b05034e0b0c2ea83388013319c001808315ee002457d80b91c6100260418af715e604fc5848fbd15fe050c1468009160a0cd458286c90d8e08da09fcc67000e2bcc6ad833b0ae61a4427786270be5020e633800715e6020c5848145027e2bfc0e48afb0e46084c34841c981062c2409f8aff0ae62bcc0a2833b18ce001c00180b90b222be46e58ea90bb60b0c3078b0509e213146ac8b02827f0cec0a88b0b18ce2bcc0018dd715f608748ab408398ce001c57981c90106050c09f8aff09da2bc20e4c1511616319c0038af303922bec39182130d222bfc1118335160a002617880088427010463380c10bee17cc2ea8e7b03463de4581816915ea0a9c01a80208393319c0038003017216448ab8af9043a2bfc6e585d71c2a09e41458dcb0ba637540b781c8841f2bcc348821282a3054458682f71eea0054027415185ee054417b820f01022c14161833503ce2bbc01f8e4d15f63f94579814105ee109c1ac912501023bc4582421585ee122c77282ce841f0024584408185fa02020e5cafb0e460d341a28b0d160606b40b8817715ea2be40de81ca83cf03040f340a7817a029a0e4c1c903aa08f20a6c0cf033905268af80bb00122c141998b088183083c577803f0292007410a832f06960d1419f8b0916062c140a6805b058616ac31a80c1059a0b4c1ab8b00818308541a58b09041e2bbc197814d067e2c1416180c102920d14581805b0bf60e8c583803f0b5618d42d48653069a2c34046801108ee0b1c0268a5115fa0d24585855107c20d3e1c0839e86930b941ad840f09dd085600e82c9041e2bbc8af8724841f083c109c5d115fd083e0658eb0833b123c24a852082930524107819d1619)) (q (ReplayFast.packedGroup 6 0x222c4c184d11d1d24b689f83a48d33149463386989117222c2568fbd0f7d0dc61d2844b09323f0c24c83a5067e112c29d8525125a452c1b8808b011202ec74a82ed08e2231c29e8ddb0742072453a495588961264236492d893220741b647bb98ce126474e846c8f6f24b43db83b50f7524b61e083af12aa128c3e14917889e06b404147bb925a128c3dd47b7922e128c3db4fd9867211d26dec40f1b793f2e22a8832922b0ef41e489149227104c489474b88061d2a7e3c4d5060a428a0cbc01f002a065a7dfcf091b6e07f2002c17900093ef61fe84030f59088e13e806b0445269e04489a6844720ec76e904f04453ee66c0806b1a6d3e762938d331dcd3e2e3db83b50f753dfe143828901353de61858f7580f241ba7b7cbd901f22b027b3c53b229a3d6e1bf839a82b305641384f3b83fa34fc0ff46598a560fd420686588d331a641cf4f39880a3a4a2f8c33f09dd0e962f884a90f9234e41de85290fa61fbc349864307493bfe13e9051107517ee1e783bd12b116ae26e85fa843b14ec10e821f0b5517c629e85f10935394e1bf8e529df7034476c8edb1de917c64b0852f1dfe14f40c685f10afe34e477d8695126a192c1e988a1088210241b288fd130a048c4d945f18a7a26ec297853b077a34e43498643130a0df420985f1074e09dc07590e69e6b104c1be83af07ee19f47df4f179b561f3a77fc99d09d6258277dcdab130913ae77d8271137609dc2754efb821e07844c24ef987fa43322e3c161201a171c2e485b30c2e04340e082929def06fc0864ef1a14a09c274ac53b092e0b1c27c4285850a026a72cc8bf088a390c3d3461f8792187a451c723081a104c4514c4180f604da61fc40d1f3930462bf829e9763100c8234b339cb23eea546ce9511710fc68278266825704ac1f84a83877a2292242c4d11b5111f6242847d1fed29b65368a83182203f45d84a8394da2a0a545cb3301fa03ec5468a8b06262a3a599cb3301f22b3c56d831315ad2cce61d8c41187d2cc67788b33062e0c4c5984b3399ae0c7459945078a0e3ee4189831d14a93bc659a8ce106363362772c0d11db522361de888c80ff0fd403f4e479c8e07f2757cf7b026916367b8858d0b513aa62978dec9d4f403c7f94e9b82ba0a4a74ac4db0ff93a466a380c29a2b134c45f4d0780f639c409c8303228d3006271807b040122ce68a8d0707d23002453c8b3114d39ee2af88be94a7038407180c90735231e46380f08a0f141c5294e5b8afe0a8272cc4091141393626a8f349c7306bc4ea4e3581f203cc4e84e318a4a13847b14b7596ea29840d88b6a94df0f646ce433b867629c408280fb14da06bc5374c25950e2ecc07e8c249c5713846d44e0f8ac2383a70fc07b09c6080a70bc4e120c135b626c84431ad92ab60dd8aac9c2b032c0a786489bbf316c2a88c609baf137c7e54dd5a0be092c28585112075374625b83d722da154a6e6c5672021372e2a9851b08e1361628e83d71b091e06227817108dd1dbe3b7876708261e02402c413024506360c68805117212b43ee418d918206343f64b1b80aa016c58d4c2f868e30ba6e3c84d045e221a6e1c30521c536be117884a8bcf0cc418b83550bce01b25f4c05900aa016c5954b139a660e7a0a6c2c5029a0082278cb1309e22fa458a4da7842a369a5f4c31d17d1369e01a804b011636dc6cdc171091e3f626c8c4e3039535d61d783c10f8535ae3c384d50e9d356e01a81989ab3396c04c8be29a933fac2394d3f80720662624c3ff21e9311e4ce8961081e26ea621c0fd188d30a620280db1f81305e3ff89a498132bcc3a78c07880223d2354c0570d510dce044809706e522a6206840b1151160e19a858283b7076c0014c05913206b25f1c0bd06e522ce4c183b7116517f62fe89cc97af40342008eae914f260c45383cd12b52ef603d84e320dd2ee626d84d910152d4e1c080e0961b0e6c28f911896170f348874b099c7e371c6e84b0789663e2a582c93b09aa2342581cc6b197606bc64d4b018896054257fc4450449296607d8a5895fb06b4784821b03f52bee06c80d50ec5039e00e801501cd2be6169804895ef0fec09485c70b8636346c7900095eb0a4430986150c021a5c74d4af387fe101c3be4af197b62ef422e8bd68427035420282130a2235aa577cd3b1dfd2a9e5b18f0d17712a164e484d313752946269888093cf2e2461480f317a926664d5900b0f150e961be8413074926064a78998923b14cc85e491387ee2a9a091c3f9024522de19a9024915f137c19640c388ae030a038c45700e110c61e984309157101474a430986260c22359c5170d6522862bf843c912b017471a46b98a7a1ae2448c2ef098121c62b08e90906f13647e3466d8a5e19b2415c4db1ff11d5e1e7916a81ef03dc62446b98a561ae20cdc5f303351cce1e1902c871b134c1c6472f87ee20da392c40521391c8e45088af081e22aa34cc03b1b350cde19b8313084e3f344c086988d9300ec83c859e8d8f0f542bd84388d67146c23146ad81be0374228469189be0d941924375879e0dd46d3465d9a8e01aa329c5cf05723642037c06f017d18ce6218551185918c6784826e82fb06ac0be462b9f1a364a066c0f1018a03341ce4307860e14fa313c4e31b51188622591188c3f035c77c460f8a4a3e6a2fec9c109d2271a1a1c34306e5) (ReplayFast.packedGroup 6 0x712548cced15820b7c66c45dd8bba07122dbc5b70219200e549903915211f3649383fb0ec1128e251863c8e5b235c1fd8742816f02dc7e4472b9c8210ea05bd0df09be32fc8378039162642b403e808d016e0c3c6c4471f8e3e101c1fc872c8e3f1cac1fd88028e371c7c1fb871a8e431c841fd87cc9dcf114477350258a5e0ed47464f7d9efa3bca276c5410d2a1a5c33184ec9e2b018402e8f14a03f14341ca500b856e39ea804cfc9215a3df60c88b129a0f3cbc0688d06898f11147be8fb484230c140b6cebd098e39fc108816c92ef25dc1fd8778a00f248c1dc8892a00b157c222909f0a253ece26f87d19f662f4a3d8c7b11c1e1f427fcd17910893f9606a824f037604327f1c15d1ee93f8611788269fbb3da47b0813a9f73037c06e8e9c9f27135c3fb4f7d82fe05ea3a3cd33039e3df23a2c7470e893dd639b81650ef91cd639a815d20da21d274bcf5b0599046600b8118843b086c10e407f876a01fa58dc57f088120de02b8b1a8b070ff474b40a38412028a0adc26902b5127626c849c86b30fd41ac435b87ea0d6a130c20d0b0505162af8260809b05140264167815a059a22fc2e520b90fbe1fc83ee888f100c41b417b980205ec73842b18562111c22f47358e6a05943bc446f89be11ba7b3c51d09dd3c466b4832491e300547ba4789a22e23c230fc5090abe193c30f878892231d541fd89108ee30fd420087709df30ea422081c891e7157c32783af12dd1dee89a877b080e23ca74ac13b1d1f031c09b4c498ada07f2251c3f7094527164ac83ff11bd239e3858ebd0e112336803893a895324d425487be8e931d2420388e68ebb13544c7474787ea1d1a3a5c75d119a1d2a3a6c9c50ebe100c3a649c5880a101c4674933880e1e0a491c8df09aa25aa46ac9c511a2101c3b048cb92660f04867411984de09c40e6811901351eb687088cb07f2248a3aec8cd0eb91d8e3d6876308061d4a3d6c405080e235238ccc490f5a100438c49b789ae26da3bdd1350ef5381613a810f111132f633c86d4983f14f480449bf927e1d3c1fc8772927f101c1fd88ea925b390421f47498ee20fe43a448e787f6239a3f2c0e300051ede45f84d70ff91a66284838e8b27114424b458d9e123ee21e4c3c9160912b601c803b027512864df84d512050e965e9890c86e3157c4e441e1874a12640f08371095a128487c90ed07a63cf42b6837f0d6211041b58dc0895b0e941b881e10b26138424c84ad21da3ad46ed87b6895b0e941b8859309c2137c29d913f0fca36d45db83a90d320ddc2c684ad118622b445288bf099a224a2c6c7ef0f9216343e947e589c2112c24c913f1d1e3d9a2c6c4131d55128e20188ea86e30dc4251858d1272270c29584a31b56262a2c6c3a50b26137c3f2891b1a721a5c2c647e5925a05fc1e4852921b9164e4aa83a48b1b23445828e0f124d0dc61d284990b261efc1e480d90fce1ae483d817f17a63d3c2c683708b2716342c947b7889614ec2928497058e3a522c9c3a508961264236881709a20dc22c6c7bf075e1f221b8c7b30fde1efc2018fe883c30dc42c684a3134207841da896683c316341b884a3138614ac4d083a50fca14f424c85430d2a164c3db826b1076043c4b381e113151ede6d380351386268471e804b12ce02ec4d3840f183e06dc64e4593937e157c5e9847512061344788458d8f86164c29e87e50b1a09ac3db8da71c0a3f822c9c7e50f6e369c2c685930f870f3c1de87c28f6f0dc41d284990b1a1f9429e891708e211d41d4851f0ada0e7c474893f04d637dc802458d86e21edc77c858c8fcb0dc425083a50fca0ea43db8499122e1eec35849179f2611c23f2c371074a1f9429e8499122e32f413586b90a863f747028dd71fc2128c4d089031316270c4b383ff02913f861b8893f04ee0e7c28e8fbd84ce3dec1384e05874a319c24c803b1dba09f47028fc30a363ef474e4fdd86e232f429e826b1e123b7265ec917074a12641b887e51a5e3f742c984a3134226fc4818cbd1385164e24c83a506e234bc7f18fe10b260e7a7f1c371074a126401d88e908da13845db80e11fc2097c8b78f7b01123d427eec1710f763a1e7ee81ac9a5f205c4748dd6922f0e9424c83710fca14f423884750a3e146c2b684e1073e23a413589171d0e099c06280f11c460a7a48bc471089a147c2928fdd04b123a628d851f0a4a089c06280f1012a055448b458d8fb216343df47e586e23be43f2458d8b1a1f223f2c3710fce157c69784a10a7a0e9424c87e511d211b27f0c277127d3f7604c82d09f7b03141334e8784ee0a5454b893e8fcb134474387e4927f1fbc719893e8f77007400a8db509c21eea7dcc1ad043607f2743c4a31fd2270a3f2cfe91d0e14b43f24d2f9a5e128c49c83fd13413e2e10d8e6a91d311344744ef9894624e477c89a09a5f1f641fe87be911734bc3cd44a189421e9c25188bc894312b425087e286e30e944458499089614ec29282c706e23a5424b437191160e941b88499058a112c2388be509c214ec63381ab1b163e740088699211e3ee274ac53b1c36377446384ca9aeb35d47c54371874a0dc4445844b0a7614f424c847107be0c0401a804b1b4e39bc24b488b874a112c24c8fc30a7a0f8c1d2844b0a761264445913f1b6a4534747cddb0741222e1d2844b093224b40bf846d102e))) (q (q (ReplayFast.packedGroup 6 0x14ec1c7853d053209ac2258ff702b209dc44c837f0616362c0d581e10a8a1a7c30c8697226e3ad423e897f021e19241ce8869030642da1ced137073a3fe43d846498a8a1a543258f1d1089179e61e87a6871f021c11981e10be6128c1c744a188060f1415b8698871f44dc32485450d2a18e484f838e87cb060c62d439d90b2383c4364087853212841ce83e5010e42921f2c1e10d72150434d86710d2e44dc1f287451c1e262c85c898e8943078c25041a983521632250c39d0532078429e8c67094205441358aad0e85029605285e68e8b243448290b912051d0e09a813b022e01d474e44a1932644dc2518dea87cb265c48690bd1c1d0f266958440877309ac678439d8792078425083b90d72150434a839d132637b457983e4873b0ea414c853d09a211cc28f839d04d623a21dcc4a10792078435c83b913261cee4df8dec877313441dc897d1e790ee680384d512460ee445f44a1879207842a2869509421d0c39d82990a7a134489b847304d62ab4779474389420a640f085450d3a196c35c87430e8a157c84e47458ef644f23a1c4d5214622044918d6b1b7a269239dcc09121112860f083c909423cf428f86b91326054489b90d289431cec48684a1137e3fa2250c73b0942241422484e9124619b4449473b83c2151434a873b139242cc3c6473b8d7214f40f085450d3619c439d8fe9080e1e1c85c87848e77134483443e587ca1d12033c53d04d6223439d838900ce101c4f68dec8d331a6434a853f09fe3c4a34cc6390d310f260f086b90a821a5434d86711c2a0f2458288f30e9a1d2c85c87628793385435c81e10a821a541d783c911e6100c20287429c2b078430fc61f0ace438a479c685208e23ca324cdeb09fe14fc34a8e8d1212402c32742999c2a08cc14c441f8a3e3ee41cf4299883e0a6476e883b022a3c2408b81510a36192220fc27d1e0e0a6470a806b1c4638b4689841f06d63a0a783c299182201aa14cc27d0531089e28f8226853338541199013053243442708f0708e90a6680982990c1e404c711883b1fb6006c08d50139c2a08cc80982331076350c7bd82670a363d542394f0789c23c1c0a850cd9dba20ec78490cea0273b7478488568c3f187c27f90cc8c3f235486690130c3d107e41d8115083d438e7498b049a9320cc6a450d3937e3a32868c27d1dba362c42b50cfa09e097a783cf070105433646a8deaa1830f8c840c3a101be41e270ad0810896054470a492d8afe24b270ad0810a7609f476e883b1b16385426550818a7a1acc840473b87a20ef439d488d87a2223285ec4dd10993d4e4048f531bd942de3e98e0f0f653c7640588311e3a209a852c1511f723bca851c4d51391412e06d8f57209614fa84fc5091bd542766048dea980f02e410143e587ca301c34249098d0a404c2af890895070f44541509382a6026a1c7c38f1032404c4a146998d321a120d4cf090352391a1f8c3f104e1350e7848d42a10312fc2384fdb9dde0a541374bb9878a3f6a3cccbb90f3141b6295855d1bce37b434a879921ca13643c84daf876e44e23ccc79909ba1eba647c3bd12e526d66d787ec930f258c4c389b5024623fa183c52f060d2a2e831832c949329244d244f1991e1f9a048ca8b09e1021e030805d010e0244860497792ee3d8282fc5a31c7a07fa82ec1eb182136be6d788849e6f423c08d48099e6e202280ad0150fb9414618288f4a0730acc0b6501b89b223426b6c2bd1ad9405626c87b29f231e6c26e87b29f1330545e3cbc701f22a8a79bc3f507fe1eaa38dc71b07f610143dc4977a036012a3b8c77112ed39064e384d313712ece7b6832a90cb08b4849413f827e219253bca7712152da67c48f90933f267c49b4b4983923cda543c4dd121524a65a48b57150e03d45d94901a0de00dc060807d064a023482c436f887a39041b7844091db076c5b4485791da09c2407c80f12011f363e6840507ee1dca2dcc5b9022510b680a8856882310b420889289203240426e8840a06709d48478494987302540e9908e89cb078c2724983973a2f840798c38929f253c42542e185c2260c534501b86d611027cbc2fd06593c361fb84050ec93b26840832a9adf39946b790769a47406c4d64d11928633ee819893a97b72d444dc4bd5967a33fc18e8cfa931b15744c647ff8ffe26a25a8c4d912152b6607d8bd4954f15ec2ab4a77857a25024c0cac7186603e45ed494f89b626e21a2c94f068a2604205897491b30ef41e788d894bf332c65781af18fd0dbe1a0836e85cf0fa456c42e1954e03fc07c8b5085b7344453b82e705b60b845664a5d94ba06bc52f4d1194ee344416e82d515bd344656982e31a1934267648324991f134c3ee4c3d8fb20d4c3d94be7987a2b4c07c8be6955b112c4744a77955a29dc16b82d915c929de56d82df1a45260e7868a7691db3dec12f48e191c2243c20988ec914f260c4534c558736437c6994983930640e2556cd111a120b9456748a991523e5c54f81b518c122a66478aad18a9121e24384ee914739946b784ee8e47228c39188a9116940ee5708ad5098a2ac2695c341087932de6958cb7098a346a548ca9120760b9416b8abca0772b1c16c8cde937b258c4c38413137940e61e683bb12b540b626f8da8834740b40d150358a6642e20d1c959135a104c0d1502da2e21f1c0d14cd98bbe) (ReplayFast.packedGroup 6 0x31dc0b58cc5014632a43ac8a4585ea3f7a3accd0101f6095c5f0416b8b462cf45ef8df70172260c5ce805100960404092895f0022340417d8e0b07ae33fc6818f7b084e04cc06c8758814705ac05181af148911e623c81b70fc52f7e5ef8fdd17e22f7c2d183d71b492f2e5bc80f317952fc65ef85a31b4237045f84da1811a36826d2c13b026e031c7ca47f58f2e05943c7c78f21fa060c3fa4bf197e22d2a6d0c5390a4641da5efcbdf1b420f642e64da197be15ec6d085390aa5368661c8bde9b2f31cc0808b6e97bf09a46c84bbf96de03cc5df4b9b9a0204045ce4b4b969603cc07d8b9a96972d2c0808bde9b233dd40af8fe310ed16462b6823d1bf216441004c218aa2330c0808c2098af12c462b4815a18e20526c2cc671dcd2afe356839e94f72afc56283e914f51af60f090168993398416d43b5876a420a1c7c3f9071d0ff61d5840f07fa0de448e84c90d6e1af431c865b1e5a3caa5a2c57f1d4529d62418efc94d7038c5ac40f794ea2d1452c80f7020229aa52ccb4514b2296a6b6c81b045e21826b5c3b70f910cee19d88a89aaf07d411e4b5389de17c45a94d398f9234ae7f088669a2737f43fe4c3d8132389a61cc0811f55301e2d18c0700a1305602880bb088125fe61c811b12fd2ed65ae8a8f01ea2ed22e6c2cf059a02342e64aa78a722a9a5f8cf7b02652f1e54d845d15791e6628e8798977312c42aa4b7f8fba08bc41e4b53869610fa599cf7b026d16ae11785aa95e7113c4a88f3c82fb073c0be4aef883e11b24f6c3d71b3926467848aeb04dd25f620b85fd068a2642324c40d0c91113e270844f031e11ca4a8c51f204234ca499cec11b2e3cba484ce1f00cd23ce29c857b0aa923a67c78b1f064921b629c886c91c7452c7c78690919f1acc23648a79f2622023c8c53b0f211ca63ed87f10e5236bc3e546559bfe195475f488d84fa433429d8efe90db15ec7f84869830e423242ec8671d9e221a42cced51b2e36ba407cbf11b7236dc6fa82628ff73b241b644db89b61e6a002c5390a46001412f41db8006076c0ee8b7e8ff3157484847b99c763aba22ac8c708aa03c20adc27d02b620ea3d8c20f197d1ebe7b6830a8f5b0f8c4538d288f3f15b415047998a3e25b23cac4031ad91a9e2ae86a6818300e406047939ad20caa08ccf7f02311e4670890ae8c17136c305477b81760cb23b1c1cf04dd1d4e6ab83268e9b01e46c8474b87362d4c1d0474986ce36923a2c2c91bd20d2c741407781be01da3a1d06720dd1c8617c8fa88e3303148294717884e1e5a383c01f20551bce0fc8cf68dbb0d941e984408d731c8420091088cfb19f41fa83fb0ef919f64bd84010ee51926207876489db0aec5dc447d9dae2bbc330404980ce012447e82298092019c4998228872b09ac0ac4229872a07843248ea904510e560248067220908a60f08649208e0124033896482db0c0c0b640d3857a0e52024c0d30286019c1148ef51922078442e875311c614bc69c83bd08fa1a5434e869f048e198c2e285b50c32012223ec0d51b4108a60f0847c830326fc8234049910606040c58fe702ba0354114810b0526043413b80a904e2043c0938055004a16742ca800d05620122069c4ed01a514068858d4c89db0fe420387728423091c0b640d383c213648238fe7110617fc276818b0566264c6f686a50a5e19e43b686f312de2544069821089db13b428084ff1e31182e0c48f0a8bff3edc27f850b1b41114e06c8ea682fb114c0be449d9b0a3742208c3f70f290e3e2af8fc6829b017c0a64279802a3de2095c3fb025508ae201849c82c70f14825414383c2058c0a1821719221fba10bc4d91219058e0a180671375050e1158de70d2a198c0338ef502861ae4295855d02c611147218f5282c7379c29589a50fce0ffc721850d034619f44c74143851623f46f3869d0cb626743848707188e0ffc1e78fbb0c8a104421782170286058c305422b84560e746f386950cc6019c77a838f0bfe1ecc0c38fb504f2036446745ff871e019c77a8de70d2e1a542ae85fe8d731ecc0c38fb5120917fe2ff8c911c1e1ee21c7c0671dea0e3a2ffc4030bfd19260338ef488fb019c77a847d0c9232443d946499922411c203872688fb23f4499847c8bff1364342447d8a56157477a8dec873b15fc6d4827d20ba3b7214cc3510cb108ae033839d0456203c0f08fe719221e7a115c39d0532019c11585ff00d508ae2ff81e108fa08aa2ffc1e10972379c34a85ff100e19243c8818704f21a6613e8edd01a23044005813a8c93078425c879b0972379c34a86632162061c13c846701a20ae487687fb02921fe22ffc4b90bfe11f43c845ff897213642ff8f650e2d17fe26c8c90853307846f386950aba0e7403384b908fa1e6414c447d900e32421cec06713760784033855d0a5620f423e88071bda1e24033839d03c2379c34a86010d2e15fc2ff83d31be62ccc58d827706820dac6088e231a2517fe0f080670a7a17fc3d78e0f0f9d17fe26085fe873b07841ce45ff8306093c60a80d1027604d40188f7b178d11f60f0852b0aba201c3a48dec873b201c1c7c7ad208d0a663c8879308061a12115c71920d9021e115829e80cf021c58080870466021c14c838f03c244dc1ce83a90a7a09ac29d844b11323fdc36e85ff035634cc29583a101be00dc033439d810e)) (q (ReplayFast.packedGroup 6 0x3d8c2688e0f1159143645881771126044446088bf115a13546f386950cf6192c20683051f763d3475682770a1a043c35f827282ef111c42a8111118214940bb873f09be3d8c458806b20fa01ec44d858306f622b22ffd11900cd111e08888c11bce1a4c69d86950cf618040bb873f0dc2111c2ff827704e2045c3d3806722fe137c74e84728f6f07341df8fa88f4f05dc39f827704e2045c456811111821b840bf87a70462093c45280d11e6a32fc44d47a784ee09bc0b98525117e074c3db86d5013222f47b388988bff111c08888c11bce1a7c30c86950c021a3445f811111820a3c11681770e7e1b8481b87a722f21ff444c890902fe063c0c8824f1a66260a223c1110eb223020bbc11d022223040bb804902fe111c06a8a83223d15f62b48d311bd9111e08881e1118105de08888c103c205dc44d840513cd05de08888c103c2111c45c811d016e03442be8111118205dc2ff457d888e22e408e811111821b843db81e10afa02dc85680d112a20e6c1d4911f151b05fc7d949e78be6412a2bec1111182159c44d80db0be64132223cd150222230446181e11cf614ac6f6817787f622b2088c9e71162044442a816502ed044622381111172148c2be8a8d1d221cfa546c57d088e148c6a380d513ce22c42008111117239ec3fe8a8d218505de46189e7116205dc577829093cf279c0ad885493cf279c39f8177022222e406a815d0f4e0a440c38ede93cf148c08888b90af63a44223c1111172224c26c81771186229441188ac82ef09dc08888b91cf61e9c0c381771136036412786050cfe2c4413788bf1a2a071c2238e7f1852224c1818e710e7d05de0ad885504e2043c08888b90f4e061c29c8e7b117e345422281770e7e03545eb824f116218142fc86671dd905de29c89e704e23dec1338b1104de05dc45f88a511861b84456837d0826354c44986270a9e4202588c53904e23dec8868266853714dc5dc411191860444458815b10aa0a6c13b8d9915df184469d857911490a6e14d89e78a720562088c5230af6279c44d8111114a1e9c22981831c2e1ff2088c4030222224a4f3c86d05370a6c577806b13ce12c429c8e7b0af617e48308ea3114a226c26890db11252bbe4f3844b21de12c4134885511861b8462b8d0f1c2e064469988b111362294414c16510510a6e4f3844b21de12c413488550dc21cfc06a815d0536315c687817f032234cc44d88a50f9a114a14dc7a70ffa0a6c56cc1831dbd279e45e826910aa14e446188a513ce22c42e982771b323e342bc49e7918615ec7518893115a0e3c45f498381b2226a3acc8c30a5622e468a8e5888fb13a4269847c8ba7350c7de44b983c212e22c9c0d51dbe3a6a237cee11a9511a60f0904686af11bc03342cb96fe21ea152c831045e1f4a14dcd130f4d08c60c8818f0041068629c826a82d70c4c1ab82a51d4902b62d1829b15b205ac1188469015a0bfc7c0804f011200440d080f3059603c458842cb85362b640b5823108d2168c0568f810112023417f804f0022005417f821501e20b2c5e58bbf08ee028a0d0c16b0b460a6c56c823108d202b417f804f002a00447c0808d011208b410a82cb08ee2cf40788bca815b2d2c6cb82570eb208240d781a10ba617542cd85f7015a2cec080800288d308c40b5829b006a35f40258b4b0112096c23485190a3e231a234c23102d635f401a804b05362d2c12d808901e2006c73a852108d23fb2118c16b05ee3d82056c0ad03ba39240ae823082d705ac2c98f6105ea2dba2c9c16b170a2b6414d8b9b1306095c654859313cd05ae5c28ad9053606f40db816b15de369c2c9875895df313c12b8bbe82d70a6c0b5826b15b22e140de81b71b8202ec5c480331ec20784633822d02d6168c5cb829f182215b44d58da5084e2bbc4d3849b194e366c63a4b9781c2038c3c580c91e7a057c4d54b8998e2369c6514b8582d62e245cb82fb170a33fa5cbcad9045a0a6c0b58b990176012c6e08035172e2e6c6cb81e108ba1f7c23a8f5504d52e665c48b9919fa03ec3518bdc9713168c1a8816b15b22e145ea822d17121ecc2d18b79053d2e160f087ec93cf06bc4f34ad9973a2b646fb80b91c7a01445c282f1173333f40808b98970b2e5c14d8b4b04ae1d646cb816b0b462e1417b8b9a970b12645c24b9799f204045cb4b8583c22e141888d7b1e012e160d9845d0fbe2f4c3da4ad9973a2b6466181010d462e125cec2f521f63d84028804f170a022400880f301e22f3a5c4c29b02d609aa5bcc56d06592b6666180fb179d279e0db8c7685372b646ec89e705ea014402780891cbd05ae0b5829b15b32b6466a81010d462e2214dcdd902d62de42d180b9053602244f380f10022032c027813307b236425bcc16b00a2012c0198b8902020bd466a4ad995b23352522c5390ab105ae5ef8a4502d52dbe680810101f62e743518be0948b00d402580890672257c25a8da70a6e164c2a9857d1b221ee4133459385ea0ce20b5ca4502d6319c24c8bdf0a6e168c2a9857b0afa364409d80330b2606ac83c8da48b2705ac24c8bdf0a6e154c2d1857b0afa364409d8dc1011a022c09b80c70066319c27c859282d72f7c23b85a302d612d42a88f6100a22d2c05c82570eb22cf40808c211676028c6394b3d80062e140518b6e8eb332940808b7882d72f7c23b85a3167a) (ReplayFast.packedGroup 6 0x1f947da85cf02fe04446d68d430e8d1f963308d8f0cf23514316810f038e09d23f0c3d507351e462bd86268ef70e741354461873a09ac29c85f909321dec3ee914309b61e443d987d30ac20fe423047918af6149c748477b8a721c962fc84b1096e0f542bd8e5108790e7639287bf03a309f476e839d18223bbc0e88e6b125a08fa395c15b0a7d1c96392872b03c21fbc82383f70fa51d0615b81108e5713c4718888a8e4b056c3f645c98a7e1c9c0ae85c90af61c943df83d50e4e1f4c3f787c90882104c57b810f04e20a24714843c8e4b1cac30987248e571c9c31c8f450f911c96393815d052209dc3e484051e8a19042e58ef08b931c9c0ae87d90b921efc3f78ec30f911c1643286408b931c9c3ec815d0a7e1c1412786070c021724309900d20823662382c17f08021f9c2af87050d5e41045eb470589a213c47a78da917a6152c586453f8e4e1fb406a81e10a7e1e940ae87ed0e0a1a546f387ee8e0b1e9439387ed0b8a1804127824b02fe141402485411bca0c4434f82770c320a4c1058b09207e049a29fc7ed0e4e1fbc33586950b8a20ec087853f01aa100488e453f8fb21c9c3f687c9077a14a42bf81e10a7e1a5406a86010c72093c7a2817f0f7e050c3138ea322861f7236ec4b11d691aa626984c68cef231445a87410e4a227a335c1e11bcd058e2168163125d18be2248e4c841b18e4325820c8c5b13547944629a2ee3ef22eecffd0a41175e1b283d30dba2de439591228b63371c3f7459b9ed21dec02845979e4a142c8534535971e15445d244af9566154455c44a9830e08bc2e085dc891b24bc21684528727403c1c94229862208a2153c4b1054d121e87683d30076294a213c51d0702203a1f2cf2b1f320adc45243b58076395a1bdc5310a6a25d21aeccc118de06ec56443558fd61f840c18840866f101482543358406312403c81cf00410cce0e688548663205c86f841e862f40743f2427f9ed23692139c1cd04fe09ca172c1e11a9901fe29781e100fe0ed41a883031b110b763d882c881c300dc063813101c108361bd8d06840f0ce460341dd82fe3e920ecced70cd61824124850b08c105060ca8141107a09ac0ec414183ba05048a18ed9110507760f0814083b308f416583e50fb9050611e89b5032a14341358c5a824b44b44d2412196da2e0c0dd8a62817f02fc0908aed0376321a090c1c1037a2a9205fccd1157606fc63240b38116087c41a40a585ba044204ec3530221013625489408003000460c403f808e0442016c2e5022100a62d8810c800300a4554802d16ee040464d82f500020142016c029155200046e04029808603fc08285d716ee326c0628029193a03c47bd8791012e2fdc7c782cf192a325c17683e9066e3262000cc19005a2aa40008105193500b604480b3164a3064016811d024a04844618b76805b02cc59288bd1932325418e800119363064215803f013a00b42d0863506b900a660c88c115510006000803f117a32640468a27192a00a464f804d164a02cc05a8aa90c8e322c7398597000e19dc64b8f8f08ee0784257404d811a325401f88bd1932027418e80a5191602e4554804d0bc632846ae8c95117a326418e8001007e0274513848d2252325c19883550842269a026cc190c5e166c02688b8814b22f4032803f045a044417a80be80530bcc2438e508003000445e8c99193a109c60c4001993a00040148d79192d01360218089028100a645e8c9906660224026862f0c52166c0528c8b016a02e45928c19062e00a445f41419c76175a052c8bd1932082c1038c93191232547e683e904da2fda026c03f117a326404e8355062e2c9405a91311915000645e8c99193a0ccc0008b25016602d464580a5155200f445e8c990666027431686a9009a175a052c03f117a44c464c400180023062026cf7b17ed000602a88bd19323274199803f01160504026803d00022aa405c8c8b041a325c05281d503ba07646268e8b1911083601e8aa9117a35a47c782f505ee10ec64f8d6303c21c120a0c03f117a326404e862d06aa0c7464a403f917a326401f8c9b05aa325201fc8bd193200fc64f82d7192900fe1698a75194222f464c833505a6027404680891ad2325464b82c905b2016c189801d155202e405980f11832322c5928bc911da083401f81411ba523b671f8d7d1899230e24a8bf6917b02ec5548c19011222f2460c5d701fe38345bb48bd8bae03fc45e48bf8bae22f671d8b76917300a45bb48b1940615c2456cdb5176e0e0a44dd0d91fdd17860c186950d3e18042f0489783c23eea449c195047a318a2f0c24f045e18642f08dfd01fe0712153c5370aa5018e4498e7100c63b6c62080c7054e08c2449c063214a3b6c03d84e10e85018e0318e7090cb058430c85cb0526219481e4857839e030a42ad0631f5120fe83180ae849b093484c860708ca1ff631f901e89bb13742c2467587ea1aac32886748cab0edc32a47df8c02192c80047a781b2373476346f38de6065227ec4fd00a11e766568cc9036a2b6a39ec89701b61cf23acc40f1da224720edc1db11d91cfe0098e548dc33a7440b44ad832a14345114193895a064a35fc27d10ad160e06f8d328a1b1e743ef8183107d111e4db884082ef14dc8aa4111822223040f088c3022223043ac844710aa04444608de70d2e14940bb88930a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec11041678a4615ec6a381671af62fa20b3c57b02ce08861ea86ea82cf15ec21e805500b6086441b906103de2c8c0f58b2f03aa15ec1368b39106e054c02a805b084204741578b2716420f242208167044206ec05d8a54855f108408e805b00aa06bc0b38b208433148c2bd8d471af500c62f483d91f5619942f4836b07b215ec21e8f510062031c09882af00660bf410c8552855f1b3449882af185e43ba366c05b00aa2cfc590810514a900c61ec836b1ea204ec0188ec5002215ec21e815301e203da362c5730e2919962bd88d30bd34184744857b0a461b342f48ea30dce0fe437f45e98e1215ec29185e91d221b9402a8059105617b433283f90dbe207c36246cd8d9e1b4474886cc8d9f3a8c366c6cd07f21b3a375c52320c2351c74486eb08061b9a2f4c05500b23af42f4882a8fa7056c388428583c23f9a07acb83179a03d4559428385060a123e4c07b0ff63ea23e1c0bd06da138c3fd47bf96d22ed23ddc4e311e11ece70482028f533ccc010472d8e5a00823d3d0f303311e966158c3308ba302a3c8ca9102211dee0d68a968eef06c463c476f9d26460a3b4ce411b62018c8ad42a19be20a823afc9fb0ae11d5e0b88d3e8e5b05cc79b8d8285b70b6c088472b85ee3f7a376c76f081e1caa34fc0470776299a2fdc92109be166a264c4c9022117be1d883b7125d176607185418b463692297c59f1a8e2eda294cd691bd20c9a280c183030e20f2263c3c702210fae0c3849f0bb10ef65aa8b7301f62d1a0afc15f16150ebe7b083a0849b100c0c384d9057a09321d6c5a30d6a080a1c4c3ad02210b967f6859e85330e6c21642198a3a3dda0f1c1a10bf106162fd8c8f0752078c0c2829902fe07846f386950c022a0c7fa90ec830b06141de8960830b06141de896a830b134c2af818503c214a46f6418587120b940c283f904320ea42b383bd11ba11141d080d107d61ea21c4c21907121d5a172c2190eae0b941c4c43115050b960c283f904320ea40f082e505320e840bf80d1049e182434f8de7101a1502172c18507f223f20c2c75704320ebc17284310a02078488585410d2a19ec33185670a5e131c0c2838885cb14040f0910b043214bc17285410d2a198c7da802f07521a4c802867b077a235c3768fe7048e0c6481c452f877a252a280c21903c214041de89488a03442c2a086950c020ea414c838782fe209210cc5ef07f20fdc46882190eae14f448a88e30335086610c81e10a5e0e1c1fb85008a5f128c22283af0ace0784396891b0a5e15046a7869502fe19ec0bd472d83c23f9c40d471d924a0fec3af43af877a0eba2a5cd791c950ebe1d783fb12990ebe1d790b10e390ebe1d483af0eee1dec3b2876907f2152c396477b8eee101c1fd88d70a9625223bbcf0d12210ebe1d483af0eee0fec49383fb137e152c4c247778ec226fc2a587828eaf19f4216875707520ef44a383f911b23d6c5de806a8eaf14f41fa87568e57102c3bb472796ea29740dd81b516cd1b2e62f8c8d0366297a35eca9701d11a9e11788388ceb2a546218bba8c9b0aec3d3460b87661a9a2f2c53712ad16a61ec857b096e154c0d08d608a9702dc586803b0e9506160c280e88a7f390c07444db913645e2234c40501b608960c3824f044a1ff430343cf830e03a2183c4d30d790a66586806683bb13641ff85d082f3198c0c38fa280ff01fc29f40e981d201fc39540e982f201fe07487ef00fe07743f6901501d6202423441dd8fde03ac3ec815b05321e9203fc0eb00d603a43f38f4f09c21fbc2ae80eb101201fc06886bd0d1e1a942c287ed0cfe34ec6c686d5049e07743f140e981d603a43f787a50fb20a666b580eb0fb2059414c82771b32185c32d8ec10fa50a6603f80d101d61f6413887d3021e0fd42068ec10fbe195a074c7ef01d604f476687ed0fb20f3c03587d305323ea203fc0e901d61f64365807f0f66202426d87c9060e40541d083a90fa6158420587e70246193434b85a90fda056c2f287a489b71f2407587d90ef601fc7c887d30ac219d203fc77b01d2149c07587d90cba1f4c2b0807f0fda1f2433a8edb09b61f746eb854b074101fe07587d90ef61f4c1fa872703c201fc3ee860b1db61e6a03fc0eb0fa61f6403f87c88ef714fc0ad817982f21e92393c0eb0f8505e60bc872681d31dec07487ec8ef7056c3d287ef0f7e03ac3ec80d90786059449987d28a3314647b340d38806034a113c51b044d1c962938f628c631eec38345cf87ee39721bdc52d06f517262258c5689e3437c8044461903a34ba227c03312ed0e9e6bb8a8a844f145c113439d9256267a183c44f1ef903ae0758727073a1e940bcc0d50b9103ae23087ef09e21efc18387ed154e1f241d4853306f2173c31b8d3b0c861f4c2098d93074e09dc0758179111e43ba2e7c3070fda118427887bf154e0ea406c8f2f0fa503a63df87ef01b203a43e944f189e21fb4183c3070fa513c6230886c860f1f243f7837d082611843f783bd03c2225c183827701d6098c12f853b0c61118627884610b9e1fb42bd80c31d461f72230c4610f7e13c43d984031f22165c3e445cf873a3802278c77b08c21efc291857b1f361f7427885cf1a8e1eca2e7c0d908060af46ea44618ef614e439284610ef61f9c29c85f909320f542bd87dd0f221ecc3f083a10fa60ddc22286cb01be) (q (ReplayFast.packedGroup 6 0xf1404f43c19d2623321dcc81b07ee20c21c3c69500a90dc61f083b8866f15842ba4125824a0f048c1421f840a446a043c21f010d0c6e26b878684c310b47e04233932e26a44d1862f11f1087625b8f588157078405541f18a9a153c5724193892e386c463414d8896064c40b814d03aa08720c9c44b0a7617fc0bf814d03aa03d40f0819303e226fc05541f183aa44da0a6c525089614ec29081f1029a319c0bec17d12a10536225853b0bfe05fc0f0853d01ea08cc0c9826109a205320c9c44b0bfe14f4135850f0356064a130c71f015505360a6846c83e307c40538233903a087629d80f50a7a0536135814c83e3029c29d8525089614844568066829b122c28740f5843a42a2053c53b0896319c29284e104c2148411980f500c6029c0a8814d05120a1c69b83bf04ea07b4196414d83e20534137417d831e05f2053c53d07b6138403180a700aa078418d8371070e0f2c19b87550eca19242084337866e246a1e5c1630ecd0e1e3b68f83123d0dc620b84e100c6029c0f08371132e0e1c57d8bac870f102c1c3437180c607841b8840f070f058c37643718a4a14841bb8eaa8637105c29e83db085a22943918677175a052439e40f581ea14ec225852509c21484759848b00ce07b429d844b0a4a09840f0861f1f7a14ec290826d0272419c6b240f58a76112c29280f500ce063c119852104ea033c45142618752112c02a86950c0209841c385fe84c308cc2f9425d83c215f2119c53b004e3cfc700821d84fa18a20b5c0550d2a0784342904706e105360f6832a81eb06447408066815715f427f850b0be9029e2928d48813f0f2c497403180620982042c03101090036018800c804f112c2598fc30a76236c013825d092e0b1c6ee4027889612cc23682330a763f0c85480271aae36042b6829b03c2149413281ab1b4e027c01d814c813f26d407a40278966009c055914b1af6339404f8ced09260b1c22580a705ea11b466f856d06260a6c3da8647043a13e2053c4b31ac6009c055914b1af6339404f8ced19be0c4c485409f892612cc8a582d30896115c17682f11ac62b1c75a8fc319be2fd459b809f0636191c3748e23014d02ae01384b32296112c29d84971af602ac1768d631d6a3f0c7c58bf51b163d246598846815712cc676844b092e452c6bd84b319ca452c2258fc308da337c6c5856d062632cc14d8906804f12cc8a582c7058a1514676818505a6115c67882f519be2b1c1868027015605ac672454585da0614678450f8a76112c292896c88cb34f40d6424d94e23092069c2bd030e1364126850f0a22119482b80d2895f0a6c2b68fa488370a944374349808e12ac16988eb06920ae417581790c45106612785670c0a199c110440790623f9c4c243f3895e2ada1e4c0d920050e0e25588688653414c07142c383c24072026c383009a422c2b682c30d6a02346b38f3f05a10b0e2d1804d1c7a422c2b680a18f66356a026c38301d20b4c2d18f4b03aa0ca411d82c30096004c00a8033009a1344271813b02860f2480e831716da2e2c0508187212a23fc18d8b8c8793168c87683a1061645741d482fb1662238447b85db0ea101362d183290476012c01982c301d23d2c1e482fb07e6101c06c83a10099101e619810119e10fce7a58b6d13f62e440c38f6307420e721e4c5a3065208ec025803300260e0c07482d303aa0f24050cb9316b22db45c58003171e06cc73680a1063a00042d086351d96178c5ca43c98b460ca411d804b00660e0c1e48b7904fa0a721e4cf4b028603644a082f507410e0e2d190fb06720ca63cf8202858738f47c242afa23212ea156cf23049d0a061a0909284f30a0408a82708443127c84b421981a23f02106c27702b1077e1068fa90cae3a6202dc55d0b55015e33a80fb020a29e2018c03100ae016c38a866b0d2a192c15686fe80ab07840c2854480631f4c36c805500621b4a02ac0550257060c074405580aa016611780e880ab088402a805903be17b46c680d5049d00c610c80310d861f4c36d870100ae016c02a86f506fa05740954219843209e438142ad87e61bc213cc7110af6088402d8059055a1a0432882af04f20b0c1fd908685871c44291805b00b21be47ff84071a8e1b8a157c05700b61bec1f986ee855b239c13cc4e120c21c4210cc2210fa6015c02d805504321c0436d816102560df437a421980ae016c10c8e850b86363c75686fe844300c436042198fa61b62018c0310e21014e1e99078806300c402941f18a4209c47b680cf0705059e29c85d2827b0364497405380d6059c0f88053043204f40448097022a04e41879067109e1f22029c1f1188207c4291865d02ce015402c805304da2ca4129854f163a2c3c07d8b2c80a71d8c0b381f10432018c09e80531e8e300413c819880a7059c0f88fa900a6215410c833d1db61f0c70f803b20b242248774219827a014c02d805500b20ca45958837039a04541368de3107e2ce45a18419044107c60b3813b02ce016c02a805903e22cac41b826d022a2ce410c805500b601645958e2508362d0c110c6c5168108660b38837022e0454046805b00aa2c840788b1501f2370452a41f185860c2c15690ee82cf1c0c03d86e71ff6015c02d80590e161bfc26a88708063015c02d8059006241840b381f104322fe40988b81183a08840808cb48443) (ReplayFast.packedGroup 6 0x20604f808120d5027e01885270bb215bc026809f0406020429285230965020629384e70102102405981e10c8a02c457d40b3816600c4293856f067209fc2cd80488167078405a80b10166280404084090a4e139c018856b0ade22c432282fd0882232a05ac0310a4e0bfc05a80b101c502d62b5856f03c222c2040c0810163149c2a08030813f168c01840818062020417880b10a46149c1ef80b10a4e027c05a80bb1486286409e40bb8a4e0e2c509892e816b02cc29385250a4628046ba839d216a232a04fca3f1426027a059c52701c5027e2938d34810302c42938111013e02047e98a3f0a4e027c2928a4314320b5c49782bb02c502060408030816300c42b5843f05f610f2040c0bb068501fe16a811080c30d346e4403d81b2250a018c52300fe020401e803100c202d405980ef13be27544eb8209016214940ca81d508ee22741458f6b0baa17dc11a40ef8a4a149c0da82e513ee03fc50740b3809a149401880b50a46276451280b3146e130402682f3146a0134292852702060b944fc40818062018402680ef02e639d401d8081033628cc4ec8a25146227e405982d9146e044408182f31469066e04080ef02e639d401d8525032a07540f6803d00620184291819b038206d451589e9145227dc5168e6d063a0b6426085a10c6a040c45b848305e629320cdc06101de07b40408525032a075401e80310a46277c4ea89cf13ba02cc736831d13c61684260863505a622dc24189e481df00c4291807f016b02d407789d3036a2872077c1bb1c7102d602689d9143e06c4512403d8062013429285230976126c4f18a37145a06d403f4031809a1494291856f006212ec24d8f0913c628dc01e80b5144607f40dd879a816b0134292856f02e202d201ec52503aa06540268a371446075c5174031833603bc03085250916124c4f18a47149e00f407481bb1476288c22f875704a2095c52089ef147a282c18e814b0061066e077804d091628da077c061009a14942b7819b146608ac3ab8a31065a03bc4f5422b809a066c4ec8523143e06fc03f419b847e01844ef85250ade03a40de89d30eae0cb44e789dd01df0c740f0859280c3013403080ef045609e44ec89e113a6066c0de829484f308ac0778061009a09e451a8a1f146206fc22e82958a4a148c29387c484f303bc11fc1c1010108ae07785250a460bb40c6419b93a611744ee40ef83360bb4077419b83361494291822b0982286c07c8a3b04a6282a115c5250a4613044f1419b81de0bb48148a3b009a15ac2918e0681df09e44f18a4b020a286a059c04d037206dc4ec406181de066c05982ed13c201340308a34833702cc17782ed149603be291852709c902d679d81948167149419f8707059101860e080e8809b0184059804d0a4a148c87d818d13c502ce030804d0222148c293819b07c228fc16f8a4a80c340a4026c04d001e018400c805d1e363c3a040c52300fd013629380810a820204077804d13a6283405984ac809b01340408499016a08fc18b822b052908fe02680810a46149405a850d047e0f3c14a422b8a46149c0c387c10f961ed406c837904561fa214ac5250a46149c4b188ff126e100c7f986371b1e26f44c340b581de148c05a826b0a4a050c14a8317047e0a741618354862f15ac291852707523d040e442c38a5614942938f170f790a7629283550a56408c6d590c4852b148c07780b504d6050c02a86950c72149c29281870306245411f902301b23cbc416423f8e423b6c50a89e1047e03e450440ef8a4e415467b40b581de02d2040c04d052a149c07182050ad6148c29389d101723e040408ef914010a5629380e30a460a541ef81c9142a03fc5004295809a15ac14a82f308810a5602682798a4a148c448423f8a4e3dec38c40ef93b628442b585270ade13fc07f814f0ebe031419440b5942215ac2b789db09fe03fc71d875e809b03bc02681e1143602d42b5856f01e238ec00888b11afe03fc4f140ef8a4e01342b5856f03c203bc0718205116103be0f08a1b0a4e03bc829814f016903be0f08a1b01de02d62b18a0a8167283429380ff0aea27d40a780ef0651013611f8df9016a15ac0598279009a0a740aa84fe84f3149c6fc829505860c5c13c80e2862f148c293894101b227cc4f880fb1c6a28046df804b05f636941ef83170e9a27f44ff831d0b250b0e28a82571f7908fe29180b50a4a08fc28683a701360b1c24d850e847f08fc16183a78a46086c11c826b0a890b0e29180b50a4a149c04d83a71bde3fb435a859f19ee03c4161901d0ab50e9e292852314460b1c24d423f816602d629185250116022404680b9016a08fc11d857d074e143450689d3095b15d407f8e3b13e90e9e2b783a6847f02e4044852304d6284444e80ff09fe38ec62540b38a4a145c28a85231c4638b411f84ad0166126a2c9c52312150e9e1d381428afb14943868e19032915d6292852701fe03e44f882e5140913fe27f8a068ac715ac2b780f901e6278c6fb88b08ab7274407c89f28587148c2938a0b058627c22a2c5151c2512b629285230959143e29184f30bfa293a27fc9db01f2284227cc9b309d226ea259c50d13e9035e06b885883bf10340ef44119542304c07c8bc487b7061c2c941e383c6156a198c4bf06610f2e0c391870ba1058e0b1877881571a142b180aa813f))) (q (q (ReplayFast.packedGroup 6 0x176176802f8a9600c40178129022e017421881272296137c6c4830f0132025c085812f1b6e052c1cf87991f4e0a5c135414b82fe03444be8147a05e0152097c4df21be44647e4841f1201049e08b8431024e088c0a04127805e04a408b84bb09360c041688099012e38b4085812707320b82093c031093612ec4c08259032a1af2017c02f010f137c7ea402f8d76065c0938f5b07520a8c00a801d003e04a408b805d08620c442b68321058a12ec24d812f082e00bc6368cf518661c5c676402f870a0b4c12d825517ce3e2401782c10c3a186c0a08f89082e003414f808706aa1e5c777840d0cb2346c65b8308825f00c46b741298b46049e6bc8326822f42fc7ae837f022e00cc2d1804b20fe0c9a08bcf5d06fe27b424e8ed907ae10c40068301096a0b4404b810b032a08f4536824d06aa1e5c3fa8d3907ea0edc3fc405d806201741eb853921ae0c942b685e509e5017602e848309e5021e20b8195068a1434208405d80ba35e46c4814080bb045c02e80331cde012a02ec031022e0c041cc8d79069a0c94193856d00ba00dc248808709ee11448888f9c822f00c41cf8cbf0a3a147c55782c7092637740c98fa682271ae43ba90b10ee1042e71d834f01e1041e86e88d0816b0cfc16e40b38f260cfc8a840858afe03ba029c5390aa90036006886f02b6014a023c38501b20982006c94d010a041c05a89970166105c414840f008e0034088404780a60f5c493400d80620b4c1d4800d00a63f74074804709560d245748ac50a9a3a42083c0b312f502d605980b512f503b61e68110816b02cc4cb841722e205944a683b7188902ce00680b302223f74018808500a614e42bd800d01d2011c255898f129a11141c183bb01023a443d7892711d60f54329831515ad02ce02983d9154e257c059827702cd02ce042899700a614e47ac849912be263c075898b030e11f2042c0851062014c4c28e17130a25ec02989970166044424e892710522532059c00d010a20c403188eb0eba0034042883100c625ec475835307fe265c305894c810b02140ea806b001902164cb855d03aa014c29c828b001a15ec4c2821d083608f407481110306011c8308ea31fba134454c806d08d6078c251406d830608bc2378d5480a7263c4cb806d132a0034029806300aa1a4c69d86950cf623ac26a86d5029a262a036c00d00a607544ca80550d2a19ec30086630d2607844cb89930a561bf44c7898509a6220c2228e7903160c1c35488eb0946419415983190422144a029c995131e200402a86931a761a5433d8f31132a07840a68406809b3a7c029400b84fa01ac0b78c111dba20ec7ed800b022e07441f6402b85760442006c0b5001a0444015806d009a121c024406d8ee600ac79c8926809b01341e9874d0e9500ae059886f132a003408880b5005614e47ac84b7130900ae3b9802b016a02cc075841b07b5011625b85391eb100ae4ca8773016602d400681110b52261405a857b005600c422b8d47034d00ae01589970aba249c4a687cd214d00ae05a857b132e157429c80ef0bf203a449f84990ba100360af89950ee6035488583d1001a01b40ae907b15ea380c2a18dc502fe082c34a86930d3a091412382290b8a180432185b51fca042c0868107005601140a58127022616ec2df85bd0b5a183404280ed04f610547d6406d816621ba006c3d10ee6035405984a700aa1a5434e86630b8a18042e08faf0b6a42ac6c3817f031608a40cd810b021a041c02281d7001a0ac42b3812f025201b40a385b90b31075e2ce85bb004a049c0a3811282bf1dcc0af81d70742057c05a81d703fa02cc0f1849905a60ebc0f3815d03da011c40141ed85a6057c0eb82070e7e02d42bd81ed06de00ec62a420783fa075c10781e702ba057c16987cf0e9600dc61d82b90a521eaa0fec3bb129907b605a857b161a0dba0f3c1d70166079c0f683bb10c507b639f80b30dae057c16983af0f42011c1cd874b00762a7c0c3818310d625443f941e783ae03540af82d30166218c1d7869f0f41075e07480e301aa057c05a857b05a6011c0eb83c7124d075e60a8a6682bf02cc0af877303370574437415f82be011c074415f816a0f5407181e714b60b4c7ef40bb81aa061c874815e816b02ec059886f12f61dcc0b0867d016a26540d1894d033604441d9842f0cbe18641528292817702ec08880b5132a066e3b980d5016621bc4bd81610346105c4a68b61076e038c1eb8c4481770b4c059886f12f61dcc0b080b5132a14e433e899701d202ec13b827104de0fc4087898f1e1203541e680470b8e03a4434898509c212c41038a92817702cc437877302c20a443088d3b0af2253205ac99701661dcc4bd80550d3a196c200886f02c23ae44a640b3816625ec0cd857f016a056c4ca89971d4602ea0cdc0b502b626540248edd02c705cc5db897e817720c425c8984816b02d42bf80bb01df00c46a340bb816a15fc0ad89951b46012205ac97b016702cc21081a28167056c4ca81e106ea1dca04fc3c90cad02060c3864c809b175c87640318a4e00c429184e480631494291809f006201340c68a4a809b40a4018c03105ee027c2918a4b0a4a126c040804d146a292c01885170a2a125c6d38a21016306f4074409f813e0bd4018409f8a46149c1f04081806214942b78081006a065473a817320bd) (ReplayFast.packedGroup 6 0x387c00684ed0e3901760be81cd09c607a4196815f06c20da402e8de31efe24ec4e483c50576316211dc4e3085a04bc0c7417b83c2159c441817f216205f402a86950cf608ec2b3844502f61c6a11dc0550d2a19ec2b3844502fa0784441817f02f6138c0258c6703ee14f411d8269065601e414081cf1a660e6c21b83e285033b7487b908f077e1602134c4e306060c7c8658e7e847705f42718325060639fc0e38239a06609d48478d37073d08ce6bb8b1283ef00240be84e303ee01ec3a18eda83ef002410280550d2a0f3c7d7417d850a015434a866303c2450c7da884482870fdc0b540e58ffe08ca037ce310afe05f403785a31d2a04ec227803301c901be0a18c1103ee05f4790823903ee0d2c0a1806f18223c84141423986820dac14141f782fa050c6088f211d060dac1b18282828708e411d8f21025e07dc09b814316360a04450414382fa04bc0fb8137001a043c0fa8a6f010a0ea41e98143137207464a089c71b86242a0bec17d053a09a47ee817d0afe0744150811709821af20e8c1d102f90a7672d81d183ee04ba0bec1d10276419c3a2401b80362c4a0a3c55d07ea103461f86a50a06363c34340eb83c21912057c147018e24d40be8961056e0444075899d07660a740ad89bb188e0b04006899d06fa0fd43fc80af06b10b0643d8165133902be4ce83f50a660c0c261875906b60d440578734853b26744b084eb137105f615b811101d6157c77a88fd053a26e40f0817c853b26740ad881310f503ae15b82c105860a741ea80ea8587138c47442c192c214ec16084e320c202144dc89bb03c200342098fbb04ee0e52160c00d11fa25841be84cd13750ade4b0855f00123bd447e82b7058226e402a86950c9626ec402800c82fb05f44b042c1801223f44b0815b12be21ec4ce8c4707fe3d0a15bc00911fa26c415b89ba853b26c477a89b900aa1a54349867b1a761b544dd417d8abe26741ff9024818f051c063817d1e7e24e4224829d1282078402a852d0d36344485d429d818e3cfc49c829d125e056c430894309e634440b282a300c60b0214ec0c7008a250405380c7127225040f080550d2a1a4c4a18d110cf634ec34686d504ee2c141378691038e068e18184ce82fb051c06384e10222068c14e8939089241844a08d1102f90b0646882b7871e003214ec4e1014e41844a041a3828e031c0d184e10abe0a747e2892f10c2044449c89431a2214c41e6816505670d6c00642a381c608145b2429d885a25040f08c1f1bd616047518b0483470444063815b1282029c49c8d11089205f6336891a818f138463380bb02fa0a741518edd02b620ec39281c7097e043c6b38231018e375c0d142a3817613841519061056312fc46742a381760a8c158429d98ce1274579829d05631604715429d98ce2bcc24e800901763b7441d81c7021e068e00681a3053a242c2fe83ee853b068c00680550d2a1a4c34b864b1a76348c14e90d5060a240a14ec00d0346348c8788e7c82fb02ec0be8edd04fa3c240a8851b1f7905f627080bb02fa03a44c8829d04060ac42d1826b10a50a762708b4f017630f4168418fa1ee391a0bec4e102f9051e4d9893b09c202ec0a3817d831e073c8b08edd0351051e6338951053a13c4004817d01a2271c5468146853b02ec14e82b1893a0a8e29c81fc853b319c4e3806702fe051c0688f7c82fb0e6c81684f121de153c55640bb98ce05f444c403189a2134c14e9061134a0a8c49d8009022200c43c380bb01d100c629d807b006241ba151c4d309a20a7483089a502b6294422b82a315090a960bf8704854720a44b5429d88ae134c4b58e4100aa159c54282978292003214ac07b20b60ccc137428b89021224017427f8222061c25583110572136423386690c4a0d440888b1f05d231ec70e848b18ba06d462840eb8af63d7a040c3d907aa0ea42bd827f010225cc074803d06f20e4c0c1860f109902061d483d9022226ec04080ea84ff044415b890c84f7337466b83e917f5074e045801303a509e606c8ba084c329f41f48aca84b706d40744259829a0cc212ac95f12cd00c60188bb2848f00c47e54245806214ba11fc0310bb908d60188fd6845700c4379422980623612111c0310be108460188b52841700c43cc420980621152103c0311ed907f6018846283f300c46b841ed8062228a0f3c031118d075e0188e90834f00c432e419d8062399a0cdc03109dd065e018819c832700c44194175806241da0b7c0311e09057e0188fd0829700c42c5412f80623d8a094c0311cc9049e0188ee8822f00c40fc4113806205d202ec0310869012e0188570805f00c429040098012045c017805d06ce012c0a087b1217e0f5c89181130bca15b48374113809600bc3d8835f05a1012e02e804b093a09ac093404b822e00bc1b2805d06ce050485f83d7082e037c0258195001a044c0948a6d1ef604bc0d18aa1020a3202097cc1317e60fa46064129847a0d543cb87f5081a311461383b71a71044e08b802f00ba05041eb908480bb045c017836513da002402e83a100d6003406881950226078409483550f2e13d420683748253105c0d181851901044e089800d0ac2253c2868fc0801300bc0048b0d05f22f4a004c02f06be452c08b8008824f452c017846105f20e6c2138b0c822f00bc17681171eb62ef208bc7bb0e95)) (q (ReplayFast.packedGroup 6 0x8c40a84259862a021424d829d0542084412c8306862b0a8412e80e9053a08441f5430788860c1a00ec2d1003a0054197430985763f02183c32301550bfe2b0860285fb100c26383e484231a64108820485cf2ba41738a80842315fc06882fd073e147410842fd81a243b217ccbd901e630b2178cceb07d22ff2175c1431a5a06120f4c1870541015e02b867517de03e457341e39b76078a08cc2ed01d1041e0f48107081604620b5c3f507f205aa088c2eb02210b6616c811085db129408842e98956044216bc2d702210b7e16f811085c70b8c08842d587760442169c3b302210b1e2e98158858b0fdc00642c397ae410484d42c181b63b0a15dc16305730fec00640c788ae031a15bc2b9022105160a282a08227044c3d341d18d6213220a4c2dd07b903ae0a4812101a603aa018c03103a10a8601889b8853b00c44e0429780621ca2142c031150d0a0e0188a7684d700c45a842698062456212ec03117b50966018894e847700c44cc42398062407211bc0310bf908ce018915c83ef00c48ad41e980621dfa0f2c0311c8107860188712839700c43874185806225c20c0c03112b505f6018888482f700c4485416b806223da0b1c0310f15053601889c6829700c43ed414980621fc20a1c0311355049601889cc824300c44874119806225d2083c031135d03ae018894481cf00c44a040e5806238c472040c3806236c205ec03101863a8c4dc40b780621da2055c0311095029e26f8b4e814313e44d8407d80ea04ea033cf691abe028202ac009097e205a024c843045e21fa018c04900aa0e1403e8031015e01aa02ac05500ce050c76e883b04fa22348bb904f04ce146c0b185fe80ab01241c28031015d01260a1814d00ce3b7463380a7028603a429e8f0901c6081435f8055009202ac26f851b089a08dc5e984bf1d46052c19a87271b9e3e5a02ac20500aa1a543009018815714f40be8048814f050c03e806700aa1a5433d864b085a01ac41d8063014e003408780b70156039205bc0550d2634ec34a867b0292248c4b386d512d502ae6ff897912dd019e29e807d02861604307807d00ce02ac09291831f0601ac18d87308157019c055913680cf0784033807d208e02dc0358c08816f01f421680ab82d6050a033c07d00aa1a54300814301d21bdc03381190d0a05ac21640678dee015434a806702fe23bc055407d8286039c26f80bd039601946bb80b70e920d946c480eb00fa03a402a86950bd6041c11685b118223a0c1a38282820f1bdc426818303c902f629e81e10286053407384bf09be061405b80bd025e0dc205bc0eb01ce050c29e810702f6002405b90df029a00ec5db84bf0dc1041e03e80eb0dee03a408380550d2a180434281198a16157c1f38848820f0e1c2b286f70f1a2c644a140eb81ce01f40a1806302d606144a18f830f19039e0a1806702fe01f4486800d2146264c1fc825c80fb07842ae852b020e07a403e91370e7501f600681e90286060411e810701d2137c09081192296072c1b28d890012373c01c807d0606022404680eb061e104c00e80e71a5603c449441198232050a090c1430a7a3ecc0f481070286012426f81cb1b9e2c1c2ff817b0242060608381e11bce1a5430081430302093c0bf8b45009106060fb81070286034410280b7030107de0f481070286078482391370ede05ec1da80b68303159c0f0818083d3050c01880c7020e07846f380a70d3619c479c87870f0a40d43b54107828600c40fb81e9020e044406380a7046607846f386931a761a5433d84a1120a1b5448140a78176029a083c1e9028613840378f1515e607dc033817f0a56078401881850466041c5d880c6846707846f38567052e248a0f4c1e903ef050c00680bd09be07846f380e9025e07dc11985e110c108ce2958daa83ef003403180bd0772052441341e983c2379c34b80e9226e00340f48e0f101507a6006913703c2379c34b8e0f0bc2002c42d40eb83c2379c34a864b01d6173c6884121828613cc074853d047a09ac556835d024203646884143806207a43c18143001a015434b8031220a0fec0fb84470b0907de0f08ed9208d07a60f0803103d207dc6f386950c9608cc11c883b021e00344ce872f015d08e600581e8846701bc00541f7806226ea0f4c53d0282050e0068031015e0e140a183f7078105ee29e817b009105f6157835682f7137c00487d082d7002408cc4df029a23a205ec53d00120962018c03109b23244074405d957e00ba018c031121a14ac01884571dea2414222853e806300c402e81f70222015434a81e1030a115c1e08ebb0c9e1a12018c17d03ee138c018817b00f607a2018c0550d2a05f40188e1f02fe01e67728fae806305f463380550d2a138c018817f1f5e034465f839f20de0e0403c872c806305f42718da900ba319c0fb853d0406393c03c8073039e34cc119839b041e0cd408c83e306c23424018816a80bb05f40fb81e109c6159c441817f00ba02f470f82031c9e01e40e78233041e05f4271820300f2393c0e7807318ce34cc1cd804b0a7a0cd408c83e306c23c4205ec05d03c2159c441817f02fa319c0fb80bd03d3138c0bd81e9047105ee195832d067a42140af8be2817b138c60081cf21023ea40af80bd0f9101760be842d02f607842b3888302fe319c0fb811100aa1a5431c823b00ba) (ReplayFast.packedGroup 6 0xb4419f8d27062605ea00ec05f046e13cc633891708e200741e982f5083e38b405f8296810b01e425f80850d6611c2042cdb5059901e603c82bb09360a840748869029901e612c807880e702546ca405f824a01cc005805f028610b407380a70aba1aac31f818504723b5202fc073010a2d1402f408580e6017c2bf8211014e0a8404282bb01de02ac00682ff214102162bf8085017901ce07480730036017a039c0e702f6100c05381250aba15a4304805f0156060c1278239042201aa02fc073014e017c0738163029a157c055812b185102ce039814080bf017c092400b8272002a02fc17d01ce029c2ae805f001604e40bd840301b9029e053814d09ae159c26880e7030a02ac05b814302c602cc0be82391daa0a9415640b3829a135c00d80aa814f053426b80ab01ca01ca04dc27b05b229ea032c33b01d1015679d8171189101066b48325006302cc1b6401b82b6015400d804103aa056c02f80550a763b7403281eb04fa20ec018811b029e08d41314065907607540ad805f0062046c0a7801b01c609f4053829f0b4615fc5a4403183aa056c02f801b00aa14ec00680e3047220ec087827d0022032c067826711320a2c0f2803100ca02140944031854235fc52c82e101d60214018401b82b6026c02a853b04fa3b7441d81590036038407b80a79eaa080a00dc27d00aa14ec0ac883b02b6075402f809b18ce003405d8edd014e046c008801a80cb0534032820309c604ba032c2bb00ca058c06a812c825f084c0bd40a79ef6075402f808902a6029c07bc1eb0469029e0f2814d0abe0a7c2b6857f075a041c07b84110752058c0f485db0295026e0ad8055017607940ea805f1dba20ec08782bb02fe07bc392800d020e057a02ac055002a00440ad827d1dba08dc0ea805f029a071c15d8c67058e146c0a8814480ab056c13e8edd046e13cc0ea805f029a071c41d810f001a0154118809b058e105c083851b07de05ec00482af102e06343d6409b8472038c04d405582b608dc27981d500be015411c80e30462026a02acedd03de00340ad827d046e05340e781c71076043c39282c7020e066428d83ef00aa05ea04dc1c907be2eba020c0731dba07bc0e78041107614ec11c80e301360664225823f025e07241ef8bad020e003204dc17f008206440f2823904660c22039c07303ca08cc0a682a100820aec0ea8163039605f4092868f0b0a19fc6c6863b2156026c11c80e705863f047d08143031600ac14182b509c60d940b683248137010415d818501360ddc006841320e6410419b409b879e0afa039c04d00820aec0a6823301ce01cc34286a50d6e19e40208163024a30a436a817f16020a72039c0e70082058c11c8125013609c413781c7039a0614039823b0582050a039c3790186053402082bb00e6190434183910712452c34881a3053901ce061810f0082058c63384e10b961824455824f00ca05fc039832b014e025c187409b824a05f402082390186039c633827705120a1c0c48291047601ce1df84e1115e0c940398303013600341a3843b0752244c0c24189824a184c30886011a76093c125817f0a0a15dc58082368303300c69283e91a31045656a83e915b901ee26a888080df18648c5404d88ae0e14057400b8082002c0be804d01ce045402f404d809a04ac02f404d8082017c026828500f601ba026c04100f601320afc5610ad224f419b404d801a01bc026807787f205ea037cda90b020024788806f18ce107c2398da902be0a0403b817318a9013600685610432003409a810f029a05ec026888880df01e4037813903020492037c12f00dd0606006817b054205342ae805f07f20c1426e81891ffe363412481c70a22381209cc56d008202f208ac00d07ee158405b80dd80da03a203dc12f00d501e6020806a80df01040a0405f815601060a682bd0542134c0208277001a017c0378185024a01e4411817a80830034026826f00be01040068115021e319c15e82a1038e053422287b703021a043288d4502f501361be81848083017c63382bd054201ec09c8e9f188203743d4801f009a053402082b702f5010602f807b0272319c74f82bd01ba1ea400f804d054209d40e38229046e01041c640dd81ba006a09ccc41026a034409c41818c5a05ea09cc2bd02530a84006825d050605ec07383f91ba901ee28e812918ce09d40e7807b00ea35043d4407b8272160c6b2405f801a0af4150814d088a01ec135816b00be05ec182910704e901ee02f81a70b02078403d405f82860af4150805f030204942ae83f52241060602f83f5021e04940c0814c80bf017c0ef817b057a0a840d380090b023b7442b90c083bf04940bd80e707ea0f0c0ef4181860a3ab483a818080f701ec82d84e304e620447d490630ff50af6006814d0abe018c05b817b060a0fe43558651024a41d40c2429585e2338203cc06301d207a414a80790c250a56074806303d201ec271817d1db6034412786050cce0a5415e822d1cee387a15ec06305420784147827704e204540a6826f1f6a073442a818c852b073c3d98d9f04dd084e15d8561060a354417540eb81ce072410980d9052a10b407382a10b02069c12e817b01d60af42ae8396852b06341508c67107609f414a806a8427039c0e48163046607941094295821e003414a8030846315fc307825882a3)))) (q (q (q (ReplayFast.packedGroup 6 0x3940bd8189014603fc0a8841c82f7062407f817b033a0b420bdcba702f6028c5a683a3174a0bd43df418981ca2ea461e81848303039443c8b5c8163002c07280a301fe02c40a8c1a11eb102c6058812f02f610b40c48ba7081e06045c3815101d202fc4ce418183022ea20c4c0e5175201cc4d38241030b2e1c0c0c17d01d105ee0728ba9014603a40be8b8702a205ec5ae816510cd05ee4b0849f02f625620bec1b7038206f45bd8a651b4e2dc20bdc255001505b60d2897282d7104c20589ac8163002c85f80a3801602c45d48535173e0294532804f001605ac5c380b1175214d45cf80a514ca3da4001821516f6005401a8b711cc6028a0b5c00b01ca2e7c0588ba90a6a02945328de1002a30f416440b181622e1c5cf82df21f62992058c0b116e22e7c16f833914c90546072815108963f0c11e4161837203a20a8c0e5047a30f47e1851b02e904be0978151125e05840b1c4d3127504be0978151125e058600580e5126a03a4022803f02b235b411e881b156a060c19c8c5e82b3385c005412f80b603940058151125e14e40748159030e115c2bd886102c200fc7ee812f09522a741d4881b01de1c1c08b843911a224c428341618016257c49c815b8442198469d86790daa24ea0acc00b09323d64174405b80b61d820a9c05b0eb505460728151084210b443081651d4241c432f8619231603a40728d6d1276134c0574151876e246a0a6c0e510cd052e2db8432828b306c54781b51845050e09c8caf037e06f455581419bee1b2a09cc1b3036206bc56f8df71995040e082810316b90446263802b022104ce7d5800a825f002c07f8adf0aa22b6a096c187014104ae07281a880cf019c0ca4101814200ac68840ff81fe30b2076c4c701da24ba07fc12b02022b0407f8f6f171e03147058d691ef60a54006412b801603940808ac1185a041407f8f6f19d22e3c1eb80c51c5e167c821812b1c76334c6348b35023a37e465c81bb0d4104ae0808ac101c630b407f8b8e820330b40958ce901f604045ec86a3171d04ae005812b0b460f5c09682f9171e3e5474780e2825b002c072812b07ae04b42d18c2d0d463dec5c78133027a05942c4412d801604a41ec812b9ec2013c0288b8f0022022407882f882532a9c005412582ca2a3a091c0e7135a0db420b88511a421f1c006412185da270a08cc0e5007e0254563410781ca26b40b2888681eb043c6ff800c81d703940ca83550b6208f463040e785aa03b44ae405b81d2002c07282b910c2041c497857b01c608144a1815d0aba016c49a80eb01ce406c077881a80b7002c07289430af6011402d803f01e9041e072891b10c210840b0810705a6038c1ee820516bd041e08381190cae246c6d789428233039430082051ada093c0c380ae820f039443081610526184c30a85b301ca21840b084210c02246c083800b01c612dc1028b63049e17bc77b4107843e24d207bc0e51ad903d62fd80ef1ada08f4530405b81ca218406388d11036060c02d40a781ca081405340eb830e08147e040e7a1ca409a072c15b00150376015822481ab14c42998966819f002c3198f6f0aa22b7c07c8bec819731fc54e82df18f103060d3836c805b0304061802d01960b7c08a8a7e819734141f48bfe805b00b416b82608187030c01682d715a1030e56e82df1a15030617388b305b2060205fc18708a5029e6c88a6a812b002c24c80950ada014a04ac00b0932025405380bf0156127c059846d0a3615641d4847509e610b40bf80bd155a089c433897312d63abc0b284e9054502f60058539017900a606c83c9005102fe00584991ac6029c216809507ba009c059800b093214dc6b183a9030e02f44b9891b0aba03642d78459202102f605e886101b2083442e40bd82ca114c4a180bb841a3b4a059c93512c221ec41489ba814f002c04a8499016602ac29b8d630aaa0f5c2b682e9016e311c4b0887b137614cc05340b79f8a002a059c00b093204641eb8a448157002c4e1887f12ce103c2998539014f056413b862b1b31025604a80a70859025604a892f014f002c24c853900a615642b683d705d204644ce8955134102560058959093226b42ae90a708a6134422d817f0366060c4ce8001107212bc3c0858c810f26b41db840b188902160058d9d06da348404e885a80ef002c24e836c80bf3d8416d401b9ebe002e005801b009a017a005c00d03ee002c03b800b030a02142098124810b15843528d8f029a048c0bd400b8016006c02f84df001223a402f801b09be002431080871e220304195833d061d006e00d80b280f3208c006401da11e34dc13a401b803a14ec00d80f4803b01e400e8231010a138414e8237012a359c02f814d08920024061823306f61264179847b014e19ba04ac01d00be01e41188085046e13cc004829d06f6025400640a780be0dfc14c8684812b030c04a408589c20ac200ec05f010a007424c80a70afe0f4c8768f3d06fe113c0e840a7853a007403c805f010a126411b84f3001209a41bd80b708e21134053401d846e13cc00e805f010a002413482ef05e602ec7ad80ab053902ee79e8e531d6d02de14e8db500be0214004826901570dec053c00d012b05341858107082e05ac68e898d060a048200ec08500f2017c11b84f31a2e0a740a6844900120dec6bd847b1a3e19cc32d801d1b6a) (ReplayFast.packedGroup 6 0xe646b48127033600bc7108093012e0034356849500590096011803b07ba03a400180231ec200ec01240a5804601a616682ab0552073201dc023000601a401c9067059a000c03480390b0e00ec11e81590d1100ee07f802300d2040c001803903623d8417280cb01d2060c01d80c500560292062cacd037e3432052c741107a03bc47e40698046000c0348e970362419c4e5843880d30674052806903e502960d8843920ce3882025cacd1956012c0da8233198d01a61a5819a80bf29cc0528bea80972b343bb8caa807704bc4a140378046000c07f81b30086017a012c03f01da2b6a011c0e90046000c01d80250012012c5398037151d012e07f80c51c763dec70581a1012e29fc0068115040e0c3201bc19301f62b6a019cf5b05a1009601d80030046009407f8dc11bee168c0d0808d006639dc0ca817303fe15b40e48174806700dc07f8003034200ec351819304ce168c09980331bee012c0c9874a809704dc13681fb00d500ee00185d9006e000c011804b1556009455a81af153a00ec73b87071fda1c340ca8feb0f5205a40b98acd023a04c4558806914ad012e01b80030046009402581430462357457082e5025a2a72025caab004a04e41728a9c806f000c07f80370066432402580e320ce161c12888ba8097000c01b8dc1011a068c0ba80030326432401981ab20f100de0018023006e064c56d80ff04ae29cc07d8a8e806f009401b80e5039e086c6b98a9d03560494765823701fe050c56f8d73153a2b34180845d0086012a092c797024a07ba025c0ef009635ec0f48507207623ea072c21b0b0e06b204ac0e5012902f607280bc8167039405940ab81ca02aa03dc0e50b110116072807a80170114005418f81ca063a024c0e500910206040800a80a7014c005421d843a002a0f1c1e3001507c60f8800a84870fcc005416782ce002a120c2a7001508fe07285b0847b1b74005423b81ca16420d0c0e5034108e607282ca846f0394722423581ca224a119c0e51aad08c60728c3c845303946fc417782ee002a112cc39001508866e5800a843f03946ac421591e6002a109c29b00150016002800a84230394453420d81ca1cd20fbc49d001507d66ef800a83e71b1c00541ef81ca1e3a0f5c0e51f0d07a60728bc283cb17e400541e19eb2002a0efc92100150746072858e839f257c00541cda1de002a0e5d061001507266d6800a838f358c00541bd87b2002a0dccd61001506de2a9800a8367153400541b18af6002a0d4c549001506962a3800a834714e4005419d8a6e002a0c9c3d7001506460728738831b03943d1418b81ca21820c4c0e510b5061607287368303039443d417d81ca21d20bdc0e5048105c6072888082c3039443f41518962002a0a1c4b500150506072823c822f12dc00541038aa2002a07ec5590015033e2ab800a819303943fb40a981ca21da051c0e5110d01d6072887c8087153c005403987aa002a01bc00b004a03fc6b98a9d156a06f456f8547096a0544123800b096a3c240fd80370b0e419c2324025801612dc24e8025008605c46ed8da709c22b7c318803880870394005804315be2a740de8ab5043608f47228d0f0b922bf2021cdc101163e542c380c91809009600584b7004a050c6298c7f153a06dc0a040258016039424e84b7004a08f45db8f9500e900960058025093a12dc02185d900eb2b7c55581b71569010e6fb80a2804b03f400540238016000c021802500ea008c07480a9019e028c34580fd893a038a051c00b03e603f405182e481fb002c24e8cf6819f050c62981b918fd02a6072823d0047008c03a8c8d004a05846654075804603fc03a825717a203e46114075801603fc0018043004a02a429c82570602123c0c9800b00060f5c2cf8043019e01d45e080f9181d02a6005821b035a161c051c3d7060101d60df80e880732f9474340258016008c07f8551096a00e4012825700ea039461e821b035a007c1684075999203f45e84025801603fc2a880248073008c00180e90362002c25b80a301fe154401c80748147039411e819518bd00e600580ff096e15342a880430072045c3458da903ea2ccc126407585ca00e663e8105181d008e12d8003004600e4005849d1ae60f5c0124039804603a40dd8c53001603fc1eb804304ae29b2012ccad020a306a011c023007203a400580ff038206ec63f8c530a8e12d401281ac8073161c0014023800603a411681c1001603fc0218023060232bc2a48d731bb613845f28fbf004b02640ba4023801612dc17240038016028c03a84b500063e3c5d1400382062e1c0be818114ca000c0b8825b16f5000e00580a300ea12dc0be818114ca040c5c380a9060605ec0ea80ff0a6a06640118039173e000c88980250b3a165457c81b501fa2dec12b8b4c8303028c17b8074820705f40818e3d14c9040e0058075020614d20becb7102fa03a45c3800b01ca028c03a84b5096e3e1c0c380a1175505f6074800b045a2dc40bd80a300ea12d40dd81af14ca2dec78485a303f505ee072800b014601d425b823d170e0b2c0ca914316e105460728187059501d60728075175208f40c240b181ca364203ac0e50016028c0a8895f031202c45d480ff01d205f45c38b5d1bf210745d389ad084a2e942a7818101de04ec0258075048505460728ba901d205f45c38df90016)) (q (ReplayFast.packedGroup 6 0x34422896b182e0fd4209822f1f9d01fe0f180e903ee00240c9880700fe20f44ce8789119101fe0748501032a201c24f85d1046a320c4e283b70d4d01f61d080d1001a0fe47e04075893e0772025c3b1104d0006025800080e707c4000407182ce0002037c1b3000101ae0d4800080d3069400040678206000202cc2530001010e021800080a700fc2638ace8093062c01a914080772b8c0e08ccc806b062c018c059103500be0c5881b00b20a4a013c5ef0786246a00ec03f14ce298426380f6802b45dc00040058002038c0d081d5040a001400a814100b203a400e81950a022daa00ec1d5043a00fc5308f69009e014419c81d303b50056002820501c601640ea814101622d5a008c2ad0299001607482050306093c303863f031605347a281848003000400281bd042a004425e81a3091611fc105802e8023001400081bd0362068c10981fc800b000400281930061001601381a3000a147c0f3809700a5001600280150022068c00083dd01d200fc544820d030e044c54d4005800a112c013801d009100c600a80a6804f001485780050916004401880150075007604b80150292000200ac015002200140138035003a0dcc3dc401d81fe00740a78157001a35a404d40538346066a00ec01d091e01260d181e6803b068c00e4035804e0054008800504be122c018c11901d1009e0028143004e3dec00880311301009e0008193002a068c0338262803b020c0f34015800a000400a814300a60a243dc90af03560a1c2b68193004e0074136806b1e76063c11b8cf6803b0014000801505121ee4857819320a635040cb4015800a00540cb90af02aa1ee200acf21000a000428f820b03560f741cc8f9d00fa01aa008c0111fba00040c985408023000400e8011000100160d1803508ae00147f6880e800b012400a8001032600d41798af10f4a03e407980690a8217640024069978e2b1a024cf7b00920054000819300cf1c6409a4049802a00ee000801d8326029a00ac00107ba00d422b801d097a1e447ee8014803b00041ee8373006a115c0d183a9021612f411380530ada073413284271e1204ac038801c806b01a4024803b006a00040c9842d0156264c08b800103260ea40338943139202f4853817f09aa0e92033c067031605c427483fc80cf068c00083a902ca02ea024c03b006a01242798c17134a35a458f8ce71b12414400640498002064c08b848d00a605fc771403b92b225cc4b3814d02ca00ec274896a8077035400083a90565008e01180e8806b267401a8001032602ca01ac03b12ca01d44d6816501d200fc01a8067009100ee037818d029a05f401f840f1ca200ea037c417188e0122033c16b0019012661881650faa00fc01dcfdf158900d654489a700a100b6016800c806709c4006810f0ca900c604a80e8804705947b88453005219040dd806e802b00040c980119ed23d84028804f05f602240468011002a03fc08d811f00760c3c193400581622d62000c00500ce0002010c04901d10006000819d038e050c04e80ce800f169c78f8db5176e00d401180208003001407f8007034604a407e8001022e06542798031069601cc3cb8c1718dd00c60d180fd022e12640948007006200cc0068ed901aa01542ae842d131a161471980a11b1a0f2a02ac41302d9001e03f8097034603f40028117000e0154104826480ff068c002800702e90016094800480e710ac2118c3080ab01cc02a82290462225202ac0a50346033c2b680fd025201fc02a40a5834603f40948f0902860012039c1a3019e03f42b6807309163c22039c20103fe086c7b940318196029400389c3014a04a408b8499017203a44dd89ad12e6061c1d58943001201cc10b803103b1029605280b982520002052c12901cd02760d8800480ff045c002407381fe0db4033c2ef019500c62148000803f241448684e91205001e0a181c6800b0014000800706da3da46b48b3111be0b4c47a4007800a3da46b48752800b001458f807f01fd00160ce80cf0ada01fc00f400180020014003401f806203fa003c19d019e15b40e3814302ee03a4003848b162d001e65d8f6900ce31ac10191430471001600081c7028606740678231043e03fc03f80b91abe3da411d4001800e33bc4d38073014a05ec67980e9000232c400280a301d6338c26289c8800b001c67789a700e605ec0528cf3000a03a40008cb101fe28e407280eb19c6305c26280cd034633c4067801f0ada0c94482401f813a077408b80a0800332ec7848001003e2c5c5818479006a05cc6788117033103ae1a3813e81cb001c67780a519e60584047c4e902e100164d38073011e39a471b81570009007e58b85a71605001e27980cd19e210247c781a3019e15b407282cf05a2001c08b801f0e0e2bac095898901d5039666d8ce3067e03fc192831311ea237c207890c800f336c7c78ce3059e0b4408b82ef05ee1c1c07f8ac31232001a066c4990197068c07e40a580e613ea03fc0a500fe0b8c55e40a599b60b64561404b80960ce4395822080bf025c08d404b8ada06cc7ec403b8efa02743a74037836e06840dc402590a226b2011c08d2275000e0118003004a00ec052803701fe06840db8f6109160e6c28c8097019a08c46d480e90f3a012c0a280fb00bd03163a3806a807703fc011802500063d840d080a50206) (ReplayFast.packedGroup 6 0xc31e40158006068c00b81e101d2001410281b10022157406c818b0282206c0e5801509a22344011c06d07f2003200bc0030022157400280d9031610b409e8165002e460c02440178006001406c818b027a05940088017018e24d200bc00301d210b42ae818b030e005c357827704e20034087840d02bd005e00181628023000c01e8005800600140c58011036205341bc83b10346078407480170192060c1c98741005606247518180802f000c07480050022068c0f0818b029a0ec41bc801702b2060200bc0030316061c01583928023000c002818b004603a400b8181030e004200bc003000a062c01183c3085a003c0128017008a0624031818501ae0532012c003000a062c01183c3085a08440074023815200160018005085a009401180170aba00dc2cb8027005e208201bc005004a008c00b89590006134421683b10a6612341e4817f0d6e00dc7d88a48806f068c1638c17208900be001842d008e165c0bf8f8512a5009e0748183008d0016074802503460784263803f005a00bc00281410362068c0f08015004d001600180050e6100567ee8ea3002a065454b4027a26e009a017c003004a068c0f084c7007e06c407781cb0c1e1344007840311aa23f47ee82e900562b4a016c40502ba00a2013c2c5001d00960018023125e06c40d181e1036e0ea4074803f004a000c49d80e9036203bc05785a505d22bfa012c00301d2068c01a881b0306093c30286070c02177c2da861303860424147819f105d008e00b802302ca005c1e189330019008e0018165084210b401380230c96246c76980f51d61008e0018421085a195c818842e803f000c076842d007e00a4086814b00b616d41a88db30c2e00bc7d488d080330ba406e40178006250c0518017036225cc1bc83b1034607840db80e9007e020407780e9109a08fc0c1824f0726181401585df1376071426f80b70241005e4b98003085a0ec401189ac801f4124284850b1e4d002602d8003802e000c01d800f0392006410782c9012e1252001c03b0006003c0ce81e5039200240b7862706da00940468dfb003d009601d800f0392006416e401f8076003c0e480190006083c6b48e2100590066007819d1e42002402e400f8032003c03581fc8033000c0c9803b006d005e004839e801f0e6c004c03b000614740db8193001e02d40078009000614740f28417007606dc0c983811ad2066c02f802c801f002400680030a3a079420b803b036e0e640c981a701823abc3df802500aa0102004c03b000614740db81931ed20e6409d82dd0076000c28e81b703260234028400380ce0e84033839b06fe000c01d81c903ee0bdc16880970462042c0048e771d0e0192004c73f0026019c1cd837f0076000c0e482d1012e042c1778061001235ec17b8381001e038402b8091003d003e04680930f523d42001c0670742000c0338e9703f20e04034819b012e03c4118803b0482122c021868b00c9000e0338e97091607e41c080690336025c07884cb04ee088c01c800d007635a400780431b52005c0d384d101a2037c2c18123000603142f38d83007e043c07081470a0e23d200bc0670741003e0348019001e005c0f6404380ce0eba020c0c305c100e601d8039088100ee01d80090ada06c4020403b80de06c4021807501d201cc01d822d045208c4781841d00ee00342098071030202a40c383b71902021471e830080ef06c4021890d137626b4051821707fe05941db8a17228100ee03980e900ea06c4021803b121a26ec4d680a3042e061c0b283b7142e01f201dc0730076168c0748075036215740388181015206240c383b7081e13641ff85db030a086409d4073829a01c44b9403b80ee00340d880430076041c043403b80ee003407481b10086104c03880a9076e00ec03940778362105a039c06f00860edc2078d2880e301c403a89611dea01ca03ac06f036215b402181f71fb201dc16d40738362157462387891e862672038c0e90362157422b818700e63bd403888f502ca0edc3fc83f5001901ce02188df09b201f2038c04300f90136068838b074203da00dc2f71531002e23b807109d2002c074827700de126423b855d02e2006c08b80a109b62114026893b0f2a03bc00f404d801613a40378009090a25ac03c8904803705c40378067093211dc00d803f08ae01341c280af12d60ebc0a0884505aa08bc121404d82e209dc49d80d9009a211456c8ff8809b019c03784770c1e006a005c07301d2002c176804d011e01d404180d1040a00fc06c8089126a16942548edb1035020e23b80e905da17340418587059e0264118877a81133f745694083807e29a203ac0730016013417280e905da13a423b810104f224ea039c0e900160bb402684e91276036401f84c700ea05fc19c824f00e629a430382450c7e0bf4482407581d200fc17684770b9a2a8c0c18f851089002e005804d08ee33ea005c0750016023c026842d08ee305c0b283c300fe0f242b98eea80ff05941e1809f1f3d01d602680e9011e13a423b80a11276068c0f0818701b2305c7d781650786184c32b8f9f0ae63662026c0e909d211dc2ae81e3009a07dc00480a1182e01d4482404d89d2013403f80e905da078c23b896b0142305c0c3840f1ca2321203fc4770e0e0b32026c04d011e157403f847701d23a5c1d481e309d2))) (q (q (ReplayFast.packedGroup 5 0xc4974027800610b2012c027000608aa011c00303150076001893a802b000c49c400b8006206a003c0030016054c00480e9000e1e0a005c0270006002c002806701d211041a8805b000a126401581790c46004e01f81108017000c21680e90006016c0018205003100260c0800901d2002c0028003004e062c24c8143005611a40eb8184801700040b04009800606040c5818901d203640694001804a00240c080030012062c074800d0002002c03181890e8200140338fdd00a5002e009801d000600240c580db000a019c006847701c6008c00a800b0145008e00181d0803b000c074800500ce0034004818b08ee01ec0718191007e131c0058a6709fa2eba004c00900270004012801b002626ea00dc02701dd004e77a801321c2005e00189348027441434286a513661adc65e400980060024000800d02b203b2004c00102b2000c074800d007e11dc00b800b0036038c00482050025006e006800500ce3f7477e8ae6802f000c216800d007e26b40b280291285001e2638006802b13cc5d74013800a019c058873316bd001e01f802c800300044268025000203a411f81830006001424c803d1376093c0068605007e3362000c0e90046002c23b801500260014006849900ce0004263801680030014033800d08ee08bc000804b007e001a009c0150046009423b8013047203640028141032a140412781f50c02006c309810505250056018802300160364001800500ce12640a0800d08ee00d40bf84c7007e0054000801d15ce22a42c38968806b000c0028067093205040068477098e00fc00a8001003a2a7c2c38bb71e3e1b22018c0250301008e0748023004e000c0c5800b004a11dc7518195102a050401888e4804700bc01180031031008e001818b0aba008c40d402f80062342012c003004a00d480d8003004a00bc0ad80e8806b009c01281d7001100be01280031285009606c8024804f01bc002402581d200bc24f81871f5e110c01383b112e614c4012402f830e1062013c49f030e3ebc2218f57049e181c31f8ff312e60096337800b08f5005e01f8015802a07ac87d8ae6802b333c27e8242802712f4002401182860012006c1170009001e2798ae68003000400185d88003001c00180e9006a001403380d900b200040ca8501077900060028067022e0002003c005001a0bdc001803501d200140338007009e014400984c70116005400880d916e500460d78010802b0014033828d10bd004603380d903de2df40a881ac801b03a40028067015a30dc5ad804d186900160018011000a036406882051236005449d8edb11a2005c582855d0d4a363c439800c802f) (ReplayFast.packedGroup 3 0x22001c003004e008c01481651da609dc019400b8002270a003c00d000b002c003800502a2019c24c80e9000200fc00a84c7044a056401081410485002e003800502a200044d08007000a0544074800102c2005406c8165003d001e4c9800b01b2001c009800b001200645bf80168033006c47e83110e823bd46ea4017800a03a4033800b0a0206540a084c718c1004e162800a800f03a40058007000a126401581790c46019c00b802702660d440094017800a126400c8efb0ba1002e00b80e9003a00140338007026603a424c8009007e12a4005802504fe006c017401d800a126401388690039000e00185ee8053)) (q (ReplayFast.packedGroup 1 0x400a800112ce0014003800300020ec406c81df1dea003c201890280070004005802712ce000c00480071336000c01380bf0fad0026003840f00fe) (ReplayFast.packedGroup 0 0x50022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25918 : (runProg 6 (evenMask 217) (s25918,get4 s25918 0) p25918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h56 h64 h76 h80 h84 h90 h91 h93 h94 h98 h99 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5259 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1127 u94 94),Z6154,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u62 Z2364 62),(R Z7375 u98 98),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3564⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1582 93),Z6777,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2643,Z7561,Z2643,Z2643⟩,Z3808⟩,⟨⟨(R u12 Z559 12),(R Z5742 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1870 u98 98),(R Z6893 u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u57 Z2939 57),Z7792,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u26 Z873 26),(R Z5823 u109 109),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u121 Z2119 121),Z7112,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3315 u120 120) u127 127),(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5278 u107 107),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1167 71),Z6386,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2454,(R Z7435 u80 80),Z2454,Z2454⟩,Z3635⟩,⟨⟨(R u7 Z336 7),(R (R Z5672 u107 107) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6803,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2674,(R Z7596 u28 28),Z2674,Z2674⟩,Z3866⟩,⟨⟨Z654,(R Z5761 u109 109),Z654,Z654⟩,⟨Z1960,(R Z6940 u80 80),Z1960,Z1960⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z7843,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,(R Z4914 u84 84)⟩,⟨⟨(R Z938 u27 27),(R (R Z5844 u56 56) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z7150 u98 98),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,Z3380,(R (R Z5119 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5302 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6622 u98 98),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7479 u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3715⟩,⟨⟨Z387,(R (R Z5705 u56 56) u120 120),Z387,Z387⟩,⟨Z1734,(R Z6843 u28 28),Z1734,Z1734⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7696 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R Z5786 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2012 71),Z7024,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5001 u127 127)⟩,⟨⟨Z989,(R (R Z5866 u56 56) u120 120),Z989,Z989⟩,⟨Z2254,Z7210,Z2254,Z2254⟩,Z3449,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5614 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z6737,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2582 u58 58),Z7518,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3775⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5723 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1835,Z6877,Z1835,Z1835⟩,⟨(R u126 Z2816 126),(R Z7754 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4504 u56 56) u120 120)⟩,⟨⟨Z774,(R (R (R Z5804 u56 56) u107 107) u120 120),Z774,Z774⟩,⟨Z2058,(R Z7079 u80 80),Z2058,Z2058⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R Z1098 u30 30),Z6014,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7263,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3515,(R (R Z5182 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5264 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1135 7),Z6218,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2401,(R Z7400 u80 80),Z2401,Z2401⟩,Z3570⟩,⟨⟨(R u71 Z320 71),(R Z5652 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z6783 u28 28) u80 80),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2648,(R Z7568 u28 28),Z2648,Z2648⟩,Z3824⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5749 u117 117) u127 127),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1894,Z6898,Z1894,Z1894⟩,⟨(R u57 Z2943 57),(R Z7808 u98 98),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),(R (R Z5827 u109 109) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2149,(R Z7128 u28 28),Z2149,Z2149⟩,Z3326,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5283 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),(R Z6418 u98 98),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2465,(R (R Z7444 u28 28) u80 80),Z2465,Z2465⟩,Z3663⟩,⟨⟨(R u7 Z340 7),(R (R Z5679 u107 107) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6808 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2681,Z7603,Z2681,Z2681⟩,Z3875⟩,⟨⟨(R Z675 u30 30),(R Z5766 u109 109),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1974 u110 110),(R Z6972 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3018,Z7849,Z3018,Z3018⟩,(R Z4919 u84 84)⟩,⟨⟨(R u91 Z954 91),(R (R Z5849 u117 117) u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2242,Z7165,Z2242,Z2242⟩,Z3388,(R (R Z5139 u84 84) u107 107)⟩⟩,⟨⟨⟨Z164,(R (R Z5309 u117 117) u127 127),Z164,Z164⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6690,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),(R Z7487 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R u65 Z422 65),Z5710,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z6847 u28 28),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨Z2741,Z7723,Z2741,Z2741⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z720 7),(R (R Z5790 u107 107) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2019 71),Z7042,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3107,Z5006⟩,⟨⟨(R Z1044 u29 29),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u12 Z2258 12),(R Z7217 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3456,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩⟩,⟨⟨⟨Z268,(R (R Z5624 u107 107) u127 127),Z268,Z268⟩,⟨(R u91 Z1427 91),Z6746,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2590,(R Z7526 u28 28),Z2590,Z2590⟩,Z3782⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5728 u109 109) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1841 u35 35),Z6881,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨Z2836,(R Z7759 u28 28),Z2836,Z2836⟩,Z4548⟩,⟨⟨Z811,(R (R Z5810 u107 107) u127 127),Z811,Z811⟩,⟨Z2071,Z7083,Z2071,Z2071⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z5023 u107 107)⟩,⟨⟨Z1105,Z6050,Z1105,Z1105⟩,⟨Z2310,Z7278,Z2310,Z2310⟩,Z3527,(R (R Z5188 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5268 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1145 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2409,(R Z7407 u80 80),Z2409,Z2409⟩,Z3614⟩,⟨⟨(R u71 Z325 71),Z5657,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6789 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2656 99),Z7586,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3854⟩,⟨⟨(R Z620 u29 29),(R (R Z5753 u107 107) u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1924,Z6908,Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z7813 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨Z909,(R (R Z5833 u109 109) u117 117),Z909,Z909⟩,⟨(R Z2159 u58 58),(R Z7133 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3351,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1203,(R Z6502 u98 98),Z1203,Z1203⟩,⟨(R Z2478 u64 64),(R (R Z7450 u28 28) u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3691⟩,⟨⟨(R u7 Z344 7),(R (R Z5690 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1715,Z6824,Z1715,Z1715⟩,⟨Z2694,(R Z7648 u28 28),Z2694,Z2694⟩,Z3879⟩,⟨⟨Z683,Z5772,Z683,Z683⟩,⟨(R u7 Z1981 7),(R (R Z6993 u28 28) u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3029 57),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z973,(R (R Z5854 u56 56) u120 120),Z973,Z973⟩,⟨(R u12 Z2246 12),(R Z7188 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3433,(R (R Z5144 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5588,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u91 Z1372 91),Z6713,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2547 121),(R Z7493 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨Z440,(R (R Z5714 u56 56) u120 120),Z440,Z440⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z6860 u98 98),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨Z2772,Z7732,Z2772,Z2772⟩,Z4231⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2030,Z7051,Z2030,Z2030⟩,Z3117,Z5010⟩,⟨⟨(R u93 Z1060 93),Z5958,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u12 Z2262 12),Z7243,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3498,(R (R (R Z5168 u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨Z288,(R Z5630 u109 109),Z288,Z288⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6753,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2610 u98 98),Z7534,(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3789⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5732,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u99 Z1851 99),Z6885,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2851,(R Z7764 u28 28),Z2851,Z2851⟩,(R (R (R Z4611 u56 56) u107 107) u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2080 u120 120),Z7090,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z5030 u109 109)⟩,⟨⟨Z1112,Z6102,Z1112,Z1112⟩,⟨Z2320,Z7291,Z2320,Z2320⟩,Z3534,(R (R Z5192 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5273 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1158 71),(R Z6338 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z7413 u28 28) u80 80),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3619⟩,⟨⟨(R u71 Z332 71),Z5665,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1650,Z6795,Z1650,Z1650⟩,⟨Z2666,(R Z7592 u28 28),Z2666,Z2666⟩,Z3861⟩,⟨⟨(R u93 Z637 93),(R (R Z5757 u107 107) u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1929,(R Z6922 u28 28),Z1929,Z1929⟩,⟨(R u121 Z2952 121),Z7835,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4910 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5837 u109 109) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2166,Z7140,Z2166,Z2166⟩,Z3372,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5295 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1210,(R Z6555 u28 28),Z1210,Z1210⟩,⟨(R Z2501 u110 110),(R Z7459 u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3708⟩,⟨⟨(R u71 Z366 71),(R (R Z5695 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1724,Z6837,Z1724,Z1724⟩,⟨(R Z2713 u120 120),(R Z7692 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3883⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5780 u56 56) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u7 Z1993 7),Z7003,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u91 Z3048 91) 121),(R Z4990 u127 127)⟩,⟨⟨Z980,(R (R Z5860 u56 56) u120 120),Z980,Z980⟩,⟨Z2250,(R Z7200 u80 80),Z2250,Z2250⟩,Z3441,(R (R Z5149 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5604 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1376 91),Z6731,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2572,(R Z7502 u28 28),Z2572,Z2572⟩,Z3760⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z5718 u107 107),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1831,Z6872,Z1831,Z1831⟩,⟨(R u62 Z2789 62),(R (R Z7743 u28 28) u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2054 u56 56),(R (R Z7072 u28 28) u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3121,Z5014⟩,⟨⟨Z1079,Z5986,Z1079,Z1079⟩,⟨Z2285,(R Z7252 u28 28),Z2285,Z2285⟩,Z3505,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z292,(R Z5637 u127 127),Z292,Z292⟩,⟨(R (R Z1574 u27 27) u29 29),Z6763,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2620,(R Z7541 u98 98),Z2620,Z2620⟩,Z3801⟩,⟨⟨(R u12 Z551 12),(R Z5737 u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1861,Z6889,Z1861,Z1861⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7772 u98 98),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4627 u109 109)⟩,⟨⟨(R u65 Z853 65),(R (R Z5819 u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2086 57),Z7098,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3234 u64 64),Z5036⟩,⟨⟨Z1121,Z6126,Z1121,Z1121⟩,⟨(R u62 Z2356 62),Z7337,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3548,(R Z5249 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5260 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1128 u94 94),Z6162,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u62 Z2365 62),Z7390,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3566⟩,⟨⟨(R u7 Z315 7),(R (R Z5649 u117 117) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1584 91),(R Z6779 u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u99 Z2645 99),Z7562,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3809⟩,⟨⟨(R u12 Z561 12),(R (R Z5744 u56 56) u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1871,Z6895,Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7794,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u26 Z875 26),(R (R Z5824 u109 109) u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z7118 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3318,(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5279 u107 107),Z35,Z35⟩,⟨(R u71 Z1169 71),Z6394,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2459,(R Z7439 u80 80),Z2459,Z2459⟩,Z3653⟩,⟨⟨(R u7 Z337 7),(R Z5673 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1659,Z6804,Z1659,Z1659⟩,⟨Z2675,Z7600,Z2675,Z2675⟩,Z3868⟩,⟨⟨Z657,(R Z5762 u109 109),Z657,Z657⟩,⟨Z1966,Z6953,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7844,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4915 u84 84)⟩,⟨⟨Z940,(R Z5846 u127 127),Z940,Z940⟩,⟨Z2196,Z7158,Z2196,Z2196⟩,Z3382,(R Z5121 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5304 u56 56) u120 120),Z141,Z141⟩,⟨(R (R Z1234 u84 84) u120 120),Z6674,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2509 57),(R Z7481 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1735,(R Z6844 u28 28),Z1735,Z1735⟩,⟨Z2722,Z7701,Z2722,Z2722⟩,(R Z4119 u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2013 71),Z7026,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5003 u107 107)⟩,⟨⟨(R Z991 u28 28),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u12 Z2255 12),Z7211,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3451,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5617 u107 107) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z6738 u28 28),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2584 u58 58),Z7520,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3776⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5724 u107 107) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1836,Z6878,Z1836,Z1836⟩,⟨(R u126 Z2818 126),(R Z7755 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4523 u109 109)⟩,⟨⟨(R u12 Z776 12),(R Z5805 u107 107),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z2061,(R Z7080 u80 80),Z2061,Z2061⟩,(R u62 Z3181 62),(R Z5020 u127 127)⟩,⟨⟨(R Z1101 u30 30),Z6022,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7266 u98 98),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3519,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5265 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1137 7),Z6226,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2402,(R (R Z7401 u28 28) u80 80),Z2402,Z2402⟩,Z3610⟩,⟨⟨(R u71 Z321 71),Z5653,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1606,(R (R Z6785 u80 80) u98 98),Z1606,Z1606⟩,⟨(R u99 Z2649 99),(R Z7578 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3825⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5750 u56 56) u120 120),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1919 u109 109),Z6899,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2944 57),(R Z7809 u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨(R u26 Z884 26),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2151,(R (R Z7129 u28 28) u98 98),Z2151,Z2151⟩,Z3328,(R (R Z5054 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5284 u107 107) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),Z6430,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2472,(R (R (R Z7445 u28 28) u80 80) u98 98),Z2472,Z2472⟩,Z3670⟩,⟨⟨(R u7 Z341 7),(R Z5680 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6813,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2682,(R Z7607 u98 98),Z2682,Z2682⟩,Z3876⟩,⟨⟨(R Z676 u30 30),Z5768,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1975 u98 98) u110 110),Z6976,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z3019 57),Z7852,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4926⟩,⟨⟨(R u91 Z958 91),(R (R Z5850 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2243,Z7166,Z2243,Z2243⟩,Z3390,(R (R Z5140 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5310 u56 56) u120 120),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6694,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2535 121),Z7490,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R u65 Z424 65),Z5711,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6857 u98 98),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2743,Z7725,Z2743,Z2743⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7044,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3114,Z5007⟩,⟨⟨Z1046,(R (R Z5871 u117 117) u127 127),Z1046,Z1046⟩,⟨Z2259,Z7218,Z2259,Z2259⟩,Z3458,(R (R Z5163 u84 84) u107 107)⟩⟩,⟨⟨⟨Z269,(R Z5626 u109 109),Z269,Z269⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6749 u80 80),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2599,(R Z7527 u28 28),Z2599,Z2599⟩,Z3783⟩,⟨⟨Z493,(R (R (R Z5729 u56 56) u109 109) u120 120),Z493,Z493⟩,⟨Z1844,Z6882,Z1844,Z1844⟩,⟨Z2839,(R Z7760 u28 28),Z2839,Z2839⟩,(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2074,Z7084,Z2074,Z2074⟩,(R u126 Z3200 126),(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨Z1106,Z6058,Z1106,Z1106⟩,⟨Z2316,Z7283,Z2316,Z2316⟩,Z3528,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5269 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),(R Z6330 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2413,(R Z7408 u80 80),Z2413,Z2413⟩,Z3615⟩,⟨⟨(R u71 Z326 71),(R (R Z5660 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6791 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2658 99),(R Z7588 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3858⟩,⟨⟨(R Z625 u29 29),(R Z5754 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1925,(R Z6909 u98 98),Z1925,Z1925⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7814 u98 98),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2160 u58 58),(R Z7135 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3352,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5290 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1205 u56 56),Z6514,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2480 u64 64),(R (R Z7451 u28 28) u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3694⟩,⟨⟨(R u71 Z361 71),Z5691,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1718,(R Z6829 u28 28),Z1718,Z1718⟩,⟨Z2695,(R Z7650 u28 28),Z2695,Z2695⟩,Z3880⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5773 u127 127),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u7 Z1986 7),(R Z6995 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3030 57),Z4981⟩,⟨⟨Z974,(R (R (R Z5857 u56 56) u117 117) u120 120),Z974,Z974⟩,⟨Z2247,(R Z7191 u80 80),Z2247,Z2247⟩,Z3434,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z5589 u107 107),Z194,Z194⟩,⟨(R u91 Z1373 91),(R Z6723 u98 98),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2548 121),Z7496,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨(R u26 Z446 26),Z5715,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1818,(R Z6861 u98 98),Z1818,Z1818⟩,⟨(R u62 Z2777 62),(R Z7736 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z5796 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2041,(R Z7058 u28 28),Z2041,Z2041⟩,Z3118,(R Z5011 u127 127)⟩,⟨⟨(R Z1072 u117 117),Z5974,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2279,Z7244,Z2279,Z2279⟩,Z3500,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120)⟩⟩,⟨⟨⟨Z289,(R (R Z5631 u109 109) u127 127),Z289,Z289⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6759,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2611 u98 98),Z7535,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3791⟩,⟨⟨(R u12 Z547 12),(R Z5734 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u99 Z1852 99),(R Z6886 u80 80),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7765 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4617 u107 107) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2081 u120 120),Z7091,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3231,(R (R (R Z5033 u56 56) u109 109) u120 120)⟩,⟨⟨Z1114,(R Z6110 u80 80),Z1114,Z1114⟩,⟨Z2321,(R Z7293 u80 80),Z2321,Z2321⟩,Z3545,(R Z5239 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5274 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),(R Z6342 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7418 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3620⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5669 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6796 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2668,(R Z7593 u28 28),Z2668,Z2668⟩,Z3862⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1931,Z6926,Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z7840,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4911 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5838,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2183 u98 98) u110 110),Z7141,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,Z3373,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5299 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1222,(R Z6562 u28 28),Z1222,Z1222⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R Z7464 u80 80) u98 98),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3710⟩,⟨⟨(R u71 Z367 71),Z5696,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1726,Z6838,Z1726,Z1726⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7693 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3884⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u7 Z1997 7),Z7005,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u91 Z3059 91) 121),(R Z4993 u107 107)⟩,⟨⟨Z982,(R (R (R Z5861 u56 56) u120 120) u127 127),Z982,Z982⟩,⟨(R u12 Z2251 12),(R Z7201 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3445,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5605 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1377 91),(R Z6733 u80 80),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2573,(R Z7512 u28 28),Z2573,Z2573⟩,Z3762⟩,⟨⟨(R u26 Z459 26),(R Z5719 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1832,Z6874,Z1832,Z1832⟩,⟨(R u62 Z2790 62),(R (R Z7744 u28 28) u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4467 u127 127)⟩,⟨⟨(R u12 Z769 12),(R Z5800 u107 107),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z2055 u56 56),(R Z7073 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3123,Z5015⟩,⟨⟨Z1082,(R Z5990 u28 28),Z1082,Z1082⟩,⟨(R Z2289 u107 107),(R Z7255 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3506,(R Z5176 u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5640 u56 56) u120 120),Z293,Z293⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z6769 u28 28),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R Z2634 u35 35),(R Z7544 u98 98),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3803⟩,⟨⟨(R u12 Z553 12),(R Z5739 u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1862,Z6890,Z1862,Z1862⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7774 u98 98),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),Z7102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3302 126),(R Z5038 u117 117)⟩,⟨⟨(R Z1123 u94 94),(R Z6130 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u62 Z2358 62),(R (R Z7354 u28 28) u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3550,(R Z5250 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5261,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1129,Z6178,Z1129,Z1129⟩,⟨(R u62 Z2367 62),Z7396,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3568⟩,⟨⟨(R u7 Z317 7),(R (R Z5650 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1585 91),(R Z6780 u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,Z7564,Z2646,Z2646⟩,Z3818⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1879,Z6896,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z7803 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4665⟩,⟨⟨Z877,(R (R (R Z5825 u56 56) u109 109) u120 120),Z877,Z877⟩,⟨Z2136,Z7119,Z2136,Z2136⟩,Z3321,(R (R Z5048 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5281 u107 107) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),Z6406,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2461,(R Z7440 u80 80),Z2461,Z2461⟩,Z3658⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1666 1),Z6805,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2676,Z7601,Z2676,Z2676⟩,Z3873⟩,⟨⟨Z663,(R (R Z5764 u109 109) u117 117),Z663,Z663⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z6961 u28 28),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7846,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4916 u84 84)⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2210 u35 35),Z7163,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3385,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6678,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u57 Z2512 57),(R Z7483 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩,⟨⟨(R u65 Z415 65),(R Z5707 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u99 Z1794 99),(R Z6845 u28 28),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2735,Z7703,Z2735,Z2735⟩,(R (R Z4159 u84 84) u109 109)⟩,⟨⟨(R u7 Z714 7),(R Z5788 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7038 u80 80),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5004 u109 109)⟩,⟨⟨(R Z996 u28 28),(R Z5868 u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2256,Z7212,Z2256,Z2256⟩,Z3452,(R (R Z5159 u84 84) u107 107)⟩⟩,⟨⟨⟨Z247,(R (R Z5621 u107 107) u117 117),Z247,Z247⟩,⟨(R u91 (R Z1391 u89 89) 91),Z6743,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2585 u58 58),Z7521,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3778⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5725 u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1837,Z6879,Z1837,Z1837⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7757 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u12 Z777 12),(R (R Z5806 u107 107) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z2067,(R Z7081 u80 80),Z2067,Z2067⟩,(R u62 Z3182 62),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R Z1102 u30 30),Z6026,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2297,(R Z7267 u98 98),Z2297,Z2297⟩,Z3521,(R (R Z5186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5266,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1139 7),(R Z6294 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2404,(R Z7405 u80 80),Z2404,Z2404⟩,Z3611⟩,⟨⟨(R u71 Z322 71),(R Z5654 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1614,(R Z6787 u80 80),Z1614,Z1614⟩,⟨(R u99 Z2651 99),Z7583,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3830⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z5751 u56 56) u120 120) u127 127),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1920 u117 117),Z6900,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),(R Z7810 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨Z887,(R (R Z5831 u109 109) u127 127),Z887,Z887⟩,⟨Z2154,(R Z7131 u28 28),Z2154,Z2154⟩,Z3337,(R (R (R Z5055 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5286 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,Z6442,Z1182,Z1182⟩,⟨(R Z2475 u64 64),(R (R Z7448 u28 28) u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3689⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1703 65),Z6814,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2686,Z7623,Z2686,Z2686⟩,Z3877⟩,⟨⟨(R Z677 u30 30),Z5769,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1976 u98 98) u110 110),Z6978,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,(R u57 Z3020 57),(R Z4929 u109 109)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2244,Z7167,Z2244,Z2244⟩,Z3425,(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6698,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u121 Z2541 121),(R Z7491 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨(R u65 Z428 65),Z5712,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z6858 u98 98),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨Z2744,Z7727,Z2744,Z2744⟩,Z4211⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7048,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3115,(R Z5008 u117 117)⟩,⟨⟨(R u93 Z1051 93),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u12 Z2260 12),(R Z7238 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3472,(R (R Z5165 u84 84) u109 109)⟩⟩,⟨⟨⟨Z270,(R (R Z5628 u109 109) u117 117),Z270,Z270⟩,⟨(R u93 Z1487 93),Z6750,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2607 u98 98),(R Z7529 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3784⟩,⟨⟨(R Z519 u27 27),(R Z5730 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u99 Z1849 99),Z6883,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2848 u56 56),(R Z7761 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4589 u107 107) u109 109)⟩,⟨⟨(R u1 Z817 1),(R (R Z5812 u107 107) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2077 u120 120),(R Z7085 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3201 126),(R (R Z5028 u107 107) u127 127)⟩,⟨⟨Z1108,(R Z6063 u28 28),Z1108,Z1108⟩,⟨Z2318,Z7285,Z2318,Z2318⟩,Z3530,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5271,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),(R Z6334 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2418,(R Z7409 u80 80),Z2418,Z2418⟩,Z3616⟩,⟨⟨(R u71 Z330 71),(R Z5663 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1637,(R Z6792 u80 80),Z1637,Z1637⟩,⟨(R u99 Z2659 99),(R (R Z7589 u28 28) u98 98),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3859⟩,⟨⟨(R u93 Z628 93),(R Z5755 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1926,Z6911,Z1926,Z1926⟩,⟨(R u121 Z2949 121),(R Z7815 u98 98),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4727 u56 56) u120 120) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5835 u56 56) u109 109) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2161 u58 58),(R Z7136 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3353,(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5292,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1206 u56 56),Z6518,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2488,(R (R Z7453 u80 80) u98 98),Z2488,Z2488⟩,Z3696⟩,⟨⟨(R u71 Z363 71),(R Z5692 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1720,Z6834,Z1720,Z1720⟩,⟨Z2700,Z7674,Z2700,Z2700⟩,Z3881⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5776 u56 56) u120 120),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u7 Z1987 7),(R Z6996 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3032 57),Z4985⟩,⟨⟨Z976,(R Z5858 u117 117),Z976,Z976⟩,⟨Z2248,(R Z7197 u80 80),Z2248,Z2248⟩,Z3437,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5595 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1374 91),Z6725,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2556 u117 117),Z7497,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3758⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z5716 u127 127),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1829,Z6869,Z1829,Z1829⟩,⟨(R u62 Z2780 62),(R Z7737 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u71 Z748 71),(R Z5797 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2052,(R Z7068 u80 80),Z2052,Z2052⟩,Z3119,(R Z5012 u107 107)⟩,⟨⟨Z1076,Z5978,Z1076,Z1076⟩,⟨Z2280,(R Z7248 u28 28),Z2280,Z2280⟩,Z3501,(R Z5172 u84 84)⟩⟩,⟨⟨⟨Z290,Z5632,Z290,Z290⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z6760,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2612 u98 98),Z7536,(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3794⟩,⟨⟨(R u12 Z548 12),(R (R Z5735 u56 56) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u99 Z1853 99),Z6887,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7766 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5816 u107 107) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2082 u120 120),Z7096,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R Z3232 u64 64),(R Z5034 u109 109)⟩,⟨⟨Z1115,Z6114,Z1115,Z1115⟩,⟨(R u62 Z2351 62),(R (R Z7297 u28 28) u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3546,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5276 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),Z6350,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7428 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3632⟩,⟨⟨Z334,Z5670,Z334,Z334⟩,⟨(R (R Z1655 u80 80) u94 94),Z6801,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2669,(R Z7594 u28 28),Z2669,Z2669⟩,Z3863⟩,⟨⟨Z652,(R Z5759 u107 107),Z652,Z652⟩,⟨Z1937,(R Z6934 u80 80),Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z7841,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5840 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2186 u98 98),Z7143,(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3375,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5300 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6594,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z7466 u80 80) u98 98),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3712⟩,⟨⟨(R u71 Z370 71),(R (R Z5699 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1729,(R (R Z6840 u28 28) u98 98),Z1729,Z1729⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7694 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3885⟩,⟨⟨Z705,(R Z5784 u117 117),Z705,Z705⟩,⟨(R u71 Z2007 71),Z7007,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3071,(R Z4994 u109 109)⟩,⟨⟨Z983,(R Z5862 u127 127),Z983,Z983⟩,⟨(R u12 Z2252 12),(R Z7205 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3446,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5607 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1384 91),Z6734,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2576,(R Z7514 u98 98),Z2576,Z2576⟩,Z3763⟩,⟨⟨Z473,(R (R Z5721 u107 107) u117 117),Z473,Z473⟩,⟨Z1833,Z6875,Z1833,Z1833⟩,⟨(R u62 Z2792 62),(R (R Z7745 u28 28) u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4480 u107 107)⟩,⟨⟨(R u12 Z770 12),(R (R Z5801 u107 107) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z2056 u56 56),(R Z7077 u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u62 (R u57 Z3125 57) 62),Z5016⟩,⟨⟨Z1088,(R Z5998 u98 98),Z1088,Z1088⟩,⟨(R (R Z2290 u76 76) u107 107),Z7260,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3509,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z294,(R Z5642 u127 127),Z294,Z294⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6771 u98 98),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2640,Z7557,Z2640,Z2640⟩,Z3805⟩,⟨⟨(R u12 Z555 12),(R (R Z5740 u56 56) u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1863,(R Z6891 u28 28),Z1863,Z1863⟩,⟨(R (R Z2877 u117 117) u127 127),Z7787,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R (R Z4637 u56 56) u109 109) u120 120)⟩,⟨⟨(R Z859 u89 89),(R Z5821 u109 109),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u57 Z2095 57),Z7103,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3303 126),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R Z1124 u94 94),(R Z6138 u98 98),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u62 Z2360 62),(R Z7357 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3551,(R (R Z5255 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5262,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1132 7),(R Z6194 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2368 62),(R Z7398 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3569⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z6782 u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u99 Z2647 99),Z7566,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3823⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5748 u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1893,Z6897,Z1893,Z1893⟩,⟨(R u57 Z2942 57),(R Z7806 u98 98),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4681 u56 56) u120 120)⟩,⟨⟨(R u26 Z879 26),(R Z5826 u109 109),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2147,Z7123,Z2147,Z2147⟩,Z3322,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),(R Z6410 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2463,(R Z7441 u80 80),Z2463,Z2463⟩,Z3661⟩,⟨⟨(R u7 Z339 7),(R Z5678 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6807,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2680,Z7602,Z2680,Z2680⟩,Z3874⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5765 u56 56) u109 109) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1972 u98 98) u110 110),Z6965,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7848,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z943 u27 27),(R Z5848 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2212,Z7164,Z2212,Z2212⟩,Z3386,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5308 u117 117),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6682,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u57 Z2515 57),(R Z7485 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3722⟩,⟨⟨(R u65 Z418 65),(R Z5709 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u99 Z1797 99),(R Z6846 u28 28),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2740,(R Z7707 u98 98),Z2740,Z2740⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z716 7),(R (R Z5789 u107 107) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2018 71),Z7039,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3106,Z5005⟩,⟨⟨Z1023,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1023,Z1023⟩,⟨(R u12 Z2257 12),Z7213,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3454,(R (R (R Z5161 u84 84) u107 107) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5622 u56 56) u107 107) u120 120),Z267,Z267⟩,⟨(R u91 (R Z1393 u89 89) 91),Z6744,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R Z2586 u58 58),(R Z7525 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3780⟩,⟨⟨(R Z491 u90 90),(R Z5726 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1838,Z6880,Z1838,Z1838⟩,⟨Z2825,(R Z7758 u28 28),Z2825,Z2825⟩,(R (R Z4543 u56 56) u120 120)⟩,⟨⟨Z782,(R (R (R Z5808 u56 56) u107 107) u120 120),Z782,Z782⟩,⟨Z2069,Z7082,Z2069,Z2069⟩,(R u62 Z3191 62),(R Z5022 u107 107)⟩,⟨⟨Z1103,Z6030,Z1103,Z1103⟩,⟨Z2304,(R Z7270 u98 98),Z2304,Z2304⟩,Z3524,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5267 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),(R Z6298 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2407,(R Z7406 u80 80),Z2407,Z2407⟩,Z3613⟩,⟨⟨(R u71 Z324 71),Z5656,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6788 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2655 99),Z7584,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3833⟩,⟨⟨Z599,(R Z5752 u127 127),Z599,Z599⟩,⟨(R (R Z1923 u109 109) u117 117),Z6905,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),(R Z7812 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4721 u56 56) u120 120)⟩,⟨⟨Z897,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z897,Z897⟩,⟨(R Z2157 u58 58),(R Z7132 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3341,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5288 u109 109) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,Z6486,Z1193,Z1193⟩,⟨(R Z2477 u64 64),(R (R Z7449 u28 28) u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3690⟩,⟨⟨(R u7 Z343 7),(R (R Z5686 u109 109) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1704 65),Z6816,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2691 u56 56),Z7625,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3878⟩,⟨⟨(R Z678 u30 30),(R (R Z5771 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1977,Z6986,Z1977,Z1977⟩,(R u57 Z3021 57),Z4931⟩,⟨⟨Z971,(R Z5852 u127 127),Z971,Z971⟩,⟨Z2245,Z7169,Z2245,Z2245⟩,Z3427,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z5312 u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6710,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2542 121),Z7492,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩,⟨⟨(R u65 Z431 65),(R Z5713 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z6859 u98 98),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨Z2745,Z7729,Z2745,Z2745⟩,(R Z4223 u109 109)⟩,⟨⟨(R u71 Z742 71),(R (R Z5794 u107 107) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2023 71),Z7049,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3116,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u93 Z1054 93),Z5954,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u12 Z2261 12),Z7239,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3491,(R (R Z5166 u84 84) u109 109)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5629 u56 56) u109 109) u120 120),Z287,Z287⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z6751,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2608,(R Z7530 u28 28),Z2608,Z2608⟩,Z3786⟩,⟨⟨(R u91 Z531 91),(R (R Z5731 u109 109) u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u99 Z1850 99),Z6884,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2850 u56 56),(R Z7763 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2079 u120 120),Z7086,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3204 126),(R Z5029 u109 109)⟩,⟨⟨Z1109,Z6094,Z1109,Z1109⟩,⟨Z2319,Z7289,Z2319,Z2319⟩,Z3531,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5272,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1149 7),(R Z6335 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z7412 u80 80),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3618⟩,⟨⟨(R u71 Z331 71),(R Z5664 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1639,Z6793,Z1639,Z1639⟩,⟨Z2661,(R Z7591 u28 28),Z2661,Z2661⟩,Z3860⟩,⟨⟨(R u93 Z631 93),(R Z5756 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1928,Z6912,Z1928,Z1928⟩,⟨(R u121 Z2951 121),(R Z7817 u98 98),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4904 u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2162 u58 58),(R Z7137 u98 98),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3357,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5294 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1207 u56 56),Z6526,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2497,(R Z7457 u80 80),Z2497,Z2497⟩,Z3707⟩,⟨⟨(R u71 Z364 71),Z5693,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1723,Z6835,Z1723,Z1723⟩,⟨Z2706,Z7685,Z2706,Z2706⟩,Z3882⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5777,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u7 Z1992 7),(R Z6999 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3046 121),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z977,(R (R Z5859 u117 117) u127 127),Z977,Z977⟩,⟨(R u12 Z2249 12),(R Z7198 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3439,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5599 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1375 91),Z6726,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2560,Z7499,Z2560,Z2560⟩,Z3759⟩,⟨⟨(R u12 Z453 12),(R (R Z5717 u107 107) u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1830,Z6870,Z1830,Z1830⟩,⟨(R u62 Z2781 62),(R (R Z7742 u28 28) u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4440 u109 109)⟩,⟨⟨(R u71 Z749 71),(R (R Z5798 u107 107) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2053 u56 56),(R Z7071 u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3120,(R Z5013 u109 109)⟩,⟨⟨Z1077,Z5982,Z1077,Z1077⟩,⟨Z2282,(R (R Z7249 u28 28) u98 98),Z2282,Z2282⟩,Z3503,(R Z5173 u84 84)⟩⟩,⟨⟨⟨Z291,(R (R Z5635 u56 56) u120 120),Z291,Z291⟩,⟨Z1553,Z6762,Z1553,Z1553⟩,⟨Z2613,Z7537,Z2613,Z2613⟩,Z3799⟩,⟨⟨(R u12 Z550 12),Z5736,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u99 Z1854 99),Z6888,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7768 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5817 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,(R Z7097 u28 28),Z2083,Z2083⟩,(R Z3233 u64 64),(R (R Z5035 u109 109) u127 127)⟩,⟨⟨Z1118,Z6118,Z1118,Z1118⟩,⟨(R u62 Z2354 62),(R Z7322 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3547,(R (R Z5244 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5277 u107 107) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),Z6358,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z7434 u28 28) u80 80),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3633⟩,⟨⟨(R u7 Z335 7),(R Z5671 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6802,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2670,(R Z7595 u28 28),Z2670,Z2670⟩,Z3864⟩,⟨⟨Z653,(R (R Z5760 u107 107) u127 127),Z653,Z653⟩,⟨Z1954,(R (R Z6936 u28 28) u80 80),Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z7842,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4913 u84 84) u109 109)⟩,⟨⟨Z917,Z5841,Z917,Z917⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z7147 u98 98),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,Z3378,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5301,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6614 u98 98),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7475 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3713⟩,⟨⟨(R Z386 u80 80),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1732,(R Z6842 u28 28),Z1732,Z1732⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7695 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3886⟩,⟨⟨(R u7 Z707 7),(R (R Z5785 u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7023,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4999 u56 56) u120 120)⟩,⟨⟨Z986,(R (R (R Z5863 u56 56) u117 117) u120 120),Z986,Z986⟩,⟨Z2253,Z7206,Z2253,Z2253⟩,Z3447,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5608 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z6735,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2581 u58 58),Z7517,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3764⟩,⟨⟨Z484,(R (R (R Z5722 u56 56) u107 107) u120 120),Z484,Z484⟩,⟨Z1834,Z6876,Z1834,Z1834⟩,⟨(R u126 Z2815 126),(R (R Z7746 u28 28) u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4483 u109 109)⟩,⟨⟨(R u12 Z771 12),(R (R Z5803 u107 107) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z2057,(R Z7078 u80 80),Z2057,Z2057⟩,(R u62 (R u57 Z3129 57) 62),(R Z5017 u117 117)⟩,⟨⟨(R Z1097 u30 30),Z6010,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7261,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3512,(R Z5181 u84 84)⟩⟩,⟨⟨⟨Z296,(R (R Z5644 u56 56) u120 120),Z296,Z296⟩,⟨(R u93 Z1581 93),Z6774,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u99 Z2642 99),Z7559,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3806⟩,⟨⟨(R u12 Z557 12),Z5741,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1864,Z6892,Z1864,Z1864⟩,⟨(R u57 Z2938 57),Z7789,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4639 u56 56) u109 109) u120 120)⟩,⟨⟨Z864,(R (R Z5822 u109 109) u127 127),Z864,Z864⟩,⟨(R u121 Z2117 121),Z7107,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3306 126),Z5040⟩,⟨⟨(R Z1126 u94 94),Z6150,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u62 Z2362 62),(R Z7372 u98 98),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3563,Z5258⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25918 ok25918)
