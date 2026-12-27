import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25919 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130480481410842632) (lf 155653) (lf 155653)) (node (lf 1062944631225090188) (lf 101164465848332) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 696403) (lf 3277089)) (node (node (lf 1433759) (lf 138000520839194) (lf 1433759) (lf 1433759)) (node (lf 101716973625493) (lf 7305676353091263610912) (lf 101716973625493) (lf 101716973625493)) (lf 1126021967331868874) (lf 1474612)) (node (node (lf 18143888236557) (lf 138003206307928) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 108864000032838) (lf 55530505183301) (lf 55530505183301)) (lf 1108016365720617126) (lf 7379535393577343860780)) (node (node (lf 10773348923200854310916) (lf 6494019600652427411464) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6107553867) (lf 2023635) (lf 9150503900445091135552))) (node (node (node (lf 2483101701) (lf 1130534357481406472) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 720657311219318804) (lf 16040468655) (lf 16040468655)) (lf 396363501956268052) (lf 3211569)) (node (node (lf 11879456905) (lf 1130511269347491872) (lf 11879456905) (lf 11879456905)) (node (lf 34088820293674) (lf 8191246169420499304480) (lf 34088820293674) (lf 34088820293674)) (lf 6510329888) (lf 126457259802696)) (node (node (lf 6375596059) (lf 1130514570432561222) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 8191246185913173721150) (lf 125908377247941) (lf 125908377247941)) (lf 7449894987) (lf 9150593961442522431532)) (node (node (lf 15503581351) (lf 8781505937789120135176) (lf 15503581351) (lf 15503581351)) (lf 15906480331) (lf 8121024600) (lf 8486529204579442917448))) (node (node (node (lf 1122313) (lf 137998105378828) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333661712) (lf 82470351618070) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 6375923735) (lf 3277151)) (node (node (lf 1220629) (lf 1130500274633703462) (lf 1220629) (lf 1220629)) (node (lf 105015844126878) (lf 7969849215037097885734) (lf 105015844126878) (lf 105015844126878)) (lf 15504007331) (lf 126458467762266)) (node (node (lf 10625756967207516209168) (lf 6272523563778688778248) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 127007083520195) (lf 8191327255104513048646) (lf 127007083520195) (lf 127007083520195)) (lf 7584211023) (lf 8265096207105371308084)) (node (node (lf 101166882275464) (lf 6051198665889813790732) (lf 101166882275464) (lf 101166882275464)) (lf 1695947) (lf 3219847) (lf 131955086458956))) (node (node (node (lf 112710479093893) (lf 1130493676490096662) (lf 112710479093893) (lf 112710479093893)) (node (lf 434227) (lf 891795196571336726) (lf 434227) (lf 434227)) (lf 1117015867454554312) (lf 123155772080156)) (node (node (lf 954862087519248516) (lf 1130522265135022122) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1597507) (lf 8781505956480817807402) (lf 1597507) (lf 1597507)) (lf 61029942616135) (lf 2031736)) (node (node (lf 2886000675) (lf 720650709317664776) (lf 2886000675) (lf 2886000675)) (lf 57729259970569) (lf 62129789796400) (lf 109963645616186)) (node (node (lf 26941055131661) (lf 891789696731136012) (lf 26941055131661) (lf 26941055131661)) (lf 16174915785) (lf 3260685) (lf 131956025983066)))) (node (node (node (node (lf 548899) (lf 1130493675550572552) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 999876090070286348) (lf 3288719399) (lf 3288719399)) (lf 6107586627) (lf 3162407)) (node (node (lf 1187857) (lf 138001997414426) (lf 1187857) (lf 1187857)) (node (lf 1098979476296204436) (lf 8191147090228696973344) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 12913153249393756454942) (lf 1523770)) (node (node (lf 87971467526284) (lf 1130511271360757822) (lf 87971467526284) (lf 87971467526284)) (node (lf 97926681115941660810297348) (lf 111063023288394) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 57731273498697) (lf 8412580083304722071596)) (node (node (lf 125906229436579) (lf 792708308187611144) (lf 125906229436579) (lf 125906229436579)) (lf 120410282221763) (lf 2056371) (lf 119859653066816))) (node (node (node (lf 2483200005) (lf 137998104739852) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 101165002719252) (lf 12819226791) (lf 12819226791)) (lf 117112149942421) (lf 3244351)) (node (node (lf 1450129) (lf 137999447556128) (lf 1450129) (lf 1450129)) (node (lf 137451504287914) (lf 7305676355290286866468) (lf 137451504287914) (lf 137451504287914)) (lf 123710025179297) (lf 116561923440716)) (node (node (lf 12819112095) (lf 1130534361642156102) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167502018) (lf 909831585313407038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7382777930) (lf 126455380754476)) (node (node (lf 11208532105) (lf 882780300735184904) (lf 11208532105) (lf 11208532105)) (lf 15906480325) (lf 136905708437720) (lf 9150620998433449492552))) (node (node (node (lf 145140366778372) (lf 1130491477332590612) (lf 145140366778372) (lf 145140366778372)) (node (lf 132504104607919) (lf 7305703369191469744150) (lf 132504104607919) (lf 132504104607919)) (lf 8120901717) (lf 3285391)) (node (node (lf 10182981046450943836164) (lf 1130512369261789222) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362584112) (lf 972868785957175334) (lf 4362584112) (lf 4362584112)) (lf 57181383442468) (lf 126458870415456)) (node (node (lf 106113677893777) (lf 666607513386516488) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457260597442) (lf 8781650087062056714310) (lf 126457260597442) (lf 126457260597442)) (lf 13503521126143398363182) (lf 9150566944242804670516)) (node (node (lf 3959791659) (lf 828743704692031500) (lf 3959791659) (lf 3959791659)) (lf 13893198023) (lf 3285391) (lf 119860995244116))) (node (node (node (lf 918828891648401540) (lf 138001058545686) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170915) (lf 8781623039076013375510) (lf 12148170915) (lf 12148170915)) (lf 136354476007624) (lf 136349911810076)) (node (node (lf 1237138) (lf 138001058758704) (lf 1237138) (lf 1237138)) (node (lf 13356277955) (lf 972881985465417790) (lf 13356277955) (lf 13356277955)) (lf 61029808136231) (lf 7379535384781250838556)) (node (node (lf 12013838499) (lf 972852292208508936) (lf 12013838499) (lf 12013838499)) (lf 14564270279) (lf 16175194289) (lf 9150539925943575281722)) (node (node (lf 26391299309580) (lf 8191075021639542636556) (lf 26391299309580) (lf 26391299309580)) (lf 16174915729) (lf 3244303) (lf 131956428636256)))) (node (node (node (node (lf 1597573) (lf 138001058430984) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 675621314945531924) (lf 4228243499) (lf 4228243499)) (lf 14295916691) (lf 3309863)) (node (node (lf 2214731785) (lf 16845176858) (lf 2214731785) (lf 2214731785)) (node (lf 12953526453) (lf 972878685319921696) (lf 12953526453) (lf 12953526453)) (lf 123160269373598) (lf 131954281152576)) (node (node (lf 87971467526284) (lf 1130525565012131902) (lf 87971467526284) (lf 87971467526284)) (node (lf 125907571876035) (lf 122058139566174) (lf 125907571876035) (lf 125907571876035)) (lf 66528037642341) (lf 112161729380396)) (node (node (lf 15369412773) (lf 909828288926007304) (lf 15369412773) (lf 15369412773)) (lf 119860593524939) (lf 9224480056518695862450) (lf 131954281152576))) (node (node (node (lf 11074084997) (lf 1130496974353940492) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 909808495569223700) (lf 1450033) (lf 1450033)) (lf 9002984002601856041108) (lf 3195205)) (node (node (lf 1812127763) (lf 1130500274499485732) (lf 1812127763) (lf 1812127763)) (node (lf 4228341807) (lf 7969849213937586257956) (lf 4228341807) (lf 4228341807)) (lf 6913040483) (lf 1671244)) (node (node (lf 14966841503) (lf 1130534361910591562) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 999903577860980798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175177933) (lf 8043681235024925491252)) (node (node (lf 12416589989) (lf 7969903241739952013320) (lf 12416589989) (lf 12416589989)) (lf 1062962225558880396) (lf 136905573990584) (lf 136352864600136))) (node (node (node (lf 1155085) (lf 1130500273425743892) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 891813891356016662) (lf 132504104607917) (lf 132504104607917)) (lf 53332287332425) (lf 3219847)) (node (node (lf 99516339626117) (lf 137999850209318) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691389089) (lf 792726999885283370) (lf 106115691389089) (lf 106115691389089)) (lf 130307497435301) (lf 126459138850916)) (node (node (lf 864779649745649808) (lf 7453151213295266594824) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933166964805) (lf 999917871512141912) (lf 48933166964805) (lf 48933166964805)) (lf 131957436235950) (lf 126455917625396)) (node (node (lf 102816082649251) (lf 7453151215494289850380) (lf 102816082649251) (lf 102816082649251)) (lf 16040714439) (lf 3211529) (lf 131955623329876))) (node (node (node (lf 647185) (lf 1130514567211335702) (lf 647185) (lf 647185)) (node (lf 837768498751226002) (lf 107764488110106) (lf 837768498751226002) (lf 837768498751226002)) (lf 52232909905947) (lf 123156845821996)) (node (node (lf 50031738724379) (lf 1130514568956166192) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 909834889216999492) (lf 13624729795) (lf 13624729795)) (lf 135805726941383) (lf 7379562406379015110684)) (node (node (lf 15235080355) (lf 7453205256490795139080) (lf 15235080355) (lf 15235080355)) (lf 13490495625) (lf 679987) (lf 123157785346106)) (node (node (lf 95119232770189) (lf 7969741114352389636108) (lf 95119232770189) (lf 95119232770189)) (lf 16175079569) (lf 3227925) (lf 126459138850916)))) (node (node (node (node (lf 106663500726404) (lf 1130514566271811592) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449600047) (lf 999880487445151764) (lf 7449600047) (lf 7449600047)) (lf 1744981) (lf 3244331)) (node (node (lf 10805715085) (lf 1130496975696117792) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261812) (lf 855771897110446112) (lf 136352328261812) (lf 136352328261812)) (lf 1843297) (lf 116561655005256)) (node (node (lf 4228128799) (lf 1130514570298343492) (lf 4228128799) (lf 4228128799)) (node (lf 117111747322053) (lf 8191237178713918963774) (lf 117111747322053) (lf 117111747322053)) (lf 13282196226605860044900) (lf 116559775957036)) (node (node (lf 8412526040113556504708) (lf 1071957875511640072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 42336231399437) (lf 2007221) (lf 116561655005256))) (node (node (node (lf 13221601413) (lf 1130511268005314572) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681342992) (lf 792716001010728982) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6376071191) (lf 3293511)) (node (node (lf 14161191059) (lf 1130514568150859812) (lf 14161191059) (lf 14161191059)) (node (lf 105565935583406) (lf 972878685722574886) (lf 105565935583406) (lf 105565935583406)) (lf 15504023779) (lf 126458065109076)) (node (node (lf 10625612834976808796176) (lf 5460866824533992112136) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630151028807) (lf 891820485338775620) (lf 56630151028807) (lf 56630151028807)) (lf 15906480301) (lf 7822338320538517733428)) (node (node (lf 828759099600830600) (lf 999873891047030792) (lf 828759099600830600) (lf 828759099600830600)) (lf 7449731147) (lf 16779215084) (lf 123158993305676))) (node (node (node (lf 9887797121270329483268) (lf 1130525562193559572) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686353) (lf 7305766419586253045782) (lf 16174686353) (lf 16174686353)) (lf 123709622493385) (lf 105563585773596)) (node (node (lf 810733704834072708) (lf 1130507971483648042) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115624272032) (lf 7231979454286396899370) (lf 106115624272032) (lf 106115624272032)) (lf 9003074083391570215076) (lf 131956831289446)) (node (node (lf 1008911880453062800) (lf 675614712641273864) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 48933166964745) (lf 131407076245678) (lf 8043645209526441345082)) (node (node (lf 102266125508770) (lf 8781316788803793485836) (lf 102266125508770) (lf 102266125508770)) (lf 16174932173) (lf 3326217) (lf 125358956118106))) (node (node (node (lf 1216014783430770704) (lf 137999446966298) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 29140413874196) (lf 108858631045146) (lf 29140413874196) (lf 29140413874196)) (lf 50033282596890) (lf 116560312827956)) (node (node (lf 10404369013426501156891) (lf 1130534360165761072) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 15235375299) (lf 1071964475802632260) (lf 15235375299) (lf 15235375299)) (lf 1108016365720846534) (lf 119857237147676)) (node (node (lf 29140078338083) (lf 6272631650169745866760) (lf 29140078338083) (lf 29140078338083)) (lf 1663051) (lf 2007267) (lf 126456320278586)) (node (node (lf 130304007577741) (lf 792710507210866700) (lf 130304007577741) (lf 130304007577741)) (lf 1080987069697327248) (lf 3277083) (lf 9150666050922397696102))))) (node (node (node (node (node (lf 286725) (lf 1130485978969063432) (lf 286725) (lf 286725)) (node (lf 1062946280693858444) (lf 7305766414088694906892) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6107603027) (lf 3178789)) (node (node (lf 1695903) (lf 16845832218) (lf 1695903) (lf 1695903)) (node (lf 1098979476296319140) (lf 8191120068630932701216) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1826911) (lf 105565599039546)) (node (node (lf 15944730714125) (lf 138003608961118) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 1071965575314260038) (lf 55531042054213) (lf 55531042054213)) (lf 9076870067985174806694) (lf 8043618180232095678508)) (node (node (lf 11611185315) (lf 7305703361494888349704) (lf 11611185315) (lf 11611185315)) (lf 12175256455500821782594) (lf 2023603) (lf 112163071557696))) (node (node (node (lf 4630585349) (lf 1103463281961631756) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 7305676346494193844244) (lf 11745452199) (lf 11745452199)) (lf 46734747664404) (lf 3244337)) (node (node (lf 1187977) (lf 1130512368859136032) (lf 1187977) (lf 1187977)) (node (lf 1126004372998078634) (lf 891800694129475616) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 53332622901280) (lf 131954818023496)) (node (node (lf 4228112407) (lf 1130522267014070342) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 891817186803892286) (lf 117111747289221) (lf 117111747289221)) (lf 7449894955) (lf 123156845821996)) (node (node (lf 126455515504802) (lf 7305793433487435923464) (lf 126455515504802) (lf 126455515504802)) (lf 13758980237) (lf 991336) (lf 8855464086054305038408))) (node (node (node (lf 145136608681988) (lf 1130534357749841932) (lf 145136608681988) (lf 145136608681988)) (node (lf 11879702701) (lf 6272613643467817746454) (lf 11879702701) (lf 11879702701)) (lf 1777753) (lf 3318163)) (node (node (lf 46732801122323) (lf 138001058676774) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581121) (lf 855775195645329446) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 136354072559706)) (node (node (lf 106113677910173) (lf 6493884492663606050824) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007486189767) (lf 972886378143219782) (lf 127007486189767) (lf 127007486189767)) (lf 7584210991) (lf 9150539922645040398388)) (node (node (lf 101166882259080) (lf 6124985642184786214924) (lf 101166882259080) (lf 101166882259080)) (lf 1695943) (lf 3227907) (lf 136353133035596))) (node (node (node (lf 112711552966797) (lf 1130494776001740822) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 8781541974282720559126) (lf 3959857203) (lf 3959857203)) (lf 123159866671304) (lf 125354795368476)) (node (node (lf 1237015) (lf 1130525563669954602) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 8191327239711350259754) (lf 4765294659) (lf 4765294659)) (lf 61029942616103) (lf 7379472334386467536924)) (node (node (lf 6644097059) (lf 792708304429334536) (lf 6644097059) (lf 6644097059)) (lf 57730333745161) (lf 7584202800) (lf 8043735281518988918842)) (node (node (lf 24741897609229) (lf 76972793479180) (lf 24741897609229) (lf 24741897609229)) (lf 13758963857) (lf 3293453) (lf 136354072559706)))) (node (node (node (node (lf 1161964990027153412) (lf 1130494775062216712) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 4228259887) (lf 675621309711040532) (lf 4228259887) (lf 4228259887)) (lf 6107586579) (lf 3211559)) (node (node (lf 1140957193) (lf 138002265882650) (lf 1140957193) (lf 1140957193)) (node (lf 4228276263) (lf 792721502327144480) (lf 4228276263) (lf 4228276263)) (lf 123710025195727) (lf 123158187999296)) (node (node (lf 10738704532) (lf 1130512370872401982) (lf 10738704532) (lf 10738704532)) (node (lf 97926681115943860034904068) (lf 999917876880851032) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 66528037642343) (lf 105564659515436)) (node (node (lf 12148121765) (lf 855785093397463048) (lf 12148121765) (lf 12148121765)) (lf 120410416439491) (lf 1859795) (lf 123158187999296))) (node (node (node (lf 4630814725) (lf 1130491476795719692) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 7453376399873705295892) (lf 16040452263) (lf 16040452263)) (lf 119311307415701) (lf 3277119)) (node (node (lf 1204243) (lf 1130534359092019232) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 765702103586127908) (lf 1564735) (lf 1564735)) (lf 15101321377) (lf 125358016593996)) (node (node (lf 14966595743) (lf 1130522267282505802) (lf 14966595743) (lf 14966595743)) (node (lf 7822338331541218279556) (lf 8191327250706466537534) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7382777898) (lf 136350985551916)) (node (node (lf 12416589991) (lf 7453376393276635529224) (lf 12416589991) (lf 12416589991)) (lf 13758931085) (lf 136905708437688) (lf 126457259802696))) (node (node (node (lf 145140366835721) (lf 1130493676355878932) (lf 145140366835721) (lf 145140366835721)) (node (lf 12953460909) (lf 7969786155846221561878) (lf 12953460909) (lf 12953460909)) (lf 6510288969) (lf 3309935)) (node (node (lf 99516339626131) (lf 1130514568285077542) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738289045536) (lf 999890383721447462) (lf 35738289045536) (lf 35738289045536)) (lf 55531914428452) (lf 131956428636256)) (node (node (lf 123705863938193) (lf 5903624711100845686792) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457663258823) (lf 8191327257303536304202) (lf 126457663258823) (lf 126457663258823)) (lf 132507192058063) (lf 119858847760436)) (node (node (lf 3959808043) (lf 7010429357724455305228) (lf 3959808043) (lf 3959808043)) (lf 14966972619) (lf 3293443) (lf 9150593983432754987092))) (node (node (node (lf 918828892453732493) (lf 1130507970141470742) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12148170899) (lf 855771894291628058) (lf 12148170899) (lf 12148170899)) (lf 1117015867454554312) (lf 1277980)) (node (node (lf 1294487) (lf 1130507971886301232) (lf 1294487) (lf 1294487)) (node (lf 13624713411) (lf 104465953521726) (lf 13624713411) (lf 13624713411)) (lf 131407143526599) (lf 7527109337371195686940)) (node (node (lf 15235063971) (lf 74773770223624) (lf 15235063971) (lf 15235063971)) (lf 13490512009) (lf 16175177905) (lf 116560715481146)) (node (node (lf 24741830492172) (lf 720652913172807692) (lf 24741830492172) (lf 24741830492172)) (lf 16175079625) (lf 3260687) (lf 136354475212896)))) (node (node (node (node (lf 1335443) (lf 1130507969201946632) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 855765297221812244) (lf 7449468971) (lf 7449468971)) (lf 14698569923) (lf 3326247)) (node (node (lf 3288473609) (lf 138004682096666) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184565) (lf 101165808025632) (lf 136902151184565) (lf 136902151184565)) (lf 1008928926708908190) (lf 136352327729216)) (node (node (lf 1302559) (lf 138001460822078) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 1071978769453793374) (lf 117111747289283) (lf 117111747289283)) (lf 62129454227529) (lf 8265096202707324796972)) (node (node (lf 15369281669) (lf 972878683709308936) (lf 15369281669) (lf 15369281669)) (lf 119860459299010) (lf 2040053) (lf 136352327729216))) (node (node (node (lf 13221568645) (lf 1130500272888872972) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 972858890352525332) (lf 62126769446957) (lf 62126769446957)) (lf 1098995421161226388) (lf 3162439)) (node (node (lf 5570256915) (lf 138001058660388) (lf 5570256915) (lf 5570256915)) (node (lf 11732417495893935505438) (lf 8191237164420267802660) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 827491) (lf 119860995244116)) (node (node (lf 999903581619609750) (lf 138003608305758) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8412670172896167501956) (lf 8781650082664010203198) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16175177901) (lf 8265042163909842763828)) (node (node (lf 11879620745) (lf 909801898499457032) (lf 11879620745) (lf 11879620745)) (lf 1695823) (lf 2056411) (lf 8265096220299510841420))) (node (node (node (lf 42334217805837) (lf 1130507970007253012) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833297) (lf 972878684648833046) (lf 132503030833297) (lf 132503030833297)) (lf 66526963769429) (lf 94568469331996)) (node (node (lf 117108525670533) (lf 1130534359494672422) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691323553) (lf 972878685991010346) (lf 106115691323553) (lf 106115691323553)) (lf 1099008066820260036) (lf 131956697071716)) (node (node (lf 1008894837821505680) (lf 7969660047360073564168) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729259987013) (lf 8781650096957661364312) (lf 57729259987013) (lf 57729259987013)) (lf 1080995317645164718) (lf 136351522422836)) (node (node (lf 837765199746654370) (lf 7969660049559096819724) (lf 837765199746654370) (lf 837765199746654370)) (lf 16040845519) (lf 3227913) (lf 136353669906516))) (node (node (node (lf 385055) (lf 1130525562327777302) (lf 385055) (lf 385055)) (node (lf 1482805) (lf 108863999754266) (lf 1482805) (lf 1482805)) (lf 52232909840411) (lf 125355869110316)) (node (node (lf 50031738740763) (lf 1130522265537675312) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 972885284000301124) (lf 14161600707) (lf 14161600707)) (lf 135805726941351) (lf 8043645193033766928412)) (node (node (lf 12013887651) (lf 7969714090555602108424) (lf 12013887651) (lf 12013887651)) (lf 119310502109321) (lf 6577340466) (lf 9150611983537613340730)) (node (node (lf 130303739125925) (lf 7305676342096147333132) (lf 130303739125925) (lf 130303739125925)) (lf 1080987069697327304) (lf 3162395) (lf 9150666049822886068324)))) (node (node (node (node (lf 1089541) (lf 1130522262853320712) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 81370839990292) (lf 11879702699) (lf 11879702699)) (lf 48933972254741) (lf 3260715)) (node (node (lf 11879456909) (lf 1130500274231050272) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 7305793446681575456800) (lf 1531963) (lf 1531963)) (lf 53332690018337) (lf 119860189937736)) (node (node (lf 6375612447) (lf 1130525565414785092) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 882809987549134910) (lf 125908377215173) (lf 125908377215173)) (lf 13282160193960349040712) (lf 8265123224305089069100)) (node (node (lf 1368103) (lf 7969849198544423469064) (lf 1368103) (lf 1368103)) (lf 5167988804) (lf 16712130791) (lf 119860189937736))) (node (node (node (lf 11074183301) (lf 1130512367516958732) (lf 11074183301) (lf 11074183301)) (node (lf 11216124826914795126800) (lf 101165136298006) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5973270551) (lf 3195211)) (node (node (lf 12013723795) (lf 1130525563267301412) (lf 12013723795) (lf 12013723795)) (node (lf 105565935583390) (lf 101166210678822) (lf 105565935583390) (lf 105565935583390)) (lf 15369789635) (lf 131955623329876)) (node (node (lf 10625756950164884652048) (lf 630578716367486984) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6912811079) (lf 972885278631592004) (lf 6912811079) (lf 6912811079)) (lf 1080994217999302828) (lf 9150503893848021368884)) (node (node (lf 101166882275492) (lf 5534689831825006821388) (lf 101166882275492) (lf 101166882275492)) (lf 6375989319) (lf 3162371) (lf 9150611993433217990732))) (node (node (node (lf 9887797121271134814221) (lf 1130534358286712852) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 132504104607889) (lf 7969849206241004863510) (lf 132504104607889) (lf 132504104607889)) (lf 136904298930389) (lf 109961632350236)) (node (node (lf 954848892909928580) (lf 1130511270018580522) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624206496) (lf 7305766430581369323562) (lf 106115624206496) (lf 106115624206496)) (lf 1099008066820014244) (lf 1884262)) (node (node (lf 1335331) (lf 6493929528659879837704) (lf 1335331) (lf 1335331)) (lf 57729259986953) (lf 1974385) (lf 105565599039546)) (node (node (lf 102266259726498) (lf 5903633720499123699724) (lf 102266259726498) (lf 102266259726498)) (lf 15101190345) (lf 3178765) (lf 8855473103149164445786))) (node (node (node (lf 1302673) (lf 137999715434522) (lf 1302673) (lf 1302673)) (node (lf 3557064724) (lf 118754235842586) (lf 3557064724) (lf 3557064724)) (lf 137453853434066) (lf 119858847760436)) (node (node (lf 10404369013426501148690) (lf 138001461477438) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8338874188302428700867) (lf 909835988728627270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108016365720846502) (lf 8855473069064303984668)) (node (node (lf 29140078338053) (lf 6493992579054663139336) (lf 29140078338053) (lf 29140078338053)) (lf 50033081294923) (lf 2007219) (lf 131953878499386)) (node (node (lf 792728653582860428) (lf 855785093665898508) (lf 792728653582860428) (lf 792728653582860428)) (lf 1080987069697294480) (lf 3178785) (lf 131956831289446))))) (node (node (node (node (node (lf 548869) (lf 137997836304392) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 7969849200743446724620) (lf 1433647) (lf 1433647)) (lf 5704933443) (lf 3195173)) (node (node (lf 1695919) (lf 138001460477978) (lf 1695919) (lf 1695919)) (node (lf 1098979476296319124) (lf 765699904562872352) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 6510338139) (lf 123157785346106)) (node (node (lf 18143888187405) (lf 16845832296) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 972888582535184458) (lf 55531042086981) (lf 55531042086981)) (lf 62129454243941) (lf 102266124582956)) (node (node (lf 12148056227) (lf 7453277314084833198088) (lf 12148056227) (lf 12148056227)) (lf 113813212455107) (lf 2056419) (lf 8412670166292385923136))) (node (node (node (lf 1409392645) (lf 1130484879725854732) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 882806691967041556) (lf 12819226795) (lf 12819226795)) (lf 119311307530437) (lf 3260721)) (node (node (lf 11879587985) (lf 1130514567882424352) (lf 11879587985) (lf 11879587985)) (node (lf 137451705688242) (lf 909815092638990368) (lf 137451705688242) (lf 137451705688242)) (lf 6510280736) (lf 136352864600136)) (node (node (lf 6375858207) (lf 1130525565549002822) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 8781541996272953114686) (lf 125907840311429) (lf 125907840311429)) (lf 7449698347) (lf 9150611975841031946284)) (node (node (lf 11879637157) (lf 7453367386077380771848) (lf 11879637157) (lf 11879637157)) (lf 112713566560397) (lf 991320) (lf 9150611991234194735176))) (node (node (node (lf 1188989885118226436) (lf 1130485979774369812) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12953460911) (lf 6493974572352735019030) (lf 12953460911) (lf 12953460911)) (lf 6510288981) (lf 3309929)) (node (node (lf 46732801187861) (lf 1130507971215212582) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356162593) (lf 7969885243834116915238) (lf 35738356162593) (lf 35738356162593)) (lf 57731139018789) (lf 1785946)) (node (node (lf 123705863954589) (lf 7453115184498247565320) (lf 123705863954589) (lf 123705863954589)) (node (lf 113263121064130) (lf 8781623065464292442182) (lf 113263121064130) (lf 113263121064130)) (lf 62129856897103) (lf 116560312827956)) (node (node (lf 1400875) (lf 6272559594774731063308) (lf 1400875) (lf 1400875)) (lf 1827023) (lf 3252619) (lf 8265123246295321624660))) (node (node (node (lf 774704907479523460) (lf 1130496975025029142) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 483379) (lf 909809595080851478) (lf 483379) (lf 483379)) (lf 136354476007636) (lf 126454307012636)) (node (node (lf 10604437650) (lf 138000118644778) (lf 10604437650) (lf 10604437650)) (node (lf 5033730115) (lf 972878686393663536) (lf 5033730115) (lf 5033730115)) (lf 57731273252903) (lf 8043555121041219354652)) (node (node (lf 11208532131) (lf 101164196773896) (lf 11208532131) (lf 11208532131)) (lf 13490512069) (lf 7584153648) (lf 8265096210403906191418)) (node (node (lf 26941055082509) (lf 7010483400919983849484) (lf 26941055082509) (lf 26941055082509)) (lf 16175079629) (lf 3162383) (lf 125359358771296)))) (node (node (node (node (lf 1204357) (lf 1130496974085505032) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 5903633724897170210836) (lf 7449485359) (lf 7449485359)) (lf 14698586323) (lf 3227943)) (node (node (lf 2214731789) (lf 138003205521434) (lf 2214731789) (lf 2214731789)) (node (lf 4228276247) (lf 855785095008075808) (lf 4228276247) (lf 4228276247)) (lf 123160269373646) (lf 125357211287616)) (node (node (lf 10738704524) (lf 1130514569895690302) (lf 10738704524) (lf 10738704524)) (node (lf 112713432342723) (lf 118759604682840) (lf 112713432342723) (lf 112713432342723)) (lf 62129454243913) (lf 109962706092076)) (node (node (lf 15369347237) (lf 882806691161735176) (lf 15369347237) (lf 15369347237)) (lf 981897982156300482) (lf 1859763) (lf 125357211287616))) (node (node (node (lf 9463472261) (lf 1130493675819008012) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 8191246162823429537812) (lf 16040583343) (lf 16040583343)) (lf 1098997070630109380) (lf 3350935)) (node (node (lf 1543675923) (lf 1130494776941264932) (lf 1543675923) (lf 1543675923)) (node (lf 4362592315) (lf 7305703376888051138596) (lf 4362592315) (lf 4362592315)) (lf 15101272225) (lf 126457528238156)) (node (node (lf 12819095703) (lf 1130525565817438282) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 972881980096708670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6577274922) (lf 7084387492795500675124)) (node (node (lf 11879637129) (lf 7969885227341442498568) (lf 11879637129) (lf 11879637129)) (lf 15906480269) (lf 1121531563521802424) (lf 9150666034429723279432))) (node (node (node (lf 13490069641) (lf 1130494775867523092) (lf 13490069641) (lf 13490069641)) (node (lf 11879686289) (lf 855785094336987158) (lf 11879686289) (lf 11879686289)) (lf 8120967257) (lf 3252619)) (node (node (lf 117108525670547) (lf 1130522264866586662) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362469408) (lf 8781650069469870669862) (lf 4362469408) (lf 4362469408)) (lf 57181383196708) (lf 136354475212896)) (node (node (lf 123708011454621) (lf 828743704423596040) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457663250626) (lf 972888577166475338) (lf 126457663250626) (lf 126457663250626)) (lf 132507192058031) (lf 9150593965840568942644)) (node (node (lf 10994520702001000833058) (lf 7231790286609372577804) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 16040714443) (lf 3318163) (lf 123159530176596))) (node (node (node (lf 918828892453707908) (lf 1130511268676403222) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550824099) (lf 891800691847462938) (lf 12550824099) (lf 12550824099)) (lf 1794139) (lf 105564659515436)) (node (node (lf 32437539397651) (lf 1130511270421233712) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 1071961177267748926) (lf 14161584323) (lf 14161584323)) (lf 131407143526567) (lf 8043618171436002656284)) (node (node (lf 11476983971) (lf 7231844327605877866504) (lf 11476983971) (lf 11476983971)) (lf 119310502125705) (lf 132507124990128) (lf 8412697184591615311930)) (node (node (lf 97318390292645) (lf 7305649320498383061004) (lf 97318390292645) (lf 97318390292645)) (lf 15101141137) (lf 3293455) (lf 8855473108646722584676)))) (node (node (node (node (lf 1597587) (lf 1130511267736879112) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 891794094777647124) (lf 4228243495) (lf 4228243495)) (lf 14698569875) (lf 3162411)) (node (node (lf 3288604689) (lf 1130493677161185312) (lf 3288604689) (lf 3288604689)) (node (lf 16711622837) (lf 7969849211738563002400) (lf 16711622837) (lf 16711622837)) (lf 123160269275294) (lf 1572928)) (node (node (lf 2214846491) (lf 1130534361105285182) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 130854232637544) (lf 125907840311491) (lf 125907840311491)) (lf 66527500738633) (lf 8412670155297269645356)) (node (node (lf 125906229502117) (lf 999900281473581064) (lf 125906229502117) (lf 125906229502117)) (lf 119860593516738) (lf 2007269) (lf 112163608428616))) (node (node (node (lf 10000375941) (lf 138001058463756) (lf 10000375941) (lf 10000375941)) (node (lf 62125695672337) (lf 999880488116797460) (lf 62125695672337) (lf 62125695672337)) (lf 1098997070629994644) (lf 3211591)) (node (node (lf 10134659219) (lf 1130507971080994852) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405471) (lf 8191246171619522560036) (lf 106115691405471) (lf 106115691405471)) (lf 843875) (lf 123159530176596)) (node (node (lf 1318945) (lf 1130534363252768862) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1071961172301643838) (lf 1630279) (lf 1630279)) (lf 15906676941) (lf 9150485879449511854132)) (node (node (lf 12416491657) (lf 8191327221019652587528) (lf 12416491657) (lf 12416491657)) (lf 5302214727) (lf 2056379) (lf 9150539935839179931724))) (node (node (node (lf 9887652997286160605188) (lf 1130512368053829652) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12953460881) (lf 101165136936982) (lf 12953460881) (lf 12953460881)) (lf 66526426865737) (lf 98966515908636)) (node (node (lf 117110136348821) (lf 1130500274902138922) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288670369) (lf 999900283755282474) (lf 106115288670369) (lf 106115288670369)) (lf 1099008066820260004) (lf 136354743648356)) (node (node (lf 1008911880453079196) (lf 8191020976244990836744) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 40136939708425) (lf 1071978764487688286) (lf 40136939708425) (lf 40136939708425)) (lf 131957436039342) (lf 7379562422871689527354)) (node (node (lf 95669055742114) (lf 8191020978444014092300) (lf 95669055742114) (lf 95669055742114)) (lf 13893214409) (lf 3260681) (lf 9150593986731289870426))) (node (node (node (lf 647199) (lf 137998776467478) (lf 647199) (lf 647199)) (node (lf 3557179428) (lf 118759604551706) (lf 3557179428) (lf 3557179428)) (lf 50033349713947) (lf 136350985551916)) (node (node (lf 10404224882845128286226) (lf 1130525564072607792) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 15235342531) (lf 999906881764573252) (lf 15235342531) (lf 15235342531)) (lf 131407143297191) (lf 105563585773596)) (node (node (lf 15235113123) (lf 8191075019440519381000) (lf 15235113123) (lf 15235113123)) (lf 14564270217) (lf 2023669) (lf 125356808634426)) (node (node (lf 130303739125901) (lf 765688909446594572) (lf 130303739125901) (lf 130303739125901)) (lf 1008919579920498832) (lf 3195163) (lf 131956697071716)))) (node (node (node (node (lf 872488965) (lf 1130525561388253192) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 7010483405318030360596) (lf 11879702695) (lf 11879702695)) (lf 48384216547396) (lf 3309867)) (node (node (lf 1187981) (lf 138001058627616) (lf 1187981) (lf 1187981)) (node (lf 34638576115739) (lf 882793494874718240) (lf 34638576115739) (lf 34638576115739)) (lf 6510329944) (lf 123158724870216)) (node (node (lf 2080595991) (lf 138001863475268) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 7453376422963449479230) (lf 117111478853765) (lf 117111478853765)) (lf 13282196222757368004680) (lf 8412697176895033917484)) (node (node (lf 1324114368627269666) (lf 8191210127429340741640) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 42336164282380) (lf 16645021926) (lf 9150593976835685220424))) (node (node (node (lf 13221666949) (lf 1130514566540247052) (lf 13221666949) (lf 13221666949)) (node (lf 91882494649641645491191824) (lf 855766396733440022) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6376022087) (lf 3260747)) (node (node (lf 14161207443) (lf 1130534359360454692) (lf 14161207443) (lf 14161207443)) (node (lf 864796144299262110) (lf 1071957877524906022) (lf 864796144299262110) (lf 864796144299262110)) (lf 15369789603) (lf 136353669906516)) (node (node (lf 87046201075363972919820304) (lf 5903588682303826657288) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736546106405347394) (lf 999906876395864132) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1957999) (lf 112162266251316)) (node (node (lf 96768164659336) (lf 666609712409772044) (lf 96768164659336) (lf 96768164659336)) (lf 7449731143) (lf 3187075) (lf 8855473095452583051340))) (node (node (node (lf 95118293082253) (lf 137998775828502) (lf 95118293082253) (lf 95118293082253)) (node (lf 8855301943827497320592) (lf 8191210135125922136086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 136903762026697) (lf 112160655638556)) (node (node (lf 954862087519248530) (lf 1130512369530224682) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 869299194036617376) (lf 7969849217236121141290) (lf 869299194036617376) (lf 869299194036617376)) (lf 1892455) (lf 136355548954736)) (node (node (lf 2617548835) (lf 7453160220494521352200) (lf 2617548835) (lf 2617548835)) (lf 57730333745221) (lf 62129856913457) (lf 7822320309438543102010)) (node (node (lf 1417261) (lf 7969669056758351577100) (lf 1417261) (lf 1417261)) (lf 16175079631) (lf 3195149) (lf 9150621008329054142554))) (node (node (node (lf 1433745) (lf 137999849668634) (lf 1433745) (lf 1433745)) (node (lf 101716973740197) (lf 122052770775066) (lf 101716973740197) (lf 101716973740197)) (lf 137453853434058) (lf 123157382692916)) (node (node (lf 1286173) (lf 138001998348358) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 972886383511928902) (lf 1613893) (lf 1613893)) (lf 1071983720075411622) (lf 126454307012636)) (node (node (lf 55528894341157) (lf 8191093033839028895752) (lf 55528894341157) (lf 55528894341157)) (lf 50032947060803) (lf 2056439) (lf 136351925076026)) (node (node (lf 1062946280693907620) (lf 891813890684928012) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1080987069563076752) (lf 3211553) (lf 136354877866086))))) (node (node (node (node (node (lf 286739) (lf 1130491476527284232) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 8191210129628363997196) (lf 3288719403) (lf 3288719403)) (lf 745555) (lf 3309861)) (node (node (lf 113261375897744) (lf 138001863180314) (lf 113261375897744) (lf 113261375897744)) (node (lf 1098977826827436180) (lf 7305703374689027883040) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6376087631) (lf 136351925076026)) (node (node (lf 88521223348365) (lf 138004682702958) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 999910180299456586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66527500755045) (lf 8043645201829859950636)) (node (node (lf 15369281699) (lf 7969786148149640167432) (lf 15369281699) (lf 15369281699)) (lf 120410416455883) (lf 2056403) (lf 116561118134336))) (node (node (node (lf 2483134469) (lf 1130485979237498892) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 891813891221798932) (lf 16040452267) (lf 16040452267)) (lf 119311307530389) (lf 3309873)) (node (node (lf 1319057) (lf 1130525562998865952) (lf 1319057) (lf 1319057)) (node (lf 137451705688234) (lf 999887085186564128) (lf 137451705688234) (lf 137451705688234)) (lf 15101321433) (lf 1638472)) (node (node (lf 10805829783) (lf 138001997692998) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 7969903271426765963326) (lf 125908377182341) (lf 125908377182341)) (lf 6644391979) (lf 8855473077860397006892)) (node (node (lf 12416508069) (lf 7969876220142187741192) (lf 12416508069) (lf 12416508069)) (lf 130305886871693) (lf 136905775325369) (lf 8855473093253559795784))) (node (node (node (lf 1188989885118226436) (lf 137998641610772) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16174686383) (lf 7305658333195195957270) (lf 16174686383) (lf 16174686383)) (lf 5973385289) (lf 3342697)) (node (node (lf 46732801122309) (lf 1130511269750145062) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738289045536) (lf 8191246172719034187814) (lf 35738289045536) (lf 35738289045536)) (lf 57181383442500) (lf 125359358771296)) (node (node (lf 123708011454623) (lf 5534689829625983565832) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035941177416278210) (lf 999907975907491910) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7449927759) (lf 8265123228703135580212)) (node (node (lf 25841543503907) (lf 6493920523659648335884) (lf 25841543503907) (lf 25841543503907)) (lf 1958095) (lf 3260675) (lf 9150566961834990714964))) (node (node (node (lf 918820095555379332) (lf 1130500273559961622) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550840499) (lf 972859989864153110) (lf 12550840499) (lf 12550840499)) (lf 136354006204616) (lf 131951865233436)) (node (node (lf 10604437650) (lf 1130534359763107882) (lf 10604437650) (lf 10604437650)) (node (lf 5033746499) (lf 7969849220534656024624) (lf 5033746499) (lf 5033746499)) (lf 61029808365607) (lf 8855211860285916020764)) (node (node (lf 11476967587) (lf 891787497707880456) (lf 11476967587) (lf 11476967587)) (lf 119310502125765) (lf 16175194349) (lf 8412670162993851039802)) (node (node (lf 26391299309604) (lf 7305631306099873546252) (lf 26391299309604) (lf 26391299309604)) (lf 15101173905) (lf 3211535) (lf 126458870415456)))) (node (node (node (node (lf 1335429) (lf 1130500272620437512) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 7305586274501646270484) (lf 3154468903) (lf 3154468903)) (lf 14295916739) (lf 3260711)) (node (node (lf 3288473613) (lf 138003608223770) (lf 3288473613) (lf 3288473613)) (node (lf 4228177943) (lf 891813892027105312) (lf 4228177943) (lf 4228177943)) (lf 1008928926708908190) (lf 126456722931776)) (node (node (lf 10537304204) (lf 1130522266477199422) (lf 10537304204) (lf 10537304204)) (node (lf 117111478853827) (lf 1071975470918910040) (lf 117111478853827) (lf 117111478853827)) (lf 66527500755017) (lf 9150503889449974857772)) (node (node (lf 12148056197) (lf 891813890416492552) (lf 12148056197) (lf 12148056197)) (lf 113263389532354) (lf 1728691) (lf 126456722931776))) (node (node (node (lf 10000343173) (lf 1130494775330652172) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 7969903248337021779988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1098997070630109332) (lf 3178821)) (node (node (lf 1812111379) (lf 1130496975964553252) (lf 1812111379) (lf 1812111379)) (node (lf 4362592303) (lf 792723701350400036) (lf 4362592303) (lf 4362592303)) (lf 123709958062240) (lf 136353133035596)) (node (node (lf 14966579351) (lf 138002266128458) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 8781623061066245931070) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175177957) (lf 7822320306140008218676)) (node (node (lf 12416508041) (lf 891787499989942280) (lf 12416508041) (lf 12416508041)) (lf 130305886822541) (lf 1121531563521802424) (lf 131954818023496))) (node (node (node (lf 109960827576452) (lf 1130496974890811412) (lf 109960827576452) (lf 109960827576452)) (node (lf 16174686381) (lf 882806692101259286) (lf 16174686381) (lf 16174686381)) (lf 8120901705) (lf 3187075)) (node (node (lf 117110136283283) (lf 1130525563401519142) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115691389105) (lf 7305703380186586021930) (lf 106115691389105) (lf 106115691389105)) (lf 125909316706469) (lf 1835104)) (node (node (lf 123708011454609) (lf 7305577260705321746440) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 999910174930747466) (lf 1646665) (lf 1646665)) (lf 131957436235982) (lf 123157382692916)) (node (node (lf 102815948431523) (lf 7305577262904345001996) (lf 102815948431523) (lf 102815948431523)) (lf 14966972615) (lf 3178761) (lf 126458065109076))) (node (node (node (lf 385041) (lf 1130512368188047382) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 87967909806106) (lf 12550824083) (lf 12550824083)) (lf 52232909905995) (lf 109962706092076)) (node (node (lf 50029725442067) (lf 1130512369932877872) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 891820490707484740) (lf 15235326147) (lf 15235326147)) (lf 127008828350631) (lf 102265050841116)) (node (node (lf 12013854883) (lf 7305631303900850290696) (lf 12013854883) (lf 12013854883)) (lf 14564270277) (lf 811091) (lf 119859250413626)) (node (node (lf 97318390292621) (lf 738667311682322444) (lf 97318390292621) (lf 97318390292621)) (lf 16174882961) (lf 3195157) (lf 9150621013826612281444)))) (node (node (node (node (lf 1597603) (lf 1130512367248523272) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 972858889278275604) (lf 7449468967) (lf 7449468967)) (lf 981901281160872082) (lf 3195179)) (node (node (lf 9731940489) (lf 1130494776672829472) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 8191210140623480274976) (lf 16711688377) (lf 16711688377)) (lf 122610177917086) (lf 112163608428616)) (node (node (lf 2214846487) (lf 1130512371275055172) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 7969876249829001691198) (lf 125908377182403) (lf 125908377182403)) (lf 66528037642313) (lf 9150539918246993887276)) (node (node (lf 125906229436549) (lf 101164197412872) (lf 125906229436549) (lf 125906229436549)) (lf 1679437) (lf 2007253) (lf 8265096218100487585864))) (node (node (node (lf 11074117765) (lf 1130507969470382092) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446929) (lf 765694402843852822) (lf 62126769446929) (lf 62126769446929)) (lf 6376071239) (lf 3227975)) (node (node (lf 12013707411) (lf 1130512369127571492) (lf 12013707411) (lf 12013707411)) (node (lf 864796144299262110) (lf 891813892429758502) (lf 864796144299262110) (lf 864796144299262110)) (lf 811075) (lf 125358553464916)) (node (node (lf 53330676293661) (lf 138004682096744) (lf 53330676293661) (lf 53330676293661)) (node (lf 5302198343) (lf 7969885260326791331908) (lf 5302198343) (lf 5302198343)) (lf 15906676909) (lf 109963242962996)) (node (node (lf 12416589961) (lf 972852293282758664) (lf 12416589961) (lf 12416589961)) (lf 6375989323) (lf 2056429) (lf 116561923440716))) (node (node (node (lf 9887797112474236461060) (lf 1130514567077117972) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174817457) (lf 1071957876451164182) (lf 16174817457) (lf 16174817457)) (lf 66526963769417) (lf 102265050841116)) (node (node (lf 117110136283269) (lf 138001058709546) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115624272048) (lf 101166479114282) (lf 106115624272048) (lf 106115624272048)) (lf 1099004218327990436) (lf 1867876)) (node (node (lf 1008911880453079184) (lf 666607518621007880) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 57730333745223) (lf 1080995317645164718) (lf 7527136375461634375738)) (node (node (lf 102266259734699) (lf 666609717644263436) (lf 102266259734699) (lf 102266259734699)) (lf 15101190349) (lf 3293449) (lf 123159932829786))) (node (node (node (lf 647215) (lf 1130534358420930582) (lf 647215) (lf 647215)) (node (lf 3557179412) (lf 104460584468506) (lf 3557179412) (lf 3557179412)) (lf 51683154083914) (lf 1409068)) (node (node (lf 10404368998033204142098) (lf 138000521297968) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 14161633475) (lf 107764488405060) (lf 14161633475) (lf 14161633475)) (lf 135805189808295) (lf 8043681221830785957916)) (node (node (lf 1351717) (lf 720650714149552136) (lf 1351717) (lf 1351717)) (lf 972888033719779464) (lf 2056437) (lf 8855473085556978401338)) (node (node (lf 97318390243469) (lf 7305703363693911605260) (lf 97318390243469) (lf 97318390243469)) (lf 1080977173958426768) (lf 3244315) (lf 136354743648356)))) (node (node (node (node (lf 1409359877) (lf 137997836943368) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 7305631310497920057364) (lf 12819243183) (lf 12819243183)) (lf 48384216547348) (lf 3178801)) (node (node (lf 10805715081) (lf 1130507970812559392) (lf 10805715081) (lf 10805715081)) (node (lf 34638576050203) (lf 7453376406470775062560) (lf 34638576050203) (lf 34638576050203)) (lf 53332622901280) (lf 125357748158536)) (node (node (lf 4228112411) (lf 1130534361507938372) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 7969885257028256448574) (lf 125907571875973) (lf 125907571875973)) (lf 13282196226605860028488) (lf 119858310889516)) (node (node (lf 15503515811) (lf 855758702970912776) (lf 15503515811) (lf 15503515811)) (lf 13758980293) (lf 2039929) (lf 123158724870216))) (node (node (node (lf 13221798021) (lf 1130525561656688652) (lf 13221798021) (lf 13221798021)) (node (lf 11216124835161333678096) (lf 972859988789903382) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 6376022039) (lf 3162463)) (node (node (lf 945853788350218387) (lf 1130496976098770982) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105565935485086) (lf 7305766428382346068006) (lf 105565935485086) (lf 105565935485086)) (lf 15504007363) (lf 1736788)) (node (node (lf 10625756967207516225552) (lf 6051162634893771505672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 113812943986883) (lf 909835983359918150) (lf 113812943986883) (lf 113812943986883)) (lf 7584211047) (lf 8043735278220454035508)) (node (node (lf 101166211170440) (lf 5903624713299868942348) (lf 101166211170440) (lf 101166211170440)) (lf 7449862223) (lf 3195139) (lf 126457528238156))) (node (node (node (lf 112710479126669) (lf 1130491477466808342) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 855766399552307222) (lf 1466419) (lf 1466419)) (lf 136904298930377) (lf 119857237147676)) (node (node (lf 954862087049461892) (lf 1130514568553513002) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115221553312) (lf 8191210146121038413866) (lf 106115221553312) (lf 106115221553312)) (lf 57731273482279) (lf 1966192)) (node (node (lf 2885984291) (lf 675614717875765256) (lf 2885984291) (lf 2885984291)) (lf 48933166948361) (lf 7584202856) (lf 8265042167208377647162)) (node (node (lf 26941055131685) (lf 855760899175301132) (lf 26941055131685) (lf 26941055131685)) (lf 15101173961) (lf 3244301) (lf 126458467762266))) (node (node (node (lf 1695889) (lf 138000118136858) (lf 1695889) (lf 1695889)) (node (lf 99517816152213) (lf 738678306798600224) (lf 99517816152213) (lf 99517816152213)) (lf 137453652033738) (lf 136351522422836)) (node (node (lf 18143888236565) (lf 138002266783818) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 999907981276201030) (lf 46734412161093) (lf 46734412161093)) (lf 1108012517094375590) (lf 7084387488397454164012)) (node (node (lf 55528357404677) (lf 6494001586253917896712) (lf 55528357404677) (lf 55528357404677)) (lf 6107537483) (lf 2023651) (lf 109964048269376)) (node (node (lf 1062946280693907596) (lf 972878683977744396) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1728595) (lf 3244321) (lf 136355548954736))))))
set_option maxRecDepth 524288 in
private def p25919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f6460dcb99124930164838bf117aa08a40e585b5180a0b0260cc5b3077e2dbc4714c1791122e644454c11982201e2609c3c1010d241e48381a70b6a304c0948c1585be0ae2609c22917a130462f6823d181f17343134c0d800a0cf2605c20d177d241e11485b5120e0b02604c87f023a2192603c1071771212e07e80ff00ca00d44254be3804202445e2c04300f21b9637285ce920f072c1148907178a30140948131022616d42d985850afa0ae40d182c309f22e645f14c05825204c408988d511c6226410683bf012a01e42f285bd0c3e08342da82b9058608fc601c55d11c9300632485f8978b005c00785b70452241c0fe81cb0b6a16cc15c8bb305820b0c0328083022604c4096812901fa0e545f18bc497cf14944384be38a4a2f625e2cbc510c92f6610988f11172229449681df012a0efc5df4bc59132235443f88e311be025410680b1077e11cc5f349078b6a2f8a0e5c5b70b6a072c5e2890704522f640fe8be382da076a5e0c5b517c5241e5e281cb0b6e16d44838113178222ac5ed81fd17ff08941604907920e23e45ecc5b517b20ae2483cbc511a6072c0ee85b7046207f41128bff17e602544558be1120d2ffe1128bb307662edc043813112692fce10485b517f62efa5e2cbc502262fcc0e581f111ce07dc47c8207026224d45db81291156025403c85e50b7a187c0ee823917fb16d45fdc2c305712f162da8bc517f308a41604bc597e6072c0fb88f917f2208404981f111ce234c0b08bc501fa224c01b8bb300ce081c0ee85b505720b0c11c861f0b7a0eac1d185bb0c2a247c49881cd00460b94076800a8c7b18f43044bc5978a2fec5fc882097f72fcc0e581f111ce2f4411488d302c207dc47c82070b6a0ae4161833897f306d44834bf78c9e18225f9c84303962fc45ed88ab011a16dc5f988e704022fdc098812d126a21dc4498101176e2f045eb8079041e06944694bf783962fc410f85b517b20af25fac6510be92fce42181cb17e22f6c455808d1782087c0ee85b50b6607b40ed88bd002e009c449810100aa176c2de85f317e60af40418131025a0e5449a8877126202c423980f697e7072c5ec8bf18b6e16d40ff8203044a2fb25f7c20317db059c0ed4beb8c9e18ca5f4c5f50ca2179a5f3c0f70bea17045f2c5e700f12f6e09485b5043e0b4c15e41cb8396241a5ebc0b117b5072e2da8bd717c2072c47c8be3859e0ae25f0c5b502520b4415e41cb97aa239c0e581df117a0784421803717ae22ac5f080fd176601925f0c0951782081c5e88131025a24d443b8893176e2f7e058807917b717942f385bd0b8217ec2fa813b090a03da5ebc1cb17aa239c2da807d040a08a410f88d311f205840ef81e1117a210c01b806501fa0ae416182d111560ce40da8820978f02d40724339812a2f0409c85fb0bfe16f42e285e50c12174c03c819d0096010c26e8339004624a45b8891e8c7b193c2e745ef8bfa19442f741cb8b6a18f40e582b88c7b16cc5e3807b026204b4094893510ee224c058863d17b517261cb8382839716d416082c317aa239c2d985b517ae1c0c0e58bc70b912f5e5e38bd511ce16d438281cb17be2f2c1618bd70b9301f4042821f11f2172445582d1120d2f7e2d98131025a24d443b889317bb11cc5edc931173211044944bd797ae2f66167890697af0b0c5ea88e70b6a1c140e58bc711f22f440988129126a22ac5db8095177d2f562da8bc897a70e8c1c84bd18b6a0b025e7c5cd0c212f3630880790b9a17b25e5c5b505712f2611281d6978f2f045e2c8ab120e2f0e2da82d105712f0608a8892977f08e45dec0791777187c372c64f0bc917262d980950472187c31285bd0b9217943008079176e24d42498499027a216c449463d912622ac42d8bb70b6611cc37280f7021a042c2fc803500d217241cb863d07060b941d5891e90b703f407f810110b6210c5dcc03500c92ede2d983bb076e2ed64948b9912612ece2da807b176301f41604a6383222e5a15dc5850afa13ea15cc2bb01020ae218cc5b5045a156404182bc82e3165c18c842c82df05bc0b8859094c3298c52384e314c116ae2c982970b5516a62c9845d0b512ebe0428494975b164c2d54bab8b2616a212dc5b5054a0a9c13681d48493096c12480869753052402f810c8af316142bc85b8974f08940e943fd844607521f9c3f300fe0ff25d2c4471747100420e4ba1801a0054195416982d2059c1544b9f854a0aa45cec167173708940ea4b9987920bc41ca4b978b320a441414b95816a03625c9c23b17231824327861e855316d41544b8f80fe020c0a94b8d813e013a5c5c267050505ae0b4816b0b212e261e48344970f0a0406c4b858b52166c1a64b83814e2e061ba804e96ff0f4c04345af8b3616ba5bec09f06e6013a31fc46d16de2dd20acc64f0c7d05560ac807b02a916c622f85b096f7164c2d84b79878a0fea5bbc2210aad2dd640c847310392dce2cc819109b52da61758b6896e30f0c248c36505d20d1a246c491010612325b7c12b09560f142494b6d87860dac1a34b6b81460dc40274b69873e0f041c64b6787860dac1a2447786fe11da5b2c16d03a52d8e29c85b888f30dfc23c4b6189ea2d621edc3db07da021a5afc40f082200625aec5410a8601e25adc265055a0a825acc16d0446068a5abc485080e11da0f3c23303cd) (q (ReplayFast.packedGroup 6 0x32d610d88be996702d463b41ef8b6a07bc0eb4c41988201e25f4c29f00f22fa407a4cb191aa0a7c4754caf81fa04046518834995b16d40f681d89957309c09c4ca9853e03d22a5c54b0b0a15f41e184f8994f16d46504ca58c3a190c2f14ca3813607dc6264ca182da088c0ed46e580f21b940224c9f8ad2155264ec5ed00f1326e13182769927324c48a4c99872a243264bc911192b11044854c938aba244a648c1a711f5323e0ed88d8991b23ec0d381ab116a077c4754c8b8fb62432644c90d07722452643c3610046011a642c22d1907087c0154c078132301a640c3ab00d131fe43f852511152dd6201857284832dd4402419b8336090263dc5850afa31e627f855897e70f1c0434be1840e082445f4241846200ac11685b51796307c16f419b97aa08c42da819b005608b45f08bd10106044c09885590aaa156c5f981af09ea1ef415c82c30482188c32685d30f7a31f41038bbd18f2249440e8c7b126531f640688e511ba31ee1ad804a98f30eec1db881718e624825f9c5b30b0a15f445f8897119e13fc103809517322ef41db88ca8b830eec1db85c0977301ec5dc484990922fcc41280ff10512fce0828101108d21264248879020620aa5ecc0951055066e63c8bd918ea08b45f0819b17aa16142be8bd117e601ec041808f012a15644158c4b989613fa63ccbd918ea08b45f08bd50f7a2fce1168209033616142be8bd1010604c42ac85550ab613fc19a8bf3177a31841db88e298ef04b40724bf3845a08245f983b30ab2155426e855b172630a25eccc75045a16d45ec4c75846200aa635c26304e918563278614987b30f4635883098e71f6c632c01d008531862d988df1732237262cc5b307221f6c1cb801d00ad315e326860c987b07940f088ae984f17fc60ac64d0ba5302e2d988191732205a3bbc5b307720ef42e0c8cb17322322015c5b5057230f448385c11196072c0158c27182a318445f85b3173223241de857d0b0a140c62c88630b6e16d416182d1112e045c605856d11a207242ae84e10eed30562d98b9911920ef443185b5182a0ae462f82c3044a319445f8c1d18ad30f62e081cb0056241c2db85850afa15b427d8c3d18ab1bec4974c3d8b662e6462a8c3d0e5230345f84c3d8b662e6462a8c610db2157461e81c911c931862da85b318c131c60538c6f895a055a636c093011e30344004c61844a076c00b83951813020c1604bb38882238a3edc5b317320e441d1883a8f7b025404988068b83072c29281cb005631842e08bd5120e16dc2c2857d0ada13ec47286fb8aba138c36c45c18b82072c1dc8c27005608342db81dd0df607f40da88e5101a15740498c0917791bee5f881dd176631840e583b90056241c2db85b30b0a15f41128c5f18da2fcc04a88790ada13ec454855d09c61f6c37d837f00c61ef2636c117023a21e25d9cc6103960ee4613802b0b6a1494432822503ae317c0ee885f012a217408a8bf28b83309c43485c1023a220a2e0cc1518be08942da82b905862ecc63081cb077200ac10685b311ae307441a888301622dbc48184730b82024c408802d170610e448045c197e601e40ee81df0bce22cc2e080370bea019407e80f698d7077c4164c69805e2e32633c01f0085319608e887c98c3072c483802b184e3184631c525117d318643183b9041a16d411281d703ba21f408e8c5f112e02545de855d11a1317e2da8c1e98bb232c27489208bbb19442ee4bbd977a08ea62dc4e111a131660478c57981a20ba62ac4e909c6249a629c5b310fa222c2748c5197322222627c09d189b00dc0324c4b805a31261b5804e988f053416f4c45879e3012621c115020201e402b8c418bca193c2ed4c3f805a019261ec5b50ef11bee2da85b30fb61ddc07886fa9877013c612c02d005e043a606c3c1184917361dc83bd124116f630486110b7a17342e78639181917162e28c398bd201e261bc0790bca17a42de85c50b9e18dc606cc0d008d30d6326863698670674617c15b03b52f0e4538bc3120530a60b0819c805700ac613c12d01d530962d98bd2805730a4015880f0122309c44d402b839630940158bff18520224474802d11aa16dc0da81fd185e01a2618c1c90eed30be1d1852511e100ae4338c29011230940e589071182085c2c2857d010204c409488f51102226c0588091101e30540da84fb11ee138c0154c158b6a3052015c02d0b6e16d4458815d033a182c2e085bf185e005c17081db001607f40158069075623b2617cb6d185b11044774c298396308c48388c1042e16d46148081022601e42f485c50c1a23dc271819d02b605840ed88d49853241c46081cb17fe23545e8808502c2085c61688811846085c30685c50bd201e40908c0511e92ffe2da8bfe984f16d461382b8984b072c61189071182085c2da8bf110662f5446a8c29185e309403c82c1010a16cc4408121092e23d2617c161042e17a42e2860d185b0674615c4e311ed30a62da82b91066023444d8c2785a223a2612c113025201e4046889a984716cc1dc83bd184323c45cc88ee980b16cc24b49078b6a08a44838bd982260b02483c1cb180a241c11485b517b2307e09482c097b316d460a8213045216d40d381af05720b04161813117b2307c60e882b105a2f8c4004c1f913622c45f1880e983b07840478c0a97b316cc1dc83bf077a) (ReplayFast.packedGroup 6 0x24342398759049e075c38381c911b1230e64780e30226020410b83bf17ae3304461819d0c22190c2f6807911a2022c486883703de307629288d897af085c04980790bca17a4327864d0c3e183411f853f03392e46647811300f602042da814305aa33040498209170e24541df8bbf03ba075c46c8c1d03be20dc62688b4970f082404180810ab2155426e855b033a2e4411f453d81020ac416382e50106317c5e5853d0412083c10b889b113222ac5ea82510aa914f604180810b6a2274167889b012614f445585590aaa13742ad823f0c461934306819d185230ba3bbc1db113114f629e802a858f0ac43bb82c710a704ac098889e858f020407182b10eee213416182e5010616d45e582c70412083c10b8853198123361a3834f008d0b1e64788cd033a184432188d1121a0edc16348d18b663252466c083010213742ac89151187138c48942c7822617b403c8093058d214e46c891503ae093c2aa484d9222317c4534777851e0b92396c1dd03991a0e447812b10f10b9615880810b6621f444b8c5f0256231446782e50a8a11cc4658b99088223222a2c5b30b6a0ab43b742e58562225c09588cf0b82020462f88c510fa044c04185b30b6a0b9446985550ab6151445f81db03ae005c0ee8395119611cc31282511182024c1058c108c4b16cc3c445458562225c0408c5f118a21f42da829f0eb60204158889718be2314108808305ca234c2aa855b0256233c2e081430a8a230416a88c28a8b044c03d8093182207740f081df105e313445642e58562225c0408c5f118a21f42da82e5117e0a7c34442e58562225c09588cf0102317c46282190b8221f408980830b6616d40ed81d7002e07741ca88cb08e61e2446182d51182024c5df42b190a60ac417285451782230a2a2c2b10262214c17288cf0122044c04180810b0a15f4015855911a213fc19c804b0086321c1a783630036007400f88c7119a20bc42683ab05d210ac19543398ba619342ff8683027d0b96098809105ca1ddc39685ff0c02193432485d30c1a17ac31280430122020c040804b069e0ce45f688f5041e30a422084dd069623ba19cc01d0006006c0488113010602041048b87047e01e40ce80fd0ab615142aa8338970f044c041807b0102082411c823f00f206740ee855b0a8a01942aa88428e5b044c048813901fa04fc3bb82e5026201ec5c381010e5a188c341864d107e22ec2e9803700ce010c01183ab12352e1e341888e90b300ec5c347778b6a0b940488113010233b42e9864d0bfe188c09f81390e5a2204104823903ba077c0eb887e8e5b03f409880ff02021a0c47a883f10b2082411c81dd17711a0e2d985e1890a1b12172c1310122020c5e08883120602c417288b30042057467685cf0c9e16ec00582e1088210e447e890106d20d12172c8830122044c0418cad195e235c09c8bd7041e180403c8649076e0eec2f08c5911fd0ac609a80e30266214c04880810b6a0b9443e88c5051a33c441782b101fa03fc4268bb919fe22fc14f872d0eee1a0a396c87d118a22fc14f884d118616dc2da82db03fa0a0413b872c99ff07740f781f1118222b41058cf9804208e40218cf3982a188a158ccf1105e21f44298091022602042da8139066e1804158829f0c9222fc31281d703de077411c88c099e321f44298091022602042da810102720cdc300829f0c9222fc2f081d703ba007402a47778226020c04081ef194622fc4568211053e057c19b80ff109a2ee40ee8251039a155430b88d30ca21ddc5f24337816233dc07a42e5826a0244089808301020a3c44288fb191e02c417280fd021a33cc09c82db0bfe18040f7864d0c9223642e185d30bd6083c03c8cf1008a002c1a7833705c20d144854cf1804206c445a42e5851e0b92429c5b505860ae4678828f19e60b966478cf9110a02c409a80e30266024404185b310a601142e7864f0b76002c1708395091a243424c82e490a701ec00d801d004620dc67e890885cb22140488113008a173c2e9864f0c9a16ec2ff800b02760b944298908991f02042da815b02c2323a67cc13501c604cc2d9834f19f224241af890f094e123267cc13501c633e4099485380f603fc0808853106e00d467ec3ab00cd33e604185b3091a129c487843b19f6242a679c5b505720a3c09a80e30266024408980830b6603f4679813b0bfe19342e98cf9069e1234253890f08760d7c485890919f70ba41a24cf3826a16d415c80e3026616cc6794cf98122012a67bc5b30bea19442fe8cf5827633ce24c848c99e30b0c2da82b9118a33be156868899db00840214ceb803a040402a4ce98ab223e2673c211040e23aa672c08301020ed41dc8925126a338e27a855899c324d466fc525125917062d985c099bb08644734cdb994e16dc2ad856d09ea237447788a3121608440498cd9858a08fa66bc5b311722e6422088b699ab11046304cd38b66243464acb99192933465f188ae999f020c04085b317320e54437801705c20bac0d1886d09ba33361aa833c985f30bc44c4ccb877e2eda664c8a51732228a663cc9f10ed33160f78826998716cc1db83bb10e22e644374cc191d60a3c433461d8bda0734321861c97db16d44588bed11a932f605a8cbc997732ec4494cad82ce32b265fc08507f532f609780e699770a7c4734cb9872a23c265bc16703fd))) (q (ReplayFast.packedGroup 6 0xce41038bbb00f10ce61588bcb0586329c0898041067231f2172cca711ca081c03c85e50c9e187c66c823f17fa244a158c1130106020417282b1025a049c30185550ab6230c3bb8897118a233c2e0809100f21794327861f186633644604c338106020464f86028eef020430182b1024e0b942da8c330eee229c04882c711ea0b145c3815b02c2076c4714cc382b618ca657c87f191f05843194c178b660edc1dd8c168eef230c04180810c06156426e85550562049c08985b3191e1ddc64a8633076e0eec6644c95812615a444d4777810216d40ad81610eed323e61988c301060204301855909ba155408985b30b0a15f42da809109fe0cd45cc8c8f02b6000c0b081db18c20edc5e24c8f8ab618cc0ce83b70c12193c2b4861f19b223c2626c079058a2eee5dd823e9867230c04180810c06156426e82b1024e04b41728113113e323c48880910c66306e2d983b7077624345ebcb991215230e04180810c061554158812d0b6a230c10a8209041e236442d88ea9187020c04086030aaa0ac409685b5118a084410588bf1182216e12781d68c070ac409686030c6b18d410b8219118918d646982151229180e31a82b1024e04b41728113010216d446188d31156245449a8bb700f2179432785cf0c06216c47381db03ae056c0b381dd117a008431980470302142449b485b9126044c5db80790bce194430b85f5010601ec2d9829f02c207340ee885b01ea03e4000847312620e441cb8c43119b303442148c38c6a0b942d988c3119e23341dc83bd1723306c49648cd919a238c08980830b6601e42f4864d0c6e14944968b99072a249417082eb09d2333448d48cd8226020c04085b30b6a076c00b815b02ce0e5445d892d00420ee4319807909ba13a42f289250c9e2332461c6350562049c09681130b660efc61982db1186313403c85e90c9a18dc5c88bd7112e23144658c9511812fb6162878897af2f5c096812705b602042d985b502b6057464781db17da226446f8c95858a11cc3c44bd7877e044c096812705b618cc2748caf192a2f5c45284730a8932be26e8083010216d448588d903b6005c1a64c9597ae0b14639854497af0efc2d9878917ae31ce23988f0989b0ac40968127077e044c04085b510fa221443c888110fe0b140ed815b17ad230e158812d024e30cc1df8113118621f44428879110205841628bd698670efc31a8113010616cc619887d189a21fc63f80790a4a2e641ca85e918a6222417082eb0c9a221c31b8ccc989b044c04180810b6a076c0f7801702b620a400e80790c66179426e84e90c9e2224466c5cf119930ce1588127010216d44618c331132076c00980e898670efc31a811300f217a4326863711862e442f586490c82179432785cf0bb602042da8c33189a11cc46f81d703de0774675883c989b18d415881270226020c2c2857d0912126c62688dd11c20da462fc4fb0695313604085b303de32b408686f9020233b44164c33877e18d408980790bd2193431b88c317220ac409685b30b0a15f42da83350a0630cc46288cb08e61dbc3ef84b5053a10f42b94c33877e044c03c85e90c9a183404085b509d230cc617c5b311be11cc3ef4b91810602042d985b506f20e5400b82e105d6076c46d88bf16ba3182461c3bf0c6a044c03c85e90c9a183431b85e50c9e176c1588127025a020c2d988c317320e441ca839705c20bac6068b91185e2f3441d810118b130be463882f0046040402b4bcd89d230a25c8c897114622845aec4e91999230e46188d18a4a2432461c5b30b6a0a7c3b7847308e2148c4658707851615ca31ac2b1024e02040488093011622ac44d882b03de303444c85478a4a2292158c2e50562044c04085b510c621cc3838cc30a8e21940ed80170c6a21dc10b88c30c66024c0458cc510cd230e04184dd09d20d34437463585620b9443980830b6a02042a3886510c6075c6618707022615642aa84dd0bc618cc104824f10cd18ce5e6819c8a8f0ac417288731986218c383811301060204107854710ee15642aa84dd033a184432185ed00f2178e049856910cd151e1588863041e0b944398cc317ce1c1c42e8113010616cc5cc8391072a21bc1cb801500220b8417584e910da008c1aa833d0c6618d431b864f0ca2193431785bf0bd20c1c0058079083202bc048808b108a217c413810701b50b96158812f10c604c4435812b10be020c04082e5058a15144338cc70e0e085404881130106151c30886430bda175c03c8381077a31cc4384547842a0674271887485cb0ac409788630e0e04c443582150256217c0488113010602042d985e3033a13742a3855910ce21dc274886f173221c41dc80790bca193c2ed82e5109b149443245478e0e217c0488113170e21dc2a38bd68e0f02042da815b02c2076c43245e3856204bc098886b10c604ac42f8091042a044c04180810c221824321864f0bda187c2f18cc1047e156c5ae855510ed178e09782b110ba218c098886b042a044c30886430c1a193431485e305ca219414f82b285cb04bc42e812b10be024404085b503ae07bc0ee8ceb104d0ac6172828f056114f62d983b9077a3322163c0830102327a158c53d110a0ac444f82e5191e038c0408853109a0b1c47d8b91118624543838cc101262e1a383c083010215542ac85b30b0a15f42da84ff1732) (q (ReplayFast.packedGroup 6 0x3d444a884b1059300e163830717ba0a7c093812b19c22ff62d985b50ede11cc220887097bb0ac46538bcb98fe224a2a3c54711552eee03d8cfc97670ac4653887f02262eca5dbc2b1194e226443f81131062043408086f911c62ece0978865066e0ab409c46f98b6611cc37c48c3824e04ac436cbb310c920e61088cdc860f1ba416382b1194e044c04185b307220e541cf8c0d072e0c1c47388db04321c0403c430785c2004400a86e90226084403c83070e02221c41c801d10da310c09388a090db110443647018bca193c2e78874860f1ba4089821100f2179432785cf060e04ac43a891a860f1ba4089821100f21794327862f0bb6043438088a11056008c1aa830700ae106406d88488e0308443748701025e223c48d88c3107d1c0610882ab0dd204cc380886d104e2174461c02318851c0615886e90226084403c85e50c9e173c0208701110e21d6011883586aa0112380c29f066e04040d588348dd30b1c19a82b1194e044c1de83bb047a224c47381cb126a303448a812b025e210c14f88ab10ee040419b42c7858e0102373c44110d5188642989110252229a19ccbc11205010615880830102010419c88eb025a04c4483886711ea338c61643398562329c02088d51102020c04085b30b6a0a7c19c8c2311f2155467188f711de0d6c1dd83b511ea23c40958391181a226c1f0810d1066040437443398562329c02088d5010602042d9833911de2e644788ce30b9b149447c43398562329c02088d50422044c03c85e90c9a18dc04185b311ee0d6c19c833d05c20b9c65c43398106020426e84e119d1010615881130106020402083390ab2155426e84f50ab6173410586e7024e04ac31087010f2224cc22088748f230d6c61b47018562329c105811300f2179c32885f50106222449288dd10de0a7c05880fb177a11cc0f087db124118862db82b1194e020c2d985b50c42222449288dd124e0edc14f892107221f6c6068b6907c207840ff891706c21c02310c5b70562329c04185b30b6a0eec1da868311c624cc496829f06b60e4460683e1107e07fc31046e78b9a082c0418081067215542db82b10ab213d426e8041194e044c2d985b510f2226445488a3053e0d6c61b83b5114a0e4460683e103fe20ac310c1e10e01173619c82b1010602042ac84f50082214c2e6889f1146229c096844110bd1736020885306720ac404180810ab213d40938129192e21aa29ec29f0eb510fe1dc853c86730ac465389070c06010408985b3067210fc44988ab1976049c0958877126a02c45db80790bce19442fa8bdd01f510fe1588041120e329c30183390b6610fc29285230a7a188443c86831116049c5cc885d0882222229ec5b30a7a0efc2e64621853e16d42d9876f00820ac408980790bd2193431b86e7024e1884203828c8dcf329c2db85b5113a069c44a81fd03be1c12310c2b1199e21c2146c28d0ae510fe089889910fe3064093812b00f2219447185e70ca217d466a80b108e6148407d829d087e15ca2e6c3bd02562e422a0cb9912590ce66538853113e245446c8911024e21ac2928cd285cb0ac465388d9010616cc010815f00160b842928c9880830ac404180810082155448382e506720b14649433980820ac404180810aaa241c09a82db05ca0ce46538603022616cc2db85b50b9a150444988e719761b8c3ac81ff177e0e0460689308a83044c2a045cd822624542a0c541177d0ce604180810aaa324c11985b50eb6020c04085550562329c65d81c918050b9609a82b1010602040208555120e0b6c1728791194e0b1464688d885cb0ac46538083010201042aa89070c0604d416d85b70f220b14172888500a2040408681ff0dcd0b9604182c5122a0b941dc83bd19150b960898bbc808316dc020856c847b173449483b51261010619c82b10226020c040855909ea08f40ee8041040e07841728131126620fc3108c0d0b9e24b43278ce50eef179403c42e5847a01040f081dd0562020c040855909ea156c08987770c42249c1728841076a30344974777847a01040f082070562020c04085590ab604d408985cf0ba6193c32685e50c4601e466d8cd9076a20dc37fcc0d1219188603d804b190e010c1ad89170036320441d40418562020c040855909ea0ce42ad8ca70082238c098860311b233646798c7c847b16dc15880830102156427a83390ab6329c089877703fe303411e88e311ba237c09883b50c062ef211ec5b70562329c3bb81ff181a020c040855909ea0ce42ad8113040e188409886ff047a0b14444888b076a3042310c2b1010602042ac84f50226249449683b5177908f610385b70562329c3bb81ff181a020c040855909ea156c09a81130b6616d416d86ff058a0a7c608823d0eb2188c31083810c9a194449789210ba6185c1ad81cd0006011a3bbc2b10ab604d4653819b05b6180c37f82c50e151bfe15880830102156427a891312160d6c11d86270096190c2eb46e3858a0a7c37f4339826a0ac46538083010216cc2db8339077e0edc1dd8c17176e31842ac84f51242249c1c88c0d16d21f6c1f0810d03fe245c08081e106c21b8a19cc55b0b6e15b41588ca702260ce430180790b821794327861f19b23242301cce7041623622e0c079177a1794327861f19b223640ef88b486730ac404180810ab213d40898bcb0586) (ReplayFast.packedGroup 6 0x329c1138c788083020404180410126022c05988811052303464f8bdc81670cdc2d985b50ede02cc094808101060ac402080930bc61b9c427829f122a022c3ed88d0909f020c15885e3066e02cc0958127194e16cc46e886511c610e447083690f360d1417488db06c22392373c55519c615a447743378082022c04185e30fb602cc0958127109e0cdc49686e7087224aa373c5e3016604ac04182b10082022c09482e50fb60cdc41e8921194e03b414f807b0b6a0da4256876107ea0eac48c8361125d0cde2f180b30256020404182b10082024c04586e7066e329c29280ec8dcf20b42aa45e3816604ac09481270562329c2d985b50bc621b416386e71221178e059812b024e04a4020808b0562329c425884f0dfe0a7c42b85e310a5215e2208855981a20fa429cbfd1259178e1588ca70082022c059812b1096178c239852512691bfe488883708e61bfa427c43f181a209a425c8e3106211cc60688de8bc702cc09581270082024c04180810aaa178c2b4844111e920b62b4883311ea3034639472d8ad22352059c0410122022c4158c0d114a0ac465388990166149445540b3808202440418081192a1552020c2b1010602042d980b3008222245cc8ce317b9174e45188690479010602081328a8f242c48a8b9911a10c1e2d985b5058f0a7c3b741338b661b12020c0b300820ac465385b30266049c094812b05ca03b4163830717320cdc21f8525125a11c4416443f90e611cc4384337926a11cc3104307835623f2099c0b30562044c04180810b6604cc098812f060e212c39685470ba62e646718c89053e213c19b843e909f21dc1dc88708ba704bc09880b30562329c08988a319ee174a2a3cca711ba338c2a3484b90960844109890b19c62452425cca711b2237467188388e5b0c1c099812f026202cc1588ca70226020c04085b300f2179c32885f50ba62e64671872d109603d40588be710ed212e09983070e5a179432785fb0262044c2d9829f19ea227a396c5e50c9e17ec09882b1194e23645d988988ba721bc46e890b016232a2183c307058e174c21fc43f1155174e1588ca70166151c03b80ef01e203f4020808301fe040439683b90fb6215c41e892119462ee445c81dd0042057c0e686190c9a170c2e9800b008a0b84422c34f06891cb61c086208dd319342e1454798c20ee44734307826604c41588ca70dd20c1c41c8bba860f04cc09886e901e203f40598041022616cc03c85e70ca2185c42583071732151c07880fd025e04c405980410562329c07f81010e5a101c42285230a4a0a344864845922a1884293828c8e5b21144138ca30e590c1e07e88a301fe040442a883b19462ee418388b690970ac4653811300f2179432785fb0166010446c8c6111322edc6518cd08dd303f405980410562329c08980830102338c45188dd12160404108883b19462f8c45b4133816601041588ca7022616d407688530dd204cc43081cb042601e42f2864f0bf6212c42788af114d213e42582b1194e02cc07686e9026621840e582130082214c08985b308e6213c5cc88a517be21c2427c0b30226228c5ef886e90970ac465380b301da1ba40998861039616cc427884b1249213e07880fd0562329c02080b310a6044c07686e9026621840e5821300f2179c32886170b6611cc4618b99114a21c407f810110ae20f46518bb903ba213a461c4730106228c490886982021f6a430c041056204cc5e080b30106020467188fc90a7020c04085b3193e332c4928ce50a811ba61588ca7016603b409686e890972e6466f46e985ca0a7c2da86888c4316cc5da42e58b66242c4888b9908e62432076cc6108e6238a059c2b1194e044c16386e90166224c43f884b042601e2059c5b30c4203b42da876f0c4203b443080b302260b94434813110a60cdc43548698c42218437482c70226230c434807891870b9431088c285cb188407782e48c43218405981350c4103b6076886101661ba416382b1194e044c482807910d204c45ddc8d904262452434c2b1194e04cc43481ca920b02cc08985b30bca193c2fd88c319ea214a461c5e50c9e17ec4308041022616d40998bc1113a22be5fd813890c302cc16382b1194e04b446c891511a20ac465386e9022602cc163891511b2084c03c80830b660e5438082eb121103b605980ed05ca04d4093862182521b9c31042e585ca04c44304869842621b2430c2e5025a01045e088690882240a172c0fd01661ba416380410562329c08988d9122a227c109810100f220dc2f38ca30ca222d42df82e4909f07340af88bd1176149466b484b858e020c2d98bdd072a1c041758886906b0e5c1c8482d8a460a32396c865104e21845dc830782be1cb2059c2b1194e1ba408982c7107201e42f386510bea179432785fb0b6616d41838bdd105a239c46f88c311322edc41a8bb311c611cc3b780f70a420a740598572906b179432785cf00820ac465380fd01fe328c42788af006a00845dd883511b520b6163830717ba0ac465386e9022620e403c85e70ca2185c14f884b039a0774416484b858e0ac465386e9022620e403c85e50c9e173c020800310960d6c023482d98060b1c1838bdd053e0ac4020882d06b6212e0d58904905b0ac465386e902260b1c41c80790bce19442fa85e50c9e173c020807b034a011c000801d0042)))) (q (q (ReplayFast.packedGroup 6 0x1e42f586490c561c041598c0d16d20f0437281ff0722021c3bd870507c608cc476876106aa23ba396cccb042201e42f2864f0bb623e42d988cd0bc707841e082e5906a148a076c05b051a03cc2f180ed05ca022c37f821f02c50b96079828d00b6178c07685b3010a0e5417582e1040a332c09080790bd2193431b8c8301e60ac417288c516ba2422076c5b317320714155829f045e15f42c285030b6a03b43bc853f048e1dea076c57d0b0a140c07688d28bc70a3402085e308e2058a2f1c05b01e6178c2d9828d17321cb441c8ccb02420ac410980790bd219343068bcd0056231241cc02b12151cb61468701808211c22f1c0f3051a016c14f85e30b6a15f42d98b990b0a140c3bc853f0ef60104372c3c10e59178e469857d0b662e642c285030b662e64076c0ed125111c61e083a38152021a076c5b50ef2139449b405b808216d402d80ed194e2fe446c40ed81e6016c158828d199604842d980ed07460214102822504360e5417288c511d60bac274809310c224221d1c0ed051a16cc2da85e28563072c48a40ed80b623642e280f311ce22fc10b828d0b6602141ca82eb10d9016e14680f3199604842d982b1010a08141ca82eb00b6329c10e80ed11b62354011835501261b9202dc28d0b660ac40428395002e08142da83a30436076402d8163981a22da02dc1dd01e615f42d9828d17321614281839505d60e442388ccb024216d403c85e50c9e173c3808c0d00b61de429f877b07ca12143b8405b80f2179432785db0b660e441cb80f1053a016c62c882f09d2058a380c92910ea247a1d1c0f311ce0e8c045884a85630a340798ccb024216cc41e82b1194e03b441c807916d21c0446d483d8082022460942b181e60aac31a85b3051a332c09085b500f2179432785db05620e8c2f1c1db002e152e1e083948a47007402c43a381e6332c09082ab0c6a01e42f2864f0bb615f42d9828d1732161428185b501da22fc274877901e2212c1e0801d106a015a158c5b30b6a239c0eb81db03ba005c0b38393117a0e5c1d1802100b2210a146c4730562178c239854b11be03cc49884710082148c14680eb087d152e158820500fa03cc2398ccb024201041128ca70436243446588f1012601e42f385eb0ca219242fa862b0a960acc14782c3058a10fc452815101ca03f405580f48a9703cc665812105620814239821b11e2024c65388cb126208944868471053a058c271892e82c718cc0b18572856311cc02085b50562152c4298087015220f22a5c0f308e624c415888df0426332c09083c3117201e40488093114a23c45ed890d053e22bc1e189210b6a152c49784e10ef122e607984730562237c02085b510a617b4321864b1262084c665829f0786248449888af0ab61524270892e915f16d42c2857d0ef614fc27c877889bf24c42c2857d0b6a137a2f1cc851219137e2818c5d0ef10ac623980410b6a329c0ed88cb00260394160843f051e2432079c0410b6603cc26f82b117320f342f18395124a238c175891b00460d54606883f011621a41028221045623d446781e102c207340238c150c3121a61e6872d0aa90ac626f892d05620814110822b045a089c47a88cf1222238c0498161023e21a4492838100f218cc2f284dd0c9e2dc42e7891b190e24ca434c3b50c66139449942b1878e137c49680410b6a15542b488f50dce24cc47182b1040e024c2ac84dd0c52249467188cf02c20e04319462981260ed43c842b1823e0ac2313c2cf120517160208bd089bf04843138205044208ac11684df05ca23ac46288a31225137e313822704560884102808508e211cc09080f30b66137c5cc8391181a0e7c1ca82e110da22dc2e283e110d218a448b8361124d18a61ad8355123917162a784dd0b8a232431488ee8b8b0eec2e288ae916f024c0458832915f18dc306833d06aa30a4463486d88e604844258c6111b6022c00e83bb10d9137e113822b0442081404288df11e2232c04986290a9a24bc451892116e224640118361008e173c32786091852137c38348a381260eec27287908c5305842da854f09ba0674306864d0ef6186431481cd04660aca436c3550dc921861aa8c368c4f11cc09080410b6a21841e385550ab2156c2b484dd0dce1cb448688df11e20af40498207058608fc31186270c9a190c30685ed185201e446583bb19c62482434c5b50ec121862398041078e1554396885780820f1c2aa85690dce021c41ec8f111be0aac2db85b5014e027445282db107a07fc3edc1e10dc51cb62d987da8dcf16dc2da81d703b6021c0b386e681e703cc42b822d0e5a244242bc0410b6a1cb4158c2c1122103ce07880f30562215c1028221045a089c37f88d9183623ac045801d03c2310402a4857878e01042d9855510ae1f6e3ed839090af0ac423980410b6a214e160890c909f077c0cd472d808216dc2da829f11c6089c0eb81db02ce0f1c39647db87d2021a158c473008216dc2da829f056203b411381d703b6059c2f1892107861cb62aa80870ad21b9e04e82028bc716d411381db002e16cc1e68394866f137431942b1853e11cc07880f3008216cc19a83bb0562029c1e380b311be212c1c8808b003a021c1cb8057040a3102158c3bb066a11cc2d983c70166237c44c884b0722024400e839718860814105872d0aa902ce1e385850afa) (q (ReplayFast.packedGroup 6 0xc1a2e4c3c702c601042e480f311b117261ef80f9078e0e0c0b18041041601e42f2864f0c3e190463088bf0ba60d3c2e4855b047e336447282c311320d8c0538c6f11c1172603c85e70ca218ec1e3805b0aaa153c03e833707ee00242e443df823e04543bd854081f30f7c0b18ce70706016c03c85e70ca217d430b8835118a0a7c07d80f9000e03f40e681dd03c2077c4178c4f115920d62f4864d0c1a1794327861f078e30a426e84e50a9e156c11f854512250f7e19a8383078e02cc41a88d9023e174c1ad88e48707058c1c1802b0b8a0e0e0b1884311f20f7c1c188b7194e149446a48b791f2016c2db889d8ada16cc2c2857d10c31f8429f862789f61f7a1efc16311d6047c421805b0c4e329c1ef484382c60f1c02d80410b6616d40798cb10edd0f7e1ef88d4870716cc610400580f2179c328863b0bea016c00d8005000200741c180f710c2210c1cb80fd03ba01b2439c1d711b1219e0eb81dd10c3016c2a28bbe8c8301040794627866a15f42c285030b66230443688f887bf058c67380790bce19442fa81c500b6010465880fb015602c41ef45d380f2179c32885f50bca193c30f85cf00b622fc46c8855008e1374000854f01f6156c156823e8a4316cc3f043df81ce219a129cc4507bd058e129821d008216d4160816304a60874653805b00820e8c14ec29d060e10f61e1890a853b0f0c46e416384a6087402085b50582094c10e816300820e8a0b1c163053a0f14488429d878e094c65383c50519058e129821d194e01041e3816311b20ac423888d082c7016c2d985b5058e094c10e8ca700b601042d985b50a4211c43b7843d11be0a740b1428d926a238c1468cde8a83047c0908910857b010410f85b5057a0b3c5ed889c84a7094c020821f17a1094e02d85b304a615041d988af1912174c5eb454184a601042d985410a4624422a0c2530152016c02085b30242150445782b10ba6242c5cc890d010e086c60e45d3856223142d985850afa0cd427485030fbd150612988c507820f0c1e3890d121618d415882e709d201e42f4864d0c6e0cf41ad891284a7016c02085b30c4e0ecc24b825287bf16cc1d980410926016c11e8391181a2da45b784a707be043448b85d312460d7c37b4253876616cc3208ccb126a0ef41dc854104a519061d988ae8c4f189c02d80410b6616d4439864101521dbc043829f1969190608f8873115e18d403c85eb0c92190402d85b30b6a21841638041116e238c45cc0a910b522de08f88af00b601042c2857d091202a4043821b116e0d3c62f48b780b616cc2be879b06d223845d5844d0fc51be608086f890c3016c02085b30b0a15f4281886104a522be1108c9e90e70f1c43983c310a521ce02d85b30b0a15f419a850310e621d64698c5b0fbd21ce02d85b310c32184436c4e90fbd218602d85b30b6a0b1c290485b8436021a129c5b30b0a15f42da89290a061f7c3b7853f053e1f8446e821b04a5215603c85e50c9e173c02380030c65094e2da81d704a6021a052c0a502a5214e042805b0b6616142be85b51252140c3b787df053e14fc46e885b0fc120f645f81ef105d20e641b81ef11b1171611685c48ef716cc3bd48358b0a15f41028c788ef72dbc44f472d8b660e52383c21d010d1c062d98b6f113207bc41546ff91ce07bc42146e78b0a15f437346f18456338a373c22118f11b962d983cb072a0bac020849307220de41558c6111b60ef41aa88e7181a21a45b783df10620434110889905b6040446a82c50de118ae0208c0480b7016c313c0410bc716cc291c3c5092d14864738ca711a601042da821b03b6004c14780e510ed139e19c80b311b90ce619a83b50166237a159c20b042a2302079c2270dcd03b62d9804101d903be2d980ed87a6125a02dc5b301e6016c0768b99124a03bc159828d12220ce408a8bc2867324d419c8213077a058423ac4e90c650a36159811f05190ace0458854851b24d410985b3173224941de80790bca193c2ed828d11ea30341e082e5107d0a361598041119e0a3c075887281df03cc02d89350b6603b45cc8925077a238c65388cf042e13a423a828d1222047c077447580b6238c0768093107a086c47a40ef81de16cc5cc8c37124903be2d98b99124a0d545b4891a81db03cc02d8935125a03b4049808b11ea20fc07781ef843607ba076c05b125a03b423a89108673233c19c890688eb03cc02d802b008216d410f862705790a360208bfe81db03cc02d893501da329c07740ed81e6016c49a80ed01df149447140ed80b6233c07989350772047c10c807908ea03b447a80ef0aba24ca0b1c5210ae503be10c85b5177a07740ec815b0c66139c38340ed8bce19442df85e50c9e176c02d85b5043607bc0eb81db107e07740ad801d0a4601541be80ef0015016e0798041051a016c07681630bc6022c37f822908e2241a2f1c05b01e60a3407681630562084c66581210b6601e42f2864f0bb618ac48388eb0bc61bfa172c1e105c918ae14680ed0567010410e847082c7048414f86e5043a058c2d986e5010a0e5417582e1043a08440e28b99199616dc2da80790e5a17a42f585ed0c9a192432186370c56192c1598c0d03fe1c143bd85490e0208cc477477b8b6a16dc29f856d0ef51c062a4833d04660d5447646e5907a08440e285b31732332c02085b70b6a) (ReplayFast.packedGroup 6 0x1bf40f7810c847b0a2c04186e70c6a08f408980810b6a10f415e812b08de15140e28cad03de075c0ed81dd02b616fc4648863112e20f445682e701620404013808d0016177c02a45bf851e21bc42f882709d2023431945458b8a318a237c8d3051e21da15ec43d0516020c37380810b6a11bc15e862503ad10f614580830dce049c097862b036e0b641ef8252857b0af4471428b8516001421e428b8a8a086c3748545038a174c41c8cad116a009c0b18c89121a18d42da821b03b6056c48582e70c4221ac058811d001616fc32885e700f21104046828a8dd302a4372c3c3010d174e2a2821b0c76174a320c40708ed174e31085d30b6a151410d81d70c42189621f86248c7702a431bc3c5010d18862da8545043618840ed462b8afa161428180050b66202c4108817048221b2312c24b04a5177e37485de8c43004c0724603988201622f1c28f11a510fe239843f051e233a2a2c0050a8a11d623a88128a8b03ac2a285d39196173614788708a8b15140b18bcb0bc611ba2e2c28f066d151e002880b051e200a2a2c0eb11b2149e45f828f10c911d60db88fa88e300144058803051e204a237c525126a11cc18342bd8b0a15f446e8503057a30ba21ec805036e220a1efc47312050ce62398252858f0734003816101f6232c23988ce808302141604005800a32142da804105820012079c21f0581001600280f311090a2e3bd891081e703cc2d98b99000a22241458005008216cc42e83c10882125c447428b80820f04396801501cd03ce0798339051603cc1638635000a010444988811116222443e83b907be311402d43df8126001403c85e50c9e173c1ef828f10b90f7e049800507be02d4633884687bf0104073428b81e60a2c19ccca706710cde426887685cb23c42e688d485170b1c0798635066a08f400285b3112621f41ef84e9000a22040498791112103ce00283c705ca03cc378888881e70b1c1e382b3000a01042d9888b10fa125c002804101e621fc0b085271102024c2d985b500b6223c60b83370a9e156c5de81c905161dbc237857285cb0f1c16380050b662204445820b05ca08ac2ac84dd112218a41efc11900b62dbc43c42e5858e001444080410b66125c002887d0416016c44788a311210b86673860311a90b1e002888502c60b1c653821d05c90b1e00285b3058e31441ef424d849a021a163c2c7008216cc24b81630c6a0b1c00285b300b60f7c1bc839505c20bac443889318a60d541de833d0c6e19342f480790116303441443df82c60b1c02088b9067300145e542c7858e02140b18ca705cb0014020889308e231fa163c005078a0b1c1e18888858f02140208471000a016c0b186350766021400285b5112621f463f81ef03b620a40ad808b08e90af647384e9117d0aee5f585ce82c70f1c457405b824a223a002c041000a022402d816300560a761168bf282c7016c00280910579016e14e80050116058c02d883705623034468405b8b6a16cc02d82c7053b016c002809302c616cc14e88f911aa329c46082bb18561f7a15dc00501260a740b188d5194e0aea14ec04100b600140458163012216142be86ff0e0220e41728ca7043a238c23883a307860a7447284f909c230ba172c005011620f40b186ff0082016c04485b30b0a15f41728087048e2182172c05b02c616cc2c2857d0786140c436885282c70f1c4578005012601040448087045623040758cc0800b058c002802b0b8a0012076c2c50eb1001600283b3008216cc0768c1b092e2442076c5d301d90a360f0870284a7151431240ed800a058c02d804101da332c14682e5077a0ee4129833887070b1431243398b662e42172c5b3056224d45b782db17da22aa146cc2311f103b600281630082011c46c828d18c20edc07688e2851b0eec19c86e511c5011e1d980f2800b058c002802b0b8a0016146804707be0e0c0b18005194e180c03c85e50c9e176c2d9843d056214944868c0d07820b9441b443d8ba60a36023838302c60014653805b0b6616dc473856d11ca03e62ae87e0808f0f7c1c18163000a329c30180790bce194430b85f50456011c07c83c70ab21bc426e890b0f22244a07cc22b00b6010414f80fb000e07340f083c710d21564043885709ba027442086f10c5220ea023c22b194e0f1c2ac86f109ba23743c888e4800b16cc07c828d000a174c2a34005851a0f7c07c863500f2179432785cf000a242c21e82bb16e224240118046800b03e40b1805b0b6e001444e88d2800b0a341ef80f90c6a0e0c0b1805b0b6616dc320862b0c76021426e80050a7e15b43f04005870601e42f2864f0b9e18844948005008f011c1a7834a8c830a3407c838302c6016c02085b3045e0a7404380a705b62fb444c463b80f21794327861f0b6a18cc0ad854503b2077411c462b870616d4433428d87be03e431a80790bd21934306828d0c560a7c4628bcd056118ae02d85b30b6a1dba2e4c09d00c90a362be80f90b0a0cd4281805b0b660a34462886d05610a3602d80f90afa161419a85030b6621d407c83df0c6a0a342be8585066a140c02d85b310da0e0c3158935114624da146c0f90afa161419a850307be18d41c185b5010a0f141e0886711ce0a342748c2e81f30f7c0b180f90b92339c03c85e50c9e173c2e9890b118a058419b8b711212321c48945d380b6))) (q (q (ReplayFast.packedGroup 6 0x242426c80b3116a23ac2d985b711b207f40ef871d098a244a158c03316d5039600081ef121a039415888eb118a16142be85b70ada13ec37d891281f3244423982b111d616dc2b689130aba1482072c8fb11d6227c04a88c50412001440985b501ca0f4c0da88b502ba03e42ad8c050102156426e819d0c12193c30f823b03ba077c43940f987a616cc07c42bd87a616cc2ad80f98aaa020424b40e5913e045400288130b6a24441db80a301ca02ce11380b303b60dac007804e81cb001440983c711d6025410480790bd2193430688d901ca06d42e040e58412156c2a784dd185100062d980e516de00040f785850afa16dc07c88cb11e224c42b684fb18a903e60f780e5000216142be85b7057a03e4467856d09f60ce207cc2bd01f216142be85b70ada13ec19c86fb1265106e0f2808f177d0ce62d98473066f148429f87de857b234c147887703af049c07540f991ea11cc47c88c10b6616142be8c2b0c4d03c60ef870281cb00040f782b305b6039407c88cb11e22294162809501e224b409785cc81f3039404081ef05b600042da80f9025e0cdc0eb833903ba094c159811f057a0b1404a8381177d0ce644b828f10bd0cde19b85e30a4a0a3c45f40f983de03e421e88f481cb07bc16d80010566047c2d9841b11e22294162809501ca03c4496849707660ce2078c0051032229408f85b30b6a332c03c87890eb61794078864f0dea17ec612810d027a025c24d8b811255106e0f785b308de148c07c43398b6a02140eb81dd177d03e60f782db00020ce420d80f908e210f446740f98b6616dc45588a708e615b407c88a888e3025c01682db08e20b6c21e82c5189216142be8503124a13a43c74471926a11cc1c1441b800a16cc403824117d90ce616d810d08360b6c19c88a688370b1421e841b107d11be2d9843d0a4623d221fc5b70b6a2fbc0eb443d8b6611cc362441b82021bd2163c00510420a2e292880c800307bc2db85b50002089c0eb81db02ce080c145809917e6000411385b503b60a2c00b85850afa020c2ac82c7024e151a145c1ef0002089c2da81db02b6005c2c2857d0516020c2ac841b058e001440588070f7a0b145c3441b802e00142c2857d101e0b1e5b384fe851716dc11385b503ae076c0b3820303ba011c159811f058e0a2c00288070f7a0b145df42c7800a203c145c09717e500060f780010516232c16381270b990b1e46f816111e222941628095170d0a2e00080830102156403d85850afa0b1c093812b0516312c238428b83de149c145841a858f000404180810ab201ec2c2857d058e04bc21e8c4b0a8d10f60f782db0002020c0408559058e04bc12984dd0566047c2db85b503fe149c14f82bd087a225c3ed882e887b30a40b086110c1a190c32685ed0c3207341c081e117b201e215eccc111810a362db81ff000a203421e880e8003000414688ca847b0f1c04f804f047a055a146c28f01d621c2072c8df053e23c416d88a5058a039211ec5850afa0dac1f582bc81cb16d43ad400183de16cc2c2857d0b6e0f1c2378b6f014e000420d828b01ca00b414684df04790a362d98b6f01d610fa072c0a70b662dbc0f782b3000a202c238824102c208f4129829f023e00142bb85850b6e0394009800d015603ec2fc86490c3607340ee81df00d220241d5829109a60662145c29f03de0acc08f85b30b6e16d40ff828d05160784047870308e60e04467807902c21872146c0050b6616d4120828d1001106e14f80a70b662dbc00285b70b6a161c40788f508e608f40da81fd11621c0c0f18833005a01a4603804f16d62e0c0b8885111da23cc20d87628003029c2d98b6f078e0acc08f80050b0a15f42db880d11aa238c1db8473047a000401684df809e06d41b581fd09fe01a41f0854e8003001440685b316de238c0538831011e01e42f285e70c9e19442ed85f50002054c25688e1087210dc43288dd01ce11d600a8b668003023c07e80f7036a000461e805488df0f1c2d98497058d10f600285b5100e1f6c40043998bd601e2163c1ef05b60acc08f80ed060e0e6414f846f087a11cc4538095070201e42f386510bea185c16381df117606d4481443d805a0b6c2bb85b30b0a16dc2da823d0eb20b145b581b509b2228444a843d115111be01685770b6616142db85b511ea11cc11e8b6b036a23b426c88b111ee10f6262876c8733014416d88d51132212c1c143078b6e16d40ff810d060e0a7c1cc843d08e6229c3ed883e887b16cc2da87590e060b140f0882a873316cc2da889b106623d408084730dd90c1e2d988d5106222644718101058a11cc37940ed800a16cc2da880d101e201c120829f01d90af627f854e851716dc0ff85b30b6a20cc41f84730e0630f40da823d85ae094a0f7c0050b6a0a2c040807b0106044c11e88851116201443e821502c62f2c4498cad03de075c0ed83b910f620a40ee800f004e0af4301808d0d0621e40938b8310ba10e444642bd800a20141cb8399110e0dc412783f6847b0af411e8005103206dc47f423d851615f41838163047a020c2c2854706d6317a183c163047a0a2c093812f060e0dac04185850afa317a183c005048220744038307101a07bc08686f9100108f611e82bd800a11d211ec28b047a232c2e680830dce24c462e857d0b0a140c2d9812709be1f7c14f80f111be) (ReplayFast.packedGroup 6 0x1362402c40d085d200e20684329003018c08747db84ae15b23bdc19105111dde2c584d509a600fc176832a8edf0c8426c476d829a0b623b1c4bd00311d6e12b82de8eb3034c2194757897a12ec00c471d881a12020a5c14b028a021a384c0d5050d1c0e22485a48e03064414146ff863610b237ec24b05ad1bee1e283f1010d1be6259852c8de730d461c46f18772170a376c2e906ce0d12375c03900cd1b9e173835b05751b8e09580a70c6d1a0e011809306c20112328c02306aa0aee19e82bb0089193e1108569078e154a326c07f00fa15522bac5750b71192e0948156891f11b424744f1878a1252275c015016e02e41a684eb09e21642324c5970b71191e10f825c8c8b0bd41798590842308445f446438bbe0caa2f9c1f90be518fe2bf8bac8c6b0db402746318956055a0a8c08102a118b604283f48ad715ac2dc462b88da03ea313c5310b71189614f811f01e9188609481508c3b087c098863a8c2304c4308461b81b6038405b82828c33007408082348aaf0f4c2ab4617879e0d32308c22d16fd04ee613813a8c1b0f0c67d460987860d12303c017065918162c985b88c070824271855d172606722abc22d0aad180600981988bf3032c0c2801882d705ac0cc45f587860d322f9c3ad00d117c61e880868bdb08b415f45eb802602ec14281988bd315e426942b785360b0c15b45e7813a32022f2c0350b91178e60a80428bbf0bbc17685908ba7029c1fa405b805e016a2e6c2091145172e1058cd8853b04a414e45c78b262e12120c5b5173d001600282408b63164c2d8453d8c9a14f22e2c64d0be1170e32787768a4f193c29345c18c5a191a2dfc6430c9516ee32186448b5f190c30345ad8c9218022bbc6510c61151e32886048017172c00545458b8e002a29ec5c30015149e2dd800a846b024411a4521990a2f42281c59b0b51139e2c985ae89ab165426a42878b320a1a152c5b5054910be2cb842e88f716cc23d447d8b6611f223fc5b308fd134e2ca84d289b7165426d44d78b2a135a26cc59509b110d62cb84348863165c218442d8b2e10b2219c59708650a162cc82848513166414442838b320a0a26fc5930b590a9e2da82a6854716d415144818b661202077c37901dd11c60028c0a88df166c5d5443d8b322e2a20dc2f117110f7e0198b7c8707001440e4381800a206a19cc00510310cde0028816860f001440742e5800a2032170c00510150b1e0028808857b001440342b3800a200a146c00510010a2e002880484a70014409423d800a207a11bc5350b7108d6655804283df049c5e341cb816a03a20d6c20b012a0b1411c40f982561252078cb8f092903be0008bc11106000410f85b50582020c15c85b30b0a15f407882570aaa03ba078c001043e16d4160813117820f7a077c4fb066e072a076c64f0be502ce04781e5004e015203cc0051021016e2bb8587009e0ac406f837508590006002800100b620140d7888280b70004002807900b6000465385b30b6e02cc07680ef035e06a40fe88ff16de0a7c2d985b511d2240c239870303be22ca077c0ed053e02cc02d8001194e001407780f1034e2042078c005101e16cc2db85b5101207f407840ef800a18fa076c001194e001440681af11ad0396093808680b7016c000800500f3204c0d788fa80b702cc16d8001194e16d402d88f1114a237c162853c80b702cc16d8001194e16dc2da80e500b601e40d481fd05ca149445588bd03be1b8a03cc11f194e0b8446a88e711320ee404a81a911ca15742e0405b800202cc16d80e5023e329c17085b70456016c1e385550ab603b4077829f01f206a412981fd070206b403c81ef1136023c41541ef812a023441941ad814616cc03483e5091901e603c85e50c9e176c0d6889b116220cc080802703c601520d6cc3d177903e62d985b70b6a00bc0168c25006621241d886ed06fe1baa077c8d51132139c04a8c4c81db08ac1e385550ab6028c08f82db194e0b842da830700a2021c1298473109620b44538ce5053e0b1404a8c1106fe07743ab8c3f07c230ea072cca7000a16cc2da880d101e201c076828d053e0b1c162822b07a6016c3ac8555102e0dfc3ab881f07c20eac3aa8353102902ce00080050166058c00081ad000a20840028ca7051502ce0d6881880b70f4437840018b6603945b780e5000207bc02d88831126220400288050aee16142db81b5056221ec2b6889109aa221c2ae84c50fe9016e44280f9110621f444083c7111e305c02d8005100a027c15985770b0a16dc0da82b110f6224426a8887098a02cc077808f105200b4027823d06d6020463d40ef82ba18cc5de84dd03be03bc2ac40b391020f1c2db855b0166155411b8235044e07f438440f99102223c60b888500b60014402809f05660b0c16b81b510f6106c414802d1706013c446836b086e2222077c22710fd0396000887d111607bc44282b3110216d416d887902320b1404a80e501de2f2c44983b900f21794327861f177e33640ee853f19860762077c88501de0e041c140ef857a025408c8c4c81cb07bc000888510fa0acc4408879012a04644478c1700f21794327861f19b2156c05988930aba2242059c3c70aaa153c11384dd195d00060f785b3000224340728b6f01f202cc09580ee8167244423988fb000a204c04f85770b0a16dc2da81b50562)) (q (ReplayFast.packedGroup 6 0x2f0e5b7810a91df16d400c826d11dd2f06190831b07e52eee17583929773061c5af4bb786422ed629a84d2976714cc4474b9f85d624225c9c54d09fa08742b64b91809e070a5c5c2a917360a925c4c531111d2e162168b81888616925bfc40d085a20145bec2eb007a0cb25b7c0c110cd2dae25e818709a92d96297890c96bb106c27e4059994a01625a4c52f126129ae2978a6a967714c43024b39896623aa59bc1c505512c2617f845111d12c1e15f825a95f3160c2c684f895af0f041c84a6b9262152a444c44113a91d8e2dd863889b3136c26a83250ec50e9612b82d680bf29ac1c3890708f6162c2c78241054a13641d28325021a017c44449998b1a0902390c9250e41017e02f899895ab117c5d54acd806e01b2492c17d1011226617b8898921b24c448445718ae2243448c8998921724940ea457180260054485442384ee15c42114acb813a019a563c17704e929ae20a847a9467100420f486f880221ba50ec2f107920e3a509c261080e15ca508c3c107f5283609b86c693cb013c0de49e1819a00624efc597111d26a604182be8eb30c8c3ac47af8f5e1fec28487f4934f004c00a81db010a0e521f1c3e3010d268e12782029333037c087494b82ae0432498c2f91295249610d892482eb05d44984989814e0fea4abc5b51245252e17584d2927b0f342aa493b88c62dea49bc59b09f124d6062866a926714fc3e7493182ce1352497c5b30b7124b60628866925705dc13d4929831a136a493c30309952236289888c924b089c2b649238b2a16e246ec45108a61cd2463c40110ed17e6229867e8423063c2fc411f823e08422f5c0b50bd5212e1e2884a89d70f44275405b8146016a3d1c0af11b90d7e463835e8a0f141c3d145cb812a172a490c0a70539247e282881c905f08ac41745ed826217b23bdc2910ef517ce04e85f2923b099c151491b84462d9248cc905121a01a248bc391071e103448ac2eb0865244e1c8838f05ee11ea486c00f0022242e0ea8085071d24261e0838e920f11ec2c782a8920b01f403f81d5002e0e3a481c21b037923fe1e786ec91fb166c2d548fb88ba23e621688f78b022eaa47ac58d09fd23ce04982ba8fdf099c15245bd83be06b215dc2bb0b791eae5848b150a4a2b5a3d4c3050995145e289850d0a2e1fba3d2c53f0f5507b615481ed04811e8628285130a221ea2285c7a50a161e82478c40d08f523be2c885df11db130400c43fd82da0ff22a8c1650345153e2a780850aa123ae1308572812f13a404b48e988061072473c47b072904ee04a8988803f045c048801f0275176e2ed80568b5f16bc0c048e596262c1c2928ad491c708cc16648e18362135211ac1170469237e08b80910275178e2f185fe91bb009408180c891b7160421748d98642205640a8432827704ec02148d78b9e010a46ac52f1109234e4a3835b142123460e48b5a919f01e42dc48cd86ae0d744d148cb92a60d5c4ab48c986b60d6451948bb8882299a1afc35f166e0d8c59c435f86be22ea463c35506b60d6459d48c5841e30a21a8c9af06a226a2461c5330b7123064d689a706a626da45fc117027d22f60f18980909f213c17248bb86c22d0a45bc4a70929140625c84d489fb14042bf84fc916b22d4536810313cd22d608280ff13c122ce0ae88a2916322c44a5893902022522458c8b1127a040c4b048b1820a03fc49d44cd82fa1332457c531071d0aee0048003057522b61308876915714bc26944a38886128a454c5370b7119461718650914f229c5658ac709c22b32453c8a7168e138c5a448a789ca13a45aa44a3826a128a403c537032a201c14148a5897213fa451c2090c6516f62de819c9143057404bc217033900b60168097009d227e1e88346913b020c03f8156913701fc03e855891330be42c8489785d600f400c489582da0752449c0bd01cd22461e682f9071d223e2da85b882e311740b8488d8606222e25984c6911304a44154887821a042c01a8068910b12e4269480d89aa134c01f880c910709ac0678286910314fc25a852890ff14e403181fe863f0c4418f801890fb2be44cc8355160521ee0c581fa90f3062c1444877896a15ca43ac2c105ad186608a861890e7166c5d648718a22168a437c305083921b629785b890d70dfc5ab4869889a1692433c26104ed132625984c890cb282c4dd81011419218e25981c906fe14b242bc40d08fd1b9e1da86e690a7215c4298a1d0206279242bc85714d521860d982de90bf16642dc485d88a6169242bca13020a277a429c0ff0202272a428c03900d10a860e482a082e705cc0ba8590909b16440ba82a89097125403d83f8909302a41fc484782ba149a421c3b70b85049610a8125187121060948086907f11ec5b4483d843607b40b381d2907728040128a288f4f00c402747a38a2a14443d3450b8a16143c28387a2899712cc265483996b206f241bc82b055120d611982c89067077c0e648318076037a417c4f5034520b608e80b101e920ae1128086905302b405889bc904f0ef4270833c83f307e4410c09b00d1207e30e82de903b12c4264481b84960b7a40cc29716f503860c5828281bb038400680dc902f10b440ac58b09a5204e11282be8667116c40243298652004419948118b0a16e2407c09d00d12036175832a90172eac2bf84d49013098413a48078b1a) (ReplayFast.packedGroup 6 0x11ea0cfc2a9033e2f5c29341e9846607a2250c5f90e221034250471188fe11ec1c388168e07144c445452b896614aa2fcc2670bf112de638817487c712dc5c543d587aa0f8a359c50910391a76182888a8bf30904205c295087905d6085810d006a037a030c44b0d31017e0ba80610816017a0bac1750bf201821c9c4470d39067e23e891312322414041894a80bf0e4c02f8bd7033e149c2c7867b902a11fa0cfc39300be067c5eb8495010a01fc1e5825b110e11fc1688581175917e613382410fde0aa421e85630fde099c2a24563856a0b44443807f120a125423e447781060fd20cbc0bd01d105e60538157015f020c1fc406180c2167c057826717d605e4030859f015e099c3f4819714c61e2a0cbc72304662f2c3f7417997a21b141c980610b3e02bc133819710ba1edc1bf87cb0ac60e6a030c1790fc601842fc867a82f305e43f580610bf21d3a0bcc17908ee02bc1338a6288ef05e403086810813099c149847882f32f442048477015e1e4c39587ef02f20aac41a87fe88ef01841c984770bf21d1223bc061080617e439e874b08ed17e613385f88c5f0f2c1c845f9852a1c022b1c2fd093b064426b417584ce14d40ba447984820a0a204c40b0812018439e839308f110261cb839300c2102423cc2671839065e0688197050d10263a784090e6e2c243a244098e7e23743984275801e004c06f406184e6102403082750e6616ac14b88190b0609045c582a909ae05b41b981be84eb0e4c5e88274859b14043178bac84eb1ccc60e825f04ee09d4060817709ae306401c810e80c30e4c030805f0e662f5c20585270b1e09bc23f83cb071e0044175849d1831018623c86b30ac6018436285f910d61e0c16687108bf31f041bf89148ac71acc1c9840b0bf2158c20188ad0ff61ca4166878e8ac71f843ef871f0f1214fc2b146b3833e16d45c2462f807e12e419582e9034e13fa0b4c5831759018625c853500c205a22fcc7b70f921f3c3e8837f11011516293807b0252221a293c2a910260a9225bc00f00261cba250c58f082a2e2c007872e893b20c426b4479833e0e4c23c87cd04c216ac2cd88c70fcd11e63c5872308f20b343f444798e6614bc0ba84d504be2b1a205c53513320c9439a439d84360a8a0cfc39317a202bc204819f0e861d342fc839c833f21a41c9819f08130e4c057805f090610243f587d3088a1272204c393015e017c2418409094204d45e144098e060e4c3e6439d894a127409a8483021a241c48c847c86130f2c1c742cd84c208cc166405f80be11f2057c0af06121d241c987030e7d0c261c980af06121d0c5e8873b0e9a100c5fd430997a202bc184839310ba21ac39c43098726067e381874082f314bc0ba899904da09bc18f40af87262f4405781790f8e1f54222839302f21f1c2008261083a21dc17e87990fb905ee0cf84fe82f31fac43587c2815f02bc0bc885d07261aca0bcc3930e061f12057cbd10a8a1c0c05740f58a5e136a057c86907260d3c07e84c305361c4c3d9837f04c209dc13a817b02f202bc2b78409081614b429381e30c5e0c241ce40af88ee15cc23c8121096e02bc07a454597a2151246ec2ff17491e6625c8bcc8a8b0e4c3cc854510ba1ec63f187c316121ec22a2c3930f3223743f540f581ea30042a247998f9a1f4c2d284570f31307639982411716003c00b832b09ad3066085810f013201a2602c37f0f852fae297817491d3003c00b832a91bb1e7c3eb88dd08aa23a25f1c19309b523763dc82ff0f3d1f2e25e84bb18091cd6399853502d3134c26a831502d23012030c53500220184192854a8e67163425e8b8a8e5f037c5fe44518e5e1cd43a684510e851cbe39988dd08ae1cba399c73308aa1d023cec6cd0d4a114435e47978f2e111422686bc8f2f1e5c224879c8f2f1f2c22787968f3b111c3ce439397d60e4a0bacb8b02ea0aa247dc4b50a7e14aa40ac3cb09291d4e27f84f9034215521c9c39311f60e4c2da8b850ea60fca3a5c4850e951d4e29a881501a62f8a1c9c393183203543a98c1d0cfb113433e4c1d8b4a1d4a60dc2d903620b6a60cc4330b162ee426b4bfd97fa0a9460bc12902152ee60c98bb89817099c1204c0797fe0a92602cbff1715300e227869c97ff09b4137801897fb042c087809902ad2fee24284768a97152c1d8486d8b2a21b21c9c39317f310344788bed88fe0f2c40bcbd70929101e175838e8727205c1c986c517da0c6c1908485080e112c23b879487270e4c3628bed088610b41ff848508ee1ac25f7c1a717590e4e1c985350762018429a8be297db121424e4beb86360c844ab83f2902f1f5c40b82fd06422f743dc4bdf889e169240bc7d70b6a205c3f58b850fd22f7c3dc837f11021f9c25c84d702ee090412f8274970b14bc30248178fae205c3f48bd10f720dfc44087e709722e142c7824109ad205e297881697d316042128baa97cf16042138baa97c7134c2c584bd097627864f0843297bf14d44ccc4d31332136a5eec37f0735255e2978956902f1694221881697b313fc27d849387a20d121c9c3930796124c5ebc0810262096a48acb570fc10e4e47885950b6a16e4130853504ee0e4c06082f712290b3613b82cd018204d40854bd18b2a14d44474bcd901205dc26b45638466158a5e5c2ab059115c625c84d680bf241c2b8853500bd))))) (q (q (q (ReplayFast.packedGroup 6 0x114e017804e88a3134c5b5831e864b029c5f942cb84660b2a14fc039007a04220a5c0810106155205dc5950a5e02ec0c8867c817714bc0a580bb00c606344d140bb82960f940a583250a5e2dac05d8321097a134c2c589e0817711ac0a587410af214bc5b580bb11aa134c25d81d906921e5c14c82b915e62c345698afd15d20d4c53a829f0ec10cae1af88c08177052c2bc83250a5e2dac05d84b9099e0a64195807d048e2e42195c29903460cac12c81ba817702ec0a5852f16d60c9418a8019082a0e7c23f411f96a22d041ad89b4817714bc26a81770e8211443a0852f16d6076426a814b064a15e418a8019015611ac07e80bb09ba123414c82b914ea2b4c5858ae90c4a17dc62b88c5157206940d48a6b15ca264c5828093023d02ee2978b6b02960c942bc8315003211ac2ca80bb02960c541a4848d0af211ac14c8544817702f405d875c88a311443ce8c6b08a51d7614c859d1202164208fc3b7023d1d1e2c08583017d0c96297832517c515e629785950fb615e42dc84d307560e7c086892100011d060a585951711052e29785950296063433ec81109a912f625d831709a50c660a6875a829714bc18c814b11aa0c5c3a18b6b0d160c6446a814b08561d0c60c4319897a14bc3a0867d0a5e0f742ca83190b722d2439647418a5e12f43a047438a5e0c9e1938be28cfb1f6c3af814d07ba1ccc16d44bd829614bc25e88d50a0212e418b8327030e06943a18bd90b0219f23a1c4bd04b22354428814b085611a425681088e772f6c00044bd8a5e165425e81b30362233a25ec24704b2095c0a5852f09b6135419384bd03460cae14c804f037d052e29785e9065614bc0a585e707ba15b44ab874717421ddc2ca875d0562190c15c8299000207040e181650456133c138855909e713cc2c84643829a04420a5c25910a2091c1958ba10eba04241ee814a865714bc3bb832b0c86133c40687970df21d0c39d46438b2a14bc3af84d50b0a16342bf864300660a640e1475f8e26052404e810c86572e844ab85950ebe064c0c381b3034a06c4195827100f20ba42ef859d0ad213f23afc257048e14bc2ca850109aa16142c6857f097a190c0d180330ebd1cee2d2873a8ebf0a640df472f97fe1cbc00c475d807a037a398c7310f251d661c880008bdf17bc064419b860e066c146474f95ae0002164c1df05911d3629784d48e972b4c57281e113fd1d2609882a48e8f29ac5a483090e8714bc3bb8b6509011cde18380010e6e0b1a23ec4f108f911de03d84768e831c4c39fc89b0ad90b9601f84d283372f540cd81e105c91cf60b381d888af099c142445585d60062229c4530ebe11543b2445388a6115a39dc7d30f621faa39cc22503b51cde5e4884e8e6b1cb400042f785ee0e32155c07b05551cce11685588e431c843954731855a1df2397c0cd17f91c4e389856c8e530ba438f4723889a300a22bc4570eb91c860e4877c8197032c00c471f84d209ac00c45e78072179a38dc723090a1c7a389c3c707e91c461e283f4863316e42b6831900011be623f848c8de308ac0d146c781aa0a22345cb5f0cfb0064066842e80c3111403040b7816e02e42c842bf82620afa227c449089e1a622fcc3a10b71176e2c7842c8ac71af422386a48ac30eb4086454594a62c2c2208afc8a8701f403d82be8a5b0ba41a4452b87ba0fc441b44cb83821e9c0dd44c98a121fe225bc2910eb5100e10f82be87cf0a1c14143d785260b621c3c59b15a90aae03f849684e70c0c12fc509111507a614882d8833f141429f819e82eb0f9c1eb808680bf05d4155805e82eb0aac0ba858f04be0e1c221842d05fa07a425b867083d305d413381e884bf097c1558273124a1c4c38d84031671097e25982ab02ea099c12f874104e62dd43a3427384e605d225bc17d099507162c5840f17b105d60ba84b717f20aac0e285a310e214543f483e10f3d074625f88ec82eb0aac0ba872103a105ee260817a83a307440f4c1e90cfa0e1a0e8c1d1096f07a415583870947112435a4417862610ca1c3c5a503d10aae43481e883a303540e84287830a063c00c42738b1e17e20f3c26703cd07a60ba86e083cf09045cb41d184820a1a0cfc4c90ac2077c295417f88022ce20bac17f02ea017e02f86c682ff05d40cf840902fd07163eb87b906fe07120bfc17502fe067e0cf8722838b2cdc37c419f924a1d3a0bfc26702fe15143f7417f82ea1c8c0ba85b516761a2c0e8891d038a0e5c25980fd033e14b429587e911c6150c0f381e9023205fc04686f10bb507462da8b3b0556067e41a87e882eb017c36b841702ea12cc50989250e3d05d620b819f00be16d42fc85810b1e103420a82a5055205d459d8563175905d615482a5056a164c447853b175220ac1c3847d090609cc0e881750946137a20bc6810812067a0e8c2a517160b440098174833f07440cf886b0d610f8e06a8284833f067c362426d852a137a12dc02d037907460e8858317560744133826f04da163c2da8b3b00be096c231875903320f8c205c07b01060fea1f1cb0700fa013c1f182a707fa240a1f1c229043e06f212dc45d096e05d4040812904b507465c582a90b6a2cec20b852703a201ec12e83fd001e090420583e302e2279220bcbfd033e2e2c00b801317ce105a250c5b5109a2e2a0cfc4a10bf2163c0cf45f997da) (q (ReplayFast.packedGroup 6 0x27223cac0eb13751e3e14789ba8f1b039c4dd4779834e27223bac3bd13b2184444883e90c991d7e08980ea891314cc12784888e6f1e3c15687788e171e3415687748e0b1c2c15687048def33bc34a46eb8aa2070a32ac6550d7d197e10b88548caf0d6c00e4655926a1a02306c0a308a5181e3b582ad0f0d17fe05085fd8066013a2ecc00f002e0cba2b9c2570385147e132857281170a54439401d803a147c04585c10bb101ce45a80728a8b15142fe893f03be250a2fec1e103c625ea2fdc4b90b3613fc5f785008bc7160c47a45e183be271a2eec9c1098a27322e2c42b065d15164a0897903ca260226cc53509b109c600b801504e114f6209847e8913062c0fe4419813e1e9a1bec14d095d0dee04e83ab0dd50d5e25884c685ef04c425742e78bc21b3a159c2910749073e0e782a884f3003c3034263831a14dc26a41e9864210b20e3c5b703fa1cda0acc037101d050639a82eb000104e601e842c820714dc2a240f7817211ea071c2270649022e04580448193089c0ed40b387860d2a056c45b175501ce4e78a1f0202285202aca2113ae040450d4051820a040c5374027845a1552012c0ad026a009421584af078a01cc04682b1058612642cb81410bfe17f42fd8c150bba04f409c8159038e0144071802700a9015e00980d880ab10ac2cb888f0182015442f86570caa098c13c405587020acc21d8336804f223c0138057072e0154054825707ed0156013805503ba02cc0f480f70192258c4c28983123602c4173884712fd038e09c813d026a038c01241e99496256c1ac8a4883a70c5c29d40e3885612bc2cb83c50b6e038c16d8131085211fc24b4051826a014408641c7827218320acc073027204d4028810d0cb504e6161849900e602340a085ff182a02b4012842b056201441a7831b06ca1f2c09c813507d6043433186670a222064334413d873e2e7a09cc95f136e10ec4d740f7804e010a056c135004a10ac05640c9804e02cc45e8054815b32f42574025811a0ac403980f7004a106424c82c3015a04e40a085ff0b8a03243d180ab01d2256209cc4990586023407b802500e6178c0a040f785620144321807301ee056400e8139027a045408d8a18827b0234158807300a2190c07b8159003a0b0c24c875f027904e616181c70912282c08a8138838f045c09c4159826a056425384890f2a253c1b2865a82b312bc4aa8459084a2524478883f0faa1bda07bc34f0c1a023415880510c8601cc161849903d2045409e85ff0bfa17ec5fa85dd02b203dc4a7801d00ae01540e388f1145a2da451583b706ad071e0ee8397022a129c1e28489085e201450782f7105a02c4515865f05360df41bd853d0b86056c0e3820503a6288a07bc2c3011a01cc24c82b103d2045409e85fd17ea1f5c07b479592a610ec4a340f791a602c407b846d16d21e5425388c911951f5e161808d00e6126415881e9022a04f42fe8bf5091223c45b4879501ee02ac07447958f2a0d6c4aa87d588e625423caca3508e628c2244c4a7025e10bc20880e686af11cc24441e9869e18343ea407386ae01cc1a781e90c1a0404082879486af07a41588101020a25220f4c42b00e60d3c04682b102020d5c161849919661f5c08b813f0bfe30543068c6503d2259a3ebca3f12b20d8c5204357856201cc1a7813506ae12bc215860d020204143eac9490f2b28541ad8a1a86af04d42cb8073069e0ac4080828b078a038c16d42ed865a005406c41e983d20d641ab896a83d325a41ad8a7a81c716e41d482ec80e704d403981e901c61a9a176c56b01520fda071c2ed085601cc06782b106ca038a386c29316f5038e09a84af0262040424c80e705861e5407182911475038e04687d680e71f7409a82ed085612bc1e284290202023415882c30932038c3ea82db026232cc4ac8a390f9617542eb85ad181e04fc039870d07da08e40f0882b146d1c3609883a9078a125c3868b7f08fd1f5624c808d05620bb401e842b01c604d4257810101fa20343e587d50ba9204627282ba8fab0b0c2d6813f0232204416787d4902332f451d480d972a2562071c2ed08560ac4161849901c51c3629b870c81c7045c0718101011a1e5409f85ff182a1f2c21d89670ff30d9430647dd82020ac42cb828b0b711f5e45f85ff182a1f2c21d89668fab2e5451e47cb803a01123cac08d12d228fc00e81170ebe04fa176c795085e116422185a505d91f2603d808307ed1e5609a808d056204140808051058612642088949003a01142ea85ad117e04fc432811301cd0bb60828101026a1a9422d84af085e17bc1768609142a282c21d8a168e071b5438186dc8e1b1c3402987948f8f00343e345ef825e03aa056c0ad0bdd1f1e00a832c8bbf005c00a85de8bdf045c08280250bde04fa2efc2710bbd1f1607580e900f6003402747c187920bc41a646f389c6228430985c10a350026379833d001218ca3dcc6950d9e04dc33547b7852a06443d9c16905051ec627e836b03811e7604f81528f332d7c2164793807e11523c5c4e909c62c023c4c20911e51e0e11180868eef0dd405184a70e211dbe5448a87088229123b2cab9051e2ba209cc09102721d7e613804484a314cc128856c8ebb14bc5f147418a6e24a233ec5350edd183e30785d50086000c0ce462587ca0e3a2bcc24f0316070a2a2c18d0a01) (ReplayFast.packedGroup 6 0x275a171c845009508563ea89d6841f001c24989d6835b001c0754181854a076a097c0070882275421d8495094e274a096c0a30dc90116096804513b208342774045878e04b41028013000e021c09781db138a081c4e38181008a20b20c0c2590aa504be102812d002a0034009882510462ffc09781a309da13ca097c12d040a004c00380bd082a26ec0d184f5139e110424b89d4825b270c089c21713b2001c1e3881681db08845f940098022013a003c009138e001c3ee89388013275c0038939006226fc0d689c30226082404a80ed069e0dd41b589d3139e139400483bb13aa04bc21d89ba81db01ec0d689c30412275c003893901020ac402787a70bba003c008801b13820574076819d0c16151c0c081dd03be07544e240ed89ba13945b689ce81630d2c4e7400793ae06b44e18007012226fc093812905c5001e00381ad1386044c05889cf09ca0d6c00482150dc6272a058c487016227440d689c306ba275400381130106146c4ec830b13a603b464385c081db06b44e18113010601ec2e785d5182a03b442185ad024a083c10489cb138e04a40968569137e26ec4de83fb105211cc24c80fb16b604fa185c1ad13860d744ea83630615121e0d689c306ba2754003834f06d2274c185c04b182a04944e5812d087226ea058c1ad13860d74003811308360d3c1b289cd0096008c2e785d10bae03b42bb85bb0cbe2764185820f041227144e380b10c9d0c2e0898bc4816313741b289cd06d2274c1a78a1d17320e5c05881670bba1474224830a816311b4089808103b60a6c4de847b01f6163c05882a5025a26ea1cac17303b5001e041807b06ba27541dd83b7139e27441788007069e0d844e6839f08ee18941fb400780e20d744ea83bb139e001c2e7804a86bb06b44e1812f02620b8e4dd815b851e272a003cbf701da01dc0d689c305c61374462819d138a056c003835d13760a3c4e5813113aa0edc21c89d108360da44e9435d8226020c040812f137a27541db89d105e2076c1ca829b0c550b8e0d689c306ba272c17189d5025e1e3a1aec13113aa0b8e1db87c113a10abe1b480b284730e7c23b41ad89de06b4109c095012626fc0188938835b02044e481af034e24e44e086390bae303c1ae89cb042626ec09389bf0b7a06b44e281dd1129084e4e481af06ba272c10589390c72175c60782e313aa30540d389c10c6603b4109861313b226fc15782390882077c4e78b6113890d7609686e31376273c10989d906ba20ba157c113024e04a44dd89bd1052272c15782ad01f6121c61c46e3825a04c444489ba8c67173c31c8632847f083411f463993ae13bc04180930d06012c4e6836306b6274c37689ce85c704c409582e284330ef41dc89cf13a20da420d4213843204a410989be8c67039449c421981ca0862171c613137d086649c89cb0432184c4df812b13aa0efc3198021138206941718093138d18ce09589d5077e08640898bc5012613be2f089c68427039409889d5077e044c0418939012213bc10989d68c27178404089c7058b24e44e582c5041602443bc89c119f207740ef8895138917860d589c8847f157411f42e382260b8c5e244ef888217844e742138106020449c8213043208344e289cb138e05b40968131137627540d281a3088210e44e789d309de1bb44e684d70bba0d841b4869e8bc32f1421c802313a6170637689cc8a37085c27185198c6612a62e1800311ad124e043882b0452087c4e289c3138e024c29287cb13a10d760b689c502ca27041ae84f5008a20344e7435d802e0cf44e78441087627544e981310eed0cf61e8834c80df081403784dd16b2068c4e28013040e271c63b89bb088202a430889d480df01bc37382e3804220b20b0c9cd05c6146a018c03101cb06bc4e4403193ae027c4e1803101ca274c1ef833d139e0db42498b8d0f4e2714008801b138217740b0835c867b03944e984a913aa0f7c4e680311386275c272835305c60eec19e8639179e23144e282270a3226ec09383248a3303944e984a91111039628c89cf0062027c072808108761e5228cc36b0a3103961e386e301ca26ec21c89d48a33270c0188493138a05844eb82b1013e1e9c02789c10bba004400d835d913e1374462860b0a8e27240c081b70bc100c615889d7138627644e6883f0062274c1ae87a30de500c64ec883f13ae270c27180311382177437988a1069e184c2e084ad0a32167c234403180622e0a41fc9d70aba2012379c9c10bba1bca41bc34f06c20d1c17489cc89270f4404f8227010e039409589bb13aa10e44e9836d171a004424942b782c2228a022c045014624e2022c15f02ee13d44e789d709ba022403f802106b6011437385d113a202a42a389c703be06042ee82eb073e0e3a0e6c20703be33e415b81cc8f1b11043c64835809624e2416c9c9034e2702413c7a31381046608c820b0b85205e104820f138e22e44e24777878e22da31ec63d009512a6412809f09521ddc1ba8b79167611a240ac1151379204e27289d6824304844de480d8c22222216ac2d5139120164e387dd836e27223b1c1df0475146e27089cd0bba0d4c41387630a351f5e09e89cc8fab157427182090c662ef40ad816103ba2e6c4e2465f89c6197a3e5c3c909c620ac4e28161118a180c5fb81df0b9e270450e839f139a1a0c49c87a3836a))) (q (q (ReplayFast.packedGroup 6 0x1374462841b17ee173c28e40e781ce275405589c3035a1e3c30889ca81cf02ac4e181ad0f1e272c00383bf076e27644e8822d182501d60228007024201d407380fa824300c449c8097042602ac4e182091026048c4eb40fb812e02ac4e18209006224e410980fb13b213a41de851881f726ec04b80ab138600c449c8213000e275c272835b0f1217344ea807101c6271431e88c4815703ec11189c50456276404b8213006224e44eb855d0ef2270405585250c46274460a813d0d06273207dc0071826274409080fb139d048600386e481f7001c07d863713a903ee4eb8097006224e40038087078e2764270820d024218a2072c1dd07f902ae1038762812f271c4eb8487012e001c27184e513b2273c11085f0812f025c4ec80311272001c09680fb138613f4072885b010e2714055821f118a272c62b8bf70b9e012c018893906c20d8c4e689d311fe086409289d481f700c449c8045000e1c1c09f89cf034a270409780e701f504fe10e84f2825b04b4243412f806224e40108045000e1b9c4e883cb0f1a2752096c09713b200c449c8007042e039442d8087138a02ac4628bf70b9e04b44e783bd024504b60188939106e00c441a40e5842e00c449c8007010a0ecc07281230dd2273a091c35b057503960188939035a03ea04bc007012d00c640287a3025a2764051800702460f0c04389c101ca275c2ae8205042600c44df84e302ba06743018c5703be188c4e285cb044a272a096c0a3000e048c1e18087008a08ac11689c30236272a091c0a3006226fc00389cf024604b44ec83c7010e08ac113822d138627144e588c518ae188c2de8826825b273c4eb855d0f460ac40b041238146275c00384e509c2270c4ec822b17e50476179843281f726ec10989c7000e02ac37489cf012226fc04480fb0c62222207dc213138e024416a89be815706b44dd8213138e087410a89c28093275c1b289cd1272001c4e181130156274402489d9012e271c34185cf01f60f244e5411b81ce1e3a07dc007012e271c10983c3045a0c9404383d507b626fc1f780fb1096275207dc11b1085012605589d1138624e41b289cd069e0f0c00383b90092021c04480a7061620544df404993ae270c27183b91272008c003807d0926272c02489c50436271c109830b01db048c3af89ba8157270c089893906ca273401189d7069e02ac4ec84e301da03ec4e3821b138a01264628bf70b9e012207dc9d71386138c49c823104261a0c2ae81bd0b9e175c0bb8bf7181e23140f5823a81db001c07640ab85e2001c05580ed87aa2872055c93913ae0d944e68007012e271c34185cf17ee089c4e288c509ba0cf204bc0a901d901c60038071044218ea038c9bf1272271c03889c30156025c16240ab937e24e403889c30766001c04b8495000e129c37d89d30aae13d421d89ce80e3025c038807500ee001c14789cb0bda0b0c05584990df604fc2ab85ad09ba183a055c3b30929025e115822d02b6270a022c9bd025a273c0d689bb11120e644e582e3025e06b43a3812d139e01141da89d10eea13fa022c3991396025c4e382b7000e084c1ae8087035a26ec08e804501562f945fa82c1053603ec23682aa873304bc1e489c2812f025c4ec800704420e8c1aec09713b206b44dd812d06ba273a171c09713b206b44dd812d139e0b8c1aec3d311110b8e003809713b20adc44d8086856f025c4ec812f138606b44dd822d02b5025e09789c3035a26ec08e812d139e011427483bd012e0a3c15b89ca842b087c0ad4097842a04b44e783bd025e270c0d689bb023a011464e8bcf05c6271c1ae8097095224e2171c1ad137604bc4e189c9025a273c1de811d008a32745e784e9036222844e04215825a273c0d689bb000e022404383c5111104be009812f042a084c4e3823f843a068a10ac12f042a06b44dd811d025a273c022823f13b227240d789d7127213843c8423f825e004c3784215825a273c00983bd0de22762097c1ad025a08540d689bb025a273c1e3812e842b1d1c57c84f90b1602fa096c1ad137601142a384dd047e04b44e184f513b2275c4de811d042a32742df85e1138e15742a442158a8e04b44e181a1000e0224372412d835a26ec28d81ad13760a3c4e580450a8e137411f82b7000e04b437489c6825b04b449c823f0a8e13740228015042608541e88345069e215210ac213047e06b44dd828f139608544ec42b7843e08944e389c50426323a096c1ad13760b8c0038547047e06b44dd8031137e045c09684dd043e068411289c71386271410982b685c7272c14780e581ca270a11fc23f08ea24e211fc23f00e20ecc00a82e2847f00541d981ad13760d14003836913a6275c21c89d509da271c11f83ed092908fe2eb8c0f0b9e2fdc03883b30a8e001c0438553138613d4114878313b2272c4e2823f055a0e622a9c54709ba06b44dd8007051e23144e5882b138913b60d689bb000e13b22a3c0150be913b630e80a913961c1c276451d86ca275c64389cc8a3704744de44f3800e1ba2243c5e113850f260d6878e873326f405581ad1376048c1cc80fb08da0f2424384ed851e270a1e4c3cf0792275423989d0890f005424389d9173214944e8448789ea0d321ccc1ad1376048c02285f7180230541cc83b3002a2d9c1a28939069e012a1aec21309d222cc413430b8cbe) (ReplayFast.packedGroup 6 0x146e2b1831b1702146a2e2c3c70aa9170e00a800d180d17063b3871511a21e122dfc2910b7516f650e813d06ed154612b81c30382154411482d68b7703541fd82850b5b0c74187871e8aef16b40c781850aed16b6141828901a21c7a2bbc0cb0e3e0a122a6c59f00ee16920d0c257074a0b7c09482c10a9a06843d8413f80fa01ec03f8149058204fa226c56307d611342d2447984ce11e212dc5330912062c1278b5904b6080a171c53305c5158e5ef86a68a7314e43244561862e09a4280455f805a070a2abc4850fb10ef60c883bc8aa70b0403e81a109951526407810c844308840e04315862a2ed22a3c0370076044229ec31b08b2146e28d8bb9085914761258c468327064c0c380188a37135c2c5842c8a3301f404283f88a2f0b9c58545158cca04dc36443d987d20f6404340538cc61aac02986728a1f1ea4356450b861e1a2a283c143110d140606b8500827304e4217444988921afa226c44d0d9d14060678018829f053c09744fb84ce0a44070437d8fb614c42e9430b856612dc156c1291762054a106c14d041a0df208dc2ad02361d52156c2ad0ec10c26185830882e705cc0ec43bb8f8e0eea10bc21700bd02fe05f80ab00310936121824c89eb00e40fc44f3829a035408544ef96fe215a276c5df065913760df85ff037504b6138812c89b304a42b087c889930c1434b44a98ace16e2251c53110bd124e148824b0316124a100c53900c60802249c879038631a416f40cb81a2032a22ac4550509121e298864888eb035438484558b1e10ba228c0ad08b6236a1c6c46d07190b2615682c916b5113e06a843487730ee452e441b896223aa20ac0630a72080a1fec76514a50fee06a84330b1e0a121f7c44114d10fb61dc8a5a87b714d446c43d38b02117437f43bf877e2c421e4c44114c90efe580844114a9041650081051525000e0298002877b14d428043bb96be10ca1dcc3b9088210e458f43b9964210ec59543a386822be21ccc4150826006215dc58b05750b5616a86ee87272c543c58aba86c71ff43ff85050fed0d7605483fa867b1c8c352431985220c62192c43708722962185c097122d03fe0f4858b0cf9014602889eb01fe278a171c18d049e03d41bd820285ab0ab437a42c58d7a19a4062867e857702fc0e842b796b207ea140c6cb0d2204dc333427d8b0615ec2c4858f072909262c685830b12163c0b98ca1019213ea0e3c3890a79066e2da81c6825704ac318401b8152006a083cbf103350266083809884770dd430642318afa16142a784ff07a216cc5cc8027000108b64578604844f00342f54225889e158a08ec2e90239088e37581c0843700ec00c883103320c5c3cc421981a603340e842178a66192210ac20500bd05c60b885810b51084e12a814905bd03c62cd8501034e229205ec12b01e102d605a80bd085d083e4498bc7085d083640f876c8417166c25c850117de2f62102c539111d07ae2ca88a8839b116c40c41ad845607020cec7fd0a7e1ffa030c06107261ad20b0c03d0b89037e01e842b1742037a0adc22903450546141858309bd04fe12482da825f095416f412d8c8a0d12092c07d02a1048e009801711d213641974121850220c208dc2ad0efd045e08680350215044e01a8aca8133026401a806681f705a414240ed8b322eb413e859081cf1ee40aa8a90800f001c28b80e70a2a143c3f640e78a2e1fcc26185170991039600b81d8816311445b58757063e2f8a055c3230865025e00a801101b102261e08bd2804300844fc89ef03be27d203bc0770d9a111435e4077889a128a03ac5330a720fda038c53f0a1a157a037cac9051e299a025c42f06de10ca024c131092901162e483b0808708b44204031805e18d2010c02115a2078c557402183ca0784555401b844215a412e40078a16141c3d087ac8007000c00d89c3000e272c10584ee800f006c4e185e10036270c0188939000601dc0218089138e0834103800713b227144e789d716b201bc26e89d10ca21f5a00dc1130005001e0018207138a08344ec820916c2270a001c043014e000c018801b13a226fc02289cf000e012420d401b835a26ec01883b9076e0082003c82d006224e404b89c70086022403e800719da173c2eb8615181e012c4e285bd0036272a025c5d7181e025c4e38003008a273c021808916c227644eb855d01ca08ea022c1ad1376010c01883bd0776029c010c9d900e22752001c0750005006e0af81cc8007000c4e18097138e010c044803112722f1400d8023004201144e64003835a26ec021804b000501d602181ad1376012e08b80748007010c044807f006224e42e18c39178a173c62b8003009606741a7833b09ba02c204bc0a9008501164e08165008601f40188939008a068c26e801908aa0ba44e889cf0c52275a03ac0a7137d010e0218075139e025c05589c3041200c449c8213000e0f0c07389d7010e089c4e280ed1872323c60a84dd0d062dc44e640ed81ce01d44e783c3000e021c11680ed1395039e055800713b2039c4e589c3008a046a073c075139e0f0c018820f1271010e03a89cf012e02ac4e180311272084c00383b3035a1e3c4e5882b138a039c07d89d916e2273401180430b9e275c5fb84e3118903ee0038075139e039c4ec83b913a20ecc04b80ab1386084c0188939035a1e3c4e5882b138a)) (q (ReplayFast.packedGroup 6 0x1c22e854d0b3209fc0d98ca3043a0a442218191041908a62dc83d50a7508761a087c105ea16740778590841b005406d830f034a09140d986230b3a08342e28857043a087e2248362843b12342d0819d03722d52106c2f903f301e42c841ed870a0bea0dcc7eb090a1f8a0c4c48d0a2d05d614882830b06053e5d6814d8a221b82097c7a7009e00bc1444107872a07ea077c0010672041c0d280ee822b01245c783d68217045414540d7895e02a42b583c507ed034623989b2813f0cac1af88cd06a1001e0038291013e106414440078522027c00380d118d204bc027409f800e053c0ba829301ae0624231814d0216001c04f814f02ea035c149818908c603440dc827f0eda311c10f81ed175a15f416084d90c0906e61498c47029a0a0c2c486050be604320c4c60f07f5035e00381750526035c0c48c47029a0a242a386428313001c068817501ae0a4c623814d031207dc08641898526311c0a682830b1218140fc810c81af001c0ba8293029e118c06b83fa82eb05d40a7c70d0312001c0a78291041a0c5c1c081b883a703542e841b98752217a0c4c0070b9e001c2278225013e0a442ee83c30c51053e00385cf07e6027e0a78007013e05d40c4829301ad027e386814f000e02ec0dc80d508ea027c21741b9800e02ec0a7822506520e04251414f829e001c0ba829307f6062618c846282eb001c23384f308d1053e0a780070e1a0a441fd82250702217c2cc820d0ad60f0c2b3837d05bd053e00382910e1a0fec1128628828f2d2c5a9852515c5001e1488006813f161c207803f090e0cb2037c06f1659001e11480070c26095404f82de81af2eb45bd858308560a12003c2290372001c14182890b1209a406b885f0972051c18985610ae614ea0a3c007037e08a419e80070506163c216845b0b12217c0dc8269087a07642cc84ad05be0b642b5821d02b615c40ba85110a761a9c0a583a10be1001e19e800704ae070425b8147056606140ad81a104ce14aa003c229000e00fc0c481b904520cf4003803f03a606140a784fb0972019c29d82eb10be0a340008025020e0b4c15e41d388560a142c4871f0c1e074c42f40078452001c2a6842c800f08a4135833d08b606e425684a705be0b640d28b9d032218d40598007077d18d616f82d9043e14442e28b5d0d4e17c63d585f10db918ae18983f2867b08a419e862b08d20c5c1c084870bfe12da315c62b067917fe5c785d2881302cc1d082fa867b08a420485fe862f18d419e418983120c5c25c41b9837208a2204c469081208a231cc15305b918de5c782de89731c7c25c46358e46182a319c2e7162110660d9841905bd18c62c082fa8c530cac35344e58c52138c2728b028c532adc2708abc84e70a4c16f422984e608a431484b7052231a41444629845209cc1488572865f00f4197422984e608a40da84190eb508a61488629031609cc159825703ce07041148c1e8c5721cc2a84629896e09ce139859f044a119c22482911619189600a801101b5054e03e808102a505d62dc81750a75188e25f84fd127a0bea30ec3c306b9186e3cd84850f3d067e0cf86a2855b0b7c15682d686a30d7c1a84615878a12ba309c7a7009e035c144460f8856174618985d08c17112c36645ff87e613ee2a6842d085e0c4c06783e789f60f9a2fbc5350c9110262ff85f70811180e3d286a2881317fc47e854f08121a8c3d2829304d6295c30583d7171e02f4301460b80820124301cb130696110458145ff88b61c322fbc29316f61b7c47e854f08120a4c47e85ff07ae2e3c1a58bad0b060a0c1428419085617da204c1b9081117fe47e829300920d2c5d6858305060a140c7842b0bee2e3443045d78bae1fa22f6c58d05f5165e2c684bf098212e62808284892730c4393427384e6110c386822484e709cc3528291092609cc2338597097217b22f8c5130da917b62f886bc89271b74139c2730bda0a4c43987b70926067e350866f033e1a7a2f6c5ed04e517de43e853f0db517c644686d68bdb0a4c47e87b70bda17c22fac50d0da117c62a786b70a2624cc58a45ed911a01c22f5c76703921c52139c6a30d7623f43db86d904e61b4a2f0c1c90e2d17761ae898905bd175e24287e0809302146044041826201040244597833a165a0b0c03d02c2005406d45d5971e26220cac807032a09f613e82888adf0c0c263856f083901c636980710da1174627d828487130e2423f45cd81a603343ab45978a9e2c3a0c0c181054515ee2978b728a6714cc0c5824f0406165c3248bb30572303400045638cc62834346455f86920bcc21644fb8b1e158a10bc5b5042d09262bd82488257029c095431589760c5220bc40f082d048e1ad88108233003c0914095812a0462116c72d045912e614884b9032212743bd827d807a186a135c1cb01d209ac14241b9852221e406b84fb049606e4650855e84872c8c4cf83551635080610084150486076a0dcc0e1031606e4016804f10f601f413e45a586060c04354455f8316157c43d4553814e054a0d0c3a504ae06842a945a38a020a1c144456384d21404055871e8a9b0a442c784110a37103c1f345118b4611262e685110dae146c224450780f6141a224c4490a9914f63b5878711a21c62224c5630a7a11242d245cf852208322a3c54703ef07dc41040b5816a03a22e6c44d0dbd) (ReplayFast.packedGroup 6 0x10437b40538142022c3db80410886021c5d68583050605dc0c78acd01b600541a480530d321a7c437869680a70ae437b824301ce1b44029833b1405039e284850f0d71033e39880cb833a2bb2050c467010f021c0c580a102a201040438533014221e4070858f085a05d417e86a70a221c0a043c0a108aa028406780e7085a032c08084ef16f6021a080c5610e01039e2c7851a81970c4c1f340878a22021a050c06500db116c0a6406580820194070858300da028426f80ca8143118c036c06501c216240c5858f04ce160c050857904d221e4280806d0b1e0452036c06510f203841348501085603842c4818b0b1e099c2c180a10af2163408381c280cb0194036804116f6032e3cb80e680db118c032c479008201945bd85110d0e0994036406580ca051c142406d8a221bdc33a82a10d0d01960c4818f0196040403683e900c904062158189030a063c25c8b5f019601040aa85990c1a04042b5846916762eb42cd84770afe088c05982fb010a089c1c841018572094c14582bd051a040416a41898506051e2c18bad08d1032e23c812f028e06140c784b9019606140c78b5f022b18ac21640cb828e06140c784b90322010408a841700da032a08ac147032206140c784b916be166421581150afa15fc0a485b9081214ea0a4c59b08d10456215814704fe01040c88185031e1a9c25c8b5f02ee0ae42cc8149022a094c322889910ae102c27882e7133a2c641aa8b20822b1c2c39b8115103905262cc859703f1051e02082830b06051c0a441758b1e1584216414989be1bdc28886750cd21b743668693026e0b2a0a3c147025f028c0974147850609a444185a305120a0c0e1858f08561634083c3f30c3a07b41ae40a18b3204bc01680a100fa041a09fc11b15d1045639b85090e1503de040807b04b9032e37b82b902aa19dc42986590cb6199c33182330a26159205ec5150d1d021e36186870daa1abc431867480930a4c2eb404180820a4400380438b620532020c007052205d40c2818b031e010c14284570b062eb402083e104ae1d6c1d2830b028605245d385bb034201a42a8837500ee11343a5872a8083001c1488043050a160c5d681750316063c38f858d0b12163c22b81850b3202f402480f702b601042dd846500ee021c0e0836b1832043c2dc830d0419010605e82910086115c0038175050a063c38f80f70082160c5d6858f032204541788481055a328c10f80ca822b0a440218457055a0a440038175031e010c22b82850e3e02f402480410b062eb42c781b3027e119408a8377027a120209fc417109103de024858d0b060d043a940bd8522010c1358007050a160c5d681750316063c38f858f08ae061405e85bb08ca01dc07b813f05e20cfc04382dd028612542408516810f091412a808703ce062209fc465027e0b740a1814903b2153c0a3822f03520ddc1868518828f0f54034810e827f069411440f78b1a160c1a08af9078e1d4a05ec291008609ac00382850b062eb40ba818f0e3e163c0c280f7027e051c0d180bd04521ca419f8431109201dc0e38188817b0b7405e842f08f60842114c1b306ee0c3c03b83fc828f16342c183410bc61d4c0d28636827f0a440218007050a160c5d6858f08ca16b421940f7848a18e2077c7c30fa61ea43fb40cb858606cc169848d05ce28244dc8aa70c3229f2021c17504fe062c0c2800705221664077875b074a04a407b80cb01aa017c09f8ba700920b040d08041008632142a88375103201dc2ce889908fa051c22681b881ef0a4407783a50eb604a42a940ef82ea062c07b805f02ea062c0c280f70196063c07781e70732089a077c29101ee03540778819042301dc0c440ef81ee03540ba821101de06440bb844308ca09cc09a8229050e1b5c24f891f05650a1e3f287710f9a1004259851e8453175c24f86ca843b14fc3f8421182ea03dc108818b043a104c0f382278cf611ea10ec00701ee16fc148887300ee11940c440f782ea03bc13f818b0522090415640f3838213dc1bb40ef82ea062c077805f02ea03bc10880070b7e06940c5829104d603dc40c80770312079c07983fc83cf104c1c4850681ef05d40778211000e16fc12a8245052211945d6858101ee079c043838b08fd079e0a1847b02620f5a07bc29102ea001c07785bf08ca2eb42be818b0322091441e82110b3203dc114829102ea001c2df8465091a0644439808302862ddc36f829303ce0bc447241e785222eb4246857f0afa160400381e7061a217c086820d874e0bea0f3c39111c903de148848d0c6503be12280ef01ee079c374411588ca01dc28b40f781de083414880f710e604541a640f782ea20f4077820d050e02e4148818b0322089c0c2818f0972069412a82450366001c2cc846500ee0e0458684eb043a03dc3e08617090103de1a1808701ee04c41fe421d80ee11945cc848d089206e40a341e7856a1fba077c175041a0a440c88185031e12e465181b3000e16640f3837706620e7c1d480ef0b71079e0ba818b043a02f460d81e7008108760ba818b03ce0872149c293056614142ab42b3890a1f7a149c7e70a0a1f9210ec29102ea06140c7820d097211944398287017204545bb88e7090220f417388e4841b05d465181b304fe063c0038599002a036c2a6830f041a206410e8376841b05d40c7801501b6)))) (q (q (ReplayFast.packedGroup 6 0x10415c8031009a005c0ec805300e214443fb807705fa0bac17480a10ffa12c426384e1163a149456d40a1857203ca03bc0430082012402685110b76014c00b81d907c20ae43fb877d0fa601dc182812f15b101de3c088d10e1d01c62dd8341019201dc23280a080a7010c02680410a2216ec3988b7b175a110c2c1810105090136024804d01c21224124825a809b0104021804900a602ec35380310a221cc400b82b903b2013417e82eb05d20bbc03887f704be1ff204fcb35164a0d6c4d0407189f2052430580a080a72eb449d858307c5013600b81d90082144415c83fb0af624ec35387310fee1e5c2308b1715ba0c0c065404980620104021804d00a60c5402482fd03a60c3403880f7013e180c06d85130a121fea038c7370e1601c4284811a813f08743fa4049808200c40268043002e027c15c80e501ce014c08a80490a22067409f836916f504fe0e3848d027e2c845988adf09c21f7c3f3852516ad04fe2eb853f02e9012618a82b9166a071c024848d1665045602082b9062a04543fa821d15d904561fd8017013e039402082b9022a180c0c4830316362b6428485130925045602080f785722bb206dc603031201842b740cb8bc21da204fc18b040101c638583570e6d014e0268031008612fc029830d068204fc49b80c880a700c402683bd0086010428882b901161a9c398805305d20fec3cb84610ffe1fdc2898b2c80a713f457c8283034a182c2348ae7165e2cb42ae87fe809b005c02082b9009a014c1f980e700e2062c04f80ca80e3013402983f300820dac03885190dd2088a04fc2830b06041c1b6826c80a701341a083f2809b005c018804307e6013406d8053013e03840c58583020e0dcc136409f87e6013406d804106e2052a029c015002e0c7c2dd80410a220ae4398819d00a6062c0838373013d036e00a801707e6013418f82ef008616ec2888031126e0e8c141817701dd01360268031027e03dc06d811504d9036e021804d01b60a0c02083f301c200c409f85bb032203dc14280c102ee110c0a3863f05f5054627184e1157d052e28c81610445051e1ff841f0f9e170448f87d0827f12fc31884f8822b16042bf82fa81ef0104288819d0e62005c15c80db01c20764079c72115c1036e2c785ec809b00c417c80db126e0fcc079804d15ae0e2c1fc40f38782212428c822281b7010c17582f90082144401882b90e620fcc24e80c9033a087c59a40c985d60fec17c84fd074613e4141846503520694079409f80ee2cba029c731022a014a018c0430aee010c04f80f707a2005c417813f01922dec5d685830b360a1444d855900620882064c01701921224020851105e60ae4398847f01b504fe04f8017105e010c09f83d1028e0d045bb81c106da2dea0a3c3d106960ba41fd846309cd04fe021809f05d20fec17980f700820ae4288854f0e620d0423f815081ef0bc42bb409f80820ae404f813f0002128c07b808b0a9d03de02082b9027e000404f885f0a2219340a5873101ee0ebc0218041129503de02183fb08ca03da09fc09f027e051c59d857d1759051e0218041013e15dc28882eb07f61cc409f83e10a620ae42358797121e217a09fc04300820f342aa864d029608ac09f823110bd04fe1d3894a813f010415c8043013e05345bd8bad088616042c1857f01c20a0c1428185018203540ec857705f60bf409f847f028e1a2209fc60708021082080c0c1027d027e04f80430aee005c064848901c2160c44883cd0ea6153a04fc0430aee0bac1fd8041013e0a0c14281910182067c5bd81770201067e2218195946614f209fca330c0d040628880ee813f010c2bb82eb079a16642c48101013e12a41fc804d06ed027e021857702020bac1fd83cd0082018409f83f50146027a09fc2b9027d04062c180430aee0bac1fd8100831324cc3e8417585661f9a0b0c0a904b905462308797091a06e4595412f8a221c8208ac5110fa6087c34e87c2820f070c11f81be81b706e4246872115bd014e3b9826500a502be58b8add015e17ac17f83030f7502be18083030f69014e3b982a10e49010e0298043015d032e28880b98a9e032a057c1070316302c08a80fb0082041c0c58115031e061405780db0d1202e40ec8b7b0886054423d8483025d054637b82b9028f1234173867703922b7a097c7b9093e1b3a08ac11504ce041c0c58240822b045402080af0dee0ae407b4107815e0a0c13e8106822b02bc23241078b1a1274020843d0572160c0aa810704da1bdc03b8ab1162e2a5459684c50ac5041e2c18101975a119207bc07715d102be029810101ee06140c78107050a2d7c05741078b1e09fc21740af8a020c3c216407b80f602ba080c053050603dc2d685da81ef014c076c45d0299021e1278489194206ea029c12f00a501c604080f70445014e029806584ce038423c405380a60194142858309be014c0438041057201c2032c053010e010415c80650f6e064413e80f50ae214442a78731033a08945974065810e189419786a7010e1894029806481432c9c56e8525165d01c637b822515d10196304809e80a7021c029819508ce022c35381010dad014e0298289050a163c2c485830b1a03b40504053810e02843db816100ca014c1f280a101161edc0cf80a101161edc0438071020304040bb87b282031acc49386b881cf) (q (ReplayFast.packedGroup 6 0x6143a18b5f011610ca032c3e106de062a022c52f0bf601c414b856d078e06142cf80030b2a130c2ad806509b6134c2c58045069e0f840ac888f08f61ccc37b82e703cd011629785fb00ca1d7426980610ada061400184631136033c022871280cb0184297836f0ada0f1c0018065028e1562032c06106de000c190846280c314bc2b68003101611bc5d581770b02226c03280670e2607a403040678062039403384450d9d0196297846f175615fc4558b7116f6202c0da856d022a03ac001889b1032055c09e83c70e6606142f381a70b3e130c2ad808700ca01bc08f834f003a261c4b989b1012a26b208fc52f08de000c5bd880b036a2eac2bf88ab027a2dc42c084810d4e0b9c367844b023d079e503899d003a2cc2032c065165905465b2871c81e70544079409b9662126c54c4037806e026c42884da83cb1d0402f416783c20794554409183e6059a047c5090d4d0236048808d13d5022e1908535011e0c54478808a82770ebc086410188b20402066c0cd0275078e30682b1086504b62da812c8083018c02041cf996e080a09dc01917fe073a048c0910275076663586808287050c16d41d3879e171a0e4c07d197d071e3408c9b0d11070e1d483f2823b04741a241c198d210ca0dec1fb194206f209bc6530cda04dc33840f581ea1dbc0f08a811506110452140db807e036a0dfc44b0d4d06e6103815f106505f60be868082d703dc05640df82d6037a0d6c0a70359024e0518092829312b40a4419f868e14b425d88aa81e3166c5d6846f0a5e2354078836705d2082a06fcaa3153a0d544bb40c990ce1a0205dc0310d01024e15887a709b501965938ae713362c7c56083b50125009652f8b2308762cb2001c52f0006165449740038006067c012806508b612ba032c3eb01760f940e180df03820f9405d8bbb004a01941f581b9037e0d6c19d86c10d5a19041bf80c8837f0fac01281b907ca037c0e081bf0d4212d4270852881bf07041f280bb177600941f580030372037c22881c3038e06fc1e48b4e838f0cec36086ad0c820dfc1e441c3974203a20dcc3e50a5e06e20e0c52f004a0f941f581c1037311bc22d81b883830fac29780b300ca0cdc49140df81760fac00183e5033e00c406f84ae837f1a6c1bf869681eb27a44f3844113b50326220895c817714bc2f44067901219e2012c3eb017614441f280c90a5e0f94486851100620fac01282c5044a0702012c0650a5e0f9448681bf033e25c44c880f507e2144401883eb097a0c9c3048067135625143528353134a009414c41bf87ca0fac28881bf01e9070606e8467145d06fe35286af0d860d845ee40f580ca08f443640d785ca1352032c3eb00ca0ac407a400387d6129c2978523000602ec5bd880b08de06c40df400387ca18bc297852302620004253819f0b2a000c08a80d70ad9000e15583e505c614bc25380310c5e11bc2888523026200043248002837f04542b6419f8a5e0f94486852f0b2a16e40cf89210e7615b20cfc5950a5e24bc1f283dd033d045e2728392812b0ed404a409d8252054c3ce8222811f2edc19080ce80eb043408b809d00e90236046808f151506e62cd82cd110906b6255871080eb0eb403a880e812b172c04a861e835311b45b441a5873211fa0d0c59b08cd042e08582bc833f1d642dc419d873e2da41f9827906521f1c44b8332833306c45bd417382e60fb202bc00f00ad0656236848c832310dc45d418f958a10e4523418b915612ec484418993222654239896482d705ac1a9836112dd059e0b38031033106160f5858504c504b615c8000824704b41a24093812608240914173864a0ee20b5ca9b06b625b20b4c5b5057200041bc8253019611c20b0c5090041052e44e85d2829322744c4414780fa18b2004c34b069201fc004406b823a0d22001c6750d5e0374162806b000619a209fc1e3159d04be2fa869e808301041f9411d812e047208dc097082d034e069831d0865045604080830ab10406285879881f7321416040e381c6094207bc57d0ae903ce59184e9158500ee01d860101b103be35586b705fe1a7a029c5a500a5039e217813905da10b2072c3d30b5102fe20b80be81c30f2c18440db806205aa06ac2711131033e2c585cd086500ae125802a8197046c19d8736819330143614037806e07da05cc58d057502be05483f481430adc0de408b8bca152a043c9f113ba0a3c502403180620a540a640778152191c1ce825c80e315b40d6822280cb0fc43d340538d32132434f404d824e083a021c0a30f4d010650883b0806316640268031176611e2018c031009a0f9403881910062010c0bb8511008216c42dd80ee80830104018804300e206440c5818f0e7a01940298b7a80cb0ae4288873100ca035460c4071808600c402680410b32144415c82830b12189c4368583175a1cc436388c30b1e05cc1f5806586521a9c2338225015d013603280430aee0104288803100e216c439882b9009a02e2038c07101f601c43db804105720134306807701c21bdc12986050a762eb42c0857f0752102203bc16900e301342a780410a220ae40674053895a1522026c08b029900c6021803104ce038402f4049810a26a2018c0430aee0124018818b010d00c6024804d00a6010c2dd804100622dec5d684430b060a14060819480a70c442bd40318086) (ReplayFast.packedGroup 6 0x289c0af894d014617f200bc15d0166289a002c9b901a225aa000c0c9029a166c056800100062f02000c14d000a00cc06487f90002020c1e3893701d6086405c4001800a00cc01c80c90002163426081d10432012c0a883ab002e03ac05f4017813e02e2000c14d000a00cc01c80c90b360ac405684f909fe08ac00b803111fa00045d680270b522eac2b481a70e5e076c196842b10020eac33b80478a8a057c0244019933a057c5904001808e1a2c22e840b00020062023c30f0c55006600c868b016e11740a481510756042200bc01701e205b40b2872d02c6066a01cc0c9029a166c5af87f902f5001600280c9029a0dbc2374005829a03242cd80ad000a00e4212813d0df100e60a6846f019100163fc814d0192166c15880ad0082001401c85ff07521812002c13d000900e6023814d0192166c2d5814d0192166c05680390079011e15880410352011c067815f153e11cc53640cf92c211cc4b8404792ea057c550403d8ac604fc1404039829a2fa409e80f5029a03242cd80ad032a0ac409e800500722cec23b4039829a03242cd80ad032a0ac409e80050ff200c4019803902520ea45c983d880730534064859b015a06545d582b1027a00143fc815508562fa41bd803301d602e40678bff062603ea019c14d063a03242cd80ad06462fa423b803d09e204f402387f9007200cc47e814b053e03ee039866110d61972039c8b102be01ca000c5b5027a03ec0004027878e159c09e89df023e04b40a08921004e179c08640a183060282064c14d17d2062c018804b018203220c5c18b00061b5c04786da8317062c36f4191852e15420c5c55b03160644038813f07e60c84368419185fa02c41b7831b0dae14143df80310ea20e6c433837f0182063e02e842e831702ec0a68b6f08a1061623381a1175905d61e0838c82e30f14247416f80ba011a0b3c3550d4d05861ac86a682bf0d6c353415d86a61a9a0a1c33b0d4d04fe28986a6824311b424b410b88f61b1207ac47f0d89038e24586c480d30b4c03440538986014a024c0e3009227cc0ef89f68093059c09f400981460ac400481b7175a2dec2c08375001f114c21940098562000c051812106ea114c22d8009009e00b43d387c51006003c00884330b02163c2d580490a62152a024c48d0d4e0fd40a3814b0092042415281d5021603d438d8705152d048615888f8821f2cb421d8a5e803b0074090810f14c104862708190803b007453084391689043e0c7843909c62d0a06fc0df0d4d042e2b180bd02c204da071caa913da0784556408990e60532031ca77166211cc594405d881a1b1202dc8030d89011e24086c4808323c4362402b85fe1a9a013c0270b6e092c0fe8ca7082a00ac0dd85b305a21d3a015c0270b6e092c015803103fa16d416d87390a42004c02d8c168057009c2db824b03fa329c20a81dd05860c1c03c82c705c208240ae802b02160b6c3de8c75177e2e1c023402b8b660b0c168800105160e443178c6d0a8205ba013c027036606d416f82d704260a74015402780f216cc013800104960174044824b02860b6c00085b30b6e16d40af81cf03fe10fc4d380850f260e44071804080bb16cc56b85b30b6a02c4031887f134e048408740278b66077416182d1021a0b3c0d3810b00ba018c0f8830717c231d43de86110706009c2ad8ad718220edc19c40278586009c0b7c3b3177d057e28e82970299055e22386a682a3004c1dd4131859231aa06acaf515e211cc5384037806e035206dc03701b504a601b84ec824f00dc2fc4123806e048a08fc0370bbd046601b8b62816f00dc05b4115806e1282080c037176503fe01b88ee81e700dc44740f1806e05ba06bc0370ad5034e01b85b8819f00dc2c840b182e20532057c0370429027e0938108812b0f0c08e409383b21a22045c21707e5021e07b85aa80e31434353406f81a60402020cba90081019e22d832103d203fc21a841100ae086a032c3030d4d018601b8204808b046408340378b260532005c15f0015006e47e814c801716bc005400d969a2d442398a7a8007006c00184f1006e006c2978b6b00060f84058848d16ca00340d24037803604c404180f10b2a00dc18a8735046d00de001852f07ea02bc39f401d886e0fba00dc52f008a019c00d8065008a0614297801b07c200dc1a7806100ce167c261855b036206cc5d6857f11560d9c4c78b01003a27f200dc595003616cc11b80450a5e019c00d800302a2118a00dc04504ae006c15c852f00ce000c4ef8462803714bc07880b300c22dac02282470346095c0c28003003601bc2ca888f0ded01be5928b2101e605d2034c1290805019e0cc880a80c30184022825712ae0ae2032c36f09b50186297804500c206c440584db06de06142978b6b008a01840d8890b11c2163426d880b036e091c07881a304b2095c2cf80030986156c2318743064201a45b2871d00ca0a8c0654065866a019a030c06500c1019e037801b013e03cc0ba806680df186c0f34065808a2eb42bf874d036614bc06b825904ae06142cf84c30ab62edc034806513be1bda033c99d06b62cc2032caeb1316195c4fd4061975a15fc4558b7b06de2dec0018462808b14bc030804506ea024a022c061008a14bc1b4856d078e1fe446a819e808b14bc022893112120184022806500060e7c231852f16d6))) (q (q (ReplayFast.packedGroup 6 0x6e0218045005a02fc097801b122200dc00c401b804a1264077801a8033006459840378062011a00dc0310266003c0b78037023e006a021c0250932065402e8043086601260608031038d011607180cf014a16042168025093202fc0218001007e032c0df8b42807f026c5964025825e009201ec0ed003a00e2012c0bf007a03b405a80ed01c6160421683650002009201ec03d0d0a02fc0188681007e00b40228c9b0182016c0ca80ef16322cc40ae89111642011e1e18122808b10943fc80011646010c59880ef0882012452f404389e208e437c403f81c61604067842d085e02940008044807b02fc036803f095e00f4021800100da0154022cb230396043a021c06d007300e4216403d80da1fe401e8150807f01b400b84ab009a05cc1e1814c807701940ab8ba2803b007421780398b02038a00ec01716e20dc400e401590b20052019c1af002900b606a80148047069c00a401d805a003418780b102ea005401181ab03de005c09580e30c9e160c00e80690549008e0068023000204ac01983eb015e085c029812f00c500ce05880e30b0604ac05380e5029200c400b854f03de00cc092805702a6068c0c0801c8067005400b854f013207bc06981450a7604240de81a70039008e2be80e2801b008c1908c69005a06b40d4800c805b04ac0204023804631a4214839f000204ac00280f4804731a42148b7d01ea06b4006c001000b003400281610045005e03f84ad002d00860238020802f01fc2218135094a1b3a00ac0890db6005c0748013011203ac04081a3010600541a68559022d009e039805080472cfc5a3847314f1006e09383f2802f008c0198031002e009c016817700360794049401b81ce03b40bb80310d0219ac13d80c5003500ce011802701ce00b4267831103260dcc03c84d1006603dc05b40338e8e053a016c0890046009c0c68003002e00cc0e4802c8067010c013c023011200cc01c8b6b09b6041c01384dc807300cc0118017000614d41f940338046039c0a7857f06de135a016c01f0445009e0d1807d0bf9008e011803b02861b5c0478038804700c434080e701da00ec35f86d70802106a00fc0a90175005e09d80e700da00c400f86550062039c036801f01ba03ec00b401f804600b409d80e700da03ec022802d0046009c07384ad00da03ec00f81550065007e011803f0276039c07d802d004e005c256814f0b0603f424c801f025e03cc15184d1012100ce09d80e701f604a405f815b01e603c4265401f9316293400f8a8c804f039c0188681027601b406082751256041a011c13b01ce03ec016814701fa0594157814f0afe04640118bb509ae0564086402381ce03ec013806d00460f94019402795ee2bbc0af898c8047039c07d84a7093205a404589970046009a08cc0e701f60abc253806d03d604640198169949e2bbc2208af482cb12b4073413b81ce01b407d8184805b039c07d802d095a0432029c12900a5007605f817302760074453416391161b5a0aac1870bb105361a68491007b103c2164007800e00f2004c0090299019e033814c8197001c06540bd800e02f2001c0030299054e003862082a3074c0a64137800e04da0a5c19d029905260038178828f001c0b44077800e01da0a0c0070ac50396072814c827f001c1404125800e049209dc0070e6d04be00386f6815b02b40a6412d800e1ee2095c007025504a600385428243001c44e411f845a0532088c3870299042e5f4814c8213001c29341058a06053207dc45f0299038e5d5814c81ab169c0a640cf8b36053205fc007057102ee003825c815f001c0aa4085800e1a5203fc46f0299014e003864a809317bc024400f810601fc04283c5001d012e003805d008203d4067804b079603e402940a58a5a157a04ec0e302990156228814c803700c43a282610caa09da003c007003602ec20088ad0db5014602880548077053443986da800f001c35f4039829a21cc0598b00800f053414b8007007600e41bd403b81120534003881905620004215803908ba0734161803b0baa102c07580171076265c5498a55020a08d2045c7af027e04ba01dc14d11fa0642007cc1302dd001e0a68297013a0b7c0a685ab0b02206422e8255001e05342d58581086605342d5808b0afa0a5c47e80391032117400381cd00ae041c01d85f7017102760a68039103211740e6809d014a095c205409d829a206401c81cd02a616ac2c088fd052e11740e082228117053447e829700720734125881b013a1bf201cc14d052e00e2043c0af011500e60a68039103211740e680871676035c10b814708ee21d2043c14d10e620641578087175a1604219823b01ee11740e683f308160e84278816f017e035201cc14d010e206422e85870866084c01c4087829a021c0a68297029a073440c845d10e6084c2fe8551038503c6088813b09e903be24286ce817f06240b380be81cf2dec0a640b9829a039400183f2813f02e404f40e3800623dc07340d1829a034429b816a81a3053401880d1015902e63e480b881a3053422d85810afa14e407340cf81022eba064c2f7017102fe57f8a7308e62bea015c02b083902e625786150241027e02e804101ea10b4071840680a707d4086404b857e0a9a024c197021500e622980788067014c077402782ce2a3c46f8a50802f28a400b8a250a5a) (ReplayFast.packedGroup 5 0x2ac219809501b6007c2e482b10002023407f801303aa008409b8a21151629fc4f58a85005201640dc400f800a033c0568105000e00442da800f04de045429c810107e5003e00280cf01c600440828031001a015c21580ad0012005406c802f006a003c08e80df002e0fcc0e4835d00c204dc0ea8020802f00442da80d3000a033c00381010ace2be408a400f801a00140828031012e00440418609078e2be4084400d800a041400880cf015a021a002c009002200140368615001a003c03a89de801f003c002806d000e10b4006803101a2000417e806702c5003e004800500da003c006809e801f0014006803100da0f9404e400d800a003c006800500120fac056858300da185425780110e92093403b400f80da001c216830f016204e402a801102260334407400d800a0fac05880e500da001c21682b1002200344ef806f014214ea006c009000a02c40368007085a0ac42de80550272004401880d901ea03242e14005801a001400381e2801b006c002c00f0166003c00b8011010e00140068009003a10ac00c80df017a01c409f401d801e005c006840b02e200440438009000e0094219814b000204b40114005801a001c21781950009005e0078011042e00b400681950012005c00e800101de2a9a016c03100d5008e5538aa508e629ba00ec00d032a004410b8003001e02f40a080ef0286023c5a340178022085c001800f001a002400c80df017a023c0a04005801e0294007800d000e10b400080230009003e07680e3001e004408085830b6a0aa412080d71071003e07680e30b0602c4008807b0211003600b816f002200342da800f024e00740188097071d008e1cf80b916f90076003813d0865005e00380f5001a00c407080110b6a049a006c01113be012c02f400980220024006806d01da021a006c017000e0032004c017000e0024006c42d085e0074296800c801301b405740078022160405680e301da001c04380ae800f1604071842701da00c4056805d021600440ca800900660254012801901be0504003808f020203bc05e8137038a008c0be802c8067160405680e301da021c00840098b02038c07680370066071400880ad0816040400440378b1e0424008402d956625f40b38ab4804b0f6c05c4019832a03bc5a38b3d02ce26e2008c011007a00440128499024203e40eb812f002e02fc1a5817300321214020401980322c8459883df02ba2c62008c01101da009424c802d032a01240c7402d8022009405f812f01da038c01f8581000210b200dc0ed06e200e2008c025093202fc021801b0c1a0ac4051804f00b60044304812f01de2cc458c815d1641)) (q (ReplayFast.packedGroup 3 0x1afc0028401083a0c141f086b080071b5c0018005800200c40028085000e1afc20080090d02098408188770db5002600086bf08021a0433b826111a21a245e886b1001221dc08886da801310040ab802a800f1b7c0008031000a021400381dd0d7e1a0426187410206098417e86db084623ec43b80c7018610140058808800f1a0400086770d7e04c4496868900be19aa002c0310d02000435f817f0dad00060088013000a033c05681050062003c012800d0012001c219809502020bf4158800106f6009c3318681099a194a009c00f000a033c0568025001a04140188009000e00442da829b07e607241cb80610236) (ReplayFast.packedGroup 1 0x6001401d8000800b001c0008445000a0fac367400180021afa003c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25919 : (runProg 6 (evenMask 217) (s25919,get4 s25919 0) p25919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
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
  have u205 := (R u206 Z3881 206)
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u27 := (R (R (R (R (R Z4812 u12 12) u63 63) u76 76) u91 91) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25919 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5956,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1127 u94 94),(R (R Z6999 u28 28) u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u57 (R u43 Z2086 43) 57),Z3472⟩,⟨⟨(R u71 Z330 71),(R Z6252 u77 77),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1328,Z7427,Z1328,Z1328⟩,(R Z2347 u77 77),(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z654,(R Z6556 u28 28),Z654,Z654⟩,⟨Z1724,(R (R Z7752 u28 28) u116 116),Z1724,Z1724⟩,(R Z2664 u116 116),Z5223⟩,⟨⟨(R Z887 u20 20),Z6818,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u53 Z1885 53),(R u121 Z2956 121),Z5606⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6028,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1165 71),(R Z7080 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2160 u58 58) u170 170),Z3546⟩,⟨⟨(R u71 Z366 71),Z6320,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7471,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z6632,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z7779,Z1755,Z1755⟩,(R u53 Z2731 53),Z5296⟩,⟨⟨(R u84 Z950 84),Z6855,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u104 Z1953 104),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z5693⟩⟩,⟨⟨⟨Z141,(R Z6096 u116 116),Z141,Z141⟩,⟨(R Z1208 u20 20),(R (R Z7186 u77 77) u116 116),(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R u43 Z2207 43),Z3754⟩,⟨⟨Z440,Z6408,Z440,Z440⟩,⟨(R (R Z1605 u91 91) u127 127),Z7601,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u121 Z2548 121),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R Z784 u12 12),Z6719,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1794,Z7827,Z1794,Z1794⟩,(R u53 Z2828 53),Z5375⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6887,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u104 (R u71 Z2007 71) 104),Z3320,(R (R Z5751 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,Z6180,Z291,Z291⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z7276 u116 116),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R Z2289 u107 107),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z6480,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1659,Z7659,Z1659,Z1659⟩,Z2619,(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6764 u77 77),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1834,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z5531 u63 63) u127 127)⟩,⟨⟨Z1079,(R Z6925 u77 77),Z1079,Z1079⟩,(R u104 Z2068 104),Z3376,(R (R Z5836 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5976,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R Z7034 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2100 57),Z3498⟩,⟨⟨Z334,(R Z6268 u77 77),Z334,Z334⟩,⟨(R Z1340 u94 94),Z7441,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2425 u63 63),(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z6572,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨Z1736,(R (R Z7757 u28 28) u116 116),Z1736,Z1736⟩,Z2669,Z5241⟩,⟨⟨Z899,(R Z6837 u116 116),Z899,Z899⟩,Z1902,(R u121 Z2960 121),(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6040 u77 77),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),(R (R Z7135 u28 28) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2171,Z3609⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z6344 u116 116),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1498 u77 77) u94 94),Z7505,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,Z2487,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),Z6652,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1759,(R Z7785 u116 116),Z1759,Z1759⟩,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u84 Z999 84),(R Z6861 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u104 Z1962 104),(R (R Z3118 u116 116) u128 128),Z5700⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z6112,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1217,Z7241,Z1217,Z1217⟩,(R u43 Z2245 43),Z3823⟩,⟨⟨(R Z462 u12 12),Z6424,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7628 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z798,(R Z6732 u77 77),Z798,Z798⟩,⟨(R (R Z1815 u67 67) u107 107),Z7831,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R Z2850 u63 63),Z5395⟩,⟨⟨(R u53 Z1032 53),(R Z6891 u28 28),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u71 Z2016 71),Z3324,(R (R Z5767 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6196 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1270 121),Z7289,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2293 u76 76) u107 107),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z6496 u28 28),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1689 65),(R Z7737 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2632,Z4967⟩,⟨⟨(R u65 Z845 65),(R Z6775 u77 77),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u104 Z1849 104),(R u104 Z2914 104),Z5549⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6943,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u104 Z2072 104),Z3385,(R (R Z5851 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5992 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),(R Z7051 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2119 121),Z3505⟩,⟨⟨(R u7 Z339 7),(R (R Z6288 u77 77) u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1431 84),(R Z7449 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2450 u107 107) u127 127),(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6592,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1741,(R (R Z7766 u28 28) u116 116),Z1741,Z1741⟩,Z2677,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z6842 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z1921 u69 69) u117 117),(R u121 Z2964 121),(R (R Z5651 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,(R Z7161 u116 116),Z1182,Z1182⟩,Z2186,Z3633⟩,⟨⟨(R u1 Z398 1),Z6360,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1564 27),Z7535,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u57 Z2509 57),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z751 71),Z6672,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R Z7794 u116 116),Z1763,Z1763⟩,(R u126 Z2812 126),Z5355⟩,⟨⟨(R u84 Z1007 84),Z6870,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z1975 u110 110),(R (R Z3123 u116 116) u128 128),(R (R Z5707 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z6128,Z247,Z247⟩,⟨Z1223,(R Z7250 u28 28),Z1223,Z1223⟩,Z2253,Z3868⟩,⟨⟨Z483,(R Z6444 u116 116),Z483,Z483⟩,⟨Z1638,(R Z7641 u116 116),Z1638,Z1638⟩,Z2605,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),Z6742,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1820,(R Z7849 u116 116),Z1820,Z1820⟩,(R (R Z2873 u117 117) u127 127),(R (R Z5411 u63 63) u127 127)⟩,⟨⟨Z1060,Z6895,Z1060,Z1060⟩,(R u71 Z2022 71),Z3352,(R (R Z5787 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6212,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1282 u91 91),(R (R Z7354 u28 28) u77 77),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2308,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z609,Z6512,Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z7742 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2656,Z4979⟩,⟨⟨(R u65 Z853 65),Z6787,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u104 Z1857 104),(R u57 Z2947 57),(R (R Z5571 u63 63) u127 127)⟩,⟨⟨Z1108,Z6967,Z1108,Z1108⟩,(R u104 Z2076 104),Z3415,(R (R Z5856 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6008,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1149 7),(R Z7065 u77 77),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2136,Z3521⟩,⟨⟨(R u71 Z362 71),Z6304,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z7459 u116 116),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,Z2454,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z6608,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1749,Z7773,Z1749,Z1749⟩,(R Z2688 u20 20),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨Z915,(R Z6847 u28 28),Z915,Z915⟩,Z1931,(R u126 (R u121 Z2998 121) 126),(R (R Z5671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6072,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1203 u20 20),(R Z7177 u77 77),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u43 Z2196 43),Z3649⟩,⟨⟨(R u65 Z422 65),Z6380,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z7593 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R u121 Z2535 121),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z6713,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1771,(R Z7801 u116 116),Z1771,Z1771⟩,(R u126 Z2818 126),Z5363⟩,⟨⟨(R u84 Z1017 84),(R Z6881 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u7 Z1993 7),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z5737 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6160,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z1227 84),Z7258,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2279,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z6460,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7652,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2611,(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z6748 u77 77),(R Z810 u76 76),(R Z810 u76 76)⟩,Z1827,(R (R Z2877 u117 117) u127 127),Z5513⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6900,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u104 Z2059 104),Z3359,(R (R Z5827 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6236 u77 77),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z7381 u77 77) u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R Z623 u5 5),Z6532,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u65 Z1704 65),(R Z7747 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2660 u116 116),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z869,Z6794,Z869,Z869⟩,Z1871,(R u121 Z2951 121),(R (R Z5580 u63 63) u127 127)⟩,⟨⟨Z1118,(R Z6990 u116 116),Z1118,Z1118⟩,(R u104 Z2080 104),Z3446,Z5866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5964,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1128 u94 94),Z7002,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u57 Z2089 57),Z3488⟩,⟨⟨(R u71 Z331 71),(R (R Z6256 u28 28) u77 77),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1336 u94 94),Z7431,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2401,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨Z657,(R Z6560 u28 28),Z657,Z657⟩,⟨Z1726,(R Z7753 u28 28),Z1726,Z1726⟩,Z2665,Z5227⟩,⟨⟨(R u84 Z891 84),Z6832,(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1893 u5 5),(R u121 Z2957 121),(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6030,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),Z7111,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3547⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z6324,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1495 u94 94),(R Z7472 u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R Z4846 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z6640,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z7780 u116 116),Z1756,Z1756⟩,(R u53 Z2732 53),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6856,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u104 Z1954 104),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z5695⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z6100,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u84 Z1209 84),Z7190,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2242,Z3756⟩,⟨⟨Z450,(R Z6412 u28 28),Z450,Z450⟩,⟨Z1606,(R Z7603 u116 116),Z1606,Z1606⟩,Z2560,(R (R Z4881 u12 12) u76 76)⟩,⟨⟨Z787,Z6720,Z787,Z787⟩,⟨Z1797,(R Z7828 u116 116),Z1797,Z1797⟩,(R u53 Z2829 53),Z5380⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6888,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u104 (R u71 Z2010 71) 104),Z3321,(R (R Z5752 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z6184,Z293,Z293⟩,⟨(R u57 Z1242 57),Z7277,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2290 u76 76) u107 107),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z493,Z6484,Z493,Z493⟩,⟨(R u1 Z1663 1),Z7682,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2620,Z4925⟩,⟨⟨(R u1 Z827 1),(R Z6768 u77 77),(R u1 Z827 1),(R u1 Z827 1)⟩,Z1838,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z5543⟩,⟨⟨Z1082,(R (R Z6930 u77 77) u116 116),Z1082,Z1082⟩,(R u104 Z2069 104),Z3378,(R (R Z5837 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5980,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1137 7),(R Z7037 u77 77),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2102 57),Z3500⟩,⟨⟨(R u7 Z335 7),(R Z6272 u77 77),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u27 Z1352 27),(R Z7442 u116 116),(R u27 Z1352 27),(R u27 Z1352 27)⟩,Z2429,(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z6576,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z1738,(R Z7763 u28 28),Z1738,Z1738⟩,Z2671,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),(R Z6839 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1908,(R u121 Z2961 121),(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6044,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1174 71),Z7152,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2177,Z3610⟩,⟨⟨Z387,Z6348,Z387,Z387⟩,⟨Z1553,(R Z7510 u116 116),Z1553,Z1553⟩,(R u104 Z2489 104),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),Z6660,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1760,Z7791,Z1760,Z1760⟩,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u84 Z1001 84),Z6863,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u104 Z1963 104),(R (R Z3119 u116 116) u128 128),(R (R Z5701 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z6116,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u84 Z1219 84),Z7244,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u43 Z2247 43),Z3824⟩,⟨⟨Z472,Z6428,Z472,Z472⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7630 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨Z799,Z6733,Z799,Z799⟩,⟨(R (R Z1816 u67 67) u107 107),Z7837,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,Z2857,(R (R Z5396 u63 63) u127 127)⟩,⟨⟨(R u53 Z1038 53),Z6892,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u71 Z2018 71),Z3325,Z5772⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6200,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 Z1271 121),(R Z7298 u77 77),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2294 u76 76),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z6500,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1692 65),(R (R Z7739 u28 28) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2651,Z4968⟩,⟨⟨(R u65 Z847 65),(R (R Z6777 u77 77) u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u104 Z1851 104),(R u104 Z2920 104),(R (R Z5550 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6944 u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u104 Z2073 104),Z3386,(R (R Z5852 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5996,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z7059 u77 77),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2126 121),Z3506⟩,⟨⟨(R u7 Z340 7),(R Z6292 u77 77),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1433,(R (R Z7451 u28 28) u116 116),Z1433,Z1433⟩,(R Z2451 u127 127),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z705,(R Z6596 u116 116),Z705,Z705⟩,⟨Z1743,(R Z7767 u28 28),Z1743,Z1743⟩,Z2678,Z5270⟩,⟨⟨(R u84 Z906 84),(R Z6844 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z1922 u69 69) u117 117),(R u126 (R u121 Z2992 121) 126),(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6060,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1197,(R Z7168 u116 116),Z1197,Z1197⟩,(R Z2187 u110 110),Z3642⟩,⟨⟨(R u1 Z405 1),(R Z6364 u28 28),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1577 u63 63),Z7543,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R Z754 u77 77),(R Z6704 u116 116),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1764,Z7795,Z1764,Z1764⟩,(R u126 Z2813 126),Z5356⟩,⟨⟨(R u84 Z1008 84),(R Z6872 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1977,(R u126 (R u121 Z3156 121) 126),Z5710⟩⟩,⟨⟨⟨Z267,Z6136,Z267,Z267⟩,⟨Z1224,(R Z7253 u28 28),Z1224,Z1224⟩,Z2254,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z484,Z6448,Z484,Z484⟩,⟨Z1640,(R Z7648 u28 28),Z1640,Z1640⟩,(R Z2607 u116 116),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z6744,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1821,Z7850,Z1821,Z1821⟩,(R Z2874 u117 117),(R (R Z5417 u63 63) u127 127)⟩,⟨⟨(R Z1070 u69 69),Z6897,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2023 71),Z3353,(R (R Z5788 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6224,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1288,(R (R Z7355 u28 28) u77 77),Z1288,Z1288⟩,Z2310,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z615,Z6520,Z615,Z615⟩,⟨(R u65 Z1700 65),(R Z7744 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2657,Z4983⟩,⟨⟨(R u65 Z854 65),Z6789,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1859,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z5575⟩,⟨⟨Z1109,Z6975,Z1109,Z1109⟩,(R u104 Z2077 104),Z3441,Z5860⟩⟩⟩,⟨⟨⟨⟨Z35,Z6016,Z35,Z35⟩,⟨(R u71 Z1158 71),(R (R Z7066 u77 77) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2151,Z3522⟩,⟨⟨(R u71 Z363 71),Z6308,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,Z7461,Z1447,Z1447⟩,Z2461,(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z6620,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R Z7774 u116 116),Z1752,Z1752⟩,(R Z2689 u20 20),Z5285⟩,⟨⟨Z917,Z6852,Z917,Z917⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R u121 Z3046 121),(R (R Z5686 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6076,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1205 u20 20),(R (R Z7178 u28 28) u77 77),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u43 Z2198 43),Z3663⟩,⟨⟨(R u65 Z427 65),Z6392,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z7595 u28 28) u116 116),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R u121 Z2541 121),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R Z6715 u77 77),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u43 Z1773 43),(R Z7813 u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R Z2821 u117 117),Z5371⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6884,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u7 Z1995 7),Z3317,Z5741⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6168,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1228,Z7261,Z1228,Z1228⟩,Z2280,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),Z6464,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7653,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2612 u116 116),(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z811,Z6753,Z811,Z811⟩,Z1828,Z2878,(R (R Z5520 u63 63) u127 127)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6902,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u104 Z2061 104),Z3372,Z5829⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6240 u77 77),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z7393 u77 77) u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2344 u77 77) u110 110),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R Z625 u5 5),(R Z6536 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1706,(R Z7748 u28 28),Z1706,Z1706⟩,(R Z2661 u116 116),Z5048⟩,⟨⟨Z881,Z6795,Z881,Z881⟩,Z1873,(R u121 Z2953 121),(R (R Z5585 u63 63) u127 127)⟩,⟨⟨(R Z1123 u94 94),(R Z6992 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u104 Z2081 104),Z3469,(R (R Z5867 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5968 u77 77),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,Z7005,Z1129,Z1129⟩,(R u57 Z2091 57),Z3489⟩,⟨⟨(R u71 Z332 71),(R Z6260 u77 77),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1337 u94 94),(R Z7432 u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u43 Z2402 43),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨Z663,(R (R Z6564 u28 28) u116 116),Z663,Z663⟩,⟨Z1729,(R Z7755 u28 28),Z1729,Z1729⟩,Z2667,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),Z6833,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1898,(R u121 Z2958 121),Z5611⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6032,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),(R Z7129 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2164,Z3548⟩,⟨⟨(R u71 Z368 71),Z6328,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z7477 u116 116),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),Z6644,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z7781,Z1757,Z1757⟩,(R u53 Z2735 53),Z5301⟩,⟨⟨(R u84 Z997 84),Z6857,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1957,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z5696⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6104,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u84 Z1213 84),Z7191,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u43 Z2243 43),Z3799⟩,⟨⟨Z459,Z6416,Z459,Z459⟩,⟨Z1614,Z7614,Z1614,Z1614⟩,Z2576,(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z788,Z6725,Z788,Z788⟩,⟨(R (R Z1813 u67 67) u107 107),Z7829,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,Z2831,(R (R Z5381 u63 63) u127 127)⟩,⟨⟨Z1023,Z6889,Z1023,Z1023⟩,(R u104 (R u71 Z2012 71) 104),Z3322,Z5761⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6188,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7281 u116 116),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R (R Z2291 u76 76) u107 107),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z6488 u116 116),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u1 Z1666 1),(R Z7693 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2623,Z4929⟩,⟨⟨(R u65 Z840 65),(R (R Z6769 u28 28) u77 77),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u104 Z1845 104),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z5544⟩,⟨⟨Z1088,Z6937,Z1088,Z1088⟩,(R u104 Z2070 104),Z3382,(R (R Z5842 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5984,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),Z7038,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2115 121),Z3501⟩,⟨⟨(R u7 Z336 7),(R Z6280 u77 77),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u27 Z1353 27),(R Z7444 u28 28),(R u27 Z1353 27),(R u27 Z1353 27)⟩,(R (R Z2448 u107 107) u127 127),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z6580,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1739,(R (R Z7764 u28 28) u116 116),Z1739,Z1739⟩,Z2672,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z6840 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1919 u69 69),(R u121 Z2962 121),(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6048,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),Z7155,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2183 u110 110),Z3613⟩,⟨⟨(R u1 Z389 1),Z6352,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1554 27),Z7515,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u104 Z2498 104),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),Z6664,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,(R Z7792 u116 116),Z1761,Z1761⟩,(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),Z5327⟩,⟨⟨(R u84 Z1002 84),Z6865,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u104 Z1966 104),(R Z3120 u128 128),Z5705⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6120,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1220 84),(R Z7248 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u43 Z2248 43),Z3854⟩,⟨⟨Z473,Z6436,Z473,Z473⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7631,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨Z800,(R Z6738 u28 28),Z800,Z800⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7838 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2858,Z5401⟩,⟨⟨(R Z1044 u5 5),Z6893,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u71 Z2019 71),Z3326,(R (R Z5773 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6204,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1279 121),(R Z7300 u77 77),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2295,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z605,Z6504,Z605,Z605⟩,⟨(R u65 Z1694 65),(R Z7740 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2652,Z4971⟩,⟨⟨(R u65 Z849 65),Z6785,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1853,(R (R Z2926 u116 116) u128 128),Z5560⟩,⟨⟨Z1103,Z6952,Z1103,Z1103⟩,(R u104 Z2074 104),Z3388,Z5854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6000,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z7061 u77 77),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2128 121),Z3517⟩,⟨⟨(R u7 Z342 7),Z6296,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1435 84),Z7457,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2452 u107 107) u127 127),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6600,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R (R Z7768 u28 28) u116 116),Z1744,Z1744⟩,Z2680,Z5271⟩,⟨⟨Z908,(R Z6845 u28 28),Z908,Z908⟩,(R (R Z1923 u69 69) u117 117),(R u126 (R u121 Z2996 121) 126),(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6064 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1198,(R Z7170 u116 116),Z1198,Z1198⟩,(R Z2188 u110 110),Z3644⟩,⟨⟨(R u65 Z415 65),Z6368,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1582,Z7549,Z1582,Z1582⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z758,Z6708,Z758,Z758⟩,⟨Z1765,(R Z7796 u116 116),Z1765,Z1765⟩,(R u126 Z2815 126),Z5361⟩,⟨⟨(R u84 Z1010 84),Z6878,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u7 Z1990 7),(R u126 (R u121 Z3157 121) 126),Z5715⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6144,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z1225 84),(R (R Z7255 u28 28) u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2256,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z485,Z6452,Z485,Z485⟩,⟨Z1649,(R Z7649 u28 28),Z1649,Z1649⟩,(R Z2608 u116 116),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z6745,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1822,(R Z7852 u116 116),Z1822,Z1822⟩,(R (R Z2875 u117 117) u127 127),Z5509⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6898,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u104 Z2057 104),Z3355,Z5821⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6228 u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7358 u28 28) u77 77),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2313,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z620 u5 5),Z6524,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u65 Z1701 65),(R Z7745 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2658,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6790,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u104 Z1862 104),(R u121 Z2949 121),(R (R Z5576 u63 63) u127 127)⟩,⟨⟨Z1112,(R Z6980 u116 116),Z1112,Z1112⟩,(R u104 Z2078 104),Z3443,(R (R Z5861 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6020,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),Z7073,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3524⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z6312 u28 28),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1459,(R Z7466 u116 116),Z1459,Z1459⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z6624 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,Z7776,Z1753,Z1753⟩,(R Z2690 u20 20),Z5286⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6853,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z3069 u91 91) u107 107) u127 127),Z5691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6080,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1206,(R Z7179 u77 77),Z1206,Z1206⟩,(R u43 Z2200 43),Z3666⟩,⟨⟨(R u65 Z428 65),Z6400,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1603 u127 127),(R Z7596 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z2542 121),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z782,Z6716,Z782,Z782⟩,⟨(R Z1788 u3 3),(R Z7815 u116 116),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2825,(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6885 u77 77),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u7 Z1996 7),Z3318,Z5744⟩⟩,⟨⟨⟨Z287,(R Z6172 u77 77),Z287,Z287⟩,⟨Z1232,Z7262,Z1232,Z1232⟩,Z2282,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z6468,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1657 u128 128),Z7656,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2613,(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z6758,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1832,Z2885,Z5522⟩,⟨⟨Z1076,Z6913,Z1076,Z1076⟩,(R u104 Z2064 104),Z3373,Z5830⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6244 u77 77),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1316,(R (R Z7395 u77 77) u116 116),Z1316,Z1316⟩,(R (R Z2345 u77 77) u110 110),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z652,(R Z6544 u28 28),Z652,Z652⟩,⟨Z1712,(R Z7750 u28 28),Z1712,Z1712⟩,(R Z2662 u116 116),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z882,Z6803,Z882,Z882⟩,Z1876,(R u121 Z2954 121),(R (R Z5586 u63 63) u127 127)⟩,⟨⟨(R Z1124 u94 94),(R Z6994 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u104 Z2082 104),Z3470,(R (R Z5868 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5972,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z7006,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 (R u43 Z2095 43) 57),Z3495⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6264 u77 77),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1339 u94 94),Z7437,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u43 Z2412 43),(R (R Z4824 u12 12) u76 76)⟩,⟨⟨Z689,(R Z6568 u28 28),Z689,Z689⟩,⟨Z1734,(R Z7756 u28 28),Z1734,Z1734⟩,Z2668,Z5239⟩,⟨⟨(R u84 Z894 84),Z6835,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1899,(R u121 Z2959 121),(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6036,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),(R Z7130 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2166,Z3550⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z6340,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z7486 u116 116),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,(R u104 Z2485 104),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z736 71),(R Z6648 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,Z7783,Z1758,Z1758⟩,(R u53 Z2738 53),Z5304⟩,⟨⟨(R u84 Z998 84),Z6859,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1960,Z3107,Z5699⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z6108 u77 77),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z1215 84),Z7220,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u43 Z2244 43),Z3800⟩,⟨⟨Z460,Z6420,Z460,Z460⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z7615,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨Z794,Z6731,Z794,Z794⟩,⟨(R Z1814 u67 67),(R Z7830 u116 116),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u53 Z2837 53),Z5390⟩,⟨⟨Z1024,Z6890,Z1024,Z1024⟩,(R u104 (R u71 Z2013 71) 104),Z3323,Z5766⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6192,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1268 121),(R Z7288 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2292 u76 76) u107 107),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6492,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1672 1),Z7701,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2626,Z4934⟩,⟨⟨(R u65 Z843 65),(R Z6772 u77 77),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1846,(R u104 Z2907 104),Z5545⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6939,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u104 Z2071 104),Z3384,(R (R Z5846 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5988,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),Z7046,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2117 121),Z3503⟩,⟨⟨(R u7 Z337 7),(R Z6284 u77 77),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u27 Z1358 27),(R Z7446 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R Z2449 u107 107),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z6588,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1740,(R Z7765 u28 28),Z1740,Z1740⟩,Z2674,Z5266⟩,⟨⟨(R u84 Z904 84),(R Z6841 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z1920 u69 69) u117 117),(R u121 Z2963 121),(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6052,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1177,Z7159,Z1177,Z1177⟩,(R Z2185 u110 110),Z3632⟩,⟨⟨(R u1 Z392 1),Z6356,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1558 27),(R Z7520 u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2503 u110 110) u128 128),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z6668 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,Z7793,Z1762,Z1762⟩,(R u126 Z2809 126),Z5353⟩,⟨⟨(R u84 Z1004 84),(R Z6867 u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1969,(R Z3121 u116 116),(R (R Z5706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6124,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u84 Z1221 84),(R Z7249 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u43 Z2250 43),Z3866⟩,⟨⟨Z476,Z6440,Z476,Z476⟩,⟨Z1637,Z7636,Z1637,Z1637⟩,Z2596,(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z804,Z6741,Z804,Z804⟩,⟨Z1818,(R Z7840 u116 116),Z1818,Z1818⟩,(R (R Z2872 u117 117) u127 127),(R (R Z5402 u63 63) u127 127)⟩,⟨⟨Z1054,Z6894,Z1054,Z1054⟩,(R u71 Z2021 71),Z3351,(R (R Z5782 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6208,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R (R Z7305 u77 77) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2306,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z606,Z6508,Z606,Z606⟩,⟨(R u65 Z1695 65),(R Z7741 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2655,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z6786,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u104 Z1855 104),(R u57 Z2945 57),(R (R Z5565 u63 63) u127 127)⟩,⟨⟨Z1105,(R Z6957 u116 116),Z1105,Z1105⟩,(R u104 Z2075 104),Z3413,Z5855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6004,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z7064 u77 77),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2131 u107 107),Z3519⟩,⟨⟨(R u71 Z361 71),Z6300,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1438 84),Z7458,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2453 u107 107) u127 127),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z6604,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z7772,Z1746,Z1746⟩,Z2683,Z5275⟩,⟨⟨Z910,(R (R Z6846 u28 28) u116 116),Z910,Z910⟩,Z1924,(R u126 (R u121 Z2997 121) 126),Z5665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6068,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1202,(R Z7176 u77 77),Z1202,Z1202⟩,(R u43 Z2194 43),Z3645⟩,⟨⟨(R u65 Z421 65),Z6376,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1600 u91 91),(R Z7590 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u57 (R u53 Z2524 53) 57),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z774,(R Z6712 u116 116),Z774,Z774⟩,⟨(R u43 Z1770 43),Z7799,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u126 Z2816 126),(R (R Z5362 u63 63) u127 127)⟩,⟨⟨(R u84 Z1013 84),(R Z6879 u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u7 Z1992 7),(R u126 Z3197 126),(R (R Z5716 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6148,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z1226 84),(R Z7256 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2259,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z486,(R Z6456 u28 28),Z486,Z486⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z7650 u28 28) u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2610 u116 116),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z809 u76 76),(R Z6746 u116 116),(R Z809 u76 76),(R Z809 u76 76)⟩,Z1826,(R Z2876 u127 127),Z5510⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z6899 u116 116),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u104 Z2058 104),Z3357,(R (R Z5822 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6232,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z7368 u77 77) u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z621 u5 5),(R Z6528 u116 116),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u65 Z1703 65),(R (R Z7746 u28 28) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2659,Z4994⟩,⟨⟨Z864,(R Z6791 u116 116),Z864,Z864⟩,(R Z1868 u116 116),(R u121 Z2950 121),Z5578⟩,⟨⟨Z1114,Z6985,Z1114,Z1114⟩,(R u104 Z2079 104),Z3445,(R (R Z5862 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6024 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),Z7075,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3545⟩,⟨⟨(R u71 Z365 71),Z6316,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1461,Z7468,Z1461,Z1461⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z6628,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,Z7778,Z1754,Z1754⟩,(R Z2692 u20 20),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u84 Z947 84),(R Z6854 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u104 Z1951 104),Z3071,(R (R Z5692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6092,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1207 u20 20),(R Z7184 u77 77),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u43 Z2202 43),Z3750⟩,⟨⟨(R Z436 u77 77),Z6404,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R Z1604 u91 91) u127 127),Z7598,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u121 Z2547 121),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z783 u12 12),Z6717,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1792,(R Z7821 u116 116),Z1792,Z1792⟩,(R u53 Z2826 53),Z5374⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6886,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u7 Z1997 7),Z3319,(R (R Z5746 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,Z6176,Z288,Z288⟩,⟨Z1235,(R Z7263 u116 116),Z1235,Z1235⟩,Z2285,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),Z6472,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7657,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2617,(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z6762 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1833,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5525⟩,⟨⟨Z1077,(R Z6923 u77 77),Z1077,Z1077⟩,(R u104 Z2067 104),Z3375,(R (R Z5831 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6248 u77 77),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1322,(R Z7409 u116 116),Z1322,Z1322⟩,(R (R Z2346 u77 77) u110 110),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z653,(R Z6548 u28 28),Z653,Z653⟩,⟨Z1723,(R Z7751 u28 28),Z1723,Z1723⟩,(R Z2663 u116 116),Z5222⟩,⟨⟨Z883,Z6807,Z883,Z883⟩,(R u53 Z1879 53),(R u121 Z2955 121),(R (R Z5597 u63 63) u127 127)⟩,⟨⟨(R Z1126 u94 94),(R Z6997 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2083,Z3471,(R (R Z5872 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25919 ok25919)
