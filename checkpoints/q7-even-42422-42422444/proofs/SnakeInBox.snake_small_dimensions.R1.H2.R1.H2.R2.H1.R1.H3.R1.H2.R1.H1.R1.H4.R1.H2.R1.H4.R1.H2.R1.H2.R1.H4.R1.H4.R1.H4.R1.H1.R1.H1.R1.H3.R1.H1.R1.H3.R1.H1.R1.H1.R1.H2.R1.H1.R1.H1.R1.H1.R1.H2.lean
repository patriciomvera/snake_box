import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119853881704459) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 119858847760436) (lf 123705863905425) (lf 123705863905425)) (node (lf 14497120392) (lf 1130507970007253012) (lf 14497120392) (lf 14497120392)) (node (lf 1153054011731837104) (lf 6125039690877872898070) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 614411) (lf 981868287690719256) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 105565599039546) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698586323) (lf 1103500666968145956) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 909831590682116158) (lf 17249018049) (lf 17249018049))) (node (node (lf 83418980732527781374738436) (lf 98966515908636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766673) (lf 9150666036628746534988) (lf 106114751766673) (lf 106114751766673)) (node (lf 6308978762) (lf 1130514569895690302) (lf 6308978762) (lf 6308978762)) (lf 3195205)) (node (node (lf 7969822190145161576584) (lf 94565113970732) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105565935485086) (lf 131956831289446) (lf 105565935485086) (lf 105565935485086)) (node (lf 55531914428452) (lf 1071957875511640072) (lf 55531914428452) (lf 55531914428452)) (lf 10470088732))) (node (node (node (lf 1597573) (lf 15301927012) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1116991671688314932) (lf 15235063971) (lf 15235063971)) (node (lf 120410416439491) (lf 1130496975025029142) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007219) (lf 747685503771656224) (lf 2007219) (lf 2007219))) (node (node (lf 774704907479523460) (lf 8486421091800106762264) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102266259734699) (lf 9150666026733141884986) (lf 102266259734699) (lf 102266259734699)) (node (lf 119311307415701) (lf 1103500667102363686) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 130854232637544) (lf 3260681) (lf 3260681))) (node (node (lf 7822122132367603810436) (lf 105563585773596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 1035944469642133588) (lf 12148170899) (lf 12148170899)) (node (lf 14832804045) (lf 16845176902) (lf 14832804045) (lf 14832804045)) (lf 3293521)) (node (node (lf 17594132365324) (lf 116559775957036) (lf 17594132365324) (lf 17594132365324)) (node (lf 869299194036617376) (lf 1130496974085505032) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805726941351) (lf 8191020978444014092300) (lf 135805726941351) (lf 135805726941351)) (lf 864790088797028363))) (node (node (node (lf 2483200005) (lf 6346382606463792283672) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 1117004865827602486) (lf 99517413499043) (lf 99517413499043)) (node (lf 121509793849485) (lf 1103512760656707606) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 792723701350400036) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 8855446045267516456984) (lf 1433759) (lf 1433759)) (node (lf 130304007577741) (lf 8855464081656258527296) (lf 130304007577741) (lf 130304007577741)) (node (lf 135254830104726) (lf 134701583761450) (lf 135254830104726) (lf 135254830104726)) (lf 3195157)) (node (node (lf 13745439023113) (lf 9150593952646429409308) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 8855473103149164445786) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018385) (lf 138004682096744) (lf 53332690018385) (lf 53332690018385)) (lf 3309935)) (node (node (lf 6375596055) (lf 864790088797044788) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1130534357481406472) (lf 1613893) (lf 1613893)) (node (lf 60480320978986) (lf 765688909446594572) (lf 60480320978986) (lf 60480320978986)) (lf 116553870131211))) (node (node (node (lf 319495) (lf 774702705905336344) (lf 319495) (lf 319495)) (node (lf 1324114368157466630) (lf 15033172022) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6375989319) (lf 134700912476192) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 7231979452087373643814) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161191059) (lf 6641602571436743295004) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 119860458373196) (lf 16040583343) (lf 16040583343)) (node (lf 15101272217) (lf 1103512762401538096) (lf 15101272217) (lf 15101272217)) (lf 3162407)) (node (node (lf 119307817394327) (lf 136349911810076) (lf 119307817394327) (lf 119307817394327)) (node (lf 4161232946) (lf 15033253984) (lf 4161232946) (lf 4161232946)) (node (lf 1859683) (lf 6125039683181291503624) (lf 1859683) (lf 1859683)) (lf 1026904286984699928)) (node (node (lf 53328528777241) (lf 8412634130898297126964) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931077) (lf 134699570298892) (lf 13758931077) (lf 13758931077)) (node (lf 131957436235950) (lf 828750302298767380) (lf 131957436235950) (lf 131957436235950)) (lf 12885426187)))) (node (node (node (node (lf 548869) (lf 1026943867054456843) (lf 548869) (lf 548869)) (node (lf 8264866511433774596240) (lf 8855446060660679245876) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14497120392) (lf 1130514567077117972) (lf 14497120392) (lf 14497120392)) (node (lf 140753663525040) (lf 7969714098252183502870) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 9887652997285959254020) (lf 83569997692952) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101166882275464) (lf 9150539925943575281722) (lf 101166882275464) (lf 101166882275464)) (node (lf 1728707) (lf 1130534359360454692) (lf 1728707) (lf 1728707)) (node (lf 1157561459784024256) (lf 104465953521726) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 99516339626131) (lf 954848888547098652) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 981901274113589332) (lf 16174817457) (lf 16174817457)) (node (lf 14832853195) (lf 138001460822078) (lf 14832853195) (lf 14832853195)) (lf 3162439)) (node (node (lf 12550643859) (lf 9150422824656682041388) (lf 12550643859) (lf 12550643859)) (node (lf 4362584112) (lf 16643981418) (lf 4362584112) (lf 4362584112)) (node (lf 1099008066820260004) (lf 5903624713299868942348) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 864785690750451723))) (node (node (node (lf 1335443) (lf 15436144742) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860459299010) (lf 138001058545686) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023603) (lf 882806692772347936) (lf 2023603) (lf 2023603))) (node (node (lf 918828892453707908) (lf 8265096191712208519192) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131685) (lf 112163071557696) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 1103512761730449446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 7969903271426765963326) (lf 3195149) (lf 3195149))) (node (node (lf 7822230220957885309060) (lf 112160655638556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557179428) (lf 1080980466318524500) (lf 3557179428) (lf 3557179428)) (node (lf 53332690034767) (lf 138002265931850) (lf 53332690034767) (lf 53332690034767)) (lf 3277145)) (node (node (lf 17594132365324) (lf 123156845821996) (lf 17594132365324) (lf 17594132365324)) (node (lf 1153027619828400288) (lf 138001058430984) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 135255434215590) (lf 7453205258689818394636) (lf 135255434215590) (lf 135255434215590)) (lf 1035926879402246196))) (node (node (node (lf 10000343173) (lf 8412417942723020161048) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 1026937269984591926) (lf 11611185285) (lf 11611185285)) (node (lf 990904631520952460) (lf 1103473178908606496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 855774096133701668) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 8855464059666025971736) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 8855473088855513284672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426865689) (lf 1103486374122078256) (lf 66526426865689) (lf 66526426865689)) (lf 3227927)) (node (node (lf 48929945346057) (lf 8855464061865049227292) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 14630600794) (lf 12953526453) (lf 12953526453)) (node (lf 53332622901328) (lf 6272523563778688778248) (lf 53332622901328) (lf 53332622901328)) (lf 136348502523915)) (node (node (lf 12819112095) (lf 1026919677798301748) (lf 12819112095) (lf 12819112095)) (node (lf 11953868503918561476612) (lf 1130491476795719692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175177933) (lf 101164465651724) (lf 16175177933) (lf 16175177933)) (lf 131950455947318))) (node (node (node (lf 1368199) (lf 7527082313574408159256) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 1117018059967332406) (lf 15503581351) (lf 15503581351)) (node (lf 16040714443) (lf 1130534359092019232) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 101166478917674) (lf 2105595) (lf 2105595))) (node (node (lf 1728659) (lf 8264916049926136627228) (lf 1728659) (lf 1728659)) (node (lf 167133284016172) (lf 123158993305676) (lf 167133284016172) (lf 167133284016172)) (node (lf 15101272277) (lf 134703329247300) (lf 15101272277) (lf 15101272277)) (lf 3309863)) (node (node (lf 101715631349909) (lf 8043591158634331406380) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325107) (lf 8855473108646722584676) (lf 12819325107) (lf 12819325107)) (node (lf 7181459523) (lf 7969714090555602108424) (lf 7181459523) (lf 7181459523)) (lf 1116976279532273688)) (node (node (lf 10625756950164884652056) (lf 8043735278220454035508) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 125908377247941) (lf 1130485979774369812) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407076245678) (lf 828752501322055700) (lf 131407076245678) (lf 131407076245678)) (lf 13690830859)))) (node (node (node (node (lf 548875) (lf 15033491552) (lf 548875) (lf 548875)) (node (lf 8265006124671490523280) (lf 1026919678201331764) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 58829174300739) (lf 134700107366420) (lf 58829174300739) (lf 58829174300739)) (node (lf 811091) (lf 101165136658454) (lf 811091) (lf 811091))) (node (node (lf 95117487743109) (lf 9150422813661565763608) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827831877675) (lf 8486511182484352008250) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972369429) (lf 134702523793446) (lf 48933972369429) (lf 48933972369429)) (node (lf 3252619) (lf 130854232637510) (lf 3252619) (lf 3252619))) (node (node (lf 117108525703317) (lf 85769020948508) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 1008922871877861460) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 134703328395332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293511)) (node (node (lf 14698373267) (lf 105564659515436) (lf 14698373267) (lf 14698373267)) (node (lf 106115691389105) (lf 1130484879457419272) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (lf 1008900883591462956))) (node (node (node (lf 1089541) (lf 868359) (lf 1089541) (lf 1089541)) (node (lf 29140078338053) (lf 1116994970222805046) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535388921869) (lf 134700241305622) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 972878685319921696) (lf 1859795) (lf 1859795))) (node (node (lf 1216014782356865030) (lf 8855392002071987912728) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 26391299309604) (lf 116561118134336) (lf 26391299309604) (lf 26391299309604)) (node (lf 16577667223) (lf 138001058709546) (lf 16577667223) (lf 16577667223)) (node (lf 3326221) (lf 130849266532422) (lf 3326221) (lf 3326221))) (node (node (lf 10256524826167014998022) (lf 954848890023739420) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101716973740197) (lf 131955623329876) (lf 101716973740197) (lf 101716973740197)) (node (lf 1576312652513787934) (lf 16442523728) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3318163)) (node (node (lf 14832345237) (lf 9150620983040286703660) (lf 14832345237) (lf 14832345237)) (node (lf 5033746499) (lf 137997836664840) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 828753600296828940) (lf 66527500755045) (lf 66527500755045)) (lf 12080701492))) (node (node (node (lf 11074117765) (lf 9150287705672744402968) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 14227767350) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 134702523744288) (lf 1695823) (lf 1695823)) (node (lf 66528440295513) (lf 882806693175001126) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11879456905) (lf 9150620972045170425880) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 9150666030031676768320) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248956297240) (lf 138000521019440) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3178785)) (node (node (lf 48930482233353) (lf 8855473069064303984668) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526425) (lf 1026943867457142880) (lf 12953526425) (lf 12953526425)) (node (lf 123709890961569) (lf 5534689829625983565832) (lf 123709890961569) (lf 123709890961569)) (lf 810731504870522904)) (node (node (lf 1826975) (lf 1116991671687888948) (lf 1826975) (lf 1826975)) (node (lf 13758931139) (lf 1103475376589717516) (lf 13758931139) (lf 13758931139)) (node (lf 15906480301) (lf 7453367388276404027404) (lf 15906480301) (lf 15906480301)) (lf 1116994971229945914))) (node (node (node (lf 145136138895364) (lf 8486313005409049673752) (lf 145136138895364) (lf 145136138895364)) (node (lf 11208532105) (lf 15435874358) (lf 11208532105) (lf 11208532105)) (node (lf 1513271052884099148) (lf 1103478676735262756) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 2105581) (lf 7969849217236121141290) (lf 2105581) (lf 2105581))) (node (node (lf 46732801122323) (lf 94568469331996) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 9150611993433217990732) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903762026649) (lf 16443179088) (lf 136903762026649) (lf 136903762026649)) (lf 3244331)) (node (node (lf 101715631349897) (lf 9150395803058917769260) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 1117018059967381604) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 828753600028393480) (lf 15504007363) (lf 15504007363)) (lf 774704906874748956)) (node (node (lf 123705863954589) (lf 954862084163272756) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172895966150788) (lf 1130493676355878932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856716849) (lf 855785094202769428) (lf 62129856716849) (lf 62129856716849)) (lf 1035944471588290644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080989263955099748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1035926877456089140) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1103469879702585366) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 7969849206241004863510) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 9150449835259330035736) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 125356808634426) (lf 102815948431523) (lf 102815948431523)) (node (lf 48384216547348) (lf 137999849930790) (lf 48384216547348) (lf 48384216547348)) (node (lf 3350935) (lf 122058139484240) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 9150422815860589019164) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 1026937270387376212) (lf 3959873587) (lf 3959873587)) (node (lf 14832853149) (lf 16844980294) (lf 14832853149) (lf 14832853149)) (lf 3178833)) (node (node (lf 119859250954386) (lf 8265096202707324796972) (lf 119859250954386) (lf 119859250954386)) (node (lf 141300197744801) (lf 1103472077786349576) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273252903) (lf 666609715362562060) (lf 57731273252903) (lf 57731273252903)) (lf 1080958476085461003))) (node (node (node (lf 4630585349) (lf 16107044875) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 12885426230) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 43985633099788) (lf 137998776270870) (lf 43985633099788) (lf 43985633099788)) (node (lf 2040053) (lf 855771897110446112) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 119856968712216) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 8486511185782886891584) (lf 97318390292645) (lf 97318390292645)) (node (lf 122060287918230) (lf 134701583564842) (lf 122060287918230) (lf 122060287918230)) (lf 3260687)) (node (node (lf 10671546515) (lf 8412724189696705167388) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296319124) (lf 8486529214475047567450) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967070927) (lf 134704670769240) (lf 14967070927) (lf 14967070927)) (lf 3228009)) (node (node (lf 2214846487) (lf 11543593004) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 137997836746760) (lf 15235326147) (lf 15235326147)) (node (lf 1621361843598311524) (lf 765688907164893196) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 112159246352438))) (node (node (node (lf 13221798021) (lf 7084324427007554584600) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 1026943867054456886) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449747535) (lf 1103489671583268896) (lf 7449747535) (lf 7449747535)) (node (lf 8121024600) (lf 972878685722574886) (lf 8121024600) (lf 8121024600))) (node (node (lf 1543675923) (lf 10201415704) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 954875278302806092) (lf 12819226795) (lf 12819226795)) (node (lf 16711885013) (lf 138000521101360) (lf 16711885013) (lf 16711885013)) (lf 3326241)) (node (node (lf 84122774184073) (lf 1116978477548781596) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120764056) (lf 1035951066711900256) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 9445746397716005191840) (lf 5903633718300100444168) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 918817895927611416)) (node (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 134702523580428) (lf 125907840311491) (lf 125907840311491)) (node (lf 1648379043718676558) (lf 8781559983183671934988) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 1026926274868150283))) (node (node (node (lf 1187977) (lf 98966247473176) (lf 1187977) (lf 1187977)) (node (lf 12416589989) (lf 1117024657037197366) (lf 12416589989) (lf 12416589989)) (node (lf 5704933443) (lf 1130507971080994852) (lf 5704933443) (lf 5704933443)) (node (lf 1941725) (lf 101166881570864) (lf 1941725) (lf 1941725))) (node (node (lf 29139004465157) (lf 8412526031313100505116) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607919) (lf 126457528238156) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711884953) (lf 16443179112) (lf 16711884953) (lf 16711884953)) (lf 3260721)) (node (node (lf 6789122479188201341064) (lf 981879282806997036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864796144299262110) (lf 136354743648356) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139264549) (lf 101164197134344) (lf 57731139264549) (lf 57731139264549)) (lf 954848891969896476)) (node (node (lf 106113677893777) (lf 8265123228703135580212) (lf 106113677893777) (lf 106113677893777)) (node (lf 1468229558850871302) (lf 1103478675661520916) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 62129789599792) (lf 972878684514615316) (lf 62129789599792) (lf 62129789599792)) (lf 1117009263874179083))))) (node (node (node (node (node (lf 90117) (lf 1117012562409111563) (lf 90117) (lf 90117)) (node (lf 123708011454617) (lf 8412724202890844700724) (lf 123708011454617) (lf 123708011454617)) (node (lf 1605768) (lf 1103489670777962516) (lf 1605768) (lf 1605768)) (node (lf 132507124990128) (lf 828750302432985110) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1155085) (lf 1008889885857595416) (lf 1155085) (lf 1155085)) (node (lf 101166882275492) (lf 9150503897146556252218) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295916739) (lf 1130525563267301412) (lf 14295916739) (lf 14295916739)) (node (lf 17248952545) (lf 104465953325118) (lf 17248952545) (lf 17248952545))) (node (node (lf 83418980840616371656237060) (lf 837755296490635292) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132504104607917) (lf 131955086458956) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107578442) (lf 138001460625470) (lf 6107578442) (lf 6107578442)) (lf 3227973)) (node (node (lf 7969822190145161560200) (lf 1080958476085542956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015844126878) (lf 136354877866086) (lf 105015844126878) (lf 105015844126878)) (node (lf 57181383196708) (lf 7969849198544423469064) (lf 57181383196708) (lf 57181383196708)) (lf 10469212171))) (node (node (node (lf 1204359) (lf 15301640203) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 12080463924) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300482) (lf 1103478675795738646) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2056439) (lf 7453250305681208459296) (lf 2056439) (lf 2056439))) (node (node (lf 918820095555379332) (lf 918817893981454360) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102266125508770) (lf 136351925076026) (lf 102266125508770) (lf 102266125508770)) (node (lf 121510330671253) (lf 1130525563401519142) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 882809985267433534) (lf 3293449) (lf 3293449))) (node (node (lf 7822230220957885309074) (lf 8412634117704157593628) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550824099) (lf 8855473099850629562452) (lf 12550824099) (lf 12550824099)) (node (lf 14832803997) (lf 134706147213382) (lf 14832803997) (lf 14832803997)) (lf 3342673)) (node (node (lf 2147721236) (lf 119858310889516) (lf 2147721236) (lf 2147721236)) (node (lf 1153027620231119024) (lf 1103478674856214536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 135255904018658) (lf 666609717644263436) (lf 135255904018658) (lf 135255904018658)) (lf 954862086109429812))) (node (node (node (lf 4630683653) (lf 702645108377616408) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 13690830902) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 1130534358420930582) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 855785095276511268) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 9150593950447406153752) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 9150611986836148224064) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 1130534359763107882) (lf 1777753) (lf 1777753)) (lf 3227925)) (node (node (lf 48929945346069) (lf 123155772080156) (lf 48929945346069) (lf 48929945346069)) (node (lf 531458844581576742) (lf 126458467762266) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 53332690018337) (lf 5460866824533992112136) (lf 53332690018337) (lf 53332690018337)) (lf 3252619)) (node (node (lf 6375858207) (lf 918833285130797108) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150531) (lf 1103463281961631756) (lf 55530505150531) (lf 55530505150531)) (node (lf 60480320782378) (lf 7453277316283856453644) (lf 60480320782378) (lf 60480320782378)) (lf 123151745204235))) (node (node (node (lf 581639) (lf 9150359763266782461976) (lf 581639) (lf 581639)) (node (lf 1324114369164140550) (lf 1035953265466703926) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 7449731143) (lf 1130525562998865952) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410180837560) (lf 855775195645329446) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1237139) (lf 774704901438930972) (lf 1237139) (lf 1237139)) (node (lf 1450033) (lf 8412724216084984234060) (lf 1450033) (lf 1450033)) (node (lf 2040025) (lf 1130534360165761072) (lf 2040025) (lf 2040025)) (lf 3211559)) (node (node (lf 119307280507017) (lf 810742494550982700) (lf 119307280507017) (lf 119307280507017)) (node (lf 4161232938) (lf 131956428636256) (lf 4161232938) (lf 4161232938)) (node (lf 6913040483) (lf 828750301493461000) (lf 6913040483) (lf 6913040483)) (lf 1035911486239457304)) (node (node (lf 53330676293661) (lf 918833287144243252) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369674949) (lf 134699570495500) (lf 15369674949) (lf 15369674949)) (node (lf 1080995317645164718) (lf 7010483405318030360596) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 112157300195339)))) (node (node (node (node (lf 155655) (lf 123152416636939) (lf 155655) (lf 155655)) (node (lf 8265006124671624773784) (lf 9150593965840568942644) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1663051) (lf 134700107169812) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 720658410730946582) (lf 974947) (lf 974947))) (node (node (lf 9887797112474035109892) (lf 1080947480969265176) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101166882259080) (lf 116560715481146) (lf 101166882259080) (lf 101166882259080)) (node (lf 1728659) (lf 1130496976098770982) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 1071961177267748926) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670547) (lf 1008892084880850972) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686353) (lf 119860995244116) (lf 16174686353) (lf 16174686353)) (node (lf 14967070931) (lf 1103512763341062206) (lf 14967070931) (lf 14967070931)) (lf 3211591)) (node (node (lf 14698127507) (lf 102266124582956) (lf 14698127507) (lf 14698127507)) (node (lf 4362584096) (lf 136355548954736) (lf 4362584096) (lf 4362584096)) (node (lf 1099004218327990436) (lf 6051198665889813790732) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 954857688062918700))) (node (node (node (lf 1597587) (lf 15435874315) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 864793387331960886) (lf 1351717) (lf 1351717)) (node (lf 119860593516738) (lf 1103486372377247766) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056419) (lf 101165807747104) (lf 2056419) (lf 2056419))) (node (node (lf 253963) (lf 8412670144302153367576) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 8486457142587358347328) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 1130534359494672422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 972881979022901310) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 8265096193911231774748) (lf 1237015) (lf 1237015)) (node (lf 3557179412) (lf 1117009263874359380) (lf 3557179412) (lf 3557179412)) (node (lf 53332690034719) (lf 1130525565817438282) (lf 53332690034719) (lf 53332690034719)) (lf 3162463)) (node (node (lf 10805813397) (lf 1026915280154820652) (lf 10805813397) (lf 10805813397)) (node (lf 1597507) (lf 1130507969201946632) (lf 1597507) (lf 1597507)) (node (lf 135255904018598) (lf 6272631652368769122316) (lf 135255904018598) (lf 135255904018598)) (lf 1080962874132037643))) (node (node (node (lf 11074084997) (lf 8486204919017992585240) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 1035944469373550646) (lf 15369347237) (lf 15369347237)) (node (lf 1062962225558880396) (lf 1130494776672829472) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040055) (lf 828755801064947750) (lf 2040055) (lf 2040055))) (node (node (lf 10805715085) (lf 9150611964845915668504) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 126456722931776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769369) (lf 1130507971886301232) (lf 66526963769369) (lf 66526963769369)) (lf 3277079)) (node (node (lf 18143619751945) (lf 9150611967044938924060) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 131956025983066) (lf 12416622745) (lf 12416622745)) (node (lf 53332622901280) (lf 6493884492663606050824) (lf 53332622901280) (lf 53332622901280)) (lf 702645113813434392)) (node (node (lf 14966595743) (lf 1035926877187260468) (lf 14966595743) (lf 14966595743)) (node (lf 11953940561512599404548) (lf 1103472078054785036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175177901) (lf 855760899712466956) (lf 16175177901) (lf 16175177901)) (lf 136348502523958))) (node (node (node (lf 1122313) (lf 8043591147639215128600) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 15301640246) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 1103473179177041956) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 972878685991010346) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 8412490002516081475612) (lf 1220629) (lf 1220629)) (node (lf 1369155863667154988) (lf 8486529206778466173004) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709622493337) (lf 16443179078) (lf 123709622493337) (lf 123709622493337)) (lf 3326247)) (node (node (lf 101715094446217) (lf 8264952087519248678956) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325099) (lf 9150621013826612281444) (lf 12819325099) (lf 12819325099)) (node (lf 15504023779) (lf 720650714149552136) (lf 15504023779) (lf 15504023779)) (lf 1116976278524854283)) (node (node (lf 10625756967207516225560) (lf 8265096207105371308084) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 117111747289221) (lf 1103469879568367636) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974385) (lf 828753600833699860) (lf 1974385) (lf 1974385)) (lf 1008922871206674439)))) (node (node (node (node (lf 286739) (lf 15033171979) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 8855464075059188760628) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 137998642249748) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 101165136740374) (lf 811059) (lf 811059))) (node (node (lf 112709673787525) (lf 102264782405656) (lf 112709673787525) (lf 112709673787525)) (node (lf 10994520700901422022666) (lf 8855446063959214129210) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 46734814781461) (lf 138001058676774) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 111063023091786) (lf 3260675) (lf 3260675))) (node (node (lf 117108257235077) (lf 1080949679992520732) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 8855446078252865290324) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 134703328591940) (lf 15101305051) (lf 15101305051)) (lf 3342663)) (node (node (lf 102265185861778) (lf 918828889097732140) (lf 102265185861778) (lf 102265185861778)) (node (lf 106115691389089) (lf 1103464381204840456) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616163) (lf 828743704692031500) (lf 61029942616163) (lf 61029942616163)) (lf 1008900880973791243))) (node (node (node (lf 872488965) (lf 1106026) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 12482723894) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 137998776188950) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 101165808025632) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 9150539907251877609496) (lf 1187975) (lf 1187975)) (node (lf 26391299309580) (lf 981890278997311552) (lf 26391299309580) (lf 26391299309580)) (node (lf 14967005335) (lf 1130507971483648042) (lf 14967005335) (lf 14967005335)) (node (lf 3162383) (lf 1071967769371410506) (lf 3162383) (lf 3162383))) (node (node (lf 10256632915856606773254) (lf 8855392004271011168284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 136353669906516) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321435) (lf 16845176912) (lf 15101321435) (lf 15101321435)) (lf 3342687)) (node (node (lf 88521223348365) (lf 126455380754476) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570617411) (lf 1103492968507588616) (lf 5570617411) (lf 5570617411)) (node (lf 66528037642343) (lf 7453232280287582666764) (lf 66528037642343) (lf 66528037642343)) (lf 12080021515))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 1035947767908483126) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465227) (lf 138001058627616) (lf 5436465227) (lf 5436465227)) (node (lf 66528373178456) (lf 101166210400294) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 11879587985) (lf 126454038577176) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 136352327729216) (lf 12819243183) (lf 12819243183)) (node (lf 12691900407449987481624) (lf 1103492971191943216) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3211553)) (node (node (lf 396330512580509704) (lf 9150620974244193681436) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 16711688377) (lf 8855464099248444571744) (lf 16711688377) (lf 16711688377)) (node (lf 141302345441441) (lf 5903624711100845686792) (lf 141302345441441) (lf 141302345441441)) (lf 83571943850008)) (node (node (lf 12819095703) (lf 12080037940) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 1130496974353940492) (lf 14295802051) (lf 14295802051)) (node (lf 1080994217999302828) (lf 909804095509413900) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 12482723851))) (node (node (node (lf 145137145552902) (lf 810731502924365848) (lf 145137145552902) (lf 145137145552902)) (node (lf 12416589991) (lf 131948912394294) (lf 12416589991) (lf 12416589991)) (node (lf 1513271053890756686) (lf 1130500274499485732) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2105565) (lf 8781505956480817807402) (lf 2105565) (lf 2105565))) (node (node (lf 29139004497941) (lf 810733698457960476) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 125358016593996) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950553) (lf 16845832272) (lf 16711950553) (lf 16711950553)) (lf 3178801)) (node (node (lf 119307817394313) (lf 98967589650476) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356244535) (lf 15301689444) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 6494019600652427411464) (lf 15504007331) (lf 15504007331)) (lf 810733703893778460)) (node (node (lf 88521223381137) (lf 8855392017465150701620) (lf 88521223381137) (lf 88521223381137)) (node (lf 1468216364241534982) (lf 1103473178103300116) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 62129454063665) (lf 101165002440724) (lf 62129454063665) (lf 62129454063665)) (lf 116557293109332)))) (node (node (node (node (lf 1106053) (lf 1080989262411497483) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 8855473082258443518004) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 1130491477466808342) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056437) (lf 828752502127362080) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 105563317338136) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (node (lf 46734747664404) (lf 1130514568285077542) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178761) (lf 12348883024) (lf 3178761) (lf 3178761))) (node (node (lf 117110136348821) (lf 102265050841116) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 8855464092651374805076) (lf 3959840787) (lf 3959840787)) (node (lf 15101305045) (lf 134704670638150) (lf 15101305045) (lf 15101305045)) (lf 3211601)) (node (node (lf 119859250970770) (lf 8486457131592242069548) (lf 119859250970770) (lf 119859250970770)) (node (lf 106115288670369) (lf 1130493675550572552) (lf 106115288670369) (lf 106115288670369)) (node (lf 65428391780423) (lf 7453151215494289850380) (lf 65428391780423) (lf 65428391780423)) (lf 1116987274648551468))) (node (node (node (lf 1409392645) (lf 16643981319) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 954875276826345526) (lf 11611185315) (lf 11611185315)) (node (lf 42336164282380) (lf 1130525562327777302) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007269) (lf 828753601907441700) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 8412724187497681911832) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 9150593972437638709312) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568621060246) (lf 138000118448170) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3293455)) (node (node (lf 711652314142883974) (lf 8486511165991677591580) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002839869819446395028) (lf 1026940568922259546) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070879) (lf 134705073422430) (lf 14967070879) (lf 14967070879)) (lf 3309929)) (node (node (lf 4228128799) (lf 9150666019036560490540) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1130525561388253192) (lf 14161633475) (lf 14161633475)) (node (lf 1621361844068098150) (lf 7453250294686092181516) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 112155286749195))) (node (node (node (lf 1105927) (lf 7822194189957278826520) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1035951066443415606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214727) (lf 134700912394272) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284696) (lf 999900283486847014) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10134659219) (lf 9150666008041444212760) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 116561923440716) (lf 16040452267) (lf 16040452267)) (node (lf 14564368537) (lf 1103500667773452336) (lf 14564368537) (lf 14564368537)) (lf 3195173)) (node (node (lf 101715094462613) (lf 10469851164) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 8855473106447699329120) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 828744803935240200) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 954846692946640920)) (node (node (lf 53328528793625) (lf 9150449850652492824628) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377182403) (lf 138001058463756) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192058063) (lf 5903633724897170210836) (lf 132507192058063) (lf 132507192058063)) (lf 105560230330379))) (node (node (node (lf 1253513) (lf 864774695634255896) (lf 1253513) (lf 1253513)) (node (lf 11879620745) (lf 16107044918) (lf 11879620745) (lf 11879620745)) (node (lf 6107586627) (lf 137999715713060) (lf 6107586627) (lf 6107586627)) (node (lf 1153058959936815324) (lf 972878686393663536) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 46732801187861) (lf 810733701947621404) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 1080976068272013388) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 134706147819630) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 7969714099905612644488) (lf 1008900880973873196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105565935583406) (lf 1080990361923174502) (lf 105565935583406) (lf 105565935583406)) (node (lf 57731139018789) (lf 101164197216264) (lf 57731139018789) (lf 57731139018789)) (lf 85769020735499)) (node (node (lf 123705863938193) (lf 8412697181293080428596) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 1130500273425743892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129386946608) (lf 999900282278887444) (lf 62129386946608) (lf 62129386946608)) (lf 14228185172))))) (node (node (node (node (node (lf 155653) (lf 14630838362) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 8486511179185817124916) (lf 123708011454609) (lf 123708011454609)) (node (lf 14497120392) (lf 134700107087892) (lf 14497120392) (lf 14497120392)) (node (lf 1153054011731837104) (lf 7010483406417541988374) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 42333143932933) (lf 1026904284635512856) (lf 42333143932933) (lf 42333143932933)) (node (lf 96768164659336) (lf 8486457139288823463994) (lf 96768164659336) (lf 96768164659336)) (node (lf 14295916691) (lf 134701181108260) (lf 14295916691) (lf 14295916691)) (node (lf 17248952513) (lf 972881985465417790) (lf 17248952513) (lf 17248952513))) (node (node (lf 86321931657363) (lf 864776894657511452) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833297) (lf 136353133035596) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967087323) (lf 1130525565012131902) (lf 14967087323) (lf 14967087323)) (lf 3260741)) (node (node (lf 12550660253) (lf 1116987273641377836) (lf 12550660253) (lf 12550660253)) (node (lf 1581121) (lf 1117024657037197418) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 1071931485487693832) (lf 130307497435301) (lf 130307497435301)) (lf 810742499986800684))) (node (node (node (lf 1335431) (lf 1080990363466727526) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 9150666023434607001652) (lf 12013887651) (lf 12013887651)) (node (lf 113263389532354) (lf 1130500273559961622) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023651) (lf 7010555469509138186272) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401540) (lf 9150503878454858579992) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102266259726498) (lf 918839884214009920) (lf 102266259726498) (lf 102266259726498)) (node (lf 9003002018649834406084) (lf 134701315325990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326217) (lf 909831583300108350) (lf 3326217) (lf 3326217))) (node (node (lf 7822230218758660702340) (lf 918820093004709916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 9150621005030519259220) (lf 12550824083) (lf 12550824083)) (node (lf 14832738461) (lf 138004682096710) (lf 14832738461) (lf 14832738461)) (lf 3178841)) (node (node (lf 2147721228) (lf 1008900881645305900) (lf 2147721228) (lf 2147721228)) (node (lf 1153027620231119008) (lf 1130500272620437512) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1108016365720846502) (lf 8781316788803793485836) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1008905281637974068))) (node (node (node (lf 4630814725) (lf 7822122132363240767512) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 981901273039798326) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886822541) (lf 1103472079396962336) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 101166076461092) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 123155503644696) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 125357211287616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769429) (lf 134702523875376) (lf 66526963769429) (lf 66526963769429)) (lf 3277077)) (node (node (lf 18143619768329) (lf 8486529180390187106332) (lf 18143619768329) (lf 18143619768329)) (node (lf 531458844581576726) (lf 1080983764853407834) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332689952801) (lf 6051162634893771505672) (lf 53332689952801) (lf 53332689952801)) (lf 3187075)) (node (node (lf 1319071) (lf 981883680853508148) (lf 1319071) (lf 1319071)) (node (lf 55531042086981) (lf 1130484879725854732) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830449360938) (lf 792710507210866700) (lf 58830449360938) (lf 58830449360938)) (lf 125353386082358))) (node (node (node (lf 1122439) (lf 94568200896536) (lf 1122439) (lf 1122439)) (node (lf 10847144912192639614982) (lf 125351439925302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 134700912672800) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 792726999885283370) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 7527046286976412385308) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 1008918473831350348) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777817) (lf 134702926594110) (lf 1777817) (lf 1777817)) (lf 3227943)) (node (node (lf 119309428007063) (lf 7527082324569524437036) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959832618) (lf 136354475212896) (lf 3959832618) (lf 3959832618)) (node (lf 7181475939) (lf 7010483398720960593928) (lf 7181475939) (lf 7181475939)) (lf 83571944275992)) (node (node (lf 53330676293657) (lf 9150503893848021368884) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295801989) (lf 1130534357749841932) (lf 14295801989) (lf 14295801989)) (node (lf 131957436039342) (lf 7969714097152671875092) (lf 131957436039342) (lf 131957436039342)) (lf 1117004866834595916)))) (node (node (node (node (lf 155659) (lf 1080987063388209163) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 123157382692916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829040083011) (lf 137998642053140) (lf 58829040083011) (lf 58829040083011)) (node (lf 974931) (lf 828753600967917590) (lf 974931) (lf 974931))) (node (node (lf 9887797121270128132100) (lf 1116976278525100056) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1400875) (lf 9150566947541339553850) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1103478676869480486) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 107764488208452) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283283) (lf 1026906483658768412) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607889) (lf 8412724220483030745172) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967070923) (lf 1130534361105285182) (lf 14967070923) (lf 14967070923)) (lf 3227975)) (node (node (lf 14698373277) (lf 864785693569187884) (lf 14698373277) (lf 14698373277)) (node (lf 35738289045536) (lf 1130480481410842632) (lf 35738289045536) (lf 35738289045536)) (node (lf 9003074083391570215076) (lf 6124985642184786214924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 954857684640038923))) (node (node (node (lf 1597603) (lf 131948912394251) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 1026922976333217846) (lf 29140078338083) (lf 29140078338083)) (node (lf 1679437) (lf 1130507970141470742) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 909828290536620064) (lf 2056403) (lf 2056403))) (node (node (lf 647179) (lf 8486457120597125791768) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 954868681233039424) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834291348) (lf 1103478677137915946) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 1071961172301643838) (lf 3260685) (lf 3260685))) (node (node (lf 30238650343447) (lf 8412670146501176623132) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140413874196) (lf 14227947604) (lf 29140413874196) (lf 29140413874196)) (node (lf 12913153249393756454942) (lf 134703731245130) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244383)) (node (node (lf 10805813389) (lf 9150611975841031946284) (lf 10805813389) (lf 10805813389)) (node (lf 4765294659) (lf 1103489669972656136) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 7453223273088327909388) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116991672695062580))) (node (node (node (lf 13221568645) (lf 702645111867277336) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 116555346772022) (lf 12148056197) (lf 12148056197)) (node (lf 1062970472097464460) (lf 1130496975696117792) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023655) (lf 828759099599880230) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 125354526933016) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 1080969471202246720) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1549304248956297300) (lf 1103489672657010736) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3293463)) (node (node (lf 48930482233365) (lf 125354795368476) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622837) (lf 136354072559706) (lf 16711622837) (lf 16711622837)) (node (lf 53332220182560) (lf 828739306377019400) (lf 53332220182560) (lf 53332220182560)) (lf 774702707851493400)) (node (node (lf 1302679) (lf 98963160481844) (lf 1302679) (lf 1302679)) (node (lf 11953940565910645915652) (lf 1130493675819008012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676941) (lf 7453340366678639755276) (lf 15906676941) (lf 15906676941)) (lf 442375))) (node (node (node (lf 1188963496369373188) (lf 8264952076524132401176) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879637157) (lf 126450951569462) (lf 11879637157) (lf 11879637157)) (node (lf 62128917192781) (lf 1103475378200330276) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056413) (lf 7231979454286396899370) (lf 2056413) (lf 2056413))) (node (node (lf 29138736029715) (lf 774704904928591900) (lf 29138736029715) (lf 29138736029715)) (node (lf 167133284139057) (lf 1026932872340865100) (lf 167133284139057) (lf 167133284139057)) (node (lf 16711885013) (lf 16845832262) (lf 16711885013) (lf 16711885013)) (lf 3162411)) (node (node (lf 119307280490633) (lf 8412526040109193527340) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824107) (lf 126459138850916) (lf 12550824107) (lf 12550824107)) (node (lf 15369789635) (lf 6272631650169745866760) (lf 15369789635) (lf 15369789635)) (lf 10200743943)) (node (node (lf 88521357631641) (lf 8412670159695316156468) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907840311429) (lf 1130491477332590612) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856913489) (lf 7453250299084138692628) (lf 62129856913489) (lf 62129856913489)) (lf 1008922873824018516)))) (node (node (node (node (lf 548883) (lf 1035953267681312868) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 9150611980239078457396) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1103512760522489876) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 972878684648833046) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 8412580072309605793816) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994736873683535806474) (lf 123157785346106) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 48933972254741) (lf 1130507971215212582) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 1071967774337515594) (lf 3293443) (lf 3293443))) (node (node (lf 117110136316053) (lf 1116978477548355612) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 123159530176596) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 138002265882694) (lf 14832853205) (lf 14832853205)) (lf 3162443)) (node (node (lf 119857371906194) (lf 9150503889449974857772) (lf 119857371906194) (lf 119857371906194)) (node (lf 106115691323553) (lf 1130485978969063432) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 7010429357724455305228) (lf 61029942616135) (lf 61029942616135)) (lf 1035922481355735084))) (node (node (node (lf 1409359877) (lf 868363) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 1008911876090232886) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388872717) (lf 1103492969447112726) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 855771895499833376) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 116558433779736) (lf 1302673) (lf 1302673)) (node (lf 24741830492172) (lf 119859653066816) (lf 24741830492172) (lf 24741830492172)) (node (lf 16577716375) (lf 138000118366250) (lf 16577716375) (lf 16577716375)) (node (lf 3211535) (lf 130849266532432) (lf 3211535) (lf 3211535))) (node (node (lf 10268893331) (lf 9150539909450900865052) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 1008926170412744794) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101321423) (lf 134706147213392) (lf 15101321423) (lf 15101321423)) (lf 3178857)) (node (node (lf 990879889489035404) (lf 1080958476085968940) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624713411) (lf 1130514566271811592) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 828755799320117260) (lf 66528037642341) (lf 66528037642341)) (lf 105557411676171))) (node (node (node (lf 11074183301) (lf 6641602569237720039448) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 119853881704502) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465223) (lf 1103486373048336416) (lf 5436465223) (lf 5436465223)) (node (lf 8121139304) (lf 909828290939273254) (lf 8121139304) (lf 8121139304))) (node (node (lf 792721505079361672) (lf 1080947480969691160) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040468655) (lf 8265096220299510841420) (lf 16040468655) (lf 16040468655)) (node (lf 15101272277) (lf 1130514568956166192) (lf 15101272277) (lf 15101272277)) (lf 3244321)) (node (node (lf 396334361072533512) (lf 126454307012636) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 136902151184537) (lf 9150612004428334268512) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564942040) (lf 828743704423596040) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 864774695634010119)) (node (node (lf 14966579351) (lf 8412553066105004310580) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 1103478675124649996) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 909804095912099852) (lf 1957999) (lf 1957999)) (lf 954868679756480523))) (node (node (node (lf 1122437) (lf 8855247886883911794712) (lf 1122437) (lf 1122437)) (node (lf 11879637129) (lf 136347495776310) (lf 11879637129) (lf 11879637129)) (node (lf 1728595) (lf 134702523777060) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 909820588586516522) (lf 2007277) (lf 2007277))) (node (node (lf 46731190542357) (lf 7084360458003596869660) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460911) (lf 8855473095452583051340) (lf 12953460911) (lf 12953460911)) (node (lf 15101272217) (lf 134704671424600) (lf 15101272217) (lf 15101272217)) (lf 3211569)) (node (node (lf 119309428072601) (lf 918828887084285996) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691405487) (lf 9150666049822886068324) (lf 106115691405487) (lf 106115691405487)) (node (lf 1035953273856082082) (lf 7453250292487068925960) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 810733698323546123)) (node (node (lf 106113677893785) (lf 9150539922645040398388) (lf 106113677893785) (lf 106113677893785)) (node (lf 12027736546106338197510) (lf 1130494775867523092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129789796432) (lf 909828289731313684) (lf 62129789796432) (lf 62129789796432)) (lf 116555346771979)))) (node (node (node (node (lf 1204357) (lf 1117018060974129252) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 9150620987438333214772) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 1130493676490096662) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 738678306798600224) (lf 2007267) (lf 2007267))) (node (node (lf 112711552835717) (lf 7822338305145354944536) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199746654370) (lf 1116994970223198266) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48384216432660) (lf 134701315129382) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211529) (lf 130854232637520) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283269) (lf 8412580074508629049372) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 9150611997831264501844) (lf 12550840499) (lf 12550840499)) (node (lf 15101305037) (lf 138003608223814) (lf 15101305037) (lf 15101305037)) (lf 3244369)) (node (node (lf 1286173) (lf 954857686116761644) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 1103473177297993736) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 666609716033650700) (lf 61029808136231) (lf 61029808136231)) (lf 11543085067))) (node (node (node (lf 2483134469) (lf 16644104312) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 1035940071326974006) (lf 12148056227) (lf 12148056227)) (node (lf 43985633050636) (lf 134700241584150) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007253) (lf 7010510435711887654948) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 8486511163792654336024) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 123158187999296) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254427451542) (lf 1103500667370799146) (lf 135254427451542) (lf 135254427451542)) (lf 3326223)) (node (node (lf 1253401) (lf 1008892085552283676) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 8855464095949909688410) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008928926708908190) (lf 1130534363252768862) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342697)) (node (node (lf 6375612447) (lf 131952938975276) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 134699302060040) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 765688907835981836) (lf 61030076604459) (lf 61030076604459)) (lf 116553870131207))) (node (node (node (lf 73735) (lf 8043555118842196099096) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 123152416636982) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 137999447277600) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284664) (lf 101166210678822) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220755) (lf 131951596797976) (lf 1220755) (lf 1220755)) (node (lf 12819226791) (lf 8855419052257054507084) (lf 12819226791) (lf 12819226791)) (node (lf 1843417) (lf 1103503966308384816) (lf 1843417) (lf 1843417)) (lf 3227941)) (node (node (lf 88520954929289) (lf 9150666010240467468316) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576115755) (lf 126458870415456) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214564909216) (lf 7010438362724686807048) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 1008889888475185176)) (node (node (lf 53330676293663) (lf 105565196386356) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295867589) (lf 1130507969470382092) (lf 14295867589) (lf 14295867589)) (node (lf 132507192058031) (lf 828744804740546580) (lf 132507192058031) (lf 132507192058031)) (lf 1116998268757737483))) (node (node (node (lf 106507) (lf 918817891968008216) (lf 106507) (lf 106507)) (node (lf 12416491657) (lf 16643981366) (lf 12416491657) (lf 12416491657)) (node (lf 6107586579) (lf 1130514568150859812) (lf 6107586579) (lf 6107586579)) (node (lf 17249018097) (lf 7969849220534656024624) (lf 17249018097) (lf 17249018097))) (node (node (lf 46732801122309) (lf 8855247889082935050268) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 1117004865827848268) (lf 11879686289) (lf 11879686289)) (node (lf 51683154083914) (lf 138004682702958) (lf 51683154083914) (lf 51683154083914)) (lf 3350935)) (node (node (lf 7969822190145161576596) (lf 1026915279751790636) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105565935583390) (lf 1117019159479009382) (lf 105565935583390) (lf 105565935583390)) (node (lf 57181383442500) (lf 972878683709308936) (lf 57181383442500) (lf 57181383442500)) (lf 1116978478555529244)) (node (node (lf 123708011454621) (lf 981883681927544884) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564237449) (lf 134702523645972) (lf 14564237449) (lf 14564237449)) (node (lf 132507192107185) (lf 101165002719252) (lf 132507192107185) (lf 132507192107185)) (lf 14227767307))))) (node (node (node (node (node (lf 286725) (lf 14630469643) (lf 286725) (lf 286725)) (node (lf 7084274890716363292816) (lf 1008905279691817012) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1769608) (lf 137998641971220) (lf 1769608) (lf 1769608)) (node (lf 140753663541424) (lf 720658408449245206) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 42334217805837) (lf 1035911484024471576) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166211170440) (lf 8855392020763685584954) (lf 101166211170440) (lf 101166211170440)) (node (lf 1794259) (lf 137999715991588) (lf 1794259) (lf 1794259)) (node (lf 17248821441) (lf 999903583229689918) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108257235091) (lf 918820090991263772) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460881) (lf 8486484175180238897236) (lf 12953460881) (lf 12953460881)) (node (lf 121510733439179) (lf 134702925938750) (lf 121510733439179) (lf 121510733439179)) (lf 3342661)) (node (node (lf 14698143901) (lf 11543167020) (lf 14698143901) (lf 14698143901)) (node (lf 35738356162593) (lf 16107044970) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260036) (lf 5534689831825006821388) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 810742494416699403))) (node (node (node (lf 1597575) (lf 1117019160485757030) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (node (lf 119860593524939) (lf 134702523662358) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023635) (lf 855785095008075808) (lf 2023635) (lf 2023635))) (node (node (lf 918828892453732493) (lf 112160387203096) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417261) (lf 9150503900445091135552) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 137999850209318) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 104460584534078) (lf 3178765) (lf 3178765))) (node (node (lf 7822230220957683957892) (lf 9150503880653881835548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 126458065109076) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 134703731048522) (lf 1826911) (lf 1826911)) (lf 3227993)) (node (node (lf 1946320908) (lf 9150593961442522431532) (lf 1946320908) (lf 1946320908)) (node (lf 1153027620231053472) (lf 134702523547656) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 130857387704486) (lf 828750301761896460) (lf 130857387704486) (lf 130857387704486)) (lf 1026919680147488820))) (node (node (node (lf 9463472261) (lf 8264843990133075312664) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 1008922871206674486) (lf 12148121765) (lf 12148121765)) (node (lf 1062970472097464516) (lf 1130493677161185312) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986798647) (lf 855774093852000292) (lf 7986798647) (lf 7986798647))) (node (node (lf 927837191354318982) (lf 8486529178191163850776) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1062946280693907620) (lf 1035933474525855808) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287332377) (lf 138001058758704) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 48930482233367) (lf 1026906484061798428) (lf 48930482233367) (lf 48930482233367)) (node (lf 531454995955236886) (lf 1117012562409242714) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332287299617) (lf 6124949611188743929864) (lf 53332287299617) (lf 53332287299617)) (lf 3219847)) (node (node (lf 10805829783) (lf 1008905279020384308) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150469) (lf 1130485979237498892) (lf 55530505150469) (lf 55530505150469)) (node (lf 16175177957) (lf 855785093665898508) (lf 16175177957) (lf 16175177957)) (lf 126452897726518))) (node (node (node (lf 1237127) (lf 810731499434704920) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 1080989262411497526) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 1103512761327796256) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 855785095679164458) (lf 2056379) (lf 2056379))) (node (node (lf 1466515) (lf 7822194192156302082076) (lf 1466515) (lf 1466515)) (node (lf 167130062790700) (lf 9150593979034708475980) (lf 167130062790700) (lf 167130062790700)) (node (lf 16711884953) (lf 138001461477438) (lf 16711884953) (lf 16711884953)) (lf 3260711)) (node (node (lf 88520954912905) (lf 7822230229749414133804) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276715) (lf 1035953265735155812) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181492323) (lf 720650711867850760) (lf 7181492323) (lf 7181492323)) (lf 1080947482513244184)) (node (node (lf 10625612834976808796184) (lf 112162266251316) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 15369543813) (lf 1103464382010146836) (lf 15369543813) (lf 15369543813)) (node (lf 1080995317645164718) (lf 720657311219318804) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 13691314252)))) (node (node (node (node (lf 286731) (lf 1117015860944044043) (lf 286731) (lf 286731)) (node (lf 8265006124671624741008) (lf 8486529193584326639668) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 58829979623499) (lf 1103500665894404116) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 855785094336987158) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136196747268) (lf 10200989720) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 58826892337187) (lf 119859250413626) (lf 58826892337187) (lf 58826892337187)) (node (lf 1744981) (lf 1130500274633703462) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 12348686406) (lf 3195139) (lf 3195139))) (node (node (lf 99516339658901) (lf 1035913683047727132) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497320592) (lf 8486511196778003169364) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569931) (lf 134703328313412) (lf 14698569931) (lf 14698569931)) (lf 3260743)) (node (node (lf 14698373279) (lf 9150449846254446313516) (lf 14698373279) (lf 14698373279)) (node (lf 4362469408) (lf 1103463281693196296) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820014244) (lf 6272559594774731063308) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 981879282806915083))) (node (node (node (lf 873787397950718084) (lf 136348502524010) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 1080966172666970166) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921925) (lf 1103489670912180246) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 101165807829024) (lf 2056371) (lf 2056371))) (node (node (lf 647199) (lf 954846691000483864) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 9150539929242110165056) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967054487) (lf 1130500274902138922) (lf 14967054487) (lf 14967054487)) (node (lf 3293453) (lf 1071964470836527172) (lf 3293453) (lf 3293453))) (node (node (lf 84022336846697872777953286) (lf 8486457122796149047324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557064724) (lf 9150666041026793046100) (lf 3557064724) (lf 3557064724)) (node (lf 12913153249393756454942) (lf 1130534361910591562) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277151)) (node (node (lf 10537312397) (lf 125355869110316) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 134699301781512) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 738667311682322444) (lf 62129454243941) (lf 62129454243941)) (lf 1116991671687872523))) (node (node (node (lf 10000375941) (lf 8855139800492854706200) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 1080980466318344246) (lf 15369412773) (lf 15369412773)) (node (lf 1062970472097415308) (lf 1103478676466827296) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2039929) (lf 855785095410728998) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 8855473066865280729112) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 12885770304) (lf 11879702699) (lf 11879702699)) (node (lf 1549291054346960920) (lf 134701986136112) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3326231)) (node (node (lf 48929945329673) (lf 1035913683316555804) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614280857) (lf 8486529217773582450784) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025179297) (lf 7453115184498247565320) (lf 123710025179297) (lf 123710025179297)) (lf 774702701744422923)) (node (node (lf 1564831) (lf 1080962874132054068) (lf 1564831) (lf 1564831)) (node (lf 11953940565911115702276) (lf 1130494775330652172) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906676909) (lf 7969849200743446724620) (lf 15906676909) (lf 15906676909)) (lf 442379))) (node (node (node (lf 1188963496369373188) (lf 8412526029114077249560) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416508069) (lf 1080990361923141686) (lf 12416508069) (lf 12416508069)) (node (lf 1513262256791076940) (lf 1130496975964553252) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2105589) (lf 855777392386883626) (lf 2105589) (lf 2105589))) (node (node (lf 29139004465171) (lf 9150359765465805717532) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 8855464088253328293964) (lf 11879702701) (lf 11879702701)) (node (lf 14564368537) (lf 138002266783818) (lf 14564368537) (lf 14564368537)) (lf 3195179)) (node (node (lf 119309428007061) (lf 810742498040643628) (lf 119309428007061) (lf 119309428007061)) (node (lf 1126004372998078634) (lf 1080989262411546724) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369789603) (lf 6493992579054663139336) (lf 15369789603) (lf 15369789603)) (lf 10201653272)) (node (node (lf 106113677910173) (lf 8486457135990288580660) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182341) (lf 1103472078591655956) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856913457) (lf 828759098391920660) (lf 62129856913457) (lf 62129856913457)) (lf 1008922871206674443)))) (node (node (node (node (lf 548899) (lf 125351439925259) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 125356405981236) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1130534358286712852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 64877763379250) (lf 101165136936982) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 112711552868493) (lf 864774698452910104) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 9150611983537613340730) (lf 102816082665643) (lf 102816082665643)) (node (lf 48384216547396) (lf 134701315047462) (lf 48384216547396) (lf 48384216547396)) (node (lf 3318163) (lf 118759604551760) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626117) (lf 10469425180) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187603) (lf 8486529211176512684116) (lf 3557187603) (lf 3557187603)) (node (lf 14832853197) (lf 16442327110) (lf 14832853197) (lf 14832853197)) (lf 3195211)) (node (node (lf 119859250970780) (lf 112161729380396) (lf 119859250970780) (lf 119859250970780)) (node (lf 141300197744817) (lf 1130491476527284232) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616103) (lf 7231790286609372577804) (lf 61029942616103) (lf 61029942616103)) (lf 94565113888779))) (node (node (node (lf 2483101701) (lf 1117024658043895920) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 1035933474257109046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 43985633099844) (lf 1130514567211335702) (lf 43985633099844) (lf 43985633099844)) (node (lf 9224480056518695862450) (lf 7969849211738563002400) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433745) (lf 981868288764755992) (lf 1433745) (lf 1433745)) (node (lf 26391299260428) (lf 8412724209487914467392) (lf 26391299260428) (lf 26391299260428)) (node (lf 135254830153938) (lf 1130514568553513002) (lf 135254830153938) (lf 135254830153938)) (lf 3244303)) (node (node (lf 10671562903) (lf 116558702215196) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 123159932829786) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101321375) (lf 138004682096720) (lf 15101321375) (lf 15101321375)) (lf 3211625)) (node (node (lf 1302559) (lf 1116987273641803820) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 134699301863432) (lf 14161584323) (lf 14161584323)) (node (lf 1621357445551800420) (lf 7231889365801174908940) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 112155286749191))) (node (node (node (lf 13221666949) (lf 774702702415675416) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 14630469686) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 1130507970812559392) (lf 6376005711) (lf 6376005711)) (node (lf 8121139288) (lf 101166210482214) (lf 8121139288) (lf 8121139288))) (node (node (lf 1204243) (lf 1116976278525526040) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8486457149184428113996) (lf 11745452199) (lf 11745452199)) (node (lf 1777877) (lf 134701986218032) (lf 1777877) (lf 1777877)) (lf 3277089)) (node (node (lf 88520954929301) (lf 1080949679992946716) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622809) (lf 125359358771296) (lf 16711622809) (lf 16711622809)) (node (lf 1013431976714764448) (lf 7969660047360073564168) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 864774695634010123)) (node (node (lf 14966841503) (lf 9150422829054728552500) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 1130500272888872972) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929895) (lf 909804097522712588) (lf 62129856929895) (lf 62129856929895)) (lf 1008911876090232839))) (node (node (node (lf 10268844169) (lf 9150395792063801491480) (lf 10268844169) (lf 10268844169)) (node (lf 12416508041) (lf 868406) (lf 12416508041) (lf 12416508041)) (node (lf 6107603027) (lf 138001058660388) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 8191264189316566958122) (lf 2007261) (lf 2007261))) (node (node (lf 46732801155093) (lf 8264952078723155656732) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 9150621000632472748108) (lf 16174686383) (lf 16174686383)) (node (lf 136904298930329) (lf 138003608961118) (lf 136904298930329) (lf 136904298930329)) (lf 3244337)) (node (node (lf 119309428007049) (lf 954857684640120876) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691405471) (lf 131956697071716) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876069) (lf 855785093397463048) (lf 1876069) (lf 1876069)) (lf 864776894657298443)) (node (node (lf 123705863938201) (lf 116560312827956) (lf 123705863938201) (lf 123705863938201)) (node (lf 1468229558381068294) (lf 1130496974890811412) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 62129789796400) (lf 101165002522644) (lf 62129789796400) (lf 62129789796400)) (lf 1117009264881107028)))) (node (node (node (node (lf 1335429) (lf 15301640199) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 126455917625396) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 1130494776001740822) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 828753601639006240) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 8412634115505134338072) (lf 112711552966797) (lf 112711552966797)) (node (lf 95669055742114) (lf 12483117114) (lf 95669055742114) (lf 95669055742114)) (node (lf 117112149942421) (lf 137999850012710) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 1071975470918910040) (lf 3227913) (lf 3227913))) (node (node (lf 6641530511650192507012) (lf 9150449837458353291292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 125358553464916) (lf 12148170915) (lf 12148170915)) (node (lf 15101304989) (lf 16442523718) (lf 15101304989) (lf 15101304989)) (lf 3260753)) (node (node (lf 18143888187405) (lf 9150539918246993887276) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197630113) (lf 1130494775062216712) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526567) (lf 7969660049559096819724) (lf 131407143526567) (lf 131407143526567)) (lf 98965106638900))) (node (node (node (lf 4630618117) (lf 16643981323) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 1080976068271767606) (lf 15369281699) (lf 15369281699)) (node (lf 112713566560397) (lf 137998776467478) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007221) (lf 765702103586127908) (lf 2007221) (lf 2007221))) (node (node (lf 1695879) (lf 1008889886529028120) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 1026926275271098432) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254830153878) (lf 1130525563669954602) (lf 135254830153878) (lf 135254830153878)) (lf 3178773)) (node (node (lf 18143619768341) (lf 8855446047466539712540) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296204436) (lf 125358956118106) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843297) (lf 134706147213416) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 4228112407) (lf 136350985551916) (lf 4228112407) (lf 4228112407)) (node (lf 1017928978064244931) (lf 137997836943368) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 60480320979018) (lf 7969759128750899150860) (lf 60480320979018) (lf 60480320979018)) (lf 116557292929078))) (node (node (node (lf 188423) (lf 8264916047727113371672) (lf 188423) (lf 188423)) (node (lf 1324087979878400006) (lf 1080987063388209206) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 7449731147) (lf 1130514567882424352) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812229816) (lf 1071957877524906022) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 9150566957436944203852) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 134701986414640) (lf 16711950553) (lf 16711950553)) (lf 3309861)) (node (node (lf 101715631349911) (lf 131951865233436) (lf 101715631349911) (lf 101715631349911)) (node (lf 34088820293674) (lf 1117015860944126048) (lf 34088820293674) (lf 34088820293674)) (node (lf 1153045214430691488) (lf 7969669054559328321544) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 1008889885857349643)) (node (node (lf 35736342732825) (lf 8265060178308352278580) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369609413) (lf 1130514566540247052) (lf 15369609413) (lf 15369609413)) (node (lf 131957436235982) (lf 7969669061156398088212) (lf 131957436235982) (lf 131957436235982)) (lf 12886007872))) (node (node (node (lf 352267) (lf 954846689523843096) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 864793390150582330) (lf 12416589961) (lf 12416589961)) (node (lf 1745107) (lf 134701180911652) (lf 1745107) (lf 1745107)) (node (lf 17249018081) (lf 104465953243198) (lf 17249018081) (lf 17249018081))) (node (node (lf 83417800140907063963435012) (lf 9150395794262824747036) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686381) (lf 13691076684) (lf 16174686381) (lf 16174686381)) (node (lf 6308978770) (lf 138001460543550) (lf 6308978770) (lf 6308978770)) (lf 3178821)) (node (node (lf 7969822186296669536392) (lf 1035922479140749356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864796144299262110) (lf 15435907174) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57181383442468) (lf 101164197412872) (lf 57181383442468) (lf 57181383442468)) (lf 1116978477548142603)) (node (node (lf 106113677861009) (lf 9150566944242804670516) (lf 106113677861009) (lf 106113677861009)) (node (lf 1769668) (lf 138001058529300) (lf 1769668) (lf 1769668)) (node (lf 140753663541484) (lf 7969849205141493235732) (lf 140753663541484) (lf 140753663541484)) (lf 119855827992666))))))
set_option maxRecDepth 524288 in
private def p30541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0633286671ec23d546168fe318ae07140cd80dd180205043604fe39eaa30b40a286c09eab07347aa46c19fbe0174153806d0d361a743a287470dc21b047a68c951fc22f7415682ab18f209b46654fe18cca199c7ee8c0101fe06740cb8199016a00740504fdd8cca199c7ee4fdf8cca199c019803517ba30047eec0dd035e06627edc0b11a33118422b8d189ec33d847ecc2e105a62e0279ec0cb1e793f5e36087470d393f5618a83609fa716a42f44fd188d614f27cccf9907513f3e30485e49f9b118464c4fcb81923e8a5f8cbf1027e30727e0c06703a604ea5e9c7450dd92f367e08bcd17a53f260a2806c9f8f1d0c3724fc598422fdc5d08fc3828204ba7e0c2af055631ba7dfc6d50d3f1d0c34f4ca780c2329a7dec5bd19353eee0a281e68d23017c3484fb99eb209827dbc31506513ed606183829f1f0d241948a228d2302c435b86910d9204ca690cf8f05d12f361548bcc994f00d40364b81970234846534f978e8e1aa27a2cf4505d1329e7cb8ce3193216546534d219702338c2ce85971a413ece02880a09f6301fc03082191f360a543718faf8e8e1bba7d6c1fd07513eae0308f9a9f5302c40458fa78d661d143534fa580a602927d1c04701411a6622f84631a291a5e38980b10d321af2346c6e10dd21a3434b869b0e2233427c3c6b7016134ce05886b30d6e1a34348869b0e1a33467c3807097033e5c311862b0b5a338c668866b0cd218146998b809f431d0c3864f9f8dd21cc43884f9d84260a927cdc21904c133f61d883fa99a3073c7cb8c8f19c633443338cfc99b300a41524cd1995e08640308cd10b3a098466c86e90d2e1c4422c806119a216741fc4d338be217bc6994f9983920e0a7cbc2dd1ec13e560e783829f2701b4002812e9f23022417386a91f1f1d1c37a4f899f1202c27c6c7430d913e2e36487430d6d3e2635c8f07025d1bee34b86fa9f0f00241fa4f8180c630ca7abcf5718ed3cf60d98f3c9eaf0aa46584f538e8a1b1a7a8c05f006e05147a7c06d1e9702c47a1cf430d353cee2d1826a9a7b16441fd4cfd85b20e0a671ccfd19c6199c7ab837a99fb33f47a8866b0cce0b8c16382d91ea533f667e81b71f023d4415e8cc300fe0afc67181d71a7a3cec0e98c4300be02c4359868d0de60a9c17386671e830e141bd4cfd8cce33f416e838299fb33f47a08f4f18d13d067c08f51057e338c15e8cc31956018403f82a70cce3d2c1bd83851e813d8e7b186e09f0b06b47b84f838e8a1b827c0c1cf1ea23dfc16986671eae0dfa7a9c2a500523d4a7bfc66b0cce0b2416682d91ef53df61668f7b843a0a927bcc7450e113dde05886b70d221c341f94f519ea233f27bac6d103d13dce7a186d09ee3199c33281969ea33d4405e8f609ea33d447b0c1cf1ec13dbe05886b71ed71a4436481309ea7073c1be4f519ea23d4c6618667016e030416e82d31956338c15482ab19122f9402880a1033a0dec1c2839318d23dac13e8bc09ed73dac09e814b028a305c6218f6d81b604ea7b5cf4b00c2079c36a86910d3e01ca7b4c25f1ecf1b2c39f86e69ecb04bc03686c71ec71d1434d46d383ce03fc3698f5b8e8e1b027a8cf531ea2330a7abc39119f93d4603f8f57070a3d6c7a8866707060b741698cab19c601847a0cf411a6d3d8633383829ebf1a5c3744f5d8aca16fa7adc62d0c46075c0e984c09eb31ba405886970d753d5e333837a9eab199c3328f489ea7199c16c82a09ea33d2c6348cfd1e9f199c1c9837a9e9706dc333866503723d2a7a6c21904bd3d2e6218f4981c6066a7a3c2e71e8b02c43798f438e8a1aca7a0c2e70de61a3435980b108aa349279fc6b501613cf602780a09e7711846924f398cce3cde05a8f35816e0e0a799c24f15ed0df6333866503350dee1be80c106f53cc631e83dd0a42129232fc63d09b2197a0ffc1ff1e5f0c1c1d44f2d80f2100a795c6390cfa1972794c6390cfa196a793c221005d3c8631c847f09b23c82792c47709fd0d3e087834e9e4707941c54f218236129a1a7c639063a0d3c19c4f1f8c7a11fc26d85230222129a78ec1e307153c6e03d8406861b18e432d42f9861a0be40634575805200ac2ba4f19844e0b6c14f4f1785b20a7278ac2d7053d3c4e1e480190dfe1d143454f118c76161c33c84a4960319cc28d8b009e1f19cc28e8b01841608240e483a295ef18fc1a4833695eb055c578c0db023d2bbe5778af10b5e16d457b4af1960216c457a4aef95e22bbc2d98aea8cc719fc3314f0d816a02e429e4f0b8172030c1044f098e1e3c1e39f86ca9e0b0c7419b4f03839614f2780c0bf005d088610f82210c6d3bfe233842a9dfb192c32d4efb819e071c0ae82069df317fc30482d51def11ac0634ef58a3a1132779c6810cc53bc606781c702ba0822395c7450e553bbe0ab8eed81b60482775c51d089d084605980bb0419082e10880b504153ba627986629dcf18e43314ee58cce2a7a771c0d3061d3b862378edf8e123b763a28718897f0b542f344b9897e189c25c4edb8c7e093c2c7424584b209140174ed98c8a3b5e26586569dab149433d4ed3881e13f2768c2db05413b3e111829c9d9b18b430f8ecb8ba23b2628e867a9d8f103c2814ec581d20652761c6450cad3b062418485005d3afe32b8ebd8c1e0ca275dc4ef10e93ae618c837306bd3ade11182d704d5) (ReplayFast.packedGroup 6 0x19943338bc9192a312c7e68c4d18ba322c1ae82a5054e00a401681990856067464d80811e7e1d1c3548089179e3fd464783871e8d31763538c4d1f9a1ed40e28c4b028a06dc02e807f1e9d31360198035179e3f745fa4c2d80ba00e40374bc99a32317401b8bc90e121d1434d8fe50f6a071402e8c2d1f923132616cbc90e1a1d0c35b81b7185931765e4870d0e861adc0db805d18d201fc0584c2d80fe01740584bc98186030405d805d0cca2f2462e8c2d043609bc1358cef0b2210ac67683ab07e930b6061805d0cca31f42158c2d18f531a67f28cb104de31ba62ec05d17923f94061866518ba32dc65a8c2d0855317603f8bc90f6a07140db80c300ba19947a88c5f08563174616c3ab07e52f267f287b5063607140db8081179216f46268cb104de3d446374bc980ba2f24616859119fa31ec1378cec985b030c06080bb04d617a410d8c88979302043da81c5036e030c0608bc90bd2020402e859119fa3d4462e4bc99ea231a23dac6a7063607447aa81b700ba307c61d8fe51ffa308403f80b10d661adc3a287430d361c345e48c370b7a1ed46214bc98186030405d805d0cca10ac619802d075634f413547b58186030402e85e90b22334461946bb8a8a11ca353c1d11eaa06dc060805d0d4e1aec61d8ffd0f6a3ffc05886b70e861b9406086671e9a097c7ce8c208f6b3d540e786bb185a071460d86a70636017433483a7184a0e1c3da90008d771a9c0e281d11eaa06dc02e8f651f6605145f68c631fba2f2403e8f930dd21cc435d4f938182199c7a6825f1f3a31327b2c05d1f261cc4374825f0026001c7b24f9380ba1a8c3668f929fb7199452b46a79fb61a9a7b9c0b11ee607aa353c31b038a073c7aa805d0cd2306c61686a7074e3fec1c387e120033d540e28c1b039e30b41c381d118763ff40db86671e8e0a9c1ae8c2105222a02353cf5503a230ec7fe81c5036e030c060805d0cca199c7ff80b10d661d143539001178e00cc8018fb317d203740cc819d011610b42138c37086230e2801cf5520022f1c01981d118763ff40db805d01823ffc7a750019eaa074461d8ffd038a306c0db805d01823ffc05886b30e8a1a6c7ee8be9006a052c0364fff80fe01f46108ff5178d3ff62308c329fb707140e7805d06823f7c62b814500da1a6c3a286b30d8e073c0e28c57028a06dc02e8fdb180203640984fdb839e074468281b700ba3f745ee807d1fb53fee665834118493fe616a85e88573087415c47038e861c0a7fbc21d05911c4e37e87129feb199c15d82a09f4f3e9c0584edd816211cc76e86b29fe70b542ff4ff187aa091215cc66705720a8a7d9c1411f653fbe7df81e69fdb18ac31185a89fd70174044806f1fd31a7c3554aeb9672103c575429380fe0a4a7f3c2cf05493f9633388ae8d771aec7ed4fb38296306a7d8c7230dfa1ac27c7c0cd057e3eca457c22305ae0a92426c84d01e603dc498484d915e03ec4264f618e621a527a1cf4300dd3b9600e8047036a0662563c4770992126253fc6bb01611bbe7aa8c2c8ddb0c54195431b8cca199c18d8ac71ec23d5453f8ccb185a017c3768c5703721bbc06080c303a234147728cb3054a00b42158d01010211747a285eb0bca3f92772c07f1dca34342f285eb1e8a118467f4ee588ca3b92377cf5514fe30b43768c570372017c665866d0cca199c0cd8197005200ac06e81b51fce32cc3778f8f1a1a3b94228845f08563402772c07f1dc93e3e311862d1a4211ac2604d218cd219ac7e746ef999632cc03f8665018a10ac6808f8f05be32547d882190b220a542ef86ef0bd634827c7cccb196601fc7c78d0c9fcf3d5461681b900be1994333835d054a027c06282db084e343468080811f1f117c772cf8f1e891bb653f8ccb0cca199c0e2819b032e3e1401480dd033a2f74600807d0076022435486a70e8e1d1437a86ed1dca0a9416d82e91fcb34347c7c5f11a053b965ee807d19660a5410c8217192a31e41378ce6959b332c33286690cce0e141d381c50336065c7c280dd033a2f74600807d00763e4253fc6690cd62b344dc8a7f07460e9c1a481c51f0a0b347728a23062a3e3a566c385159a3b927f1c31506c929fe3338acd14fd2b1e18d8f611dca2b1c7f28acd94ee0dcc5674ac79fc60b8c68483890c56186c13c866b0b123f9c1398623131a2afc17f8acd0b5e16a45634fe785f60d4c18489b5135616d44db4fe39fc63f9617d89b89fc72b3c7728ce706e629da18dc31b1dc93f860fe83a686bb199c15182a1005203041be431b86360d741b2831914ed321e01c807086bb0d741b8861b0c5e18ac334866b14ee0dcc5678fe115ee288c7f1835317123f940e283a706122e1c2c48b73046616d46434fe586a223643178af714463d5430d86650c5619ac333819b01ba3f942c48b7304662fc46234fe5851a0e6c7c28bcd17ae0ab46394fe38cd20e940e28f8517b60ab463b4fe18cca186c31786230cd2199c1158f8f074a071432e819b032e2e2406e81f503fa0ce446c8b611fc2288a7c7c22b1f1d3f862658ebe8d8316c432a431b86c20d8c18d8319062a1b047b082a717563d546168fe317ba03247d18fdd035a300462b813f1eaa30b40648fa3035a315c0dc8fdd1802017c09786c70d961d1439f86bf0dce3f847a68041192a09c463c4fe3855a0aac63c827b1995)) (q (ReplayFast.packedGroup 6 0x18434c866705aa2ee422980b10d6e1d0c3728bb104ca084c10c82a517412ec634c8bbf0b322ec2653c069038e04ea64cc1c7018d31ee01683f098d3104c80b4c4385b617a261cc5f308e530ce2bd8b68982f01841304c098cd6199c7be82a0980f13742af4be58cd219ac2ff8d3717ca35042188aee97bb2f7453b85d714f52f763328a5314da103c51e47b59f4e0232384cbab04fe339a366c2f5018d1b2e17b80c68d8f034406346c59fda1782353c73f0d891a6634c8fd90cce1a9c1c186998d4e01743328667180e1a6466586ef1eaa066c01580d701ba1b1c680842b08520314228846908ce10b466c8ce31a0a01fc0e086cb01611b1e34c86ef0cca199c353819b01ba30040a08c071fbe0c6c04086c7192a3f9465985bd19c61b343da81c11a0a11ac7e746cd88b633fa363c0810d321bbc33286670d4e066c06e8c0102823dc40ce8fdf194e1a743a386a90d8e06e462b8d031f0a2f74218808a8d8f1a6437786650cce1a9c0cd80dd18020504653869b0e8a1b1c06b805d02611b2e02e86b30d6e1d143a187190d921ae480f8c388d7317c423846998d32199435386230cce18b47aa819b005610ac23384c08d330c6c35c86cb1fca3d547de86cb1fca199433386a7033603746038f550d3201743668c37181232dc01a814100fe1c2405884511a4a34a2366c6b90d96199433386a7033603747aa805d0102305c36680b0982f0c6c7f28c0d00ba1acc3a2869b182e16f46998bf6982f1acc3a2869b00ba34cc60b46cb8d323d5436581bf18651b3622f8f428d331ae418d86cd1fca3d547de869897eb0e1c0f346998cca199c353819b01ba035c7aa8699063601745fa808101621adc3a186c9181a310c2de8d2f182d310e02e8d2f17ed30366618c4297eb017465b8c37181201fc0a08f6e8d9b1ae47aa86cb187634546348c988d971ae433286670d4e066c06e80d70052188c7aa862d0d96408465a853c8d97199c06282a51f151ae660390231f9e408c7aa8d15180e408c7aa86a70cca199c0cd80dd1a420b6c06b805d0d9a322c60f8bf5193601fc0a081310d8e1b2c3a2873f0d361ae460680b08d9b408c60386690cd6405481186650d4e301c7aa86670336037469082db01ae01742c88f3b1f3601fc10c86e918f61cc435186cd181a30dc1a08132981b114c6064f3b97ee30841a081411ec9345635386650c4618b40df81bb1876306c29e8c9f8a9e12f2606cc9f187230340a08ca6980f0c6c353805d0cca199c7e68c070dde338c0cd8fdf0056037460081411a2a01fc2de8d01085611442338d0503823d3a68acc0719b20b3c6594cbb8d7202c2603cc070cca1a9c810853d0c4618b47aa8cb589ba12f2603cc0720423266062831b0d4e19943338ffd08ce34a40cd85bd00520a9465d4c07818a02fc7e686a70cca18ac3118667180e066c0148f3a980f401c64c8c3b180d3266062831b200a119c68a901a980f114406286a700ba19943338f55033600a406b80dd054a32d464c8c33180e01fc1a081411f113e2e228831b00ba3e2c03f80b10d6e1d0c3648fc50b7a326c61b8fc318113f1602e8c43182e3f0c6554f8b88a2031402e806b2032322c6108081068202c47c58fc4a00f188c7e68c69017e199433386a7033600a431580c51e7531a633380c50cca1a9c0cd8029054a037406b8f55063640842338c691f7b06fc6218c37198716f46104c6988a20c6c02e8c69198601fc05886b70e861b247de805d0b3a310c60b8fc386823f0a634c6230c5616b42288c691936401c61b4cc3998616746455007868229c27e6d0231f9a0b5480385e49f9b408c7e650078d4e0c2c803502388d64086311862d1eaa130280fcd2f181934ce01a8d32a03b3de434d4cd98d4e19943338cd91965406e35386650cce336465a50198d4e19943338cb719b333640cd4c3b837e070c7aa8c3a98d30174040869719f92a3e5478c68a02f0e1c6344fbd9f7a32aa80ac6090bbd34562de8d14a0271c2c38bc7470e2d404616780c6a01f0c14063500d81a60822805c0530145400e16983829f9f19a43358fce8e1b02c435986b70e8a1d0c34d870d20060fca804c6650855401e03482d1018d3496334866b08b23f3c692407380e63efc0f54c7b80ba31ea802c46b1a49400e00480709fff01440544fcf85be3f3a7fec46b1a6d3fd6069855e9fb70d047b24fd388d63f36315862305aa3f4a686c2cf1fe9338e6718d0c9f9300cc0464fb38d3e1bc2668c45b19a133f6229805d19f90fd602e83f49f3b02c435987450e3211c2644c05d19113dae06686089ea30b6c1524f4388a634da641c05d190534f602980a09a6705040374d2f828204c2695c05d028a04c2643c05d190d34761da84028d7b1af40584cf78a8a3b72676c69f0e39334602e8d328d331a64692845b1a5d32fe35980b09913001c0384c8381621acc3a2869b00e131ee2c88fb898df114c0584a8f8cca199c7ed8373151d31a63328ab4979f01745e74c638d3e1bda62ec19d03ce3dac36a4c4d80ba01ca5e7c03700d92f260a28f648f6b01747a7470980ba3d0a353c7b50d4e07140e881b70186030405d805d0cca2f246518c631fca051465f8cf700fe09bc64180371ea201b434d87450e122f3c695842b1a3a00b41d5826b0b220fda5e7c45b1a392f2635381c5039e06dc06180c100ba) (ReplayFast.packedGroup 6 0x10621f9c06307e50fee03183fa87f3018c1fc426580c20992131c06104c504ce02f81328263017c098412f80be04ba20bc081082d022e03e808a8e5311b421b437d8c720df20afc15f194d1c9e3a187388e471d0c39346dd8e861b72361c7430d851c563a28cbe8d171d1434547098e8a1c5237ec6fd0e791c1e37e87328e031bf439146f58dfa1c1a379c7310e811bbe398873a8dbf1cc436f46e98e7e1cba372c73f0e511b5e39f86d68d1f1d1c34746db8e8e1c0234ac7470db5006634a80188d271a4c00c468f8d1e0062345c68b003101b602e806c8dc301847a646c98a463c8232fc64b0cbd198e31c86628d6f18e477945898c76162219dc63f06750cf631f833c84d701a413544a78c7a129a288c6650a2104ee033813a8b0f18ec2c3458f8c76163a2c5c63b0b15163631d858c895b18f425644a98c7a12a2252c63d094912ae31e84aa867318fc19c433f8c7e0cfa19bc63f066d197631c865c8cc318e4330436f8cce0dba35ac6491e511ace31f8f048d5f01a475b46998d322efa354c15103d1196e03381c702be04ea036cfef00d913ce0e3806702ae3db2039c54700e50ae606580a30142082415c8206882b019c0e3815d027510462e882c686fb138c77e431b870e0b9a15cc6871d9509862e884468427072c2a78208816319cc1d1408f811e33bc058808f19cd02c605881c51ee206ac7c280811eaa023c18d866904260e8c35a8a8f0826103c1308fe51852017c0df82b904e22f3463b8bff17b601043da42b98426023c66342619eaa023c18d866904260e8c05881c51f0a19b43358b9b089a2ec2058c08f19ce084c0478cab01020c6c33483a3151e104c0588fe504e209846638c53037e017c1c38f571e8d09860408f551f022e42058cf55011e0c6c334821307462a3c2098cab0102199c15c8b9b1782105413080c1036e0df4663841118a63dec33383871e8e02c451586b705221d0c5fb86c90e111046336866b1fba11321becf5520023092130cf5506362f04645866d0c361994317862b0cd6199c7b8819b005203740da8339013e096c1ef8586811f084c7aa8699011e2ed46808cd5186e09dc13e805f193631f41a0821504be1ba439886af04c207147c28f7117be067403e82af007a0222130c213011e1a645da8277193609f463e82151a023d5461b805f0682097c37087450de6335418d86690cce0e9c62f838714560b9c14882a706ba32da047c31b1eaa186c317866b01022e3413b827d05720df40e28f85019e05c47b882cd033a06ac1ae833d04c2023c5e68411070a07f456680810cca06fc7a3845108ba104c29e8ca3068225e2208c61b0c4619a4107835909e6196a047c66b059a0ae40408665191e2fec5eb8c73195e3fec02082ad042a097c4bc86e9081e1cc4357808e84c30ae460f8c25187e30745e38be9179a085401d80890d561aa43a187470dba1b9437a823704c216bc174437d9eaa0ae404084150dde325462b8d0918f206e410a841106fa030406181d11a0a34647dc85910b2e17a46714411842a020418d80d701ba300402086b31f7209842088ba08d67166467f44158cd20e9c7aa82b9171a020418d8a8f082610542078b91037e2e7c06080b50d66312c1a08f591f251ace0df8f5505722e947ee8b95070e02c47a386b3054e1d141ae8fa30da206745cb4ba598122e941c38bcd1e8d2e965eb8c73195e0ab401e87b4973f3d5415c8b910cca199c0cd80d701ba2e7c6258c4717da0d0410a804104be2e8600c8f610dd12e7e3328667033603747b8819d037e3d5415c8b95070e02c47a386b3054e1d141ae86d1172f079c09f8bf105522fda5cac2b9191e2fec6398ffb042a3da43844b919eaa306c6128c1d03760e1c7a382a705520d746104b8d81020c6c7aa86990cd22eac5d28b950d6a017c0df83a7172e2e7c1c3835d054e31a47a346b5810207147b881ab033a3e147aa8699174a2e545c68b9100be06fc01d8ba101121aa43a386b518de2ee25d0c699054e0aac1ae8ba0973f02047aa8699174a2e545cb805f037e0e1c5cf8b9101b204fc5d481d1177611747b74ba98d323d545ca805f18ba3dc25cfc69917422e943358fdd171a0b2415589908e13036409f812e84271a64109827304ea2ea2362c02b07e1084e34c82130e12199433381c5033600a465880d31f0a0c6c7aa8b9f17361b1461d866d0cd6113460646c58c3619a47aa831b038a3e145cf862319561974315827b0cd616245cd82f506121b147f68cef0cda19ac2268bdd17c92e7e1cd827f173d32c63338fe698771994333819b01ae008c18d8f550cda19ac16a80c7089a11442358c3b176232dc61b807f0d212ec65d88a8e97372e6c6144cab8d322ea25cfca8f0d3219b43358b9f176a2e541a0840f089a290a109c6990e123d5418d8669042609fc1d28cab1a1a19b4335844d19652f065e08a8e9957084c13f8cb0991701246454c0d981a33ba645c66d0cca199c7724c0d951e30342078a430682322c2de8caa996319a41d28cef151e3d5415c831b0102104c6588c29037e2e6c6498f591e9932ce5478cef1783103c6148b9b14852ec62078a4297370d0464942b980be018460f421386363d5434c8665173e2ed45cb8b9500c202040dd834104262f0422f85bd17420d7415c8d0d054e2e6c5c6803d0f6a103c52b42138102))) (q (q (ReplayFast.packedGroup 6 0x1d423b9d0b50ee603dc3bc50b581ea03cc3d1485790ae021c42150b3910e16c444250b1810e06a2857c6670cf542b6343867aa15713b479850a98aca15f2853c60d0931429628f855aa14715fc3058654892718442498580a1430d4c841509f8ad6161a84ec5630af9426e190810d067942662eb85670b7d425e2e8809f059142561ea83e7005d1b1600e86c4a12713ac7c4509180a602a2847ce4b1caa16f472f508d81d60cb2845c247058942266378070a10f01ec14550858c8e159c30b4ee78d02138c773454988da1522841c6810cb9420617182b6a0ff080c1d4507d80f6060283dc3c5092d41e6292844ca0ef0c24304507589ca12ea839c0f7065541c607d832aa0df13a4252506d8c8a1952835c0f3065541a6189832aa0cf193425e50658a3613547aa50638bb21bcc53f50618aca15fa82fc4c51de541762639032a0b711dc26380f7093141661ab8ee686ab0d547734cc788b6331a82bc31906bd0d163228344a0ab18fc33d5053806601bc7f48730a0a31314761504f88da021c6e4435f85220d7a112c225044e18da826c1c31f0d412e10a82348577033415d80a4a093073c1b58192a08f034c822c1cb018d410e3218654a08316d42c1503f8b66195281ec0c5070140ee03384b8a073147c26a8cff88fe33fa81bc5650b0140d631885a8a06711dc24c5031886210bc6cb502f85ca0e22802c64b200940b665a83f2a057032c6ce502988aa32fc1fc5027806610c4045502580aa0492802c4df2009408e6768470a04311dc769501f8a7e11ba5e6c0431799406e073819a988f311c03750198d1e1a7280bc1c9018d40561c981c9016e0e027b7c05f1edd403e02c802ea00f085c1568292a00b19fc1865001842e0aa414a4ffd88c616541fd4ef7839e0dac77b4ffb86d63c5a21ec08708793fbe2e08371051a0dba7f6c2c11fd703340524fe78a4a027c0da4fe58406146c2af4fdf8ac615fa7eec34d06711ade1a986b69fb3043c19c4fcd848e0cda7e4c6810cf53f1628d867a9f87146c252412981ba064a091c129003a048a7dec3df0b0d3ee625286310b0d3ece2408f309f4f12042524fa389b23e227cfc67d0cf53e6e03e807f1f2b08cc15a4f938c2616027c8c5c70c113e2e18983289f13145424084a69a53020403e8d2909513e1603e807f1a5d095612a833c9f03027c2274f7d8d0a0c243004f7b87c63dd623f84a89ee3131432b4f6d87c612b27b4c24f067d3d9e26486569ecb1a1c2aa4f6381a615540e58ef89ec31a0c33d4f5980f6060a7abc6830abd3d5623f84a69e9b130c2aa43a58d0e07f41d24f478ada161a7a1c3c109493c461f18f109e7715bc0174f2989ca3c8603d84089e1f02046774f058c2a0d9277ec68506120ea277bc2d906fd3bce24c8eeb8c1a195a774c1e50a993b96305857c9d9704642554a8f8ade2a3a75bc4810a213506179900e83f713542aa41f183f607c40634d378986195a699c11b067934be17282b29a5703ec0d34d29878210ea692c24f066d34861a883a89a330b6c68ac21d053d3426040807d1a113436040807f1a01342623684389a0b01f4681c1e3034934062b285c499ff046c2534cef88ee140a673c2d906d63e5266cc0610e223e847af8f87001e305a22fc08108be1c5266ac0cb018d3346213842b076a3baa665cf970e15331e1d88cc387f632fe80e8070996f147c0da4cb5a03a01ba659cdd90b3a374a658c047014532be07184148a7314e42438510995707340718192994f142c7624ca3817202dc2f2455d89ea155e2ae86730aad04be0df8341025d326e24385130a66144264cc13b095e060a64ac0dd038a06ac0c94c8f807e10d40464c8b89ba155263ec1c9041d31e61cd80d31e7a06cc02782c1057e028c61285210c7a0e7a63bc5230cf531ce169830e98df3d8c60b4c69868203643708f67025d0e7e1cf867a98bf11fc2524c5d81b6056409d4c019802099262bc4570e29314e0198435189701bc7f4808a988f1a943808472987f075409d4c3b80ce326261bc03300dd30a61bb80c69813075c6044c25824204a406f83369843135c60fc47f1e6130762a3846e98370eb41f94c0d982e005c1fd45e788d6179a604c2e11ded30067cf83f897f73134676846e97ef151c6268fbf03d12fc621a808a97db16646eb4be98a8e07a2349cf070d250b0e161867a86c30c641b04be580120fca5efc7151ee92f76014825a97af042411e802e979b125408045e785c2179a580c1d716012f2615380a4978f00cc0384bc18442096a5dfc03700e12eee31f863906b12ee62cc87b51f552ed61d683fa9763036c09d4bab8052039419c825a86f30d6c1c2837897531a7c6264ba580de2e8634d8f530e712e7e7d98070973702243558b978d3e01c25cac3b9076e18da5c8c051058611140524b8d8be211642384b0185c20e02566c67d1dcd1bc611a86dd0de11d1e01e82af0e8d2a3e2b6802e94571b9c78381328573013c0d982b884c7098c3dacf9f07f501ce02e80728e8f01f47c8474580c23ee23a1c08119a11a36031868c8d77115c35d474180fa3faa39fc6391df91cf62928f0e8e77148c5804739837234aa399c1b917910fd622a83f48e6301f47e4472f8c723ba2038c05d00e101be02e806e84bf018412f408d80fa023214ac07f05290fde03183f6811301f404444198102) (ReplayFast.packedGroup 6 0x20b4062829f054200b4686c18d085120b62138425005a0634151480190021ecc2d3807d00fe1f8c216882d0042205c212482d8b4e01f403f87b30a021fd43f1842d105a205e2348db9102e35246da8c6f84fe180a40bc003102e01c2416c07d00fe171c33c8427084a143c016802b076a096c6db8dab080601ec6e0811f0af6363c25588f8902f004405690dc90031ecc28087f51e2a1dec40b82db1001205e78a87e3085a0a7c016842508d22006040807f0b561f6c415478f8b3a1a322d3c7b30a02169c3bd87e3085a205c3c78797105a19e433880cb0ab603343bd878f010201fc2e388011cee39d471185451a1a2022400c0b71e2a0a7c150821d1001317e3088502905b1dec3c787e3085a02940278047014e067400180ab010201f403f882d1cee35d46f681ad1c46052c03786a10dae07a42a28438905b10b4052801f1e2a0a7c167842d014a011c0288284902f1ecc28087e3085a205c05c80c91a3a109240bc7e3085a1fd47d28da901491fd63c7877b80fa01fc3bd479989ae317a2d3c5010f6601f403f85a70ef720b43bd85c71f2a205a2d3c7b30a021e643fa85a7010201fc03e8dbb0fc61e3c2168c6f019a3fb47d28da9808e100a637c07f010219c4303c6070baa170a2d3c7f50f6614043cc878f1e2a169c05b829f0542087418588018b8e19c4040807d100236b41b5880b8f12033c142480181920a122d3c7b30a021e3c78a87f50f32171c007808100fa20046d985a71016087412d829f1bae012c02c82db1a9e37446ec8c870b2e31ba2d3c07d01023c546d985fd059e375c6ec829f0b2e089c2d3882a9017074414280650c061f6623582db018d1e26040807d1b9a370c6d483a7070e1f643c448019e2a1f8c21680a5003e011c028829f059e0a123fac7b30fc610b4233850d084d1f6e2b385c48f331f8c3c7842d0f2f1e642e9808100fa01fc15a843b0b8a08ac1e085610b151e3e2e785cb0f1b343440d477b905a172c3cb45018f6645947cd85010fc619e4338807d1a12202c26e855f03b207f40d2877a8a033e6c29387e3010201f43c691611a1210ec280880b07820f1440084dd22b61fd23c6c7db1f36149c3f1808100fa3e148b18d090876140440583c1078a1e3c3c684d522b51f6e7cd87da8fb308cc3ec51658f663e6c3f191651a12202a8b2c6790ce2322a8b1c79722c3173c40b4f9b8fc63e6c686879d0b9e208a7cdc08100fe170c040807d00fe0acc2f884388fc71f8c2e687e88fc7208c7cd91610ba21f8a8b0cd0d0f2d1f8e68687e2a2bf16d432c515d89ae12928adc4811f85456627284b8a2af0e6c1064bc98c6616a22f1c46905b6178a346c0070d190bae38e85f11f0e11cc23881dd085a2f24175515588d6075c29e51538b6a16cc5b35151878a40da8a7c51b094d1d0601987408a1703a42854cb1819232c28a6c04901b60564090412983a204a28a5c637172a45262b9802ea28f131432951458d0a18128a1c3af085e105a78ac2231e290116022857b07954506233850d0a793f060718fc0a1fb147c34190fca27f19342d145e1843609aa2efc5df018a17826f7cdef1aaa09ec6f44edd8be63b7289ec435007e11541d68c1b0e163e8436d871d0792131c23750ad841242b4103513b8626185a3aec75d098a43543b451398b3a305a89bc525036944d60d680a28dc71b8c60b513381d64192898c50d032944be30f8619098136ce03e80811b6544b603384b9017e02ec7c4853ca06b40d425e46df8dbe08da895c1b922530364098504b838204c23a3c2af0e8e44a41c286ab0dba412c1938358a2530abc044512785ca0e3a7edc1bf1fb501b60dc806c974b03640a580351749449628b844ca247067c045512180fe0864347511f8a463d5288ec599223733641fd8011002e1d1288cc069222f19342d4473386821cca88ac64d0981444e157808ca223171c84f510f873a19ea886c21504bd442e1488eb8a213019c883c6310c4a1302367c6cf0e0e14c2882c6290981440e38a8f6f0d360014037510184321d1287fc233065d43f62e5867aa1f7183c1954ba197422f3a87cc70f1f423c1c7c3800d026143de2b58588a1eb18c431284bca1e718fc76a50f18c9a4362877c685215d16ae2d586250b4d43b62908f54a1d717447c04cc3817e009c66150e98762105a873c477092d43963cd87ad04662072871c0bb016604f41078fd6998717242124007802e001c66150e18b8e161a86fc51720a93f5e03380651fad437634d8f7907e5332e665808aa143192c85050db80ca101a86bcc6305d1435686b864b09c602fc05d806721aa14f286cc06708fe12f286bc06709c612e286ac4870979434e6be81471ab53f5e7158fd71aaa019c03290d1827e356a7ebc0671c5601946b14e2b9c5605140a58ddc9c5737840a08e02945728ac13247799fae01ba3b9c7730ef1384603380651c2235e40a28e2aa19f01a4866c56b0b510026350870f07e60024037468d8d1a305a865c5190369432610a8c16972f11bc5cb871ca18f02e405b85e8a18b10fc861c3b50845142e285819aa183032c0d680a0a17f12241de8636a17b015c1f884a1080d180e30186710c0d42ee0df8132a17307641c550b788d20ef421250b583e2429247cc8f9216a212407b892ca16b03cc07d88aa91f321bc47c80f513d91de63a5875b01f6)) (q (ReplayFast.packedGroup 6 0x1ffc26388b722b2460c09a8489005e0f843ce49d586ca16344ea8299051a458c6d691ab1b7245028d8c6830aa946be25b8e778c6244fa6dcc40b1cee102c2928d011b722d5c8b581f7119a2b1e07b8ac6a28314943338f9f081645028d5c29922c60a342058a9e9b5b0d942c68dad16594696075832a9b5b46944fd8dad235546b67618a76a35714943338f9f171146a617f82cca34f16d483641ed83da031a8d2c46908560ed43ce49d593aa468e1ef879ca2c71e741ec9163233f02fc215516387b20fb44fec189005d2756146840b13aa36da4fdc6830bfd2756205828d19de27f468089fa8b1b0d942c6828d0816275462f9162a30b193425b45ad8c9a16b28b1c28d0816458c54fcd01167d27562c68a9f13a9137e26f91698c9612da8b3c0fb0dd9317e62f85c493ab0d942c689d522c7089c15280c5085644861de9120844f089c10e858893ab0a342058db713aa33bc4fe4ecd854a00b4215458da2d23b34146840b0b1a2cc4596919d22c53e16245802e92bf138425b458d9f0a0a5c8b491851d9a467c146840b0b1a257c8b385c30b8a175c309919d20e225528b3d16723422dfa8b3c643207d257e4af80fb20d229ea2c6c28d0816459c2e289610ac2184430980fb0b19459e8b38958a34315ac89f4f85881645a47668a23144e3e148cec3df213d46560e680e30329462e49f84c522db3b0c489458d865a126c11583c10b19459e07d9194a2430ed42c3503393e23da62628f2d9d862732766d18506ca0a342058f691d9a1a1c796915b1cee44848ce4f2d9ed2288c596918b078213742ab84011df612e2766c28d1ed214743338ecd0cf618648b390331cee18648ce80fb22da3cb28cfc4690bc940ce596895b1d9a03ec5a484771fdb45b424c4f69a2ce40cc73b8fed1ed24676680894c9ed303ec7b49140a0672cb45b0895b01f62e2426290331691466e68085c51296182c7b851998b6a19543228a4ca32f43ec32a5195a0d229d28c4d05111e546161b29185017e106c1be918923270f7c76751918ad646028c4c67305320a348c4844f013a00bc2459182a31f078c0d4518988160f048c7915b1cee34044a69189167d463e5118b2d0782462a8c6c5630b5e15f28c5cb4912b6462607d84770935461e23b913aa30b0d9421583bb2307192c27184b6a30319242d1517f92ae03ec594517d81f603dc429517b877600ac3259179827613028b4d17322d1181617f8604a2ef00bc1929175891618da8b9c46905fe180a8b8cb11127a45be8918a5ca2db130c25b516985fe45a27cfc6391f3d45a61b2842b06da0ef41dd866722d145ae341855aa2d3182433786370c0619346215167a2b6288a8b2c685228b0c0c304501188d245121b2d01106c9450e262849ca023063420e841f0316061c04f9143059a459417e9010a2cb009405e82a4a287087412491429f9318e47e451638b8645862eb8b26a2b7340450b515785f60b328a1c2a5017a00ba8a0cd0116f144b6761890ca24703ec834511381f612626ddcb7916ae36e68288a6a9b5b2d843c0d05114ed0d96146840b0f020d9454f8db9224236b254fc28d153d0d96205828d06ca288a3c0d1130532064420e8517083e102c6dd828d0f0120ce1ef84028f0320cc3c087fb224303ec2e286130655444e14c81910a2e107420f87b11b7736ec017809721d70f842274a9f9fc62a7a1b2c5c50c260d944ec504d87da113a7f6cd0116ad3e6e07d832e9f0b426450f4f69898a3cb671184989da3190c32b4ecf8496163a73bcd01163d39d612585889c4718442e24ded83c222526ecc2db0c05375e07d849c9bab078c0d14dd380f605ea6e8c0dd024d37360e2820c9b870bfc3044dbb852e063c0634db99fc62a2a6dbc9ed1a0227c26dac4991b6718541954dad9fc6246a4eac5c50c2615941b289d49b5719144e94da99d86274a6bac4c5098e21da64cc1d519312f5e1268bd69757036c5d54d4f8b62410a68ec061209931a60df8c6899b3034c8ab403d807a444a661c061224132ce3418608994f17243044bed8a3641ba416c4532285205e0e891409017074489847f5a0ca44b23f1c03b22451e7629290ea8f2f16bc7ef435589ce0d523c6c3491ed106663328667033200ac0cb80c30856073c04747898cce02f405d80270cca02fc2158383011d1dee18e836e8a170744285472f8cfe1cba303c1d1194d169e16b8ece8a03172c2e485010172029c052818d004210a2280c5cb0b92109c212818d004202a2056c05104b502ae28087b30fc610b43bd80ab0f2e173c3c640ab8b4e01f4040860700fe36ec3d985cb0b8e02ac062829f043a36b441182330f3902ae2d38607015601f42d3807f0102181c6dd85cb1e2a171c3d98671016e0a7c150821d06d636b4185880a815701f40408dd51ba601f403f80811b76172c78a8db30b8e1ecc00880ad01561e246d6821d053e096c16d804b1966353c66c83f48f1336cc040807d0fea353c0328789196616ac41547898b8e172c03e808100fe36ec33885fd1da20b6c1b580c7038a1e223fac0ad010201f45f6868c8c0f1ecc280877b0fc610b43fa86070f2d20061da84aa8c0f1ecc3f1842d0c0e02e421283b51e59181e3d985010fea169c3f1842d00fa01fc400882d102e1ecc3f1842d0a022004661877b0ce2109c0c380c705ee020403f8606905b) (q (ReplayFast.packedGroup 6 0x43bc4f089610fb61a0c4aa87f31285248e20e818d035224042058923154a102c8b28928954b102c47588ef91de19f43784923831a248c55251b984663e2a491c92322cb170c4a64923924608cc87f8dc31587125481b4aa5831a23ac6e184c50de21a0c47445c3878a340421d82ad22a106a620e81a90b862b0c890842508d227845528afd236a26da552c4691efa45943ed8683236a2a928dbc7db23321a0c5b051658fb6466434189a4958710740d485c308162b0a840c67d06f92b0e07d896f1586021c834843b078a2992571c0fb21fe2dca561d0ff15d925be07d90691301170e205896f13c64484212846913c2420451041a9883a170c0d49121084a11a44f08ac3160a46d44df4ac3958646d457150efa1ee16ac136860295c71f6c341916495871f6c3419199135106a62e1841d03522b0c07d91b523552b0e07d898f08161bc44d7498f8d061a1433e89a71baa263a0d4c0fb081641a40d4867321de43fc53541a988162b0c2058ae3035146d60438d2a835303ec8d58087087606a41e281d90ab646ce8cc8b56a35743fc5794ae38d0634ac04380fb23320cbc1198ae2a2cb46645744ac381f62b0a877c6f112f92b0e4d78997078a1bc434191431351170e20e85c322421094561846922ca18ec87787db22b61a0c4f2897113b6282c8cdc0871a052b0e890842508d22b0c840d16521012b0e890842508d22b0c8b2c6730bfd420631d8667081619ec3419165010e10ec1e085870b1e42dc11590810c0545964ef84c5200f3b0c4e14ac38c76199c33d868312d6131476189628b87102c2e18673142e1bc67ae85d50bfd170e2e1841d0cce102c3788f5d0baa279c1e2843b010e25c44f0c67d0bfd1bc67cf8a14810b021468045c3883a0d6c20585c3142e279c042c3c5087645440438085042e1bc480345c3958634042e189e112da280c2ea80870d0646ac159515b8cfa1f6a561d1991586278e4b78a1113c60f1481ec08708752b0e8cc915a8a130144051441d8cce10742848f9e8a0f0c4c8cd441d831a107449b841d0a0e45944fb8ab115861a0c289903d0c420dbc1b8838b03b2156a8d5c2e30c012b0e5618311065208ac16382e3071e078c58a4ac395862c528b1c2ff058d39d67b48a208fe71314768441d883a063428391651cea1fcc81e8621031e3b2a3f9c50722ca11043f94e75816e03141798425059200840514b518456163a220c2ff08812b0e0f1836f06e2340c1c6808305c60b223f9c507083a06342058ac30fe62d4449e8ae5140e36de1e291048fe736dc5aa87f315cd36de73a893911ee370c2618d4f1b6e24ea73ace7501f60cbc11582cb010634aa73aca030fe6277a561c18d15862e242628e751b8623ea73ac4c523323cb2561c507083a06342058e751586252c3f989269587458c56187f3154d458e8b180fb1ba9458e50a89e50fe70f1421d87f3206d39d6262818d0fe246646e1c6570c1a196475f84970af625323f9c22b01060b2a3f8c4c51b511f6e23485fe8a0f107414c85071b860a340c891630fb61fcc8cf47db88161f6c3f8919e9b8739d46e1519981f6417a73ac5071cea288c0c6919912b5467e84a85870b1e0ef412b802ea33708ac19451998d0a18ec81e8acf01f637545b04aa581f62a946ea8ae4a3070a2c8c0ccb10599458e2b585890b0e095c1da8f01084940f63418513215d39d6283828d081617142b08e749f93130c6dbc487230928666a78a188a0f0a3420584870a0e36dc6808b2c9b6f2c643ed8b170b8a170c32685610c16175425b91810986195c58e4507890e141c146841d031a102c6db8d011f92130c25b86190c9614248578683207a0f1488289592283131449e510581f636ce6d9849aa07b2bf42628ae49f93460c7e45011878a12727e4cd011f920f1424e80fb12b53f2657e8ecd124936de2438507051a06342058fc9098612dc30c864b0c9a142485786831b6e2dc42628b509b6f36dc3ed80fb16d6417c5a74fc9a3063f245b88ecd128d3f262e28611092e12641e080fb11f236dc7c0c4e107fd3b3607d8ef29b6f466c49c45078cce36dc7cf8507230536de6db86830a26322a6dbc40b051a3b346db915b1ed33da45034ecd942a3404510450f87fe0134203444184960b1a181c41d06060d940e780c308560eec1b78629039a1302181c365083a0c0c0ca802b064a10ac81e836e8607199c3428303058e0b248088441058610ac310802b06de073c0ca441d86ca063c8b2841d017a143c765c38106dd143e033850f220910761b2841d031e064420f8d41058e0b2404e823b005d37b63fe8f0f100d36e623486049b5b13cc25c4a2d8dda0cac1898a2c9677078c0ef88ba900300bc08f8800966b37b448e4b2981860e021f5c52107d63b2a584c4a5095613c454fc0dd023d124e061813a86cb0d942498a9f033600a401582a5018a10aa54fc0c101863b324eac0eb0dd9163601580210249124e2c6836513aa2c24249828d0816317c54f449389262cd459491a316312ca68cc8b28958f2b1c46c4b35881633bc5a44493a346124a584c29922c522de013919e89270a643338493116e2cb2559c6390cfe19ea45bc40b19dd1ffe244802e892714945848b3b168e18e47e4867b156619fc59a87ff0a4a124c1e08f808927027c24e849701d6124c7f3822b03b20b34171838e8fff) (ReplayFast.packedGroup 6 0x171c2e483650aaa130c20585010aaa130c3ed830308ee34841198ebf128d348683d89968fb733bc59f450193ce285c50084f9878a439a1b2c08503521724214842708d20d9401083b50056030c05c85010cf225940ca83ff09f2083c09281b486cb02140d485c90b8e348404281a90b96171c2e4840b1b7633bc181c9a30b862b820d4c08506ca0c0c0d4867d0c72256c30287da9dab45ec27384b6958f2d245118b8912b642940fb8ac696332c6432b4db79f260ca24f1ca2313722e244f18b609a432dcc5a48b8916c22bfc23b84c520f50d9618181a9010a0d94378d12122b610aa1b2c67d0c72102c1b286050de22532302c6671da90d9633e87da86070c0c1b280850c0a14748b58d2108d227ea690c42b19a20084860460586ca1a0c04287da86070d9434180851a4218142348cd1013e0c0a690c6831b72109a1b2c08506ca44842158469085243bc2058b5119de2d325a8cad91633130c1ef83fe95b3195c552c6430c8a29c23edc7db084d0d961b28085081646f46778aa4955b08cc7c58a7c954b2cdc5a68b3f1346278e26289ab84663afa4a3cb79137e170c5824365810a0d948b9842686cb0c0c1b2894692df03dc779494785fe425a0d4c0850352251c890842b08d2278451191b71711251e0d48947144603ec5b990ff1371251e0ce8085116e0c0c214802d0056467c042819d060606a45a48b7314462bfc23b80fb078a126a494c4c514b123be14f836e835306a404288ef12524484215915b124703ec491492991de06a407d8085125247044a3496d846641824a3cb79167e456c23b842b0776192c7f6492981f619f4491d06914f923be0ce8923060606a407d80851e9a23bc234842b004244848d9851d19a245ac485c0cb014123be04281a901f6248c0ce83031e9a24a4890842b0fb619cc48584c311dd24c62618406925317fc34191b2924702140ce88fb884e10a401580c30329239607a8878909b186430e85a2835302140d4840b109a285c7ae85d50bfe19f4514484da24210ac8ad8a2886b714742aa41a988160d6c7ae85d50351107631486330b4506a60d485fe86b7021450b912108561f6c0d4c6832375021604281a90b92171c2e586790ce206341ad841d15b224c44ce8087163208cc15b82e3034a069c0ec884d22d62c446818d21155910761ad81a9031a021447285c7125a172c4738233083923b62ea860291cb0d6c04281a90b92171c2058b1f11ca08cc56d8087154923962e589a086b727dc042c1a90b92171c2e5840b031a02141ad894711f623b4491892486b717242e385cb06b6278c07d90ff12dd0d6e5768a11236a26aa042c40b06b623942e181a90b8e06344a688e5010a46d41ad48eb8dde1c42472c1a9031a23942e4892891cb02141ad81a90b92171c47246158c2a0cb2472c0fb23550d6e0d485cb031a23c41ad88e51b6e0212472c1a90b9617240c6808511ca03ec834897486b706a42e5818d010a171c47580fb228102160d4840b06b602124b2c3090c050d6e4b285c306b525962e489e686b7171c50b4085831a06a42e5840b06b6171c2e488e112da02144b248338616182235ac4c5140906a635a81a9031a24da20ecf8b121106a60d48b51083a20ca79dcec314990fb62c7858907da3cea5a8c6b516a21a0c2058b2d0de22c7a5a8c40b0d6a2d427bec2331f1629327b4c309074539d63428f689b870f047904b51965a2c7c58a8f5d0baa3df43018ab105c6078c1c749cd9fe618224bdcff90c111ad635a841d035220ce28b818d10651cfe273873e922b130c39f490b8932127430a83c116a20cb2419c3df089e3f2c41948ef87be113c7e5840891d3030410346b591d225ec0d48517083a23bc73a818d11f623b44ac82330cfa1ad41e08ca7089e0b8c47bc083056d23be474897b083a27340c6840b120223bc11986f10cfa3e2c48a48e992f606a428b88f711d2242c3418555031a130c6e14f698612329a485c18d127a13146e148e991ee25ec0d48517083a102c47486830aaa130c0c686f1225923a64e6818d1b86131447491b9121527360c6894c91ef25ec0d4851711ee1a0c2aa84c3031a263e76188f291ef06348c488f692f706a420e89cd12f6263c07d85171cea43fc3338f9f136d39d63338f9f16e1263e28b80fb1de6130c8d8919922dd25ee20e81a9139a102c4bd8e751eba17542ff80fb0a2e263c1198d2b206e020c1e0844e9ceb03ec8348a6a92f710740d489cd081625ec378851701f639d48d94f4d865e0cac30a860f093615ec32a4e759e9a3bca4bdc0fb0d0646cc83490ff233225ea4e6c517237e273451086390cfa42ba4e6c5170c9e39d44e68ec31e9a3da273ac6831ce9470e0ec838ea37f46fc50b91c188161bc28dfc6830cfa46f2365c30b0d9546f651491bb8fe22832360c6470d814596248832aa28341a44be41a9831a06a449b81a9165a06a420e91412242109456d89a1010e11a47be87db15621a0c6818b14a28306a420e840b13ee2b6c4d08b1f1f93021c1198aa59eba0adc2ea82e30c051fce13a84028353063420e81a912021fcc49288ed1246251c890842508d243bc4f0894f12b2190c23489e112b21f6c34191410cad248e11983c51246256435ac5810c22158c24b894f09861ad2491c5830b6216044a786111f92125a3f9c18d0352248c890842508d2))))) (q (q (q (ReplayFast.packedGroup 6 0xf360f2838e84632afc2bb87ef0fd626645888ad5081e291c1898329046208b4763861108f611f42e2868b055a1bfc1e6843a886f103c21b843b0a820ab471184fca2bb33bc4f3840f1445456e6778b05081e2e228a5c4771d8d448632b860d092d433e128858ea09b15bc2b689fc9f270f648678f9313f93ef62e68fc91e023ef27e4c5250b9a026c826432d902e0cb2780c189030a06342b7856d1e023f244fe5115817a0e02860c06500d20a22113c2271a190a6e584836e84530094114829b018d343668689fc87db08fc1f64085810a111a3d2c7a513f942ae76189c4a14b159c2eb85c0a0a316a42d182690bc93f2629e91089e8701942014d0d817a0a7a4efc9f913be3b1c5034abf87c62afa584c323064a00ba249c42709261302576c2cf053d2b961da8424958f18ec33383230ade18da55fc47f0a464572539c1f9074d269626184ac92b33b0c53045f58a4611fc7a143eb8b6617d2196c32d07d606a42058959166242644d28b2692b306a419683eb08162cc45999099164e15ac3268a510c8a25645634a198b9a4672508c63b0b9a18121f5cfc9065a28440c685230352102c50c909907d6109c21480c300560eec1da84ab01d6044409d9069222a29c250cca7b17163b6478f88dc94233f242918b6514c2191418986570656130c0758f6c934b15ac324919112b316a423482df0bc924f65b983c515fd0cb619689b91baa2dca26fcabf13490cb650884df07820cb40d4840b143224f48608958927b269449e903d15c928661ef84de9423137c1da83df1a1926d6043918e932708ac2c54959a2fe41a4539443988da021c21c489785ca17e226fc4df065a45c43788896924b190c3228a6c914708ac3c0c56b0b15137e0c681a90f02228c213842901862e2432584de912f225c5c448a38c76199c2e685250cf6228c3408b8891471a2444bc4e307fd1e061968b610de31e0459643e98cce00bc191914a865b28640c68515090218f40d4840b13260fa4378889707820f742e988a3136a1ca41968afc914724943948956865b0cb434090ae912f286428a8481094a12ac07583e9132613644db90ff16e11bc64c98a19031a1454240840b16be42ac89043e987c628640c685150902264c1f4840b095612940758c210de2068c0f088a31422225c4db48a395fa13c445146f189b225621f4c5150902102c5af91210b9a0fa43788b08932706a450c818d0a2a120420590a516c241441e083dd136a1ca45768801132526d657d89b51422255a852c3e3214943063948afea14b286428a848120a1286650c847f22b541061da84289f9311fc7e44a19943242942138429018600ac1dd90510a4606527d1c64514ed28661da83dd08510fae2e683e908fe161c29083e90956173445b856f077a10ac06e80c307d606524cec4c31ef9200611990408a0308ac15b41a990023e8c50c899d08520ed404281a9144213b41ff41a99f46200450c899d085206a421383bd08d2193c89f85009f4728644ce8801010a43047d1515b9f922e227d1c42708520eec1da8b8922b619e47a1c4ed094937561198f8b14ed2afe1198f8b14b926362e48f9e912f13c4430432d9baa14542408abf112e2634119832c912f03ac0798f8909e2225a196c1a3065a078430988970b0213c47a14dd59baa03ac7d1512195ca24f450889a48de31bc42c74a758c9a452a47dd1b914e92006890808511f6200421483bb1f91200645b867d0c7a1724290860522b610ac016802b00420eec1da880109e21292890c08509023f2447d50fb846640da7e4c4d922d123ee87d8a29143243ec4ce8429076a0ef41dd842708d202142058fc911f6148c255912122de0a3489f8d010b8a159c5b5516f8b960bfc0d782c891f728644ce88fa9f9328644ce90fb010a3f2421483bb0a4606a45bc856522de26fc4f0c23313c13f2650c899d21f610a40d4840b16f22c144df8fc912c145be1898a7ca28307942a551218b96161a87dd0c114322674214840b0352285c4e986450d823d7450f85d5158d0fae29083eb005e0ed422781af0955430650c899d010a23ec21483b50776148c82850a58a4211fc828c4a50956130c7fcc0eb1ef9278619689e10b013fce07590689fdb15bc7c9c23f0b113df687d865695532aa404389909e9b190c69b4ed58c862be26ddc56f048616226dcc4ab078240da690c64d0c6d286604284810a2a06340c884d714312c663208656943312947c480571e36047a508c0870876069c4f0c3c101d612aa4cecc21010925962348602928f41a476180eb0986129a378c5150902016402a84aa86073df44ce41a98b8e4482042c1a9165a02144a383030b921bc418189470352102c4b285d51eba2c7a4b2c5c913c10c0e0428965010a109c0628947018610a41c0802d06060a7c1b7862909bd0c0e33e830292cb109c2348964928f02140d4894714222ccc2e381a9010a4484215846921de2c9c3218b189423171c8908428928f06a4042894716662c2c2058a1114323d72571c6030b5609d42034a198baa2864563c64d0cae130c8d74a198c1a140a508cd4f164d251e0d48b1e8fb70b8c8e145019422286451044df87763b521b2d05113910c0e2e58db8835302140d485c908520eec1b284df035219c404283650b96171c1818a2313722b8c5634303810a06a433886790b96) (ReplayFast.packedGroup 6 0x634172877b051a0c740ce883b107e2d342e18c5f08263c942958bdd067a08ac15a9037007e3ea25eec0eb021e417446f42e5831a0dc40c2838105c20b4c5698b4d0b862c14172860317152e1e1188b32968f08cc561d0ff15863afa5a1cfb108dd23de2628ebf21ce15ec32c438d9d8625e2172c2e511ee0e3259bc9ab215523de172847703b223da47dc8fb144123de59b88f70bf615147924b378a863c9247bc499092e03ac2bd88f7226d2bfe32b860b0afd1fb61e287ec95c341842fb82a910612b7e76189c6956b40dc24a832e94e70c2c3014a1184fa0cf24c6cb4722a22b7a492c5c90c09225e2368ee8900b29cc0634231900a08c40ee8b56900b08c44d48925046220145308f8b141920161198a0c8beb46e45234231a14208c226cc4d91ea90e3e02a8bdc869f14944c6423183ba06341c7834f158a2cfc5798b73046242045bb423184623c7c8a58b1e869f17d40c69081069d170e20785c28fdb12748a880eb04560cf22fac38f124a1fb440289971372103c39483c1078a17d44d04805900a207e6ea8a22900b20141198f8b206e0f0452191510bea22da402c9e7081e1ca42e183c10bea27da3f6c18d124a268c364ca0104663e2c52b452988da15321c7c1dd0cce14944c686c916ee1b240ee842d031a1fb45628b3f1e3e2dcc4d78b1f1e4a11dc1728823103e14ac2948805071e150c79f84991f2e1f8c67785bd1a5d201617288970a8a0e3a3f6c6c903ba2b14118c9af04622332364c6670a4a26340c68805069f2d2c4de834f144e08cc7c58a7a869f0c741a786c911ba1fb459849f989c619824f4c0f7065d249632584e3069a1982402c64b13d22012273c4e70c96249245bc9f704663e2c5284805916e06344fc8805142221944b98c2120b62682508c805116e08c443c89ff84663e2c4474805831a22dc4fc831d0d92201443286c91342131c0f284e3069a0ce40d58e30900b0c7489381e5116a11dc7928543100927e64d18231117122de32588b713d3139c492c3570cc122de0c68ab5113622dc4ee8c2120b62ac245bc89b063a1b2455887ed8fda4172439c3c10b0120c62b285c0900b12643f6c0eb1fb91f9e11983288f773c7c43946f181ee41a22c9c23322a114061e290a888770f0487043ed809e04920eec18d03b90f3676187be84630b941e641dd83ba193c11883ed0a4a0f7c2e6883108760fb655f87ed03ba193c11883ed0a4a0f7c2e6883107da10ee50881dd0c9e08c418e8f330d110fb60ee8abf0de22afc0ee864f04620fb428088050fce452c3fd43ed957e07741f68b0b098a1eea1f6cabf03ba193c118831d044e10ec56d87fb1662103c82683ed0e5110ee18e8f33098a164c21d86479d86290a21dc40f08da191c21d831d0cbb0d2c7ec443b898a426421d865d1dd2219232ec8971dd2175489f88d288770c74113863b0cce1f7c565864d0c6e16a4244843a8b27452c58141dd8cba2d340ee8593140119767de865c9063111c45b85008cbb2afc32e915b166519760ee8abf0cba164c4fb465d83ba164c8ae4647863a089c78045b9898e45022c9c31d0b25140618e8227209a171c87085010b11109e23384268b270d34692450183123fc21f6c3c106ab093c2c5432d88160f042234259805e343405e83810ef5089e08b8259067907761938925214206341968925157e07741aa82270ad619241f6850114ae2c2c1898f8b065608ac07b8589117219c41ab865c8a0315ac2c985b9081e1ca41e08501213d16e65218f8b045614042c4459393d22cc2113c35503ba0cb455f822713fe164c23b85b922962be22dcc647062616e2323d0850b7329ec4fc8a428b272b845a58b4313462ad423685d7112d089e2e68fc9030a0f7c7a38587044e18cc826911506dd077619689250c9e2afc2bb90810b2616441f68b2d159e26e44188b8715fe2d24172846d0bf617e41c785b903ba1cd422f8cee87db2494324856b0b9a3f241f64593a1022afc7de8b2d159e26e45c38aff16fe2d2453b82e508da191c23b85fb0bf2164c89d49ff95b62c2c5938b3113f3103c84c49e99606452c5a548bf8bae1a0617285f687b30f9c2c54355a1022492196c925157e0634196868114220f643408b1114ba0c4c1aa9073117d0cb60c68abf065a1fb65b083d987b22c52280c67106f90f66574914b166d0cb649286670b9a14947cf832d16c606347e48525157a20444d483d9166d0fb67c9909e87b311dc82682e50a06102c2e6844d0b12020c280432d865a2afc3f68fc90a4a17340c4844707b20fb44fe49df8ce20ea2492c18d04611ede2338424846308c43db89ff13f22afc4f484c521551ede11887b714511fc676189ce8f6f3ef41188abf0f6e1fc44fb47b7957e27ac23b89de84633ef411887b71699228e8b290849103099c2d447b7a2b62afc599423184622cdc3db84c51dd63b0c24b8499078203dc44086570c82190c529856b09ca162c2d4827108091eee7618a568f6f2afc585468b899225ba118cfbd0462388c26284771d86439c1e0849901e203f434584c508ee3b1c32b8ebf11462492345c57712ea1edc3dd84c519de0ebc1e586ff0d1608b475f4e2396c2452c5744dc38b8e43da23ec5c70b1d08c623e8231157e2cb44d08a5106263b0c26184cb116a0ca46e184368c230d440c1447d957e2b6a21dc26713f9)) (q (ReplayFast.packedGroup 6 0x23dc26f85571666149c0c68f25169923de18e81ab0672217619e827d080d13f625e8c3f096d021647b808503ba13f428f88fb20c913f642e808511ee13f40ee851f1ff23d524b4c64514f524f62d885b51435191e28f83dd1e6212b4241893d0ce2113c22381b312d113f642e864709f925a677f8556927b147c2af855503663bfc22448fb83563d5a42ec64711f623dc04281dd0a3e11fc25283c110ba28a4774903691f7077428f867f11ee021483281ab0abd23de04284d503b9220605b80b50701217647d89b68fdb07dc2af4647810a13fe81c81dc89f307f4172438d954a194a172c3491df902161728085063a0e34188885d1e590e3627c8085063a188417281dd09fe1a0c492818d0c8e3afc119838d21ce3b0c1e289748c8f401c1e2864721ce25a2323c5c3166d13fe042831d05ca13f44d58ec322be260a27cc085063a0b945038880810b13fc17280851e7623dc0ee86830c7e24940c68b49127a439a042c4ff05ca27c40c687ed071a13e44cb81dd0c8e06341c6851f08ee021487347ed93e207743f690e707821e423f6c2e509fe27c40c68b370c8f0774341863f124a1fb432349f193e20b92503c9ab13ed27c67618a50937b0b4c1c044ff85ca13fc4f889bd1356289a4f8d15f05c923de51189ab137113fe172818d09fe23dc8af89f115f613e45a249f193e213e458149f18fda2b7227fc4ff11ed25e65ee833689ff457c0ee84ff1695256624490bf077d23de8af8b3091033b0c4bb483b89ea3d5a417c671088d17d64b689f6892f13747ab42e5892e17d4417818d05c920be2fa8b32892f17d424b47e7937608cc51247a58d0e07f428f8c0689ff439c1e084dd08ee147c27f8cef0a4e102c2ab81ad0891125e0c6849716651e4626e83fe8ecb0f041ff449783ba147c5a68477092e0f04677840b088e112433881ad180d17d680281dc89bf07741a6872e85cb2d3427c8b04856b148c253423188fe251a0eec2b503ba2d5c11886290c6a17d429182e509863d5425290d902320f4c58442598ace1702118c25903ba17d42918231056a11fc78f82e5099622144a3886e85cb077415a832d0461096612c82e50be9096611882b503ba096431a831d09be148c78f876484b308c415a81dd0bea148c23f8f1f04b21d9650b832d128e132c44242598bea046c19e847f0a4612ac0c28f55098618f40c482310cce096458c8b948beb08c415a81dd09bf0cb42628b1e8927132c455432d9d8629aa118c1dd056a08c45bc42b589260cb418e82b509be281a15ac493065a0c941918635056a148c2fa84c3094e129408c83c10eca43ec3c888f68ecb0ad419686350a4617d426184a702321294249831d06460f4c3d245f58bea0ad4291832d062222022fac32d063a124c56f8978856b1d9415a84930bea124c4d445f590c217d23b2c493065a0c7450642b5856a2564249c32d064a0c8c31a82310fce124c291883b0986129c2528111023220bc26583d30eca2c22417c82f11ed20ee19687e7107627c4188885d865208cc42e49f190761f9c11889b70926148c196863510e520ee3f3832d063a08c47968a2089271f9c196831d056a124c2628303860627c2249c7e7235a0ad2213c42709251f9e4bc832d0c6a1f9c2918f1f156a21cc41d84cb10c92ad618e8325064618a431a8da90a46130c86c84a7094a046447bc3d3005d1f9e0c68979156a1f9c4d188f713411f9e55a832d06221f9a55ac32d063a25e455a84c513ed2ad65c389f693c307d429549819d861e7a4bcc979056a0cb41888635046226fc291856513c125e6196831d046228a2440c4d7234a3d52434c64d0c6e1eee2b89148886f17241ee8446865b10dc19687ba90c308cc55a47bb935246e453045738ae6220221bc7bb065a10dc5068523098633fa21bc7bb086e0cb458a8a0d0992197446247bb886e0cb44ac42e582360b9221bc32d0462282c1968231056a2d7c08d833d0456148c686432d90d23c043dd84cb086e0cb443091b91e3e2222434cf010f76132c21b832d0a4621a478f886490d3130c119832f206e03ac6ea48619e3e218242ecec313011eee1968523086e3c047fc8c5e886f3c046dc89790996131442e84370f7640ca42ec9671e3e215221bc5651e0225e426584c310ba36e419685231e3e11fc2528c21078221a421b858092f33c046dc8da890d71a147b4485d9e020cb44358f1f031a3ccc4bc8ed910b93cce23f852310e521ae1968f011b723c7c0c6896910d6132c59b4873846621ca780c2b50a4608c46dc8a2908fe21cc774c233137d388e293854a90e70cbc19480eb0c2621cc2554dd5878212b26dccdb90659096611e824d04b136e608d8d258a46317a686c47f1b71317e26b8f5497bb08f4126802e968f15c42d449e383560ce2042c3c1010920ee7618986865b0ad4118818d1076131419689e3168e11dc47b90e709f20f044f38525010a13f68af8a26810b172404284470a4e102c27e4b4793462d1c5004b879b523b0c5a38986865b20ec26291ad098a19642da87ed1d86295c5218a7b21ce33bc29285c906592ab61c088b785c20b742d5483b934222dc5288ed90cba22d215ac23103ba0ad45bc452b86a23bf215ac231137e08c415a8413955a28a215ac23116ca2e1c15a818d04622d3418e8bdd05cb0d2419c42b5846226fc1188b871712) (ReplayFast.packedGroup 6 0x25727b1c6770cde19d47b151a59bf217fa7b1ccb31ec63d5a8cfc6190cde19d430f80b9233b3be425b51918c7218fc46880f71439463e72e8e1706823a228c4c34910d531de31e8c76a30f08cc851517f849645ee2e78588a2eb033c1044df988d637e28b9c5c70bfd45c6141828500f60d628b7c5f305d932ee02e8cbaa2d300b4012801f05352f3e6318bce928b16d44a251658a26147c0ca502d8a4640b2774c0471dd12c0e58183b5011d457e832851b09aa457602b84a49e5b173c796515b8b9a163a8a4c523095539fe73f85991c9d098e2cc8262a27719342b98b47005d1e3e231878ea27306ec35e512b8a4212b288ac33507511be636b86f8a1a7434c0a881451c293c5e112829c9d47089478b4c6398c60b9a730c3b108b60fea723c13f1b251bd637a86b09c7b38f42cc8e470af63a8a71ece3d0af63982578c04915e143ee024812496d72d3c58b84c516d543262cb90c90dd61bf42db50f9a1f22af444d81e1124143e687c894303be231287cc1e503c6214a873c3b50f6d330e02f8061068d1b8e66186e28d270d1c1a1805f0d25435e86b8070a1bf0b7c2f050d589863b0a868c45308e142ae0638079080d426602c825a93f3192c4fc507984d20e0a0fdc51b0d0607ea81dc07b1e652bfe2da8afe86870d0c1a381bf0261108e233842290bf40ec42f84c510b541364cf89a7098e218a81dc4cb09922662819c0cf00f60822816cec10949406624584bca0131a141d350078cca437a7fcceff096d3fc602c8b449fcb0a5c0ee4fdd838a064a69bc45518352c6622d83b107e51aa62a181bd0d5120a6071880a87330e6433d4133838204ca3fdce5906823a123d3c0690b5514f611582868423192c3d387fb0422204458c883d0996131426180bf0176008c00d864d207614f4414811f0fea1d6a414c06700ca008c00d817b024e3d1c41483e31a9e20823fdc811163220f426587fb1e3e1dba58ccb1921aa20f23e8c22b05091ed623182150f691f266a787608f731f2423687b88f8b20dc23687e48f530f8c87047a78c961f443d387ad0c961f2c18984d7234a1fd23d3c7d10c9a189c05f80bb0f4e1ea43e384d7207614f428a89468f531f4432687a7017e02ec26b903b0a7a3d1c1f187a90a2a189c4a347a99a9e1f123d3c811017e02ec3d48d3709b640ec29e8f4707c6353c3d34d378f3e3b643a847d18c96190440887d10f5a3dc43d147d19a6e20443e88fdd0c82019c0328ff91fca06047f84ff98c82019c032802300363fc40fa81271fca05fa7f8cf710eb53f963208f7106a21d6a7eec8110fa2190476b47d1817e02ec69b903b0a7a192c40880b300ce01943fb8fdd1fca1da407b84c7166e1f440c682089fcb192c3e5831300ce01940bd81f520e21df27eec06700ca008c00d8127024a07d41a881809a6f192c69b87ad0f961fdc27286f10ed11f4637687d09a6f190469b4fc989ae43627dec141027e35aa7d9d01900e13ea605182cc9f4f171c7c9c3e3213d002622a80089ed304fc89544378a4210da7b0c5cf1d9d36ee2e78dba9e8f14547d342eb8dee0baa79dc6871fc9112e02f90f88893112c33c84488f6b16743da9138800b05140048f070e720054002902c9aaf355c0ee4f3389ca101a180c2ff048e0a2a178c30105e2031a796c24b21ed3c962c38fed21293c061908338893311dc07a84989bf30b54823497b92f617fa6becdf91afa050470a4ef58182030c2f242f785ee17743014ee9819202921edc56d07b6161a73dc1fd1df9157628c855c9c57168431b4e0983fa32da48ac5c70c76162431589148abb157429c81d1018d377e45785a51bab17741524dc7838a066a6dcc1b501ba40926d4c05702492b7e56f8ad29ad312241df4d5f9c56358c8688d5494eb11fc53a4d578cce2452686c2a90711334632691749853431c3014bf786e6274a5f8cdc7055e390a5c3c03f17e12d7e18e833896970734071813a96930a447f14b45876a00ba59bcb371bca355c0a28dde966f2cdc6af814b1c112cde09f81411ad1275e4eb8970852b16f414a4b03a012023a57dc2e10bd12ad655a89be95bf2a8c1b98a7c95bb107c2234a21806e40a20bccc9902f10dfe05b80b506fd275e4eb829114412ad65c48291154529ee2c486330ada15bc19e8a1b821200ba503c31f064200ba4f8c4870ab926ae0309102930705445fb4975a1360cf418f802e8ff71fec41e84c5102125b62918ec1005e042c25349158a3e3d8247dca8b1f6e27da47bc09f20f12186087833e903f3a1473d83871c6119fe1b988928beb35dc6f8814b1c4d07ce06f80e10c6d07b60f981ec8abb146428844ff81ca12f226fc3751851106e1a9872e8827104c77a4303810a130c0ee851f06061a0c2e4855f0aaa06340d6844d0827334420d8efe8607021426181dd0c8e104c27f8303031a26e42b289a112e6261c4d18645230d0c0e27f8413010a207c0ee830303ee1574293818d0bea3c9450084df16950c0e430867f060521862fa84c910c221e22faca510bea46e44f945f58b6a17d227fc1dd010a104c18e8189098623dc2ab81850a6a197409d84fe8cff132446c44ff898613fc264888f234e237227fca510c8a19542d885b51646193487a905089bf16d44b6441389be13fc20989be8c8f3ecc32344ff83ba19fc48a808489bf13fc04284c303ba))) (q (q (ReplayFast.packedGroup 6 0x35ce33c86088447088c0a28bcf839a361a111cd9304ee073c1118bb9838a3622515c2651a85088e3a280c11b22350c6ca838723ca362c5e782a70552363c111829e8e8b09cc6c943fb84ea47c46c841338266099613b8d92826736646b98d9f177236841fe8d97145636346d180cf0b320eb423083fb0e223e847af871d1f56363c16d81331b0e30ec2348d9d1b3647dc6c885f321a104ce6c68da30b3235cc6cf83fd1b2e0eb45dc8da108c20fec3888f5f1f56363c3878f07145604cc1a08d931b2a09f40e487451b1504ce1328013026528ae51583fd1b3e35ce6d18d9d1dba3662515cda31b1a36946b991eb145535ce6d185ef23f128ae6c58d7321911d1616d80cf00ca36743a280c68d2306fc02f834114563e1c3488fc700260992515c00d001e28aa8fac13d028a0de609d8d8685270aa45e78379052532be0e081bd1b0e362465791f51a8533de22b8cf6a3ff364c1378d8a8d8f0194363500f80fe3e1a7fecb95201d2ee603280cf07fa072c6cb8d991b3a0eb422a8da31ffa11ac06382db05be363c5dc8d8ca3fb12bc6cf4745842a115423584691b42366c04091fd1b1206f48fd8744a3fb020422a806316323e847c381c1195e361a8fdc5991b4547d601b80710d363de48f38da508d22c646cd48eb91d60fea7fecedd1b3e0ff46cb83ad1b4a47a42f68d9104f63ff276ec0cf00ca115403191fb00220ec46cd91fd23ea11a48ff85991b1a0b7c06381b7039636842a08edd23f147fe22a83f8a3f747ec8fecda523d247e28fdc45507e647d6067806508aa1c447d08f5f0e3a47ec8fb8d9123ea30e28fdcfa10e3a11542358da10a8230e48fccd9123ef09fc6c951f58a8236840e580c705b60b7c6c78d8d043247ce2cc8c16a3e347a46d151ef88c60fe27fec5951ae63ff4475c8eb0b6d440603f9100a3db3bdc6c751eb84fa364a379c6f30e4147a62f8859508aa0fe438886f30bb1479e3c78d8d144328848f2c26f1b2528866d185951442362a64fcc9f0981211e4228847098a21428f1c05502412c3626484cb1619469e2e582ff234d2b2e8d98a9b1a9e2b7a54dcacb15360dcc53851b394d62b141b98a98931726444c38373131519fe447867f113541362f0828a9ac738c46b181491c05376e5588abd098a2b4a557c9bf135213144d046c191be234c46686c1111d276e0a4814f02a2376a4b3cbfd236633d2470caaf123e03ec4ed485f90be413242dc8e511692106420885b11ce03dc470485b81e603d44b3484190b6210407d8854a3c3149422351df875a3ff28eec4550a8e11ca2cecd3f1a3e1674652405980b20fc28cfc0530c7618f48cf51db80ae049a8cfc3b5233d434621790d098f718ec31e801f18f5325e64b85970b32348a64bcca90b2a325a7d8cfb108e147667b7844b002a0fca8bec1cf06dd065e0e88505032d23968be88e51201475e073819295172944545837315610cee5ee833aa3ab11fc69051d386120a2a41dc51f03ee20ea309c61301d616041e08f74a3a30dcc1af51cf83be068a8e6c24f1b85472e2748f56a13f0f8c84f86790f313df60798f7c9edb146c2748f6ca39313a48a751c787c61e622ffc5c90bfd35be71381451c1d352e0a08df09a9335246a2cd6f1a8a0aa46a54d6f85560ab46b751c584ee16a25e4c629179135ce6c5857b1b2d35b623f84d5097935266a48d6d055e35ca330c64b0cc1470e12388609f3f172c7cf44db820e04d426d817ea37b46f414c829aa37b064401751b78596033405151a7848e0b1a18bc31701de0caa7acc4e51eb142ae33786750c11283e2d888ce92bb24f450785b31425201631e863f0f7e1d4c07b879e85e30bc440248d1a37a25748d38495236e03dc46884c30c7623348558d4f11a5470680e8b1891a318e4261863b119642ac84e88d0a36f130c31d86390c7e46dc50a90ab213a28728dbc63f098618ec26491b710dd46fe17f8ca6a37b130c4ae86390c7a42ac5939043166546de31f863910ee42ac6a78870a367257467c51ab88aa3b867708b18a33f10fc1f84ccb963210c4665519d84d60a028c8c1bf225135d65528654962f10c45cb452b840614aa505c66f0cea46ac30c861f2339257626191ab0c7618e431f91a72156124c4ae8a0b1aea4642505c63b0c7218f48db495d92ba19bc33a89cc92bb130c8d590ab0926257450584c310662c5c06190ab0cde19d44bd4f638c32187c0e581c709752c5e8d5919f018d257626191ab0cee19bc7b1895d162e07c429a8c8a962f19dc337855e8927130c31d849309922c5c7b191b3118e46ee2d988c8962f132426288bd0b6222ea249c4c30c7618f458b8f63115a16c42498b0c915b2c3c26588aca36b050c1a34d75a36a28542d78a24917b131426488bc941718ec31c863d236e18e431f91b51aea282a4aec63b0c7218f431f88f92366257442888ff926a03dc47f51b3962e16d42d891b29183131426488c0a36f2c745978b258b5e2c928dac63b0c72464407b88db0b5e232a8d9c4c9119d42ae8d5861d0c32187c2d185a9097a12dc16f81d508d642aa8d8c1f50c2146be1158fb6962f18ec31e91af0b6616d458b51af8c7618f48d6cb1b0b622c8a419c66f0cea20ca8d5c6190c3e019c25e51a789863c6a4aec6390c7a18fc4ae85af165e03ec512495d8c7218f431f8b2501f628724a9c9530b5e) (ReplayFast.packedGroup 6 0x3eee5c18b8b0bae2e226b7cd6f1aed3eae8d286089eef14842524f6f81a6083a7acc4bd01b613f2792cfa118353b7670f8e0d028a35c2764c2dd04d539960e783809c8f043c7ac45fb88da17ea720c45508e11bd601f83c90dea022a231c06308c538fe17c90089b4b11ac2f242e183ae0b846d28fd1031a0e0a6d2cda505c211ac24b85e49b8b11ac57d400588aa00126e0c1b903d1369628c851f22a901b60a2806c9b4705345e64da187be456a6cfc01f00520482474c0b711d11eee08b81090f75367619a90249b37032c0534d99889e145c21584489b2f1a1c8574d95899e1c943918f790daa0fcc05781e88207125408146a98d523efc5dc4d9380e2115486e4d91997e2c623ffc0e10ffd0cee1a5851b022a129c31a8483090a0cea6c7cc4315f60dba6c6c0dd0329362e06e81c5032936260658d87809e028a6bec6730cf241da6b1d0f9041638c26adc4e50979355623490c48d2f00b41514463a3be118c34b4d438cfa4162430c34b10c132be547858a991317243418ec8981b1a0c7e248bd822e22f25e2c5cb049246a25d0cf251fda2a3c84a90ce96031a142e591449443281c19e49ab8b1618cc19e43d98ad60f624d3c64514ad23f62b885a291ef174416648bd84a600c2456c8ad01ea03dc47e48ad926603cc4f9482f9376269c23689948f1f22f4456474588ce4112099c1331b8a36bc1548dc08e8719c41d146eb9c2637dc0a08d7a8dcf07148ba46e19afa1b846ee814f1ab51b860a481431aa9141603485048d1b434c6b142558642042412a453187c612a431890e086ff18943138f1086f3094c08e833c85af19cc41742938ba223da132c45703861c5212fc2e1202d088e03283fd12d9057e21f9040826704cc73282ad1c8104ce15782ab1c7d03a60298b44801f10fc7d240039f56000c0af8d8704ca04cc6a1800f028a364c80a8d8880630c7419e400f82be361c018837904ca1d0c34d8bd30006097c6c682d7001e364405b81331a8603a4111837f1b1e0a4c8ff437fa09207e477b4293842e0a4a018c00304be363416b81331a8601747a78031007200dc2988d9685af01fc6c7836b115d097e1bf869b04be1bac38981331a8636645f2807084bf1b9c1bf869b0d1a097c16b911b1b311a360998c891a850dfe00181331a86057c6c386e71b2605146c4839304ca01747c1868d0e2a0b5c3708d8f06d60dfa373c00302be361c0998d430dce0e143a186a10e8a1b5c6c481b9034e3eea3a2c3931b251b9e001815f1b0e04cc6a1868d0dce07046d08d990f1e2c046d24743826631346a146e782be361c09989ab1a851a3603f91ec801f057c6c3826501a636240dc81331a86017488140038266350c02e815f1b0e36540df80031f0e3f1c7c6800f1b1a0d048f580132175003e0af8d871b2a06fc0998d4300ba000c38a869b0d1a365c0078031006e14c66c5821b04ca02dc05981331a8603a41358591168a366c3a18d98801f057c6c38d95037e04cc6a1805d00061c5434d8530800736540af8d8704ca02cc074807f0102003c6c78d9b0006362c10e8ff11b2e1a3434d8f8323d647946c6468d8266321c6a14003801a057c6c38d95000636341a0910d0dce3c1c85d400384ca1a346c4902b0266350c03f8d8f0022000c35780710d363de46cf468d8266350c006815f1b0e05145d04531826601c46a1450584363ff21fbc5450a61057e0af874507ee36620afcd9902be36341fbc5050d363de47c191fb182e005c1fb45058266350c0748223027604f4626415f84ca04cc0748d9302be0352132c2651b310de60dc8d8885af03a4111813d025a0de2132cd9d04ca36340998d4308aa0b5a1fdc505032909961fd82df1b4a09946ce91f11b310fee6ce806904ca088c6d180c70d1a36648f483fb04d51a366d18d990b2211440998d4304ca17cc11191e91b4a11ac2348da11b3633f43888fa10e261bec38e86a518721aec626853f1b1204f4107838522dd09966c88da30e8a09942cc8d9884cb04cc6a1826500d236346c982791b16085401b908884cb1d141328da50266350c6cc84630d1909960998d4304460b546ce80c708a211a42358d991b36368467e80811f421c4c3528cc7006e362c1368d8d0266350c07482231a3a31346ca91f507020e546c44133a3f236741328da30266361c5108d99178711542cc8c390e3a3e847e38c0c8267368c0998d890372366422a911c8d8f11a43634bb599ce0e82510c1331b1215142a391fd1b411ce622a8bb487f736942348d9b08d636841d8808100c6114410d8d8b195e3dda074cd9923ee03a46c68d9901c6361c1fd8d890372446a1fdcd9901d236340998d4305af47ec34640e981d20b5c6c7807f01c6361c02f82dd1b2a06fc7c38f8d01ae0fec6c48f6f0e72391c13b8d4287f704cc6a180e905be36946cc91e71b3903a607480e700522f145e183fb1dba36921fdcd9d07f6350c5108d9887f70fec6cc511ba3f6446a900c2d104d547de22a8d9c84cb09946c647458e8a36328f5c34104bd43467d08b189f57367422a8d989dbb09ac715c59f1c5533de0de8cf69b3f16441fa8d98979f11647c346c785aa1b1a5dcc15100dd112e22583f28d2335cc2af42239b322f3c11181cf1b29088e6ce8455044636348fd869084c70d042cc8263002e3002515c2250549088e5dc82231455)) (q (ReplayFast.packedGroup 6 0x436a70ace151f0a13140338e2322b13e1626282630b713856262826303b216e4708c06700ca13940c0475d8ed21d742dccec30ea50f360de81e8824f019c193848f00ca417c408876f024e0602131c06700ca008c00d813d04c60f3424781250dc2137487143cd93f220f4131806700ca0f342dc8f848ff71fec70a45b9817602cc09e820700ce019410784e903561b821e6c13d00ce0194011801b024a1b8426183cc84c73ee47ee901304c61efc033806521aa1a32131cfdd00ca019c13187df0d1a13742dc881084c701947ee87df00ce1a3426e881103ca130c8098e031c2211840348edd017a02ec1c08d6f04c61962809cfdd00ce01940348edd13f21f7c05e80bb202620440f28e030f960e041a08d6ea027019c0328fdd09ba1a327eec0bb016604f474b820e9f7304f405d80b300ce01947dc820f040e13a408d86e09f73019c0328f8589ae1a327adc11b22923d0631a8338824f07dc0934f1780d201941434ec58a36155274dc06900ce463a74cc5c71db53a5e0328e9389ba101a747c51b23953a362628a0c9d0712047624e798c6e0db478b41ff86a207fa16cc06500ce05fa112c2d9044939a612e834689db08ac6d0430d87c613b418686710ce63ee2717c5230959384e312862709da3c42563c63b0cce2b1c8bb4dc988621cc26bdc8af0589356e6588fcb0a3a09826a5c8af058d112e28c844a8de7021c001444b83ba066a008d1d90022112a2eccba50de611642f885d885d711641754cf38b9632ca65acec10955326608384a895a3356c2448f84954329e45688373154131a60dc8be8974b11642f8847295bb157c0e5855481ab080406a49f1857a45c24d8cd4b1aed23fe23484248ef3073c1b491d68da723fc48d4415809a0fc210fc8ad109e03ec43a41e797062e2c2d78b78825f2ccc2638b64820726c44dd85af135903fe0818b5f195603fc0818b5f1e023f7207fcdf71c2638bc0818b5f064e0cfc19c86350c5203fc6e4805103ce091c05040ff837204fc06c803b033e03fc369812f0d861aac04482a719e60e22097c1bb01b203fc36986bf070e3d4c73c812f04da395a0f3c10316be079c6558e1283cf032c0648e2f1bee2e946bd416187a22b72081c33906420cfc5af8df7048e05840818065082a09c47098e571d3603645ee83ab0d2e39a410c81e71d1a010c37185991d1d079e314863507fa12f20b0c1610da21a6c19f824706720c840ce8b5f1bee38bc10f8d7b00ca09c48098e571dd22f7434b8e690ef2384c09f81b918d2079c7a08e828ef310b40e684fb083e3a4c5fb8e8e843f00d40a5806e82c30ce4190833f043e06745af8df7064e1de471781611af600d40a5806f0d3a3d6c07f80d91c26019c0e68c991d3227c47f88e8f1d1a118465a41619f060cfc123833906422d7c0b047799f060cfc123833906422d7c081816180ca09c472b8e9b17ba1a5c734821923e63a3a081c19d1bee0c9c6bd80350206384c37580d90ef1040e6fb803506720c8419f821f033a0c9c0338b4b035a04f40b08dc91d2e30dc34d869d1ef23d6c0818e8d1fe2432c74947798ef203fa865cb191d1d404e19c8321067e2d7c19390131bee372410f86330c5218d40ce90cb1c5e04fc679827b1cf1432e0ce81c5033609c48658e571d36143474c8e8f0382118488e50cb8096019413d8e7919e600bc0a18e9707fa0efa809ce13082a3a8e86581cc99e7036401d8cf119e603fc35f86c31ea61aac04482ab1cd2169c7518e57025e3a0a3f6c6790ce21fb265acc1b007232d25fbd0cf20262c62285c5cf17ee36ec84a41978c6a120c2428bdd1a6504a62858129032e129a69ec44d1a7a111a89ac4e917da12b47908485023d446e79689ca926f250c262893686c30dcc1b0510d85fe3e426a8c1471aa12fde5fb85869f87239442d893701e627da093c01b004601940934bf7951e095c2c74a93922e03ec5284127824e05fa4fac23b049200ba37cc2e70df207aa47fd10d124122ce23f8fc290ef21dc47f80f501e627d243bc8b310a203ec43b4a9197ee2762543ca930b662a42542ca870b662a12886c373122d440e18a9072945f1bb48348a2ea1df14cc1ad50e99be2389c09f8e0ea1bb0a0486cc6af0589084610890d8844b18a4310862f0c6a28aa089c6330c5218bc31a8225115e3d442d24107820e044c0174d5b8c9a356a354c0390d51434e31e91d4997701fc65d43038aee0c0a042c5770109191e2748646a19f116c8744ffd89de3ff285dc5d12325401e2e8900691fb193447e50af8696470a578c15915e12d1e3268b469ef7135c7bd4eb78a2a3ada6c4c1b31b11362e0d58d8a9e9311fc8af41cd839a3d2253ac63d14e908a619182288abb121c2ae4f3b89d63cea4f1c31d13c501ce0a88072975700745d54add8a2e2b72603c51d180d11062e784408127024c87550898d0a2732826d04d051141de065900aa0c7032c89a4f2780aa3c9a1fdc11f0246015c7a341b183a203740d883fa872f0e5c33d50598a1a3bfa824c1c320c541162e385db21dd0d6e341835aa057102c8f04c778b9631da80bc1dd0c0b174430250158d0a0c247c8500980ee025406a4ffd82260f94254473f8cfa1cfa7f6c60709793f1e2b590cd0b460b7c6d24fc587a61292331c64d08fe12da27bc4f706ae198a606c63d18193efe76486af06dd) (q (ReplayFast.packedGroup 6 0x97a178c00f05e11d8e00791bc8ec3003c547475d801e45da366c00f0d991d6e007902c8eb3003c89d429b801e0a6a249c00f09251d4e0078df88ea3003c5d0474d801e27f20f6c00f03d91576007855c8e97003c53a4749801e29ea386c00f1689137e00784de8dd7003c4b646e1801e281a2f2c00f12e916e60078bdc8897003c58443e9801e0fa2222c00f21290f5e0079046873b003c6a0439b801e33520f8c00f03e10e5e0078bd68723003c60442f9801e0be21a9c00f1df109160078244818f003c063402f801e00ba16cc00f1d81021687e8084842303cc8cb412d863a0d2c7e641278ba2415205fcf8b20d208ac07587c90fb63f9a05ec4c90cb102ee1468fe2816734f405080211dfd01b62e8809f059501a6772865480cf0c9418e811e80cb003c4bc405b9b8e06d2013c1c50356081a012c3d71eed008e6c481b3023e048c0708f308037003c08b8a1a801f04b40078353001e3b9c096400f8f3e009416c8763001e436c261801b025a008c0928309017e02f42f287a700b5009600d82d9025a1d8c011800f024a0d2478b400f825a049c3cf82fb017602cc011801b004a003c0528e09089606d2007c027004a003c7a1812d024e1e7c3c48525226e11148874027804e00947a183c1025a1e7c17d83090ec63f5c3b487670e9a1d4403288010ec1019616c8763004a3f5c3ad8f43024e1e7c09682fb0166006c1ef80a51c121d72013c025001e3d0c16c812d024e1e7c3c4802700360d243c68fd707e2149489b8211088a0e5a012c12d0f3e01a41cd8025067e0ce45e490db0986016e41e87bf07190096096812703fa2044033879f07363d0c1848065004a0f7c20384c3073a1bac3dc8ec30f890096096879f07360bec03480650036009440a400f8f3e04b417d806900ca006c012863f0c76096c007839b050d003e00d863f0f3e04b417d80250c76096c0348065001e0e44143400f81661e7c09682fb1e8619dc09381b5001e18ec31f83c106121d8c032805b00da16e43a487690ece1d343b088010ea116e65f58c5506822012036c01b0c7e1e7c09682fb004a18ec12d8127033a0e14034806518922e74635803700d9016e033806500b630d460c8be718622e4c615808108b600d40a581bb1e9d0e763b185b90ed10b6609385230f3204b416c834909ae049c3cf82fb003602cc1ee80a50a460e6c0da849f07c643c43d8839d1042353c4398794873b1e7c09682fb061243943cb42d987ba0f8c3cf812d05f601a4032801b004a20543cf812d05f6006c05980a5024e148c184806900ce019408d833f067206d47048bc9072a204410886eb0f721f143cf806900ce1efc8c742118ec61da44138e9b0ea5049e3b1812704221da2093c12d024e1e7c184876300ca08443b382d90456093c3b0893115fd0b66096812706921d8c011801b067e2bdc09086291f910846096812706921d8c03280230036084409084d7080d049e3b8801b00461d8c08f80b30f3e04b417d80a1024e1da43be87ad01e6000c04387e518421fdc37887ca842302ec059806700ca1b847eb84dd0411049e3868763024e0b6410841278e1a1d8c3cf812d05f61d443a587710036008c08f80b301421d6c3b9899d20be000c0938811010e0e741cd8c070eb11c363b1870d0f0a1e8c26489808f0b006c011811f0f091c3600d80230ec6047c3868785a0ca0842386c79f025a006c0118763023e019c0328773133a1b8440c839b0e191dc600d80230ec6047c3cf812d05f61e6c3c2874d0ee203cc3fa881909ba135c408905f0f151fd626184c90fea1e2a413c7630f3e04b41848767069201a403285b5050e093c3b04825875a1ed2108c4d704212066096806700ca1b841cd8b36902b096c14347bf849e04b418488190f7e205440cc5b10b6a20923dfc12d0612093c40c479f904e20dc3df88f70f3d1efe41b89db025a01948608351080e1d4c26184d712de1efa4edc8f7106f209c3d6812d21821f2c18983510ed2019420384d720e61fda413c12d00d201941a482888fbf1a1c7d647c79aa60cf23b7cf0700111d260a2813f171d1c364ed8d51106d098e22a83f2825b098c3b7812d21b6130c76187c684c704b47a690da825b436c26b876321b61dbc38687490ed21f7c05d80b300d2019409682631d2e083c6ac81411ace35842cc8fbc8e93138c86d470d89c6209a096d0db09c604b486d87630fbe1da4131c1e504c504b686d812d04c71374408412da1b6130c2a680bb0ec602cc29f820f21b601a4033806500b6138c3b4874904c638847008d6108aa1f2c096870c84c7436c2718763017602cc29f820f0fbe019c1318e070f960d041c54263a1b6138c3a480bb0ec602cc29f820f04c6019401184550b32379c6ce8e0b1c3a35ac01b8c829c17436c27187cb0ec61da405d80b3041e019c0968e0a9ab301a40338e011c0e16647054d538c6a12aa699c2471a651dbe3ef90db09861d8c88c91090a4e1dbc26e9141102120de033806513b635640a18d52903b0dcc6868eb88f2f20dc40e8797104d20562d9881491ef01944988ec28f93027c47b476389ca436a16cc51b09d243c48e387c90ec5098e131876f1c463e1470a80bb0166139470882d9041a03ac08787a320d21efa7c2c0bb0166019c03284ef05b20604088820c9c2b27e441e82630ede38544088e2389ea) (ReplayFast.packedGroup 6 0x68a1f4c973144628343228657098618f476c89dd10f2442c326847f097a27647fe8f29026a0f4c1f4434380f6193423f84db1ffa3ca42b988f6856f0c5c4808317051e17fc4e982b70c8a08144b58657099640ec42a42b793a6191410286570986102450683090c7a3b644f38087056e21e218bc343062e25348dc88f086870c5c14785ff062616442f585c30b6e1cdc39a8ec306563d4c26180eb01e603bc07c83291f120d0c11689ae86870c4c194864519862dcc4118af3167e1a3c20783430ad243242df45c3a372265c2c9d1b906261914761832b098603ac07980ef01f20ca47c4822f0af2185c23a8d291372268c1e3c40f08f61a4c3718d0087870c2434283130c8a0ca42bc861708ea35cc4a3431794d6261c14782331d7e0cbc19484c30c250ade1a890870c9a11fc5ed8ffd1781081674781fb0c9a11fc29a82f7040a30ec64f428f8b2627dc2c9828f121224b48dc88e6851f164c58f85930bfe164414791b913410a3e18b8977147629343e087bd0466021c7ca82b71d7e40dc197828d051e0b8c26183c7078603cc2048fb30dc621fc03d8d471a9a09bc6a445938b26170c480476586a2421a2e1c593144617fc2e1876510db3b0c264886e8ecb1d942ff8593144645444f347658b261d94264886c90df40ec437486da07621e2433d03b10d91d9650b857b2241170e4e189c912c60f1481e85c30816271481d8c9b10ce271c07a91428b271d942ff85931f161d9447882331299164e483890d1222164c471476581f63b3426187651b6521064c3823314d517fe61085ff13ee17fc5288f8b0bfe210452845ff8c9e25f42ff86451ece3b0c261878d2076211a420d03b06262104195497d8bfe1914891903b1ece195c26184c50f1a21b22ffc97d0bfe23cc48689111586238a2ffc97d0bfe0f0466a8a23206e272266ac5ff12fa39d407d864f0c9a40ec2b98359024642646f445ff8bfe3f2c201497d99aa25f44b188e30af6441266accd511e608cc4864cd599aa15ec5354cd5a20a274a65bd03b10cd17fe2e4844f0ce6329c2ff85db0806366403a827500561d6265ac64d219932be479896f10853266189908508ea251a644c40f078240f25d0c5cb05fe3b3c1258ba105992e3e5c782c698d73b0c5374c5586264742503cb23140e2d6a624c9690cad30ae75f822b1855185607d8615222530ae6158780955b375c48941cf8ef6073c5564c359d7e274a615c3c1224119763418ca682f30d2c31f865d021e18bc0bc4a2d9392221452480f7145904b631f8247025a0d2c8d38113066d30a62ed86029833460414241f383e60482604c78f0b6623025f5c3e317d5209e12789aa894b162c41384a4980f08ac2c54beb89d22fb42c58827890612144134b6791ba13245984b1381ee417a460c8c11626132c4584a07a3322542413c251047e00ba2c7d0f70cf219c47e3855a8b17162c2c78631104d26ae2c589ab0ada15bc08e4587940e162a255c01d07de2d9c1ed863b0b0e18c4315862509552f9e085914897bb135c25e42cf853e0b3c6ec4bd7888a1d842c347a387c613bc3d14ba1a01603346144b9d9d7e27da224c5c70892366422784690ce645ca5c9c0a11f1e30a25c7c50905911e8e1ed85870c6215bc3d14b678b1e16241f787608aeb15d40f94b458a361a0c74784e915ba1efc3658e8f0c0623a42f44409a1223ba42044b379dd641ea575c0eb093922ee5758b66915722ec26288aa8dd70f4c3754b098b960e743044aff9b0e0b32439c9fb0cf213742aa8add0a6a21ca568c4ef1e352b1e34287430c0129d67478a7503f5210647c8233108125e62ed8978951f25344d7808715e529ee78c85aa94eb08141ca83910c05288626b84a8943718f431b866d094d284e1f28a13081112b61f28409009212b2509c0490951281e1388402934b269430149fd83da031c1ce900893eb42f420149db85320b1a4d2cfcf215638aa439c683018e3fd4301411d823a21ca4cec6830bfd26068ae84a68d231a0c1c5838903b20b8c348478d8d0617241ad878d0fb112ae3cb84aa92f31774063497585fe33ca0f8c51f03e23d5a4b6c5db0b5523de1e9802e8f5b1eb40634873821a00ba088c07b022213bc8d8486984563afa41ec9491636466450948378f0a3482413c679094920862448772903308147974815863a2bdc1a48811849a20165af880181ba04820e6c35103991ffe18e83491f9905e619081788fef462417287f583921f9679a82088fb7135445947d98d0614742af47cb8a4633fa0bcc51f03ee32dc87e8c891dd205e48b541978236065c8a747c78d0e3f820e6c68720fd049e28e812682fb07dc0e6817c89d738646c181451c6d0cee275833a864b0c9427e43fb878203ac4d2425381ba0fea120c4ab0f8e12142418253048200ba17ec2ef05fa031a3e2cd8705891efe05c80c3040d1eee2918f89094e121402d47b9816a3e923d8cd9f06791b3618386cc8f5b08142af40a7819a029a007c00f19691e9e00787d88f47003c64c479f801e2b423cdc00f158d1e5e0078f26832f003c0cb4795801e27d2083c00f020d142e007850a8f1b003c7d546cb801e1b2a19dc00f06751e2e0078cae8f13003c5104745801e1d123c2c00f0ffd1df600790b48ee7003c4344771801e1eea3b4c00f1c7d03a600780e88ecf003c7f8425f801e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2db48dc8a1e8f4713a478d46e38346060c1ed8ad90b2711242d88531963e13244664449964e132446943db89ea3c6a172ca752311060e0d18aa5089230840c185c707c61e8c1728edb041643e432783e308fa08ac3d486250c62171c1ed83591c52195c26184090a623d1c7fc8da701d638b4219832f13cd0b96224818305ca130c2ec42e587c635f425241838346112430682e515b2164c0c186e30ed32d7426588d28b270b942248c210b2616c45478ac516ae340c4a64593834617842248c2116da2be44aa8593143d178653585b114e10b960d185e115b20b94371c5b116ae132c46642e5834617842248ad90dc60b945b641838696060a1e1cb4f0996231a172c2e50ed2132c1e18a048ed317841e188708dc742cc2658a5b0b622962306d0c714e511260d1864f0dc618342ec8449126e184c5578ddb0f36171c3a887690f7a2b6c8cd8b148f7b13148918a0c889317640d184490f371e6c2d887b1963e13145ab479b964e13145ae4769849e037401846b58d6a27ba39bca5b098a292a371c64f0c1a176449b8613155e376c2ff8f1d16c2442c54a44498b921d446d083df005611240288b928c1b068c34285d9061217843c785b11f22181e58688aa8bc301ec1a882dc85cb0b941a49189039240cc16e45d983462b6216ec30905160a242f082df05ba2b1a0f6ccab0971068e0f681a30b87148c78f83828b6f38bc7d287ba8ad3046c7ad833909f30f941e986e08707193426b847f06873d6462f42b79f4a06d2102c607049a08f42ec41f1830e121c0c5917883db068c102851f0d0607b431d85c7208a370c7c889fb139a1df41368fd30cf507b60d1820503da130c17b81f10bb62b8a0f6c1a3040a16dc15b851f092e13740f642b785ee13e431f86830b92267465390f3124a176c1bd877d16061fcc7e9420583460d0c1028dc30456093c32881dd0c1a083647d8f8b1d1907b632685c30ae6176c2ee86e303da1da2102c1a3041a0d0c102873703b20e0c0ee82b70ad20e2a39bc4c30c9a15cc37187370ed31da43bdc02b091213f23b4c24d0bb20fc413e84048e6f0d2c72346e390c21a3c19e81170d231e147ac468f8c6a0c8427e461394c213145284205834607741c182048c1b29847b88a5086870d0c8888dc3078208ac127912117390d0e10683428c0f0cdc19f81170dc1170e32685730b8616ac13788fd083a006c19e43438cae3b0c306834314d5176600d86e10671170e47e841d00360ce22dbcec30b8630d22b4c5ff0b6d0e0e0d181dd041a278418b8349054215a480a83828b8721044e9456986121a14261856912f2180a2b4c1ef074e074e0eb81d309710e0e77586570c8a28b41a1ca4320f6294218bc3090d0a21ac1d481c905ee0e0a150c0b7016a02e40fc83830ed108360d1820d062e286476182a0862f130c1ff84070c9a01341e885730dc2006c5088338854307742e48a6b14a229845198a77130e13148908291078240ac680428f87a2100a106ce751432068c0ee8205840a0bdc150837b0c9e3b0c2618aaf1bb617fc326903b0a1e15cc1ac825b1cce3434721420593a628cc4208fb683470a3c8e6831705ee08140d1828f124223c448b895b0c8a195c261910b0d22246c1b8820d0ef60d2c2ec8568862f068c14789171286191432b893709960d0c42941a38346081414783170b86130c303865109861a4481d867f1ece2a2c3268e931d1e3bec6b645c3851e08140d182f70b861a0c7618a3314d629dc4c38291106217544394607841a0d2c23243178346081414783170b8708342e185d986960c740fd8e8f20ca07443df83350d96081c74189a500f20a1218bc20503460bdc29f859105420c5c261878d08122a045628991159e2aa42b28291056636f42ec85c0862f068c17b82a1040a2a044c88acf05220c5c2748c1f08122aa46df4317862e170e26e8e9307fe143c3c682770d8a1d6218bc4dd1cd5068e102828f062e08340d185c2859f215c43e41a386960c7487c838b06e20dbc0d180eb006208f416745c3851e081418b820d069628e43228657098611965a590670c0e12e218bc205051e0c5c2e18465068643e41c583730cfe3b6454a44658b860c5c102828f0b2217ac23283430c2619fc2658a608c270e2c78e81df1105170e18b82050b2217ac2e18ec30bfe3c741b08a948bff0dcc54584c51529170e23285b71e3a29822dbca8b098a2982232c6570c1e3e8c3e78a6b0f9a261c5198a6105220d7c0f1854b10620fa62329048862f081414782b7068628e41f4831686870d2c1a143e98cfe3b6455e42b78c9e28e43228ddb0cad083617b82b6830701ec08a84ef030605fc0e3820c862f2a0451c899120ae2b3a15bce65063a1acc68a836e840b0a3c172834923120c240e482b7047a09342db8317040a0b647858209016e01e41f44317a3120b940e48317102a1f922dbc3090d0a01ec0ff828904d230a40634569859e3454295c31f0f61136e326903487d30e0c144831d13490c5e1729189039214ac17b881507050ade14186b320f10a3e1478dc3056e274c2e38317196609ec74943178c8a3e9c32b89f71ece131443342b7851e171c3a88dc3045644441ea83e7056e3e2c2b58fb712061934245879a856f0a3c6e1822b1f4e3e2c1158f9b14a10a3e18b8901051e0c5c15b89d307d23a3c83281d901d6) (ReplayFast.packedGroup 6 0x167c26585928b3f003c4898f7d0b2740ec4454305801e299c4a4831320d640ec464423b801e08ec120c9f3141213142cf423b801e08ec1208305001e3b0c52789130b2615ec6eb4241801e08ec1208ec30c8f40ec4604241949e28fc1208b368c5b25442d88948887312ac4878a5b147a25fc536843914a5185609584bc8c23003c2ffced118d510e620784388bd3130c2b5847f1e21179643487808b3f003c3f844ed8b3e16cc2da8ec30b4213b4531459f801e31ac2cf8ec30b6208ac6d08a668bc30f0479445b794ce16c453745a19f16243c52587370c29167e2cf918b1265167e7c5859394be293c262861489573b0c18984c3180e0ca2253c6b515b111f676184c308f9080e101861088fb3fcc87641cd85f60732182c00f047623042d88305140e24f2182c64d060910de2728b4a8857003c62443798e9600bc1338bc8860b3ca42b983d107c200bc09a879e8493296452489c923322432120c091098a297a11dc83d16a5065e313863120a1041670781491aed024652785b51491003e0828091001e065c291811b04820f941e982470bc9065e0828091032e003c17f91a70a1e10ac21b420d89ae3dd2083c3e308f9003e0cb8091020a172c32782ff16021824301812d0ce6092411d82d9020e0d64007820d0056042c8a4822321be0a22106c1050b960bfc3278197160204b404886090ce61e540d1c3d30f31003e339800f01ba317a0cbc0911842041417f80910c7a172c301820d032e0c1412391a70346044c6998cb0860b041417f820d0b9618243398b010122193c18285e0841b02442e1810505fe02442e5820d048e469c18e837921360b3414c802f19620f4c201420d820a0bfc2e586090ce62c04048864f041a0c16124823b05b2041c1c1400f85b2041c08f802f07a6003a083c4ef020e129a106d18315a20d62083c4ef1f8a041a048c10501220834182829305fe425c215c60312ca310a182c20d012204143ce83d1013e0bfc3e4860304761e542158196841b0414255820d0122172c4ba80930b260c12282c5b1153512ae08284ab041a024404991a705ee22bc15280290eb112ae0828091041a091c8d380930c7e199c18e8031053211363b88836885700ac00e874c841b041404885cb0c9e0bfc049842b041a02dc05a80b9012a20cc03c8a7313fa2c2458082cd05920d64334823b054a0a24863874d0b4200ac201836d0a0910ae17f85cb1e5a092c580812c841b04144ba820d060b1e6c56c420d820a0bfc2e58b010122024c327820d0bc20c14261840704e22d1c1f883fe860b08ac434830514450ede1db84fc841b024408282ff0c06176c17b820c860b27dc4f39151142d08360c280c6827319143218a62825b45c4094c6af058d024e04c8bc4812304142e58129016e02d405c830516122c043018673070202440498097059a0b24227844d043a3d441e887630855024609480b9016e041405a8b09060a180c2f486692156172c03c8091080e130c09c8247025a0a140d1852b0b3e0c7441b803082730414580903b095502460488bc4825304a409c81050b960bfc4ba85b7237e25943018673088e11342ed83d107c217fc3cd820c8bff0bfc8d382470f121abc141829b86962002106c10505fe180c2ed80c3018a2c041c0864f0bfe0a6c81d820c8bff1abc4f84129820a2c042db903b025104e608285b70271143e17f85cb0a1e469a2dbcf2d21762e8209cc105160225d481d81290b6e130c0c183ff05ee19341e883e1018e15cc0178139203116de08282ff160240ec09486030b9616dc8d382470a560b347a8809d100200c2106c1230c9e0d6408282ff12ea082c2e5820d0bc3352c8b845b7a076048c0828b010c9e0d644ba820b041a40ec09181051602193c1ac82ff12ea082c14590f91ac6378470d83fd11f215ec7144129820a25d4094818315b1143e3578247183104a608282ff0b9616dc261864d02522e3c2f0861f0c5a18c42448ddf0a1e1d722f0c64d230a12f40ea87a70c0516de08282ff0b961784255863f234e091c08985b68bc3041417f85cb09560c7412385b795fe0cf2255c10512ea082c32782ff0b960d640919183041b08ac5ce90f911ca37820d1cd4b0509065e17f85cb059a0b2411d8dd48253007c11d8fa8820b068c09481970b8e16dc0948197095618ec2e38d5703462a9432785e1020a18343a8801d014a164c32b8aaf0c260834115901506f60d646ed85ff17e20e22082c129032e12ac31d85c71aae068c327875113c2041456c84c30c26376c2ff838b03b2038c6e945e1832e068c5a845d989860ffa255c5c70a461ea41f184ab0c622f9c3b045b78d06147c4fd897b08d6322a2c9c24f0e910f6e44184c9148d0b9622290e0832f04a40d182e50a46178430683db0c8e07ec2748e8f095a149c0cb80a50b6e06340d591c90b2611d42d88b7315e63b4c59f45b78bc21eec2c980eb0b622a643768a1687b7068c30685e102520b9429181dd0bb2130c60f83db0b2616c45b98c99142d164e3de89b287b7046c2db42e58252068c2ec879b1076164a0c1c78f0b62181a094c1a303061a0c0948f910b8e27ec4bd83db218e11ac0618309040e13742ab41298306068c371812906760b945a2412983061a0c37181fb09d2146c56e84ad0346183489a83d30f462d141848a750c061e9c14d81288f7b)) (q (ReplayFast.packedGroup 6 0xf1e1a380f9001e0f1c1ec83db8b8616da1ecc00f068e0f1c07c90390a4641941c180eb20d225721e3c0f9068e13a429183e309490ede2b88d68868f003c598800f068e2372167c26719690afe319831f064211141aa417b857e3faa07cc0f90122003c1168969059e05ea1a3c4c9085505ee007817b0cad0b3e00780f9012208b45b38ec2845b0f8c413417f8a5620dc19e40f982fe003c07c80a906f2003c11640f9859e03e41db800f068e0f1c0bf906501d6473a1e3cac10b622b221dbc17f059e0de628d8382859f05fc007837914be222c2db81e109960b3a1bcc00f0c8a0de41178ed7068d0de60bf8091047611fc26b864d060b1a3c7ac885c847711fc26b830481f305fc04880f9001e08ec116c84f127e132c116423b812205fc11d80f989d20d248328f49116604341e980f88477003c11d822f0b6e0d9676c8347941e232211dc091069205fc11d84c308fe0c163268f590d1e0ce211dc00f02fe08ec7618a5f03c20b3e2a585270567135c3314251869218fc12382fb0ffe3f3408982c68477003c761888a845b003c8b6417f8856003c261817f09922c6c2d88465164505fe00788c90b621194467417b949e132444540f98dc20192048c09101f205ec2d98a1e82f702440078a2681f3010407c812d8ad618ec74984dd0c9a32d43c8857304e2111487b848b0cd613fc31b40f98122010407c85b502f604b44f6417b90da272207cc041025a0244007896913e640ec7b38874815318b42d98944812303e405485b50b66024402084e90a3612b4007864f17d644d48a98a6307ba251c577847509023b1c59c412d8a3640ec1c140a981f20104048800f17d602a42db40f98082024428d838315a20242054c313001e2fac4b4851b128e11d47c586170af22dda048c091015216cc59385b30d1603e44439123109503e62d980411f0225541e09104815302a4007817b001e02a44b4809101f2195c26488cf025a235207cc00f015225a47b3888a8153003c4b48091015203e4891895712a204b618988a30cad03e60078b30815301047c083c1001e293c88289128123024407c8651207602a4096884512120c4c8348cb5028639a2096c6510986010426488430626193465a87910ae60974222834709161852054d03b024603e40488f2d143203bc054812d02fe41a481d80f310b505fe43f8a3b12ee03cc379412d81f613240019069059d03e60488f2d143203bc054903b01f23b0c615890881f3048c7be80f91d860b3c00140f99efa03ec761887e81df09441ec409181de16d481d88f9012240ec02084c307fe3a4c32680f907a201340bf40919de6003c761809081df0104077812d07a20f8421584c30c9a05fe2b9802f0916461425e8533232905ee52788b1115a41a2096c791008103be0778041207603e63628e9309ba19341db841481df003c4b485d90cad01060778041025a0f8c07c85b302f628144e58ed906f221c20bdc041213e04b607780f90b6a280c4e48ed910dd03be02080f90b6603bc0968c2107c605ec255890e82f70f8c7b0837908723d1c2618f7d1d86221a096c0ef008203e42da85b3001e193c5a78a6308fa3b0c8348aef09860f0c07583791f120f0445d872881df03bc0bf804081df03bc2618041207611fc3268383097a14548ca40ef808203e42da912d1efa16d47618ad11109010607c85b30082129c07c80410b6a04b450c80ee825b03e4020817b045a04b44c7422d808203e418289eb0992219a096cec3138e270c29481e1196d03be4f683651405010607c85b50b66003c327804101de04b43228657098630245b583df1e4104b6077804101f216cc39b84ec81df010450c817a808303e42d9800f02f601040778645062608b432b85a120d2130c604822b01d63c841e0823b161e24bc56b872908da103c21e8b071336121c096423b898a41c449d422d9642253c8cc8b5881df292c487873712de03ec44385e1093901060bd80f90b663cb411d83131d86130c2048305078e2c443f5892b0fde2b544cc80871f1641a41158041045a03bc079878111520f0403d903d087a10342f9801905663ecc7af8d4d1a8a305c1398d46878f193c264903b20e2211a182cf2d0986102432784c5099632d481d840710be211c44e8277209d08ee309823a84830f6c26284cb10fd08ee11d8909207632ba11dc23b07823df481d8dd710fd08ee2f2817b81f216d412487b11d8503e607c817b07c609040078a09139e3b6411d424181f205ec1f184ab048203e40bd83e3001e297c30884c309963c84445424181f205ec0bfc3e30f0208ac2f48ebe82f7003c1828240825b01ec3278dbb0b9e45fc2228625026a41d40bf817b06a2074466c812c860b003c323800f0bfe03e4007856b196a161c1e08ec3155a293a11dcebb1e4221d207cc00f01f2273c5048ed9207621d207cc23b060a308407c422f96a616c45ad40f98c9e003c577862d0b6e0c4c3228ec308fe11ec2d88b5b16f620ac2658565128e41a430b851501de03e47c58b41045e0f1a23dc00f08fe193c57785b7062619145b48b5316de206c2b390850996251c834851501de03e47c58b3d081e11ec2df85c50b2e085c349437989de3c82182c23b060a164c76184c3062619148348f8b0af2185c23a89470cda03ac23a84a907a6284c326837901c612f22c9c00f14be) (ReplayFast.packedGroup 6 0xe82224c6e1089112a67a084a889df09d45e444ed8c4e0efa262ce5902923832256c4ad0b2e166474844ad9ca6165472f44ab8056008409044a7984a0cfa252c0b701820822248c0a3016e28aa242c0350066000a240c2891d920e8a23ec3a90fea0e8a23ac6871031119631983be8893047419c442b8ba242b2209c8df16ca07844b0433b8522267a12ec0c51f69094619b833900aa3bb2124c64d0d1e12f419b83390916478a0f6cfbb0855044e089833e822b429c32940b384ba09440598413001e045432a8969154a28e44c391a10baa1a0208ac413001e3cb46ba40b388ea0454209883b0d061384128800f0492112405981ed0caa2a944d389871486245c6449110849311d408a824904a2003c41d833a8893104c08a86832219104e2098041801e19540208aa488270944124800f089219644e98a51092a465a19dc6550c1e245c4e9907114a1092608a847506760944007811513a644cc8cb42018456428a08ac24904020454128800f0cb219543218a190e6d0926100825108ea003c11d848104910806610811584a2003c209820108ea119408a8f7a88cb003c23a825104023c7c242847d08ca465c4e389c311e626d44b14485801e09441008f7b01d619548cb8643223511f64e0919708cb03ac7bd42018402094400786550cb2190c23e800f04a21964261820108ea04542328f7488fb010439b424992522922100c25108ea003c100847d049212062f090a888fb094400789d3089211fc8cb83c101d62882100c251001e0804209c6130cb1080678f847481671724270851d0fb243bc1ad82010166104a0f6c53303da144c29981910ab212e46d6865b16bd11ee01682ff0f2a172c4ed4475847611d412888890992132c5268a5d0a360de48e38a6d1a9e299223ac251111e094411d84c914a208ec26582510986003c23a8beb07c608c432a864314b511d611d84cb04a2130c007847506f235d223aca59215219541e086430462296a232c3c1089342a4535443d8232042c3b044398f3a1c34149421f843e22b4458442b8bbe3a7a20ac6830c1a137424b8add040d0f76314868e844f171c113874884ab095428543d987b22cec59a8ab686cf115c1ee422586ce0892206c0330e8d088e026822287ef00e46c843df837a315a1eec1bd07ed0f6e22a8c1c87b3247442481e512710f1e48281e11469044e02b8c2481231ffc17d83491f9a091c31f809102250f0e2e58c0c86cb09a41778280859745f476542a5859a0a94165436180da1f24152c2ef05490d1e02b83f082270a2c0898cb1211503be326847f09ae13f2020c0ef00810cb61228bec860b3c2c10480cf134a0a2216cc665090e1dca167c11d0b720cfa09ac64d0ae604d20bfd1c50805010681d804104a209740078791078242a40bf425d801e3e8c32a40418082090681d824084a3003c8364241801e08ec836824080cb0d2431a848509060192020d03b008109161f283d3023a0b648e44041801e010432c423b801e1962020c4c300820f04118c64d08fe3d647ba4041801e08bc30586450afa0102117c00f0ca908b629184d718be1e644c0810b07a61e540178299035e0b12096c26901f33bd46d2917881231744128400fa07603e42d9822f001e02445f5822d025a292c4e5868b110d04b6048812d045d08b6007809101f208bc2d98beb0462292c44384c915b1024607c85b3001e08b411d80911496296c4e58b13110d024611d8091045e03e4007822d1432091412082cf0a92149c32681f104ba29544448a4d20b6288a167ca3b13862c4c43e425d845e46842ea864d045a003c07c823b048a024412085490a4e07c432b860b0b7e103c4e28c2b148909161208883138e25bc523423b801e08b412080f90b6608bc1188a5b110e093c15f8da115ee28f444b8a36846303bc117422d845e08b455f8090845b08b4117d03b01f216d400785b314c605fe1968041910a13242658a4906f22962007d03b02fe08bc04885230082003c2e18230845f08bc0bf804101f216cc2da847f09ae3b0c1e1864d060a08ea117c17f045e0cec78f8090846308c44ae422f81f205fc020851b0b6616d41c18b6c82ff40ec761804101f216d429841358d1e0d2457b8339049a1a42020c13500823e4c33c83e3048904d681d8ec3026a01040bf8645196a097411782cf1db222d2167c9eb11520c4c8da9068845f131426488c482ff0104077c2bf049e43dc19e866b01de15ac31d8cb504ce20da020c13502fe010411783e30a46091686a84a4845f08bc03d800f01f216cc09a817f00823b0c26186b506263e2c834822b01d646c41228aab068e0b3c59043479b7645fc7b083610ada0f9c3a68a84859f16cc00781dd13363154542424581f2003c2d9813502fe010432284c509222ae430b83610ac22a1c8bd81dc845f003c09a8c091d8505fe00781350c8a08bc1168c090cad04d6096817f01f216cc12284f5012207dc50f906901d6374c09a87ed0ea109165f5834682ff05fc122824f057e0cf408482270f16111411782cf068f03e42d984491d8505fe12282bf049e08bc31d8ec3068e15ac07790f70cd605fa1a3c0f90b661122122c3e31eda2fb44d5810d0906091207cd03b01f108be12782bf06960cda07cc00f01f20d1c1ec83db07b20f1c07c83470a46003c1c18365045d0f6607c8abf068d))) (q (q (ReplayFast.packedGroup 6 0x192c4ac429da36e0b1a128c0b3156909260598b78848b41b453541e7a36602cc07f413581662e2459985b30a022c1208ad1ad165d044e1459201050d04360598b8281ff2a5c5348b71063203fa020d03b0081041655a8e7281ff2a5c1af89ac81230ea44cf4041821a010440886b280830244397804101c23f32020c0ff00ca010412240ff821a024407f842900ca0dec26e84a5049202cc20a8adf0cf2041413d8cb281ff043407f824f00ca0dec04884dd094a092456580b30bbe0cb2082c1051d0903fe07f810d066e18cc0898355094e01d419f809109ba0bd412486c081ff043404884a700ea14ac19f806509ba0bd4124868d11d23b8c8ce409193f211f4126810d100a11f41238065054201941bd820b021a11f4123824f0122045411e824d01fe0b3c400833881ff04d4138914d175630fc1fb80c1036e0a7407f8e671c9e3a247438e7f08ae440209acd6f04a20ccc2fa409188fa091c03282a1021a0c5c23e806501220434261864d03ce01e41388bc90b5225b417b82510c6202cc26080c70a7604d20f3c47d00ca043410584991696357a048c47d049a0434402809083af07840ef8aba825f16bc46d409180ca11f412382a108fa01941bd824f021a082c0eb827b04e202440f384a5022a3a2418f8c09025d0c7e3fd881f078e38da08acadf1516132408a41e786f6130c08a8e8907b2079c55285b10b6a3b5c5ad42cf866643a208ac6d315be0b3c54580f502290c5e2528248812311f4138827b00ca0dec127822b041619342d4856101660c7c5c58adf0afe43e404841d780ca0dec23e824f048e082c24e81d707ee0c5c1678d6e894b0f74128449d88fa0194105810d0c9a126419c841d8c6a0c8420e8bc889330dec1998251071a35ba23ec10d0853044c21484a687b30dec10583d8885301d420143d987b2389a167d1b30a0a2b7a086c42909ae11f419c810d047a0b3c1e983fe88fb0ccc27c84a88893230c0f1889888530cdc26b83dc87ef2eac09d41d78182075c82643a996560d7c5444397838e10a21c6c0b315bd0d2656f832d9f763a2a18fc37b04160f645bb91b3012238e217ac06504a22ec419981d705150a8605982459122223418c81f3816619fc431889106be235a0ebc0c1016a0c3a048ce250be638d2032d03b06920244343847500ca0c244358cb30c0619e41c88c8a80cb0d24048806501c20ce209acb4d05422cca032c135049e091c11e8349012218fc03287df0a3e006c13d81d7071a365a032c091026a08f4032824d1001019628d824500ca41ba09ac091069218fc57b86b30c6a18bc3148633063e0cb40eb81f300ea152431f8af70c66024431a831f06921acc19686290c5e075c0f9807505ea04d2150c49912c104d61a484dd026a15e20ebc687074a1f7c0fe851f2006075c2ad40e189ba0f72048c34901c22d7c04883091dfa21ac15087f681230d24048824f01c20ce419083dd0c5218cc31a83972106130c2d985df0b250e5e2d4812d227d0c165c48b05166645445bc40e1869203844358efd03920c2404882470666093411e8785060a0774150c2a104ba097c30143058412129418280792099046e2eb8b6c81c3038408d839706920ea435b83f7082607b21fbc0e102360244127839707ee2b621d4c091072e093c1d484e304562de40f3906117110ea61cb84c315b10e5e04880e1072e042411e824d03df1e143ac864d025a23f20d1c3a9137d038607081ef03462052209c12f11bd0fde3038d4f0f1d0ea64b0841321622c120d1c091047a0d2408682cf07a6135c0d18f470ce644547858f031b5907be048824d047a03841a4847d0ce620040d1c349021a068c16740e18122091c07081dd03dd0e3614785d283df02440708397060e0bd413d838d03de101a1c6c187075215720f7c091049e03841368397069207bc4fc8b470b6507be04880e1072e042419981ef0186066a0f7c4c301220d244fc826d168e0c1c17a827b049e091c31f80c7097e07bc1c683170cb22e2c7dd886311962b8446b438d8d32130c2588b95217e0e347dd8eaf1b0a3acc1fb8eb0862f35fc71981451c2d0afe2d782258b6a2e0a070c09104f6101c04882f504da0d24123824f044a16e45d580e1057208f4126844909c6130c13d80eb04560afc1e08402857f0afc56c81e6857f0e3424e858316390ae632685ab1b4a1302112c09104f60934015812107a61014048824d0056135c090409186921acc19b831f01220c248c48283062e3b22048c4ef06920cfc19b86b305720a0c04887c9044a352a048c34905060cdc18f809109fd0896338822485730d2419b862921060afc277863f067e18bc18f859f06421acc1ee84c307fa0a0c2d385a104d63b2406082df074202c42c382b90b6604cc1c68fbb105e3ad22d0c6290c6a1076134841c89df0d2419b859f0c5213bc1719083057e0f7426185a10b67003c0f3459f8692474c1a4828b06920bd419b83210b3e15e22d0c38d1f7617dc5c5459f85ea18a431a841d81f210722cbcb6311822cc426388da8b270e347dd8ea08b0f0e843a18f3d089d15e619b8287063e09aa2a4c349051513fe76484ff04d514a601c8d92885313cc780813a884f109c01584288a173344410802e8a1341040478f7f1e721422210c6711f321d0a1d4c421018d08963a183a91b12089416244ff894a) (ReplayFast.packedGroup 6 0x434c020407580ca0c7408a85aa808300c418e852b0082200436580748083030414f917c803700841a6806501662e2c03280b3003600841a6810915be043c2ef8fbb19c601041278da10c7e173c12a8f6122fe36ec1f386310c4a0a94248829c821f006c0328021069a04247968040821301940598021069a006c18e810d021209540878fbb17062e244df85671fde40ba087c01b049e09540bc41098036093c0be8065016600841a68b8902122e0c2b3801b049e3eec018831d069614ac7df85c1021e0a34089417d87c626aa096c2990225043603280b300420d34569410980ca008400d8f2d063a0454127878100620d2c1f1810e80370194010834d01662e2c00d8065016600841a68fbb02120dec56f85df049204342d78eac82130194010834d00360424089828d01663eec5c4883116f1044e1238031063a019416580b705de104416281af1b0d04260598b8b016616cc5c48b83137e22fc569410583be449a00dc109048e19342b98113067a006c08241138c9a00841a5841c820b042412381050226137426b8021069612ac096827304ee22bc6bd8411009e0fc4201412d80420d3403286890c9a15cc123834b0b5216ac3188ef519463d445d884c105723f4417790070f89044e326857300420d2c089877b07ba0cf40be811d2299041632685730212091c03280b300420d341a5863f063a00c40758b4b0036044c26184d709ba1a241248105220e07446c68b33200e404458241058cce193489f8cd1020a18da084c06500420d340208021025a0cc4137824d047a019408441179a2a0b2a084c6670c7e142c53d81ce803700841a58117021207bc00d412d80ca00841a6812d008101d603a828482fb19347ac840500ae1e12096c12d02f3019418e81150062042408b8758825b019418e811500420d2c018810f09ae04b2087cd9f100201d41428aed021e0dba0a9ceb7032905260a48151028e35720a4cd6502923812096c02106962d2c089411584d23c541654113a0ce12e487a913f08d6065a087c88118e500b6062802d11dd04162438ef5032903fe224885081c313c4566405b95ba081c2af4041816626fc0598b8915462b4c8858a7c80430104010851f01fe016c4f1849680b7008407f84dd0f1a008407f80410a3e1a0c26e85550a66038412790390e5e019405982470456016c19c81e701d62ccc4c6847707fe0f0424d405b849a091c28f86350c520c841998105021e016a070c041004203fc19b817901c103fe08986b3049e0084397806501fe02cc2ef8fbb0b663a82089c0210e5e03fc2ef806501660dec1a4410f814a02d40cd40ff808218fc07f8667063a1acc5af8205049a042441040ff808203fc19b8fd9067208f4126810903de081207fc64d0042010431a810501fe038401041058a66257c0f840ff821e13840be402180420c740208fcd03b9024658f81150b6a2c92016c0c51651008602082050122008412382ff234e22bc1414021812200b44fc8020805b0f5474c402180ca0dec0108091005a0a8c0f988fd016629cc5bc80ff07820ed41e88fa5020a2e0c2b1857d0b0216547528e6f1b9616f415689b6820b0dec08240ff808201940108091016615a45bc837b03e600b415188fd075603fc147860304f609d40968e3d170503fe1bd8b7915462ccc07f83c504a239b207fcaa7148226548858afc812301940108091008200b408981f301fe02cc1bd89f902a507ce03280b313f22b7a0a9cfbb0d2e041209acb2b06762a22089c24706c103fe01088fc8123010407f813513f200ac01684450ad2019405980911f9a091c857811307fa0f7209ac0ff0772008489f40ff81fe00840a989f90269054e2b884ed0b4504d603280b31f762b7c016837b026a3f341518104826b18d423240ff93f203fa096cead1d4e39243da8e6281ff0ed41de8065016600841bd8adf06aa03fc7dd85b31d5903fe1de913e81232b7c09a80fe804301040108091025a17240a991e0825b02442ef812d008200840a9c3d1040904b602083b7040902460108041012204b41a786231e5504b6020806500420814059802d1ea202448d38adf06f62ad473340918082081420f802b1dea066a010c9f900423c6c2728021804202441ee8fcc8123019402080210f96054c0f98ee9025a08f413d80b305462b7c209837b012239f46e782ab1ce104b6010812c83e70084203412d80820cfc19b81090c6a18a427e40f985aa0c3a048c37b13163aa47558dcf0862265a010c15300820814016802b00423f3412386350c5218cc1df83fd02260d9418080f8804301940a98041025a15a4244802107fa0efc74c863305ee0cda010c0410ad20194010802d0226093c17b4021804200ac261806506f6054c04780410c7e15c40598adf0ad212246b4877307820ff418881f301220a8419989b11c1e0e5c09d87b91d450a86575833e825b177c0158b470912193409641538082054c10283b51e4213940a9c153008208140168f51234e0bd47e641538c7e42dc020820502a60cdc12783b51eb6019415082f7845602cc18242a187760ed4150864b0cca109a0a9c6290d1e205c0a942f588d242dc2ef862920a1054e26186290622010410283b5077600840158065098204ac1cb813b016a029475180eb09c6100c03581530cfe237c1a2888e859f2cc48b08b2c8543)) (q (ReplayFast.packedGroup 6 0xc3c6d88e571ca6115416280b9016e35c418f8e1f07ae393419683008663393471d82b91fd200f2196c42d058a0c3c6d88e57064310c472a843521ce394218fcd71061a395a18cd0e71ca90c5e05a87e30116433c14f430f9cae0b1472980c91ae2032c70f830d895e001470643059ef234da180ce571cba2f1c2f99022858b0b1417bce571cb6151470f80cf01a60a22162ce5b1ca60b146d882f71c3e033c150c2f90542395217cc0cf1ae200cc72b8457172e395c05c842d086a2b9472842f780fa018c72b8457037a33dc7c382ef1ae2034472682f58be63972177c06b03b202d434f8c3704af04f412b42e59f4247ba162c0cd01920a2215ccd71177e38ea159c69f178d0a9672b8c391cb90a8e0a78dea854335c40198e5708ae2c5a14fcdeb05373954147c19d01ba44c2140cd191c9509a62578edc84b712bc70642579c3e35c476e814b176237aa12acc13182219ea129c9d521723f9a128c2970591093e2e8809b0871093647c811110ed021e00d8f1b0d06155428f8ec502460d6c12680870cf2155c659830b06120b8c10381c70392101c035827504fe1cbc43b8df31bde37ac6fd8dfd1be2377423082150b320d04600424d849a09ec203424d8d06155433c8cb282db05b4123c4a11b5107ce0f98a148487193c05e83588483090413a827b095a391472e87b51d4109066c085951afd08f675e86548477095c121802e8463121403742218c6e08840738766845b036c5ca8796845316bc1e541b5836a089e06e90fa843b087400d825a844708cc00d89d0842319347ac420d896612d4110420588a610bc23742019e8a3e74153842d1dd107fe1b4901a8293052427541a3834606d20fec05d00c635e200ec029003a096a0fdce5308c2396a0d1c1c51edd043e087879c814f3f2c0538fff0515046626b81a302320f948a441f3944a16bc50e405b878208ac02d41f188f600ba0f7c05504b5079e14c916883471bac3ad411d858e22bc140410f821e3f9a04dc525013643aa088c0b3017b003c05e410f81ba36a2084cda9089d02f605e8659021201a429181110706353c3b44109a0da184a05ec7a500d3003c00d810f017a01a4084410f821e0422034c52100d1035613685ac817b003c100808680d3196403483fb232d021e04380b28147158c0fd4087801e021c03a8244810f003c11d80d5010e2ba4265903b114d021e08e823b098602f406a808705f61d94118838305660f9433c85151e1a028c8ab408783ce035411d801b010e1d9417180a703de41b44c381a3122d07be51385fb1419021e261801b03e2132c0438878823b035411d80bd003607bc4f38ae90996229c0ff811c83df07cc1a881ef03f907fe03d847f1ffa0bec1a8828121ba1abc05182c70ce207fa0fec1fd20da29c47ef8233130d07f60fe81e70036289c50f846d00360fac2eb8a2283fb03548218b5c83f708cc2bf41f381aa08ec00d81f10996410c46941f19286283410888c483df0bec1458283196243620f3cb0101aa08ec0f781e706122ba426588a703e2421a0f7c0d50476079c18484c303de132c0f89087010f21944298233010e10246d741f186a2461c43241efa30e26a20f3c30900362834265876510f1075e1a882fb210d02f681d80bc839f0d441849086817b003c05e41cd8612180c0fd8cb31b8a1d0a06ac00f01aa3cec6ba837901ab01d41228075017a03540e69187232e268407d88f081ab073400d8a1701aa25ca05ec0bd00363f0c8cb40bd803621e405e89f6834708cc0438dae81c30d5c0704025890600920cdce130619065e28d9134832b11fc116417d88fe2f720bdc01b22e105e61ae8e788047013c011415387a6088a096c2531f1104768c3899681ab19548c38daa80ef01dc06a411785f2137c1d141138c6210f48a4407580ea2afc1208075016607f4089800f0caa19042c78aa4822b0bec5c04113922a01d60868075001e043e8368a93232d043600d800f021336ac32a40758476130c03a40c588d63d92061c3870df10306043899e81272a0c2078a8c80a301440bd40858ec20b9203ac3e30b1501961e0820c80b7160481b856316f9010658e84c716a900b6017878501b612ea010c3ad0a51006e0328021069a00b4059801b021a010414691a7156901065518eb914f900c60eb809303ca2502016c02d0036091c2e582ff059a00c40d7802d003601d42878c21005a091c018801b0b960bfc166804f05360082016c31d003600b4020824f044d010600d802d03ba1a0c28f863f00ea0c743338021069a01941248085098601046c7846b0aa9010600d802d0c7e199c0ee806500420d341248085098631bc203402d80ea00841a5806500820c746c780c5018600b4234846b022e00a40a9852a8083006c539802106960d3403280411842016c08480eb0181016e34184e90a36016a084c0b303450106010801b0082030601882790c05010603a831d003600841a58065066a367c7df802d0081024e44c81d7123d01d618e8667003618fc0608075048e024c096844d006101d6060801b00ca0c7431f811503ba355c34180750bba176c2fe82cb0efa3454142829f1e32074403c82288183006c010834b0182091c17f85cb025a00c4166804f063a199c31f850b0ae2047440040c180360c7433380210696019408a80750bba176c1658d151e32) (q (ReplayFast.packedGroup 6 0x5c728801b05120a0c025819d1b62005c7288e4d000204f41448e5d0be6394c22a8deb007603242168283016a387c1fe8ccb1caa0ed402c873b1ea903267d8808a809701341fe80db15ea04946d6820d02a5005e6d8801700960b8c6b8805d086a00fc05a8e1f027a03446438b970d3a1a7c29f8f97170e1cc40ce900d036e403c29e82b08097005c6b88e4d1b620acc21a86ab0e3a1cc401e8b8d054e0aac71d82811cbd005e6d88017009638ec72e857b1ca610d401f83ad01920f2a00bc0cb1b6209ec00b8e3a81a3116422b8e5f0ea6396a00bc0b51c3e00040e2801708a2116417e86cb0d9a03e472f4017816a387c0e28e5d0af610d401f813d01a20c045c3853f0d56403436e8703035601141e78deb002e03dc11c40d1816a387c0e2801b078204f4000819d041214fc0cb846f1ba21c746f5870301ea0f3a065ce5d003636c421a803f078202d470f813d0002393414185f3038a0a6c238871b1f2e2e1c046819d054e0aac10482071c96065c343821d1ba23e4410f8dea816b04f405a8d7102da38340a3813f1cb237ac1fe80491ca6394472b80c3875a006c06140c9860a1bfa061c0dd023e04940ce81af091e36c421a86f4816f006c09140b580d607640a88e5904d207ec729814b1bd63b7406d813d0036091c7288039197e306a033c43108dd008600d8124800302d406580011b62032412b80011b6203246b880cd1c9a008472d80cb1c3e06f472b854500ce08b405a80b91c9602dc15380c303fe393a05cc05d037a115c5d4900e816f08b431986290c6a02dc64881788003008472d80cb1c3e395c2a2845700fa0a7c237871b0e323e5c05c808b00020f7a05cc0b91bd6019c05a819d1b1902e672b80211cb6032c70f854508ae00ec0cf83011ca202e45a1808a8173019c72b80b9085a10c48618e54819702e405a80b70736034c6d88e4d0442032c35580b5016e02e41cd8db1019e35c401980671cae323c6e4808d1ca2395421690c2819702d405b80b9073636c40108e5b1f42394c17b8b1901c9019e27d80df033a395c0108e5b08ae08b405a80e70ef2064c727836d0386392c0338db1019203340658d711c9a387c65d8545070e1b5c12b81ea80cf08b406f819d0ef2393c07380b503260db472580211cb6070c72b845700ce393406980d11c3e35c402e82ef201d019e11680df033a039c05a819306da392c03f87791c9e008472d81c31cae05346b880cf1c3e15141628387033e07ac6f5813d0092019a0a6ce570042396c22b80331905037e06f802105ed037e06f8e1f019e05346d880210542396a072c2f91ca9037e0a68db11cae008472d8457045a02d40ec8545037a039470683011ca214b439687071f1a1b647b481e91bd63b740a380df1cb10c0621a8b43170d0b160108e5b037a395c2a284570da21cac297414d9cae008472d8457045a02d40658e1f0a8a0534072c0e5037a04ec296813d0e0e1b640f4414d9cae008472d80cb1c3e15140648e0d1dba370436a869f0299088611686330c5218d405b8c91054e0aac11042a59ef234dc72940779b1613ec286882d1ca900860108e5300ee39440648db1007e395c21a8d370e161c5c7cb8316804301dc7288e571ae2008472940779cae0a6c03b422182f2392a0a6cc4d1ae100460dc801080ef01dc11683691e6d01de11686330c5218d472b80b9016e32446498e4f058a36c403b8e1f019e0f5c6b8814d037e3834729816d186e1a6c7bc826316320eac72a87b7044210b4198416d827a2d2a0a6cd71006601f464140779c9e08b40ec81bb054a35c406883a100ee39642578e531c1a004409f8deb01bf006c06f816c80ef0a946b880d11c9a0e1c0dd82c51b62395c05a854700ee04f40a681471bd62ec4706407780fa3dcc3eb80770ea90a960dd82c51b6201f472b805d00660a9472c82f59e962ee2162ce57019203340658d711c9a387c1c381bb054a01cc72c42a5861a394a116ce57045a0a6e22a8e52845b0a6c6d883011cb20c3c6b880cb1c3e054472b8547019a393411682f5188d08b61528e51053636c40658e1f061e35c41628e571922324c01a80371bd638ec72980051c1a12d4259822c854b0c0472c830f1ae20a6c6d880cb1c3e054472b8547019a393461686a10d4a1b5c38082a5015e07ac1c283871102393a14dc3011cb2395c18f8e51053644f4729429b853e02e416280b70536387c1eb8e4d061e0cb46b8431f853e02e416280b70536387c1eb8e4d061e35c418f832da0a60a9c15782ab1c763454725432188a6395218fc29f01720b1405b829b1c3e0f5c1878d71060239646488c93098a053c6f580db096a12cc5ca879706610a7e1628e57085a0c8214dc30f1ae200cc1808e59058a395c2a38bb90d3a1a947cb8701053e39441968e57016a1f8c045846f1bd6114c14d429f861e35c41808e5900662ee435287010d3a3e5c72b8547058a02d421a8b87040a1f8c14f430f9ca603246d883011cb20b1472b830f1ca20c7c196c42d08620c6218fce5708aa033c70f83011cb20b141ed871d0e363e8438b8f9717ca0c5e0648db1019e387c3f18deb016a022c18b819d09f63632187c0cf1c3e03246d88e57086a0cb41ed43019cae394c1878db106020344726831f1ca210d472e85f3065a390219bcfa11a6d0cce237832d9dbe34da18fc3fd0603) (ReplayFast.packedGroup 6 0x395c72e8c3708aa030c34d871d1ef20fcc1fc8015095a00142348e0d095e396c02680091c3d01360128deb033e1514033400984be09947274005802e00247838455004a37ac00080052322412c70f8e4f1cb61d143db839105a610b472f86b91c9900fe06c86cf209500e66168ced040900960128e52804f00e45dc40259cae0094728803f004e14fc22a81270665009672b8077080e009401f804c804b394c03b8455007e009c29f800101620ed40128e552016037c6d840b1891e394c03b8e5908aa009c29f8017099e1c943918f790e3a2c6472a80b70a6602c205bcdad0aad02c6211842d08dd01de01384e9007e13d405b403f807e03e202bc42d087e0c84237403f804e067429f803f1ca2015c6b881ab1c3e395c033c017186e039c3508e5b0dae0f3202bc0571cae009c01f8e5107fa067429f801703b2155c0e88e5308aa019c62e8e0c80cf06e46e080d70da100fe0338e0d033a394c1d68077007e005c62586f51ae2123c0104077886a395a033c19d00ce1ab45c38e5680cf0674013853f002e1b5c6e080578356387a026c07b016d009e0268e591cae009c2a38e1f01a2396c0e58001080e059c06940279cae019c2798e0d0536019c0688e5b00ee394402b8e57016200046488c931ca6009c0df8e4f01ba06ac6c58c951b9a06c44058dd109f61acc1cc8e5517222fdc2188db0804f013472c801701ae1c9401384d080cf048403340d79ef23d4c1f980150261019e72b80d11cb601dc7288057009a005c6b8812b025e36c406b8c3701ce060435281d50e020a3c72a845300cd04be00b80011b0e10b421f8e5508a62fea095cd711cae034472d80771ca2067407c80e7802e00cc61b869d1f2e022c813842d063103460268e591cae02c4068819d01ce38340108d71025e04ac70f412f81ce13cc706412b837a260a073c04d0256039629384b881a3013429380771ca2015c05880d11c3e3bbc25c40d1809a02c406880b703b241f206bc0b11001034603b8e510162036c0684077809a396472b80b1002e01dc72d854108ae039470f80d71c1a00846b88c2d0d521a940ce8701024e11ba06bc4570a820d9c00b86e90e0e1c7c36c846f01ae3702072ce5700ee396c22b804d1cb2150400b800101ca38340e081ab1b16071427d82090a5a059c3968d710d3e30b2072c0b10002055c0e380210412039c6b8407781ca387c0e5807702ce06ac8ba407781ca387c72b80171ae230b434d870900ed03961e0804d0162039470684010043036c0248159004103960728d71024301ec058801b044d03960958e57009a39642a381d90162005c0358c2d03021a8436b8dc1033a02da026c4e50099035e0ce8126818735c400b8ba8809b395c06b804d1ca203946b880490186394a072c12101c9049e000842d086a361c6d84121802e0134728819d18a603e60d78db0809b387c07c8e0d0036013207cce5307fa00146b840e5816202da06bce570162005c00080e51ca2015c1fe8d711ca606ac10981211dde396c06b8e0d0ede412a072c0b101ca35c47298e5d00360eb422a8123033a06cc6d8803f086a2e1c06480450d561ce4381822881cb000407280e7802e06740d98c531b61034600d91da8163135c78d84d718420ffc1f1849f1cba396472b848f002e19840588e53080e006c57884b920ce034407383188163042c26b866118420ffc1e983e300ae397472c8e57091e005c3ac8e5301a2039c72a84251cba11a400780b11f76397a073c017163210c43878db10dca362426785471c3d034644f88a50b622282022c3ad0e163e8436d871d008a38ec13d8e4d0be6390205ac0b52376232a05ac5b1025d02c672e8acd0b5612b40078b82802f395c05a8e1f027a000400b80d101ce02c46b88cb11f96147439e82fb041502c607380d1002e02d470f813d000202c410485510a3a39646c382a28163039c0688017016a387c09e8c930392071c0938e0d041605040588c791bd5039e0688e5308aa005c05a8e1f01ce14fc07c813d0002034405a8e1f01ce049c1038687070a324c648801701ea0a9c85682c30582393463182b8824f034400b813d024e32c47e5872f184242ec00d824d024637aa093c0b51c3e071c70680d1002e04f46498d71098a05042a98deb1b123cf409384d5024503e66cd890b085a014c2378e511e4a1c7207accb108563f2a073c0d1016a387c09e800101cb071410440d1802e02d40d68e1e8197003c2dd404b9ca62c641fc8e551aaa12b2013c00f1cb9005e05a8e1f038a05b4706804b1b6202d470f80171cb213146b88e5d004e032c72740279ca6034402f807d037e009c72d87531cbe12b41728bce804f394c03e8541004e1b1c72a80df88623b82013ce5f095a17b41f44017802e39440b68e0d016a387c09e800107fa35c40a08deb004e04f405a8e1f002e3944025816d1c1a0ff46b881411bd6032c25080df074a02da06fc0b51c3e05b47068001027a005c72883fd1ae205046f580d383560822065c2d3072a0e02026c0db048d012e00b8e51027a006c14483fd009a39640258e0d028637ac54f80b51c3e005c72883fd1cb2050c0d58dea8097005c7288289050601340258585047e038c5eb404b816a387c0e38001027a394c22a8e4d1cba17cc0258209040e14fc1c28c390e421bec176404b9926324409e80b51c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x44940c680170a2e17247b58d3c802f00940c78017073a10440c885c902c21e5200bc0170a2e14e2012c0170a2e00940c78097052e14e406340178a1a005c28b81910a221234012809d03e100962e49124802f006c0d440158c9a03bc26b9018802729e42d78a688023013c06e81af023d00360fa835105f62ed484b400b817601b2004c95d03e500168008037173d000600080091c3e067400a81ad1b6100060058e530012387c0028e55004a37ac00b80011de235c401a803a8003395c0048e1f0016071c72980051caa00046488c930a7e00340ae80111b6210c48d54011996203d42218d5a801b395c0028e551ca6116c6b880091c3e001472a80251bd6005c01a803900de3944352870108de10b421890771b61002e0058e0d000a39547298b19004a37ac06c80051caa0ec422d801700021c2c38787171e0e106482591911cb6393c1c88ce7211d002e72b842d000a39540048e1f086210bc6d88e5100a6418a004ce5300ce36c40048e570a8a06f40028e55002e00041d8800d1ca2002c72c82630e1e3e8436b871d00262fa2006c0051caa0ec40048e570a8a1174217846f0e3a3e84131400b80ce36c40048e570a8a06f400b800107fa030c36a871d002607a2004c0051caa00242298e568013004472781bb001239640028e55010200946f580270016018c729400b9cb6002c72f846b0022393c0dd80091cb2001472a8081000229fc37d80671b62011c006819d01420a9c0e880c705aa0c6c726400d8376001472a80810e2a1b4400b8be91cad002e005800c804f35c402e803505e9002e0058e510022393c0048e591ca6018c72b81bb000a395404080170002151c89c8bdf0e02004e0ce80572015002e0048e59000a39540128deb092a004c02f800b1c1a009c2178e56804f001472a83af004a37ac021801707921bfc38287090d4e105c08084fb033a4652009c0091cb2004472780051caa02040dd80271ae20ebc0128deb092a010c00b8f871e7e117c36187031f5e1b441e4842d086636c40238cb11dd206741538bf5179a393400982bb052a392a013c05d1e96009a008c0091cb2396c0028e55004a37ac00b80011cae019c2a38db10722397c0088d71006a00e45dc8c471ca21a6c35285f100a62f4c3808e4d00ae029415d8051054e392c71d8217052900460028e551cb6395c0048e591ca60ec403580010722397c00882411cba39842f68fa10e3a4772008c0671b62396c72b8e5300c6011c00083911cbe001472a80811c9a434417540099cb6394c0028e55004a37ac2578b19007e3832002c0091c3e0014006c0671b61001672980051cae11540048e1f001a005c25780111c1900160158e57000a394422a80091c3e10b472d8545066500ae72b80091c3e0014728800d004a37ac01584af1ca6383422a8c1b007f3c247b4402b8012387c72b80051ca2005c72d81bd0a8a00fc0f4819d196235c4616802b0d3500fe01586d08013395c0028e51002e00ac34d8c2d001235c2015c005054a3942004c0091b62001472880471ca6397469b8045085a418a004c0051ca2003400481731ca6395c00a84351a6e11540ce8fa10e3a407c3734009810635c40028e51001a00946f580171ca608c434d8f791ea6306c05781fb2252096a002c00d001200146d8400d801a396c01f819d005500fe72b8e59007e36c40068e5b08ce14348628e51004a37ac00b804b1c1a03645e682a50d7d012e01f8db1001a396c41481ad1c3e143423390c51ca2395c72c804b085a41640128deb092a010c1d583c91ca61c0c38e83da809700fc6d88e591cae003472d8829035a387c2a3850d08ce431472880251bd6125400b842307563654729400d9cae00fc6d88e590816005c2a08077016206b470f81bd009a07a436a86d10db21c8c380800d1ca210fc35d804b084900362a08017037a07a436a86c30da200946f58da3001600341ef40b180ee00fc6d884071cb200946f58017196210fc728912b092a01ec4224077807e36c472b84071cb2150422b80251bd6005c0ce8cb1085a10fc7288043092a11bc38e87030e460f3c03484d2809b150c0128deb002e0eac1da8e511ca612546ca403f804a37ac01f804d1c3d00fe2038e531cb200946f580171cae00540ce80771c1a02c40648e5b0a8200fa064c50d08ce3c0a058c0251bd6005c29f803f1cb600ae286880b00563bfa01fc455038200fa03bc1c510523bec77880e322ca3d92033c0251bd601360cf801480973de42a08e55002e11a47298e5f0bda47bc2cd865509a100ee8e0806e802b395c00a8067009a0ed401d842d00ee397402585ed11fe397a025ce571ca6115400a8e59002e012a03bc42d1cb215043db8e5a8077395c7298455002a396403380251bd600ec000808b01921aac3588fa10e0211bc1ed85411c3e396c1fc87451cba17cc25682d51c99019e0128deb0076395c72a8ccb1ca5005672b80251bd600ec00b801507fa013672b8e511ca62e1c19b86aa809711cc38e8723001e134200acd7118a639446258431000a3952004c009087e00048058025223e0004029843f076a0fc48058fa502be173c0c5823b0ec21622004ce5300a610fc000900b1f4a0ed40128deb002e0ff426b8d711cae39741f8803508aa36ec03780e90d363de40c5804a800b0ed400b800100fa0ff47298d7103fa) (ReplayFast.packedGroup 6 0x15c13f8639170600040688cf880af007c31c8057061203245c180c3019a2eec00080d18b3233aa064c0c9001e0336642827919f103261848057003e030e1158bbb050d015e18584e5141604dc33a866f0c32187c0619074803f09d420384e504e60c2413a82d10cee1884337863d0cea18fc5d3826b003e00a409280971696309c0a0805706f619fc6724019842e1b7c00c40ad815a07bc00140c58a9a283201dcb011e5a00ec22082ff04961abc0bd40c383a20d4a05ec817035100c60188200817700c478940b78062118a058c03104c902be0188d1c815700c435e40a980621c52053c0311f0d00660188018807f029c00889a3007e2d34053819b167e006c36440a7807e2d340538b0b003628043788a56807f02a40888b3f007e295a054c01b1401029e27388b88123024415682af1959024663682ab18e1023e33783a7177502066ce8335071d01fe2c880ca80fb05945a5406580de165c0c180410b5e2e0a02bc2d10d5e0b2a028c3c104c1013e0758064809723b44184031806208bc01886450f9d00c6018804f00961d5c00d87a100fa02a407981a68097006c018808f0152012c03e8357034e03ac02b4031810200c4028801b0f0d0146054808100620144682879280a300c4054808100fa01443a781df014d014627b804a806301f403f8d2f0062006c02580510e7e1eaa028c04b00620d5c04880a900a220343e180e11a863cac8dc8b15098618946eb843b1011014668280a88063024405480311a0a1d7a018c091003601440558031141902ae05481df00fa029e07981a081234014025408f80a2013c03e877701561e82040c08f0102201c0088090811f023c05340ab9a561f52047c0a9009e1f846828813064e012c02881990156023a054c0510f05029e00d87b2811f144c559404b811e013c3ee80510efe01f40d381a51a0a03ac0ef880f0ed6424c025408f80a21dfc02787dd00fa200c682880f034e03ac78790650ff1012e3fc8d2b0095014641f804f200a014202dc0f71629014602881dd0fa601fc053836280a3023c028805a814f1f843e983730f9d023e0c2808f014e0dac4de9096814f079c0c4824f011f199c028808f0cfa31dc6f6405180a2468c040807f1046340441a40519026199428c8f9f00a1024667787fc811f20e44098d090fd1016e403808100fe140c78287d280a31fa46848838809f428441f404b80361eba022cc0b17f217c460a402f861204f40228efd10d60ddc01790151602180c0ee820922ea431c144828b04ce4264201402f8e5e04f402284751cf600bc435837706121a1458086090cba180c33c80a70096048c1268dfd1bee045c00785db08d2031416e8df507fa40c4520906913c9012e34283090c1219e4301886b06ee0dd40e684e90bb60142022c3090c06011418486850bba1084304404585ba0c243428efd0c12180c3a1807904ba097a018cd050ee900564938aa703c62b9a008c01115a22d2c00a40118022317c00d8ad101620f940228a9e802300c433c8011008a02c41f28c21053a1abc17d8c18806302c405a8011006202f402d4045809e004405780110162006c05a8031017a0bec5c1847f09ae0ad407583c1213a16bc0ca808e806302d405883e316f202c41f18139045d00967fb82cc802302d405883e30492013c00883c320ca02d456880630162135c610848f0a7e02cc0f68fbb0bbe2e0c26687230e3a00948208e951d423a742d7845308e5009629980b6802302c400d80bb0b9602d4568806307ca0f4c26b8c2108fe02cc0488031056a012c0759041004a112c14c82cb00220112012c37b15be02a45148e81062a0092018c0b5016602c4568806309ae082c0188e310186128c6f080310416018c5a58e030286237a061cad1003602c41f28a9f18bd024600d8ad109ae04b426b8f8901d602cc00d8ad100c6042c0c3813b031a32541bd8adf1c4e383c7428147012102ee05980bb016a006c05883e307822b445c180c3231a29e484e807720d1030e8c68a26817702d456880b107c6006c26b847f017628544658a6906260cac07580f3056a252a05dc0bb02722d4c81f8b4e817704e432b84cb00de195205acad109ae11fc325837d0ce60d0a058c4d707fd023e5178a26809f135c61086670cca19b43cc9041011e0dec0588f1f03ae1994820808f0cce013c0e990028163135c3338c210cca19b43cc9041011e0dec12e862308fe18bc3158a1b04222bec08a40af8d0a31da054c32b145102961fe9018806300c407f40a183ce077204ec6350649025e5fe8bff0cf5024e326877a812321e43768892810f2d2c7f684b88107003c11e407780de006c00480f7012203cc07580771a4a02a203bcd2512a6252a037c0b5119e08944634067803606d2031c01b06b1015e26c86730cbd014e0198c4a80a31a1c3d6404f8cca1422020cb0d008101366d983c113260cba025c47f023101161798250807f141c03a403b8cfa443201cc86312e203dc4cf402b80562612017c02f09ba021a017c6831f2214d429b86ca804b024c54e40178036005c012803905ad005e1f08517004a00ec00b868303ba064433785c9224a34f40668603218e00bc19182d8805f06441e8802e8077006c01cc1a9083e4162013c67b0c420dba012c027004900ae1118a68804f199428b85c920aa14340d440258b92)) (q (ReplayFast.packedGroup 6 0x2600f8cc519e217cc00380050cee186c33786390cea157c56e8555019e1e9c1c883a319ca009c0078aa0800b0014003c01f215500167998061003e00f4003800500260024142863b0c7208ac00e85f318ca052c46f90a31199007631d861d0c7234c488b80768013004c02c8061007a001c002863b0c7a18fc004801d181616340918081021e27d200ec6770c7619bc31e86750c7e17cc2f88c6504aa329469f8123204a02046dc80db057a025461e8cc10e66051405c8d07072234ea009c059007a001c00286390c7a18fc0098c9d0066302c091801d033a06cc63f840d17c100ce01980130c7618e403b8d3080670014068401d8c7618f431f8123010206740d982a700662f82009c0050c3a445c00380610be217cc02c801f007a001414286770cde18f433a863f194a34fc00e869b178e01c45f180350026095200ec05d003a34ec22b80b10152341c0e08fc1187900767c186770cde19d40e585e708d6341c0348255006a01c435186fb039618ec31c863d0c7e018c126838503f20b9c3d382a71982007410c8c3f23d630f2034c01f0c7619bc31c863d0cea18fc091808103660b2416d82f100c5018603086390c7629e40888a6680c3007c00287d10c7e3e2c513403380662e6a02cc01f000a0a2201ec03d0805014e10a80610c7e279c31c805311be3b5432a405381ee03b405d403d801208ac1e08bb7000e18ec31c8bbd0be6003c5c2903716e9004e0d981228013001406b4007803e335c5d180070d421b5c0028009002600f40ce8cc500a618e400f863b0c3a337c88b806e80a7007c0b7815b02d2336c6118c69189d00f6009801f19ae2e8c0028c8d001218f431f8123003e335c662816f02b605a466d8c23189e3f6c0dc838900e5004e00f8cd71746001464680090c7618e431e863f17f2004c029824d003e335c5d18005191a0024009805317aa2fe400386a10dae1a747cb808900d2234401e8cdb015a3312029c01f17aa001c34e8f970d3e18ec31e819d0e82314c0299027054e33342168cd3076a31ec873805919ba024422b80af1ff63322009c01f17f22e8c03e8012811318e431f863d003e335c5d18005191a00244688cdb198a05941a88c2311c23f6c1c4407d803e2e8c003869b1ea6234400f8cc519b605940ba8c231ed2313a01ec63b0c7a18fc5138b1b01f62522009c01f17f218ec31c863d0c7e093400f8bf9000e1a6c7a9801318463da40d68c4e8027007c6628bf900fa234466d4009800e1a747cb801f198a00245fc814f0282336c03e8c22801304f400f863b0c7a18fc2c68123033a00245ea8033170e022c666842d068d002609e863d0c7e048c00f83ed0366036c62781451845001e00f863b0c7a18fc6438ccd177e2f1c0388c4d18e22f5401a813d17f23314040858d0246027c1a34005800a007c0038cd701c6002415486af1971002600f8005000e34c4044826f0cea04a40464007800a00f400386af0c7618e431f80370012003c5c180a71f16004a053c00f0c7e18ec31c8009003e08cc5ba85f30bda177c6704037803e337c64282a91981001e00286af003e001433a803d058e02340038036811b18ec31c800f0205001e00f8cdf190a001c2ef8d3e811300f400f828a807b09bc10d8005003e1884337863921be3b247df84810166030c0554037806e09bc5d34037800a2ef400786390c76007c5d18bb70be62dd431f8675173204a43f34005807a2ef400f8005007a164433a8d311a3e100c67c826f0119001e01b86390c7e17c4513863b0c7a435c03882330d4a2dd458d870112d2451c5d24005803e029c1338089007a164431d863f1a62347c426840308aa175484c8007190a00dc038869b0d3a3de434a8e611a5a467c78a8cc1026600147ae8236814f00f45de408d859a32148cf803700e234b480e8cfc811300f400f8cde80ff06fc053403d80fe007c01e826f198901fe03f801f007a2e8c2c88c71177e1a8c37780ca80ff007c01e8ba319ae164431c863d0cea333c201840708aa130c03f826f000e31c45df80370d361a746638f791f2e1a5466983f5233e0ecc5ea82cd1e2a037411b8235011a02242da9113018102b600f816f02ea05945fc8c4f18461f8c0cf846d1b8101fe00f8cc5007b164406f807f0bde17cc69a8d170806038c01b8bbf198e1a746938f9708d2467c5f0803d085a2b9203fc59101be099c31f801f0c76039c145807f0e4e1bf437b86a505d201c45e382a7006a02b2073c63901961c9c37e86f70d4a0bb46268385027a018a071cc7f04de33c206fcbb70be616444988c49176e17cc00f863b0c7219d431f85bb16ea1cd47bc8ba704de2e6406f87e7059a2ebc8cf8e61176503862bd8c4481bf2e642bd8bac81bb007c0488bd517960aa45e8402382d2008a06cc01f199a333c63888251919035e00f828481a7325c2ce40138c7618e400940d18c3a445a066c59917050326602859917e5030e31c8fba81572b7c68540578e2602aa00fc0c304e6007c02b8ba704da31d401b859119d640a467840c38c3a445c00f4057803e187430c82750b5100ae834802a803f015c00f80c30c72177c7dd8d3e818718e400f863b0b65015e00f800f0bbe34fc02b8b7f0c76044408d8b6880af18ec02b85d702222dda02bc63b02222dca00fc05704fe007c5528cf900f6124c32b401f803e) (q (ReplayFast.packedGroup 6 0x106c00d802b005a009c834405f805603ec01b402780361e9489980eb0836009c03540519f6e00f201fc533007d012e0c6803e805f006c0174041803600aa01dc3150626010200bc0610466018a00ac0110096172c8b18975160208ac00b8371006200ec00a818d007e00ce023914b00990056007801522a200ca00bc01b002e25d4018803b001e159402f822b05fe329c301867322aa16040d4805080bf012c17f841080970bfc0254033962a2ac478e8032802b00541c5805e80970a34018803b0096003e0078b78801b003c0064077801e237a00ac00f002901d60078b8280e7003c4eb4071801e1f9a037c00f026901ae007887680d3003c7dd4067801e20ba032c00f1481018e007899480c3003c4f2405f801e2a9a02ec00f133d016600789ba80af003c4df4053801e2e2a026c00f160901260078aa2808f003c5994045801e2a0a021c00f131101060078a30807b003c5444039801e246201bc00f12c100d600789708067003c49a4031801e2e22016c00f14f9001600783091666006c0158fbb000a15ac026800f06123eec2ea856b003600ac17d830701d603ec07b896111be07d406a90f70f0219e42e682b6800b003c00d802b1666001407580fb01ee258401488de800b003c17d8004805728a4007c02b0222003a015c0750456020c086402980f613948d8402780f613d41014025a0d22212011c52503120422010c189013e1744012824e803f20747db400f801e0912006c01f001a248c599401f803628a2006c00d12c1002e115800a800300042ba401d8002142a009c001202d00260008604800f00041cf400580560cba001c1130ada15bc1f7874c80030014000884d0006130c33b86190cde18e431e86750c3e01ec25e88d10042305460282550926001a001c001003e19bc33a860100060004002863b0c3a186431c863d001234e403d802119ea303c13b85a500ed0026002801304fa0022009c001000a21340b186770c7619bc31c863d0cea33e403b8021012d002600283fd0002004c0048d3e80270004002884d07fa058c00f863b0c7218f403b82770042034c0228bef1866300a004c0051a3e344c6428277104a3292001c0030c32187c25e400389ba000a003c5951705000e000884d000a44bc00f86750cde180400383fd0006076406781cb041e002461e8d311a3e344c67c805f08aa34dc1c98fa100fe341a004c639000a01ac31d803480070004426801f0cea19bc30080050cee18ec31c863d0c7e000c03b8013001234446018ccd185e316468785f108aa048c02f81b9006206d2009c001000a34d46208cfb18ce348c22a81b904ee44746544009800a007c0048cc504ee09f406c40098c7218ec03780770bde004c0048c310b2a02dc0ed8b5a802700146308c5b18a211541d6859504fa0384475400980be17bc00286770c7a18fc0dc80b71a2e301422c803100ce048a001c0011a7e30f46988d1f1a26319422c805f1a6e06e402b4001800a000413e80050026007c33786750c120ff400081770006002433b863b0c3a186431c863d0c7e05fc03b8cdf190a007401c80370bc60abc2238ee917c500760028013003e19bc33a8609000618ec31c800102ee18741fe861902fe01dc13b8ca51a3e344c1d68043001234c4642863d0c7e21dc163879d0bc6014c2178d2c802700240008005003a09dc009401d91a2000a009cca11a72187430c86391a3616a4066400380060004009801d0c7e001431e8226803b00140008277001219dc30e86190cde18e433a8255181e0ff40bf80c91705004e00281770025000e003801d0006001433b863f0c7a01e400090fb0052048c0da858d009219d400f82cd0986186431c802d1ec60e443d380dd17761f1c42f40038cea007c00e82cd000e002400080050cee18ec30e866f0c7218f412a800310be09dc65991170205007631c8009000e237c0008005003e18ec30e863d0cea09dc0138033007a00745f7857b008232cc88b85de803b001402384c30002186431e863f0b1a048c01190fb00520074016403d800a130c00086770cde18f433a863f04aa008c0108c65028e30f2013c0050cee1864337863d0cea18fc013825521f600840524033800a130c000863d0c7e300c011802118b2051c6174027800a000413b84c30012007c33b863b0c3a186433786390c7a19d431f86090b5201945c1855f00460322001c01f17de2fe4157800280130004002800903b205c4013863d000a01ac31d863f048600cc58f88cd142e03dc0aa403580ee05540374033898619dc31d863d0c7e090c5dd8f650c0d009e0008005001205c431e863b0c7e009c1218530804f007c33a8001000a002413e80cf03961e9c16381710c7618fc0138cdb190232f41548243135d009e33a8001000a002406781cb08d605c431d861d0c72153c063820f05be422432c91170b6500260048001000a007c03c839100f6023a00ec001003e0b84047401382d6303a004c009086e44ba004c6190c3e12da000c005003e33140008cf900120ff46788ceb19d217cc69b87111f421bec38e8e41085a10d45ec8ee9054e0ba2004c00500f633d467c8005003e18ec31c863d0c7e187c4b390fb01b6419c8558064800f01ec002400199f2007c6628cf1000e14fc002863b0c7217cc00483fd19d633a45e1800104e231d42bd800f16e9) (ReplayFast.packedGroup 5 0xc0038049235e000c01b800705f600141a881f500f6277c08e400580ee440c0234003806e1e940048327000617ac009800f04563684018800500ee00d40378b49001a00f407b8016800b004c007822b0062368400185eb001200dc1a8807b05160b8c00285f900ce2d2454a846d0089003e0048037001e009a009c013007e0054013c07713d2014200ac013006e003e01d908d0051000e01b80531602009c00a80090082000c02e803d1f6e08cc80a800e800701040018053002a00dc07b8032802b006c01b8015005e000e00d802b00a600dc5808003008500be1a8806a804f009c01b4015809e013401780150081013e02980371602000a017c03700a600bc019404d80a600dc01781cf00ed00de0268047005a010401b9167009101360268007000501361c680491faa0102016c02d000500fe007823300ad00e6376801b009d00561158fb7002a0cba016c01b005a0044023402d800e00ac01b80fb00c1000e020802d002200e40ee80310026000c2e686790ce200fc03b86f1008d00fe00884e103ee011c02685590a4e408401f4039807201040088327009f017c023403980c20102008c4d7009e00447bd87a9020e0dfc2b7805502fa036c0424011816a003c008801b005600e402b404f809e135c23f80592076084202cc4d700b20f8c1ff4059803602d4008800f009e03ac02c8075001e0afc02b80a30055013e05a801109ae3dec7ba800f0782006c02780750ac616048c68070809f135c78d847f09ae193415a8086807308cc197804f1b6d00360068074802b00e407d803c8007012c001804708ee004c018802d003600ac7c583130456421400a400d806201a412c40038026003411580030b11003600d800d005501961b788b7059500ce4f0807680270024019800f00ca013400d802b002630840234065803600cc007802b046636dc1e083c50fb6011a019c00700ad004e00980070605004e1198f8b00ca0f146db400d9f1600b2004c1dd000f00c400387a5001a3bdc0258185137a425c004400d802200341b7828d00e6003c025801300623b1c2b285c508160a4c026400d80960034009c477008d003618e802b06da0c44025803106523b1c115806d0099001e0258007006200260088032800f027c00980090d12006c00391370022027c2e8800d0045001e00480130d1214942e88667000e0082039cf611b7606242224015a1ee01d2004c0090cfa00540508073031222f421c4073817a0a4a037c073006a01bc14880f7152a018e2638db480b3016487f8a26802f08ac00d8db307821e0400783c5002d0186834802c808700ec195403580ba00d48818042804f)))) (q (q (ReplayFast.packedGroup 4 0x12009c01b141a015c2638a2700360dc402480a1001a2834062846d13ce174404d879d07a21d32006ca0d03ca00aa000c011001a0004028801b141a004c82e89f68027012c019400d802204f4000801500a2006c5068123001a131c01a8005807a3792000c03d003600fc028805900a604f400b866903562d2c008803b003604f40a4801321f6001400080a51ec100fe028801b141a00fc01e8dfe807f00442638047007d01660088a0d027a048c0188de3006b07940f0803480af00444fb4055807a2d2c83340538036014402989730056274c511910b020a2764480800f03b9014e00d8a2700a30044834800f14a2018c5304009807a003c01d809d1696002483384b91fca369473b404f80220032009c277002501361398012807f0e2c01b4015807e0052024ca910055011e0f284c7006d00260048064808b00240d14043801219fa020c009151500fe004888080074204001403d89c6000a01dc64b000500e63248002806f00245584035801223d2019c00906f500c6004820a805f002444a402d8012226a015c00913b900a6004887a804f002442c401786fa000a00ac00918f9004e4fc8002801f4014001400d8006139c00d89f71f8641a45284009a142000a003c05b1419001600184e309b5000e0088041000600b402440038072) (ReplayFast.packedGroup 3 0x229c00888b5078a00248c688d28013223c00491b910c9002601c8573007a024c00b86690ce2015431886350916445c00e8795009a0264166400780022372002c00100360014008804f10f203ec0918025009e03ec882800f00623e6c834857b0052220c0f18de6800b214c000c01b0022000400280f714a204f47e1800700823e2c008800101ee294401b813d002e19c402581890ea22c7c11989a1017e2b6c0048b2d081e0b3c7ae40078022001400080f7006e003c7918006800b001402b800f141a131c09e803d169603942a54005801e0032000c00f0022014400d8a0d0002015c2638053002600d409e80310246)) (q (ReplayFast.packedGroup 2 0x214a003c00100590016000801b10f200240178005004e08cc7c58028800b00040038005003621e4006889300163eda004c009000e0014000801b10f2004c449804304a5004e004800d800a001c00d800f0022174404f85250046011401040098002006c43c886513fe2332003c01b000221e40028007119a) (q (ReplayFast.packedGroup 1 0x1c00482a70eda22d443c8577111e3d8479683130782234c46c8db3214a421407e80f108f200647c5400990f2223c0088865116a007c891889303ba) (ReplayFast.packedGroup 0 0x640ec007800111ba0044000801b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30541 : (runProg 6 (evenMask 217) (s30541,get4 s30541 0) p30541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h46 h54 h58 h61 h63 h64 h69 h77 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4635 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z802,(R (R Z5396 u63 63) u127 127),Z802,Z802⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),Z6136,(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨(R Z2926 u116 116),Z7189,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4805 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5520 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2115 121),Z6386,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),(R Z7735 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z462,(R (R Z4951 u63 63) u127 127),Z462,Z462⟩,⟨Z1222,Z5750,Z1222,Z1222⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z6580,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨Z597,(R (R Z5218 u91 91) u117 117),Z597,Z597⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5867 u63 63) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6847 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4690 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5413 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1908,Z6188,Z1908,Z1908⟩,⟨(R u121 Z2953 121),(R Z7416 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4854,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5584,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2177,Z6434,Z2177,Z2177⟩,⟨Z3355,(R (R Z7768 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z488,(R (R Z4990 u63 63) u127 127),Z488,Z488⟩,⟨(R u121 Z1271 121),(R Z5779 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2391 126),(R (R Z6648 u99 99) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3694⟩,⟨⟨(R (R (R Z673 u13 13) u30 30) u142 142),(R (R Z5276 u63 63) u127 127),(R (R (R Z673 u13 13) u30 30) u142 142),(R (R (R Z673 u13 13) u30 30) u142 142)⟩,⟨(R Z1653 u94 94),Z5984,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2657,Z6898,Z2657,Z2657⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4734,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,(R Z5462 u91 91),Z895,Z895⟩,⟨Z1959,Z6230,Z1959,Z1959⟩,⟨Z3018,(R Z7520 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),Z4886,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1118,Z5640,Z1118,Z1118⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6486 u116 116),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3413⟩,⟨⟨Z548,Z5040,Z548,Z548⟩,⟨Z1358,Z5829,Z1358,Z1358⟩,⟨Z2459,(R Z6712 u116 116),Z2459,Z2459⟩,Z3824⟩,⟨⟨(R u7 Z723 7),(R Z5314 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6028,Z1712,Z1712⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6980 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4780 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R (R Z5493 u63 63) u91 91) u127 127),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u7 Z1995 7),(R Z6330 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3121 u116 116),Z7597,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4921,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5731 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2275 107),Z6530,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3498⟩,⟨⟨Z579,(R (R Z5056 u63 63) u127 127),Z579,Z579⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2507,Z6780,Z2507,Z2507⟩,Z4026⟩,⟨⟨Z771,Z5367,Z771,Z771⟩,⟨(R u100 Z1751 100),(R Z6082 u104 104),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7072 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z806,Z5400,Z806,Z806⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6148,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7198,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4809 u91 91) u117 117),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5549,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6400,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3315 u127 127),(R (R Z7739 u28 28) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z472,(R Z4956 u91 91),Z472,Z472⟩,⟨(R u84 Z1226 84),(R Z5764 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u77 Z2330 77),(R Z6596 u116 116),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3642⟩,⟨⟨(R u77 Z631 77),Z5233,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),Z6886,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4706 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R (R Z5417 u63 63) u127 127),Z859,Z859⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6196 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2957 121),(R Z7445 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1077,(R (R Z5607 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2186,Z6446,Z2186,Z2186⟩,⟨Z3373,Z7783,Z3373,Z3373⟩⟩,⟨⟨Z492,(R (R Z5011 u63 63) u127 127),Z492,Z492⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5783 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2403,(R Z6656 u104 104),Z2403,Z2403⟩,Z3729⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5297 u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1658 u94 94),(R Z5992 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6940,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4745,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z5467 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1972 u104 104),Z6298,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z3046 121),(R Z7537 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4891,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),Z5644,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2258,Z6498,Z2258,Z2258⟩,Z3425⟩,⟨⟨Z555,Z5044,Z555,Z555⟩,⟨(R u84 Z1431 84),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6719,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3967⟩,⟨⟨(R u71 Z739 71),(R Z5321 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1734 u36 36),Z6044,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2812 126),(R (R Z6996 u28 28) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4788,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z5497 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2019 71),Z6348,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),(R (R Z7647 u28 28) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4930,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R Z5737 u63 63) u127 127),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u100 Z2279 100),(R Z6538 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3505⟩,⟨⟨Z584,Z5200,Z584,Z584⟩,⟨(R u77 Z1485 77),Z5854,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u57 Z2524 57),Z6789,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4042⟩,⟨⟨(R Z780 u8 8),Z5374,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1755,Z6104,Z1755,Z1755⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7085 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4670 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z810,(R Z5404 u117 117),Z810,Z810⟩,⟨Z1883,(R Z6162 u116 116),Z1883,Z1883⟩,⟨(R u57 Z2945 57),(R (R Z7250 u28 28) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z285,Z4824,Z285,Z285⟩,⟨Z1032,Z5567,Z1032,Z1032⟩,⟨Z2140,(R Z6410 u28 28),Z2140,Z2140⟩,⟨Z3322,(R (R Z7753 u28 28) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z479,(R (R Z4962 u91 91) u117 117),Z479,Z479⟩,⟨Z1235,(R Z5770 u117 117),Z1235,Z1235⟩,⟨Z2342,(R Z6610 u104 104),Z2342,Z2342⟩,Z3649⟩,⟨⟨(R u77 Z644 77),(R (R Z5246 u63 63) u127 127),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1637,Z5960,Z1637,Z1637⟩,⟨Z2613,Z6890,Z2613,Z2613⟩,Z4226⟩⟩,⟨⟨⟨Z35,(R (R (R Z4717 u63 63) u117 117) u127 127),Z35,Z35⟩,⟨Z881,(R Z5429 u91 91),Z881,Z881⟩,⟨Z1928,(R Z6206 u99 99),Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R Z7449 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z4865,(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5616 u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2225 107),(R Z6456 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3380,(R (R Z7832 u99 99) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z515 u43 43),(R Z5017 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1316,(R (R Z5787 u63 63) u127 127),Z1316,Z1316⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z6682 u104 104) u116 116),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3756⟩,⟨⟨(R u77 Z685 77),Z5305,(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R u1 Z1672 1),(R Z6004 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z6961 u28 28),Z2668,Z2668⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4749,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1977,(R Z6310 u28 28),Z1977,Z1977⟩,⟨Z3079,(R Z7589 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z366 71),Z4896,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z5650,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6508 u99 99),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3469⟩,⟨⟨Z564,Z5048,Z564,Z564⟩,⟨(R u84 Z1437 84),(R Z5839 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2493,Z6731,Z2493,Z2493⟩,Z3986⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5325 u91 91),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u100 Z1739 100),Z6054,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2818 126),Z7010,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4414⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z4794,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2053 u8 8) u36 36),Z6358,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u126 Z3201 126),Z7656,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z450,(R (R Z4936 u63 63) u127 127),Z450,Z450⟩,⟨Z1210,Z5741,Z1210,Z1210⟩,⟨Z2284,(R (R Z6550 u28 28) u104 104),Z2284,Z2284⟩,Z3521⟩,⟨⟨Z589,Z5206,Z589,Z589⟩,⟨Z1553,(R Z5858 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z6808 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4054⟩,⟨⟨Z788,(R Z5378 u117 117),Z788,Z788⟩,⟨Z1763,Z6116,Z1763,Z1763⟩,⟨Z2888,(R Z7128 u28 28),Z2888,Z2888⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z5408 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z6174,Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z7261,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,Z4836,Z290,Z290⟩,⟨Z1054,(R (R Z5576 u63 63) u127 127),Z1054,Z1054⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6424 u99 99),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3328,(R (R Z7760 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z484,Z4977,Z484,Z484⟩,⟨(R u57 Z1248 57),(R Z5775 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2384 126),(R (R Z6636 u99 99) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3689⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5270,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1642,Z5974,Z1642,Z1642⟩,⟨Z2623,(R Z6894 u99 99),Z2623,Z2623⟩,Z4243⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4727 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5442 u63 63) u91 91) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6216 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7459 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4882 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5633,Z1103,Z1103⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6474 u104 104),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,Z3386⟩,⟨⟨(R u107 Z532 107),Z5036,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1337 u94 94),Z5823,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2438 107),(R Z6694 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3795⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z6012 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6975 u99 99),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z910,(R Z5488 u91 91),Z910,Z910⟩,⟨(R u7 Z1987 7),Z6318,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7593 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z5713 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2271 107),(R Z6516 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3475⟩,⟨⟨Z574,(R Z5052 u117 117),Z574,Z574⟩,⟨(R Z1443 u91 91),(R Z5843 u117 117),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2503,Z6749,Z2503,Z2503⟩,Z4006⟩,⟨⟨Z758,(R (R Z5339 u63 63) u127 127),Z758,Z758⟩,⟨Z1744,(R Z6062 u28 28),Z1744,Z1744⟩,⟨(R (R Z2850 u23 23) u63 63),Z7026,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,Z4447⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4798 u63 63) u127 127),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1007 84),(R Z5506 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2091 57),Z6368,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3207 126),(R (R Z7692 u28 28) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z457,Z4946,Z457,Z457⟩,⟨Z1217,(R (R Z5746 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u100 Z2288 100),(R (R Z6562 u28 28) u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3548⟩,⟨⟨Z593,(R Z5214 u91 91),Z593,Z593⟩,⟨(R Z1600 u91 91),(R (R Z5862 u63 63) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2564,(R (R Z6841 u28 28) u99 99),Z2564,Z2564⟩,Z4082⟩,⟨⟨Z798,Z5390,Z798,Z798⟩,⟨(R (R Z1790 u36 36) u43 43),Z6126,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7133 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4643,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z803,Z5397,Z803,Z803⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),Z6138,(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7192 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z247,(R Z4806 u91 91),Z247,Z247⟩,⟨(R (R u84 Z1018 84) u116 116),Z5540,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2117 121),Z6392,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3304 126),(R (R Z7736 u28 28) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z466,(R Z4952 u91 91),Z466,Z466⟩,⟨Z1223,(R (R Z5751 u63 63) u127 127),Z1223,Z1223⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R Z6584 u104 104),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z3635⟩,⟨⟨Z598,(R Z5219 u91 91),Z598,Z598⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5868 u63 63) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6852,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4691 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u69 69),Z6190,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2954 121),Z7428,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4855 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5586 u63 63) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2180,Z6440,Z2180,Z2180⟩,⟨Z3357,(R Z7769 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z489,Z5006,Z489,Z489⟩,⟨(R u121 Z1279 121),Z5780,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2393 126),(R Z6650 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3696⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R Z5291 u63 63) u127 127),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R Z1654 u94 94),Z5986,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6899 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4736 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R (R (R Z5463 u63 63) u91 91) u127 127),Z897,Z897⟩,⟨Z1968,Z6232,Z1968,Z1968⟩,⟨(R u57 Z3020 57),(R Z7522 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4887,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,Z5641,Z1121,Z1121⟩,⟨Z2242,Z6492,Z2242,Z2242⟩,Z3415⟩,⟨⟨Z550,(R (R Z5041 u63 63) u127 127),Z550,Z550⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5831 u63 63) u127 127),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2461,Z6713,Z2461,Z2461⟩,Z3854⟩,⟨⟨(R u7 Z725 7),(R Z5316 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1718,Z6030,Z1718,Z1718⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6986,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5494 u91 91),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u7 Z1996 7),Z6340,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3123 u116 116),(R Z7603 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4922 u91 91),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1182,Z5732,Z1182,Z1182⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6532,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3500⟩,⟨⟨Z581,(R Z5193 u91 91),Z581,Z581⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R Z5851 u63 63) u127 127),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),(R Z6783 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4030⟩,⟨⟨Z774,(R Z5369 u117 117),Z774,Z774⟩,⟨(R u100 Z1752 100),(R Z6094 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2874 u117 117),Z7073,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4659 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z807,Z5401,Z807,Z807⟩,⟨Z1871,(R Z6150 u104 104),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7200 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4810 u91 91),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5550 u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6404,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3317,(R Z7740 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z473,(R Z4959 u91 91),Z473,Z473⟩,⟨(R u84 Z1227 84),(R (R Z5767 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u77 Z2334 77),Z6598,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3644⟩,⟨⟨(R u77 Z632 77),(R (R Z5234 u63 63) u127 127),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5872 u63 63) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),Z6887,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4707 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z5418 u91 91),Z864,Z864⟩,⟨(R (R Z1923 u69 69) u117 117),Z6198,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2958 121),(R (R Z7446 u28 28) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4862,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z5612,Z1079,Z1079⟩,⟨Z2187,Z6448,Z2187,Z2187⟩,⟨Z3375,(R Z7787 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z493,Z5014,Z493,Z493⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5784 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2405,Z6664,Z2405,Z2405⟩,Z3750⟩,⟨⟨(R u77 Z679 77),(R Z5299 u117 117),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1659,Z5996,Z1659,Z1659⟩,⟨(R (R Z2664 u99 99) u116 116),Z6947,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4746,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z5468 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1973 u104 104),Z6300,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7568 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4892,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),(R (R Z5646 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2261,Z6500,Z2261,Z2261⟩,Z3427⟩,⟨⟨Z557,Z5045,Z557,Z557⟩,⟨(R u84 Z1434 84),(R (R Z5836 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6720,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3974⟩,⟨⟨(R u71 Z740 71),(R Z5322 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1735 u36 36),Z6046,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2813 126),(R Z7002 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨Z141,Z4791,Z141,Z141⟩,⟨(R Z969 u91 91),(R (R (R Z5498 u63 63) u91 91) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2023 71),Z6350,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),(R Z7648 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z440,Z4931,Z440,Z440⟩,⟨(R (R Z1206 u8 8) u23 23),Z5738,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z2281,(R (R Z6542 u28 28) u99 99),Z2281,Z2281⟩,Z3506⟩,⟨⟨Z586,Z5201,Z586,Z586⟩,⟨(R u77 Z1487 77),Z5855,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2535 121),(R Z6791 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4043⟩,⟨⟨(R Z783 u8 8),Z5375,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1756,Z6110,Z1756,Z1756⟩,⟨Z2878,(R Z7097 u28 28),Z2878,Z2878⟩,Z4561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4671 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z5405,Z811,Z811⟩,⟨Z1885,(R Z6164 u116 116),Z1885,Z1885⟩,⟨(R u57 Z2946 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z286,(R (R Z4825 u63 63) u127 127),Z286,Z286⟩,⟨(R Z1044 u23 23),Z5569,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2145,(R Z6412 u28 28),Z2145,Z2145⟩,⟨Z3323,(R (R Z7754 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z481,(R Z4963 u91 91),Z481,Z481⟩,⟨(R u57 Z1239 57),Z5771,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),(R Z6622 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3651⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5264 u117 117),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1638,Z5962,Z1638,Z1638⟩,⟨Z2614,(R Z6891 u28 28),Z2614,Z2614⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R (R (R Z5430 u63 63) u91 91) u127 127),Z882,Z882⟩,⟨Z1931,(R Z6208 u99 99),Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4866,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5628 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2228 107),Z6460,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3382,(R Z7842 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z519 u43 43),Z5018,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1322,(R (R Z5788 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u107 Z2428 107),(R (R Z6684 u104 104) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3757⟩,⟨⟨Z689,(R (R Z5306 u63 63) u127 127),Z689,Z689⟩,⟨(R u1 Z1674 1),Z6006,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2671,Z6965,Z2671,Z2671⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4750 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,(R Z5483 u91 91),Z907,Z907⟩,⟨(R u7 Z1981 7),(R Z6312 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7590 u28 28) u99 99),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4897 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2268 u36 36),Z6510,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3470⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z5049,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R u84 Z1438 84),Z5840,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2499,Z6733,Z2499,Z2499⟩,(R Z3990 u91 91)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1740 100),Z6056,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2821 u117 117),(R Z7016 u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R Z4795 u117 117),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R u84 Z1001 84),(R (R Z5503 u91 91) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2055 u8 8) u36 36),Z6360,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u126 Z3202 126),Z7659,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z452,(R Z4937 u91 91),Z452,Z452⟩,⟨Z1212,(R (R Z5742 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u100 Z2285 100),(R (R Z6552 u28 28) u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3545⟩,⟨⟨Z590,(R (R Z5207 u63 63) u127 127),Z590,Z590⟩,⟨Z1554,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6818,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4058⟩,⟨⟨Z795,Z5379,Z795,Z795⟩,⟨(R (R Z1787 u36 36) u43 43),Z6118,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2897,(R (R Z7130 u28 28) u99 99),Z2897,Z2897⟩,(R Z4574 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4683,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z5409,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,Z6176,Z1898,Z1898⟩,⟨(R u121 Z2950 121),(R Z7401 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,(R (R Z4837 u63 63) u127 127),Z291,Z291⟩,⟨Z1060,(R (R Z5580 u63 63) u127 127),Z1060,Z1060⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6428,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3351,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z485,(R (R Z4978 u63 63) u127 127),Z485,Z485⟩,⟨(R u57 Z1254 57),Z5776,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2386 126),(R Z6638 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3690⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5272,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1649,Z5976,Z1649,Z1649⟩,⟨Z2630,Z6895,Z2630,Z2630⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4729 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z5454 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6224,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4883,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,Z5636,Z1105,Z1105⟩,⟨(R u107 Z2238 107),(R Z6476 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3388⟩,⟨⟨(R Z540 u91 91),Z5037,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1338,(R Z5824 u117 117),Z1338,Z1338⟩,⟨(R u107 Z2440 107),(R Z6702 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3799⟩,⟨⟨(R u7 Z713 7),Z5310,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z6020,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6976,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,(R Z4327 u91 91)⟩⟩,⟨⟨⟨Z88,Z4774,Z88,Z88⟩,⟨Z915,(R Z5489 u91 91),Z915,Z915⟩,⟨(R u7 Z1990 7),(R Z6322 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3118 u116 116),(R Z7594 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4901,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R (R Z5716 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2272 107),Z6518,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3489⟩,⟨⟨Z575,(R (R (R Z5053 u63 63) u117 117) u127 127),Z575,Z575⟩,⟨Z1447,Z5844,Z1447,Z1447⟩,⟨(R Z2504 u104 104),(R Z6754 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4010⟩,⟨⟨Z765,Z5350,Z765,Z765⟩,⟨Z1746,(R Z6064 u28 28),Z1746,Z1746⟩,⟨Z2857,Z7038,Z2857,Z2857⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4800 u91 91),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1008 84),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2100 57),(R Z6376 u99 99),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7693 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z459,(R Z4948 u117 117),Z459,Z459⟩,⟨(R u84 Z1219 84),(R Z5747 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2295,(R Z6566 u28 28),Z2295,Z2295⟩,Z3550⟩,⟨⟨Z594,(R Z5215 u91 91),Z594,Z594⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5863 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2576,(R (R Z6843 u28 28) u104 104),Z2576,Z2576⟩,(R Z4107 u117 117)⟩,⟨⟨Z799,Z5391,Z799,Z799⟩,⟨(R Z1791 u43 43),Z6128,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7134 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4646 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z5398,Z804,Z804⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),(R Z6142 u99 99),(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨(R Z2928 u104 104),Z7193,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z265,(R Z4807 u91 91),Z265,Z265⟩,⟨(R (R u84 Z1019 84) u116 116),Z5546,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2119 121),(R Z6394 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3305 126),(R Z7737 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z467,(R Z4953 u91 91),Z467,Z467⟩,⟨Z1224,(R (R Z5752 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u77 Z2325 77),Z6592,(R u77 Z2325 77),(R u77 Z2325 77)⟩,Z3637⟩,⟨⟨(R u77 Z628 77),(R Z5220 u91 91),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1606,(R Z5869 u117 117),Z1606,Z1606⟩,⟨Z2605,(R Z6883 u116 116),Z2605,Z2605⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4698,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z5415,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6192,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2955 121),Z7435,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4857,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5604 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2183,(R Z6442 u116 116),Z2183,Z2183⟩,⟨Z3359,(R Z7776 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z490,(R Z5008 u117 117),Z490,Z490⟩,⟨(R u121 Z1280 121),Z5781,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2394 126),(R Z6652 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3725⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z5294 u117 117),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R Z1655 u94 94),Z5988,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2661 u116 116),Z6900,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4286⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,(R Z5465 u91 91),Z899,Z899⟩,⟨Z1969,Z6294,Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R (R Z7529 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4888 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),(R (R Z5642 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2254,(R Z6494 u28 28),Z2254,Z2254⟩,Z3417⟩,⟨⟨Z551,Z5042,Z551,Z551⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5832 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2463,Z6717,Z2463,Z2463⟩,Z3866⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z5319 u91 91),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1729,Z6032,Z1729,Z1729⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6990 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4783 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z943 u23 23),(R (R Z5495 u91 91) u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1997 7),(R Z6342 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7641 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4926,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,(R Z5734 u117 117),Z1197,Z1197⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z6534 u28 28),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3501⟩,⟨⟨Z582,Z5197,Z582,Z582⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R Z5852 u63 63) u127 127),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),Z6784,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4034 u117 117)⟩,⟨⟨Z777,Z5371,Z777,Z777⟩,⟨(R u100 Z1753 100),Z6100,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7078,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,(R (R Z5402 u63 63) u127 127),Z808,Z808⟩,⟨Z1877,(R Z6152 u104 104),Z1877,Z1877⟩,⟨(R u57 Z2940 57),(R Z7217 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4811 u91 91),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1023,Z5564,Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6406,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,(R (R Z7743 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z476,(R Z4960 u91 91),Z476,Z476⟩,⟨Z1228,Z5768,Z1228,Z1228⟩,⟨(R u77 Z2336 77),Z6600,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3645⟩,⟨⟨(R u77 Z635 77),(R Z5243 u117 117),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5956,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2611,Z6888,Z2611,Z2611⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4711 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,(R Z5425 u91 91),Z869,Z869⟩,⟨Z1924,Z6200,Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R Z7447 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4863,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,(R Z5613 u117 117),Z1082,Z1082⟩,⟨Z2188,Z6450,Z2188,Z2188⟩,⟨Z3376,(R Z7796 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z499,Z5015,Z499,Z499⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2423 u43 43),(R Z6666 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3753⟩,⟨⟨(R u77 Z680 77),Z5301,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u1 Z1663 1),Z5998,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u99 99),Z6953,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4747 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R (R Z5469 u91 91) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1974 u104 104),Z6304,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7578 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4893 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),(R Z5647 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6502,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3428⟩,⟨⟨Z559,(R (R Z5046 u63 63) u127 127),Z559,Z559⟩,⟨(R u84 Z1435 84),(R (R Z5837 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6721 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3982⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z5323 u91 91) u117 117),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R Z1736 u36 36),Z6048,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2815 126),Z7003,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4365 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4792,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z997 84),(R (R Z5499 u91 91) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2044,Z6354,Z2044,Z2044⟩,⟨(R u126 Z3198 126),Z7652,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z443,(R Z4933 u117 117),Z443,Z443⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5739 u117 117),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u100 Z2282 100),(R (R Z6544 u28 28) u99 99),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3517⟩,⟨⟨Z587,Z5202,Z587,Z587⟩,⟨(R u77 Z1490 77),(R (R Z5856 u63 63) u127 127),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u121 Z2541 121),Z6794,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4045 u63 63) u127 127)⟩,⟨⟨Z785,Z5376,Z785,Z785⟩,⟨Z1757,Z6112,Z1757,Z1757⟩,⟨Z2884,Z7112,Z2884,Z2884⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4674,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5406,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z6166,Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R Z7253 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,Z4832,Z287,Z287⟩,⟨(R Z1046 u23 23),(R (R Z5571 u63 63) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2151,Z6416,Z2151,Z2151⟩,⟨Z3325,(R Z7758 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z482,(R Z4964 u91 91),Z482,Z482⟩,⟨(R u57 Z1242 57),(R (R Z5773 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),(R Z6632 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3661⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5266,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1640,Z5964,Z1640,Z1640⟩,⟨Z2619,Z6892,Z2619,Z2619⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R Z5436 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1937,Z6210,Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R Z7456 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4867 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5631 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2234 107),(R Z6468 u99 99),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3384,(R (R Z7848 u104 104) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u107 Z523 107),Z5019,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1328,(R Z5819 u117 117),Z1328,Z1328⟩,⟨(R u107 Z2432 107),(R Z6686 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3793⟩,⟨⟨(R Z704 u94 94),(R Z5307 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1692 65),Z6008,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z6972 u28 28),Z2677,Z2677⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4768,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,(R (R Z5484 u91 91) u117 117),Z908,Z908⟩,⟨(R u7 Z1984 7),Z6314,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7591 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4898 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1165 71),Z5710,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2269 107),Z6512,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3471⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z5050 u63 63) u127 127),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1439,Z5841,Z1439,Z1439⟩,⟨(R Z2501 u104 104),(R Z6738 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3997⟩,⟨⟨(R u71 Z749 71),Z5334,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1741 100),Z6058,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2825,(R Z7022 u104 104),Z2825,Z2825⟩,Z4431⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4796,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1002 84),(R (R Z5504 u91 91) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2083,(R Z6362 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3204 126),(R Z7673 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z453,Z4939,Z453,Z453⟩,⟨(R u84 Z1213 84),Z5744,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u100 Z2286 100),(R Z6554 u28 28),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3546⟩,⟨⟨Z591,(R Z5211 u91 91),Z591,Z591⟩,⟨Z1581,Z5860,Z1581,Z1581⟩,⟨(R Z2556 u117 117),Z6823,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4059⟩,⟨⟨Z796,Z5380,Z796,Z796⟩,⟨(R Z1788 u36 36),Z6120,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7131 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z5410,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z6180,Z1899,Z1899⟩,⟨(R u121 Z2951 121),(R Z7409 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z292,Z4849,Z292,Z292⟩,⟨(R Z1070 u69 69),(R Z5582 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6430 u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R (R Z7762 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z486,Z4985,Z486,Z486⟩,⟨(R u121 Z1268 121),Z5777,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2388 126),(R Z6644 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3691⟩,⟨⟨Z652,(R Z5273 u117 117),Z652,Z652⟩,⟨Z1650,Z5978,Z1650,Z1650⟩,⟨Z2632,(R Z6896 u104 104),Z2632,Z2632⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4730 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R Z5459 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6226 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7492,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4884,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R (R Z5637 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6478,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3390⟩,⟨⟨Z546,(R Z5038 u117 117),Z546,Z546⟩,⟨(R Z1339 u94 94),Z5825,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2451 u127 127),Z6708,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3800⟩,⟨⟨(R u7 Z714 7),(R (R Z5311 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z6022 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z6977 u104 104),Z2735,Z2735⟩,(R Z4329 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R (R Z5490 u91 91) u117 117),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z6324 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u116 116),(R (R Z7595 u28 28) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4902 u63 63) u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u71 Z1172 71),Z5729,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6522,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3491⟩,⟨⟨Z577,Z5054,Z577,Z577⟩,⟨Z1458,(R (R Z5846 u63 63) u127 127),Z1458,Z1458⟩,⟨(R Z2505 u104 104),Z6755,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z4022⟩,⟨⟨Z768,(R (R Z5351 u63 63) u127 127),Z768,Z768⟩,⟨(R u100 Z1749 100),Z6068,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2858,(R Z7043 u28 28),Z2858,Z2858⟩,Z4463⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4802 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1010 84),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2102 57),Z6380,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3301 126),Z7701,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z460,Z4949,Z460,Z460⟩,⟨(R u84 Z1220 84),(R Z5748 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6568 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨Z595,(R Z5216 u91 91),Z595,Z595⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5864 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6844 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4114⟩,⟨⟨Z800,(R Z5393 u117 117),Z800,Z800⟩,⟨(R u100 Z1859 100),(R Z6130 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2908,(R (R Z7135 u28 28) u116 116),Z2908,Z2908⟩,(R (R Z4587 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4647 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z805,(R Z5399 u117 117),Z805,Z805⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R Z6144 u99 99),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7195 u99 99),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z267,(R Z4808 u91 91),Z267,Z267⟩,⟨(R (R u84 Z1020 84) u116 116),Z5548,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6396 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3306 126),(R Z7738 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z470,(R Z4955 u91 91),Z470,Z470⟩,⟨(R u84 Z1225 84),Z5763,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2326,(R Z6594 u116 116),Z2326,Z2326⟩,Z3641⟩,⟨⟨(R u77 Z629 77),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1614,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1614,Z1614⟩,⟨(R Z2607 u116 116),Z6884,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4702,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R Z5416 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6194 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2956 121),(R Z7444 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4858 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1076,Z5606,Z1076,Z1076⟩,⟨Z2185,(R Z6444 u116 116),Z2185,Z2185⟩,⟨Z3372,(R (R Z7780 u99 99) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z491,Z5010,Z491,Z491⟩,⟨Z1288,(R (R Z5782 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2401,(R Z6654 u104 104),Z2401,Z2401⟩,Z3727⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5296,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R Z1656 u94 94),(R Z5990 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6936 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4744,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R Z5466 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1971 u104 104),Z6296,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3033 57),(R Z7532 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4889,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1124 u94 94),(R Z5643 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2255,(R Z6496 u28 28),Z2255,Z2255⟩,Z3422⟩,⟨⟨Z553,(R Z5043 u117 117),Z553,Z553⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5833 u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2472,Z6718,Z2472,Z2472⟩,Z3868⟩,⟨⟨(R u71 Z736 71),(R Z5320 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1731,Z6036,Z1731,Z1731⟩,⟨(R u126 Z2809 126),(R Z6992 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4784 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),(R Z5496 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2018 71),Z6346,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7643 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4927,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5736,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u107 Z2278 107),(R Z6536 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3503⟩,⟨⟨Z583,Z5198,Z583,Z583⟩,⟨Z1484,(R Z5853 u117 117),Z1484,Z1484⟩,⟨(R u57 Z2518 57),(R Z6786 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4038⟩,⟨⟨(R Z779 u8 8),(R (R Z5372 u63 63) u127 127),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R u100 Z1754 100),Z6102,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2876 u127 127),(R Z7080 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4667,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z809,Z5403,Z809,Z809⟩,⟨Z1879,Z6154,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z7248 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z272,(R (R (R Z4812 u63 63) u91 91) u127 127),Z272,Z272⟩,⟨Z1030,(R (R Z5565 u63 63) u127 127),Z1030,Z1030⟩,⟨Z2136,Z6408,Z2136,Z2136⟩,⟨Z3319,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z478,(R Z4961 u91 91),Z478,Z478⟩,⟨Z1232,Z5769,Z1232,Z1232⟩,⟨(R u77 Z2339 77),(R Z6602 u99 99),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3647⟩,⟨⟨(R u77 Z641 77),Z5245,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5958,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2612 u116 116),Z6889,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4223⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4714 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,(R Z5428 u91 91),Z873,Z873⟩,⟨Z1925,Z6202,Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R (R Z7448 u28 28) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4864 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,Z5615,Z1088,Z1088⟩,⟨(R u107 Z2222 107),Z6452,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3378,(R Z7817 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z514,Z5016,Z514,Z514⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5786,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2425 u63 63),Z6672,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3754⟩,⟨⟨(R u77 Z683 77),(R (R Z5302 u63 63) u127 127),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u1 Z1666 1),(R Z6002 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,(R Z6957 u116 116),Z2667,Z2667⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4748,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z5470 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1976 u104 104),Z6306,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3071,(R Z7588 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),Z4895,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6506 u99 99),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3430⟩,⟨⟨Z561,(R Z5047 u117 117),Z561,Z561⟩,⟨Z1436,Z5838,Z1436,Z1436⟩,⟨Z2487,Z6725,Z2487,Z2487⟩,Z3983⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5324 u91 91),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R Z1738 u36 36),Z6052,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u126 Z2816 126),Z7005,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4367 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4793,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u84 Z998 84),(R Z5500 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6356,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u126 Z3200 126),(R Z7653 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z446,Z4935,Z446,Z446⟩,⟨(R u84 Z1209 84),Z5740,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u100 Z2283 100),(R Z6548 u28 28),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3519⟩,⟨⟨Z588,(R Z5204 u117 117),Z588,Z588⟩,⟨(R Z1495 u94 94),(R Z5857 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2542 121),Z6795,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z787,Z5377,Z787,Z787⟩,⟨Z1758,Z6114,Z1758,Z1758⟩,⟨Z2885,(R Z7118 u28 28),Z2885,Z2885⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4679 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R Z5407 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z6168,Z1893,Z1893⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7255 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z289,(R Z4834 u117 117),Z289,Z289⟩,⟨Z1051,Z5575,Z1051,Z1051⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6422 u99 99),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3326,(R (R Z7759 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z483,(R (R (R Z4965 u63 63) u91 91) u127 127),Z483,Z483⟩,⟨(R u57 Z1245 57),Z5774,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2382 126),(R (R Z6634 u99 99) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z5267 u63 63) u127 127),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1641,Z5972,Z1641,Z1641⟩,⟨Z2620,Z6893,Z2620,Z2620⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z5438 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6212,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2964 121),Z7457,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4879 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5632,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6472,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,Z3385⟩,⟨⟨(R u107 Z526 107),(R (R Z5020 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1336 u94 94),(R (R Z5822 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2434 107),(R Z6688 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3794⟩,⟨⟨Z705,(R Z5308 u117 117),Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z6010 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6974,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,(R Z4325 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4769 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R (R (R Z5487 u63 63) u91 91) u127 127),Z909,Z909⟩,⟨(R u7 Z1986 7),Z6316,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7592 u28 28) u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z387,(R Z4899 u117 117),Z387,Z387⟩,⟨(R u71 Z1167 71),Z5712,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6514 u104 104),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3472⟩,⟨⟨Z573,(R Z5051 u117 117),Z573,Z573⟩,⟨(R u84 Z1440 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2502 u104 104),Z6744,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3999⟩,⟨⟨(R u71 Z751 71),Z5338,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z6060,Z1743,Z1743⟩,⟨Z2826,(R Z7025 u116 116),Z2826,Z2826⟩,Z4441⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4797,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1004 84),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2089 57),(R Z6364 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z7675,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z456,Z4945,Z456,Z456⟩,⟨(R u84 Z1215 84),Z5745,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2287,(R Z6560 u28 28),Z2287,Z2287⟩,Z3547⟩,⟨⟨Z592,(R Z5212 u91 91),Z592,Z592⟩,⟨Z1582,(R (R Z5861 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2560,(R Z6839 u28 28),Z2560,Z2560⟩,Z4071⟩,⟨⟨Z797,(R (R Z5381 u63 63) u127 127),Z797,Z797⟩,⟨(R (R Z1789 u36 36) u43 43),Z6124,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7132 u28 28) u104 104),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4689 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5411 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z6184,Z1902,Z1902⟩,⟨(R u121 Z2952 121),(R Z7413 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,Z4853,Z293,Z293⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2171,(R Z6432 u104 104),Z2171,Z2171⟩,⟨Z3353,(R Z7765 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z487,Z4989,Z487,Z487⟩,⟨(R u121 Z1270 121),(R (R Z5778 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2390 126),(R (R Z6646 u99 99) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3692⟩,⟨⟨Z663,Z5275,Z663,Z663⟩,⟨Z1652,Z5980,Z1652,Z1652⟩,⟨Z2652,Z6897,Z2652,Z2652⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4731 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R Z5461 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1957,(R Z6228 u116 116),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7510 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4885 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5639 u117 117),Z1114,Z1114⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6484,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,Z3412⟩,⟨⟨Z547,Z5039,Z547,Z547⟩,⟨(R Z1340 u94 94),(R (R Z5827 u63 63) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2454,(R Z6710 u116 116),Z2454,Z2454⟩,Z3823⟩,⟨⟨(R u7 Z722 7),(R (R Z5312 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1706 u99 99),(R Z6024 u116 116),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6978,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4777,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z5491 u91 91),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u7 Z1993 7),Z6328,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3120,(R Z7596 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4903 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5730,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2274 107),(R Z6526 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3495⟩,⟨⟨Z578,(R (R Z5055 u63 63) u127 127),Z578,Z578⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5848 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2506 u104 104),Z6760,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z4023⟩,⟨⟨Z770,Z5366,Z770,Z770⟩,⟨(R u100 Z1750 100),Z6080,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7049,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4803 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5517 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6382 u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3302 126),(R (R Z7734 u28 28) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z461,Z4950,Z461,Z461⟩,⟨(R u84 Z1221 84),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R Z6576 u99 99),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,Z3632⟩,⟨⟨Z596,(R Z5217 u91 91),Z596,Z596⟩,⟨(R Z1603 u127 127),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6846 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4115⟩,⟨⟨Z801,Z5395,Z801,Z801⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R Z6132 u28 28),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7141,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4634 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30541 ok30541)
