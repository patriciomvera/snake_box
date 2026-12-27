import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s37901 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929048) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 116553870213160) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978771065200842) (lf 1130534358286712852) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7449927759) (lf 7969687076654419230742) (lf 7449927759) (lf 7449927759))) (node (node (lf 352267) (lf 126450682822667) (lf 352267) (lf 352267)) (node (lf 385063) (lf 9150566939844758159404) (lf 385063) (lf 385063)) (node (lf 9076798002144061571222) (lf 138004682096710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988130267224) (lf 792724800862027814) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161240211) (lf 1026920777309929496) (lf 14161240211) (lf 14161240211)) (node (lf 4094009373) (lf 1035947767908483130) (lf 4094009373) (lf 4094009373)) (node (lf 761933) (lf 792708305905909768) (lf 761933) (lf 761933)) (node (lf 3244315) (lf 122052770775110) (lf 3244315) (lf 3244315))) (node (node (lf 85837127663780156267462668) (lf 8412490002516081475612) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12101532535098593321030) (lf 9150611993433217990732) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 131407143526567) (lf 8191102043237306908684) (lf 131407143526567) (lf 131407143526567)) (lf 3490135))) (node (node (node (lf 1335431) (lf 100064618266664) (lf 1335431) (lf 1335431)) (node (lf 10920688686960707141640) (lf 1053958868151468072) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6107619411) (lf 1130500273828397082) (lf 6107619411) (lf 6107619411)) (node (lf 15906513073) (lf 999881586957139990) (lf 15906513073) (lf 15906513073))) (node (node (lf 918828891648401540) (lf 981902375571374166) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11215908654132681310224) (lf 918834384642506806) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5973385241) (lf 6124949611188743929864) (lf 5973385241) (lf 5973385241)) (node (lf 2056413) (lf 999890383721447462) (lf 2056413) (lf 2056413))) (node (node (lf 47832447000599) (lf 119852807749656) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033746499) (lf 1026932871938015296) (lf 5033746499) (lf 5033746499)) (node (lf 778327) (lf 7674755336560062316552) (lf 778327) (lf 778327)) (lf 3375401)) (node (node (lf 532509) (lf 900805692213428252) (lf 532509) (lf 532509)) (node (lf 99740291233317385855918090) (lf 137999716098084) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 57731139051561) (lf 972854491232124940) (lf 57731139051561) (lf 57731139051561)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 954857684640038923) (lf 10000375941) (lf 10000375941)) (node (lf 128654404575394) (lf 981879282807029804) (lf 128654404575394) (lf 128654404575394)) (node (lf 12544308436063486623764) (lf 1130534359360454692) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 765696606027989018) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 963856087935844376) (lf 1187857) (lf 1187857)) (node (lf 11946721428) (lf 8634103147273783115830) (lf 11946721428) (lf 11946721428)) (node (lf 136354006221000) (lf 8191020976244990836744) (lf 136354006221000) (lf 136354006221000)) (node (lf 3514795) (lf 936849889374634032) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 1117004865827602456) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369674953) (lf 1035947767908483136) (lf 15369674953) (lf 15369674953)) (node (lf 6913040483) (lf 828743704692031500) (lf 6913040483) (lf 6913040483)) (lf 3244351)) (node (node (lf 11476983971) (lf 9150503880653881835548) (lf 11476983971) (lf 11476983971)) (node (lf 12249124504285802504266) (lf 138001058430984) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131407546245291) (lf 7969669061156398088212) (lf 131407546245291) (lf 131407546245291)) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 126452897726522) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119232770189) (lf 7896107278036934131756) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 138000118644778) (lf 48934106488855) (lf 48934106488855)) (node (lf 974935) (lf 7969759141945038684196) (lf 974935) (lf 974935))) (node (node (lf 14027202705) (lf 819749693805658136) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 954875276826345530) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 828752500516749320) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 12348883014) (lf 3260687) (lf 3260687))) (node (node (lf 10404369013426366930954) (lf 1117018059967332376) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 98530627489893313900199942) (lf 9150548940839411433544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604255219359170596) (lf 8781325796003048243212) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3342667)) (node (node (lf 15369347237) (lf 918834384642424872) (lf 15369347237) (lf 15369347237)) (node (lf 5436465227) (lf 137998105100300) (lf 5436465227) (lf 5436465227)) (node (lf 7315497005) (lf 972878684514615316) (lf 7315497005) (lf 7315497005)) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 126452897726488) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 126450682822696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396576851988690042896) (lf 1130496975025029142) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040943823) (lf 747680006213517334) (lf 16040943823) (lf 16040943823))) (node (node (lf 80999653353768227677749252) (lf 136347495432203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 9150638997438796218412) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1130534361910591562) (lf 1777753) (lf 1777753)) (node (lf 140754200477880) (lf 972878685722574886) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10182728842672787832836) (lf 112155286781976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362526767) (lf 1053968763756265530) (lf 4362526767) (lf 4362526767)) (node (lf 6241755165) (lf 909828288926007304) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 972888577166475338) (lf 3391773) (lf 3391773))) (node (node (lf 121506572181645) (lf 819740898383806492) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027399305) (lf 9150548947436481200212) (lf 14027399305) (lf 14027399305)) (node (lf 130857387704486) (lf 765688907164893196) (lf 130857387704486) (lf 130857387704486)) (lf 3490139))) (node (node (node (lf 1597603) (lf 9060220968) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1130517866014703642) (lf 14698586323) (lf 14698586323)) (node (lf 130857723101360) (lf 7969930271034297679894) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 9961593105863934033926) (lf 1026940568519524363) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1499315) (lf 1026920777310011446) (lf 1499315) (lf 1499315)) (node (lf 8120901705) (lf 630578719320277000) (lf 8120901705) (lf 8120901705)) (node (lf 140754267504860) (lf 792726999885283370) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10256777044238889312262) (lf 136347495432216) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1859779) (lf 963886874261880896) (lf 1859779) (lf 1859779)) (node (lf 122610245099679) (lf 8191291192222633558024) (lf 122610245099679) (lf 122610245099679)) (lf 3244331)) (node (node (lf 1335331) (lf 981870486714056732) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 138002266234954) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 7674755338759085572108) (lf 1925227) (lf 1925227)) (lf 3441003))) (node (node (node (lf 1220741) (lf 100064618348598) (lf 1220741) (lf 1220741)) (node (lf 33538393350187) (lf 1116987273641410604) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307530389) (lf 137999849930790) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 909811792090808346) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1053928081825431576) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 116553870213178) (lf 3691307031) (lf 3691307031)) (node (lf 51133398212635) (lf 828744803935240200) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 909823886718713904) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 1053958868151468056) (lf 48929945346057) (lf 48929945346057)) (node (lf 14295867525) (lf 1053967664244621376) (lf 14295867525) (lf 14295867525)) (node (lf 15772459235) (lf 7969660049559096819724) (lf 15772459235) (lf 15772459235)) (lf 3547567)) (node (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301387) (lf 1130522262853320712) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411765419) (lf 7674539170375017906196) (lf 131407411765419) (lf 131407411765419)) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 112159246352448) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062946280693907620) (lf 7822338316140471222316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151174) (lf 1130517867491098672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 792723701350400036) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 918828887084204056) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 1053954470104891450) (lf 16644513974) (lf 16644513974)) (node (lf 120410684874907) (lf 6494001586253917896712) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 972891881070067792) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 85765799608348) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821735768159698950) (lf 9150620998433449492552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676901) (lf 693631313126834188) (lf 15906676901) (lf 15906676901)) (lf 3178833)) (node (node (lf 30239321546787) (lf 1053942375476805672) (lf 30239321546787) (lf 30239321546787)) (node (lf 5302214727) (lf 137998105378828) (lf 5302214727) (lf 5302214727)) (node (lf 15906726061) (lf 81370840350740) (lf 15906726061) (lf 15906726061)) (lf 9060220939)))) (node (node (node (node (lf 548883) (lf 136348502523928) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 1026930672914726952) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432137) (lf 1130514567211335702) (lf 14027432137) (lf 14027432137)) (node (lf 131407411994831) (lf 7674638250666331865110) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 95118293082253) (lf 1053952273028038728) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 954863182198292534) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603545) (lf 138003205652568) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 936839987327451174) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670547) (lf 125351036928024) (lf 117108525670547) (lf 117108525670547)) (node (lf 483383) (lf 963880277192015936) (lf 483383) (lf 483383)) (node (lf 14832804045) (lf 101164197412872) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 1071975465952804952) (lf 3277089) (lf 3277089))) (node (node (lf 990878240020267148) (lf 85766202408988) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 765688909446594572) (lf 66527500755045) (lf 66527500755045)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 117656804573224) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 8412535047308448284716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134467) (lf 1130494776941264932) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 999881587628425238) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 1117019160485757030) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 9150485880549023481910) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764553) (lf 5682263782215928414216) (lf 119311441764553) (lf 119311441764553)) (node (lf 210014640652382) (lf 972870983906541610) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782145171) (lf 1026930672914726936) (lf 118209782145171) (lf 118209782145171)) (node (lf 14295834819) (lf 1053958868151468096) (lf 14295834819) (lf 14295834819)) (node (lf 122610177917086) (lf 999873891047030792) (lf 122610177917086) (lf 122610177917086)) (lf 3391789)) (node (node (lf 3422871587) (lf 1116978477548437532) (lf 3422871587) (lf 3422871587)) (node (lf 981897982156300482) (lf 1130480481410842632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 61030076801099) (lf 8191327223218675843084) (lf 61030076801099) (lf 61030076801099)) (lf 3309935))) (node (node (node (lf 188423) (lf 9060220986) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 963864884029161516) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564368533) (lf 137999850209318) (lf 14564368533) (lf 14564368533)) (node (lf 958565) (lf 936833391868379162) (lf 958565) (lf 958565))) (node (node (lf 401425) (lf 4295295000) (lf 401425) (lf 401425)) (node (lf 101717107859607) (lf 126450682822714) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625001034) (lf 8191029983444245594120) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195149) (lf 7969930285327948841008) (lf 3195149) (lf 3195149))) (node (node (lf 5972893705) (lf 1035945568885194776) (lf 5972893705) (lf 5972893705)) (node (lf 954875284611940484) (lf 1117021358502264896) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15504007363) (lf 5682272791614206427148) (lf 15504007363) (lf 15504007363)) (lf 3260743)) (node (node (lf 55528357437477) (lf 819749693805658152) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758980237) (lf 1130534357481406472) (lf 13758980237) (lf 13758980237)) (node (lf 9224444023324234301610) (lf 828753600833699860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 116553870213131) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 1130534360165761072) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 7969930278730879074340) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1053936877918584856) (lf 10134659219) (lf 10134659219)) (node (lf 3959840811) (lf 1035944469373550650) (lf 3959840811) (lf 3959840811)) (node (lf 9224362949183415074970) (lf 7969741112153366380552) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 118759604682840) (lf 3227927) (lf 3227927))) (node (node (lf 119857371906203) (lf 963856087935942684) (lf 119857371906203) (lf 119857371906203)) (node (lf 44535120453641) (lf 8486457149184428113996) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616103) (lf 8191048000041778364428) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)) (node (node (lf 30239724199971) (lf 116553870164008) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731143) (lf 1130493676355878932) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 909808495569223700) (lf 15906676941) (lf 15906676941)) (lf 94560952975371)))) (node (node (node (node (lf 1204357) (lf 85766202163211) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 963882476215304232) (lf 26940786647049) (lf 26940786647049)) (node (lf 941365585509941392) (lf 1130534358420930582) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040960177) (lf 999900282413105174) (lf 16040960177) (lf 16040960177))) (node (node (lf 112710479093893) (lf 981901273039798283) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605737) (lf 1035927976698921014) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106505241) (lf 5460866824533992112136) (lf 48934106505241) (lf 48934106505241)) (node (lf 761917) (lf 7969930279830390702118) (lf 761917) (lf 761917))) (node (node (lf 14295474325) (lf 109955995140120) (lf 14295474325) (lf 14295474325)) (node (lf 532541) (lf 1117002666804314176) (lf 532541) (lf 532541)) (node (lf 1826911) (lf 972852292208869384) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 14966579351) (lf 963856087936090140) (lf 14966579351) (lf 14966579351)) (node (lf 58829979639883) (lf 9150639028225121796196) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500754985) (lf 909828289194442764) (lf 66527500754985) (lf 66527500754985)) (lf 3391845))) (node (node (node (lf 9463472261) (lf 94561892663307) (lf 9463472261) (lf 9463472261)) (node (lf 129204361715875) (lf 900814488306401324) (lf 129204361715875) (lf 129204361715875)) (node (lf 8043744303020015894674) (lf 1130514568150859812) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 6494019610548032061466) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 85765799510040) (lf 1433759) (lf 1433759)) (node (lf 12416491669) (lf 8486457137089800208438) (lf 12416491669) (lf 12416491669)) (node (lf 1117012018962530504) (lf 666607516339306504) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227907) (lf 8781587021274110623786) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 963882476215304216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369674947) (lf 1035945568885194816) (lf 15369674947) (lf 15369674947)) (node (lf 778321) (lf 6051198665889813790732) (lf 778321) (lf 778321)) (lf 3244337)) (node (node (lf 11208532131) (lf 8043699236229295472668) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173398212802) (lf 1130493675550572552) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13355938164705535475754) (lf 6493929535256949604372) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391859))) (node (node (node (lf 1237127) (lf 117653516009483) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1053936877918748716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106587207) (lf 138000118366250) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 6494001601647080685604) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 125351036780568) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 963880277192015930) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350219) (lf 693629116385280008) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 8781623053369664536624) (lf 3326221) (lf 3326221))) (node (node (lf 50031738724379) (lf 1035947767908483096) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964864132) (lf 8043735289215570313288) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 8634112179769926238370) (lf 7674521151578461880332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162443)) (node (node (lf 11611185315) (lf 963864884028997672) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301325) (lf 1130493675819008012) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742797) (lf 765693307493105684) (lf 7315742797) (lf 7315742797)) (lf 3359103))) (node (node (node (lf 109960827576454) (lf 119852807749643) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449485359) (lf 8043744281021662281772) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631447) (lf 138002265882694) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 1071946878650482724) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 900819985864507416) (lf 10403111059) (lf 10403111059)) (node (lf 4094124077) (lf 1026938369496236090) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 6494019600652427411464) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 972891874627551302) (lf 3490073) (lf 3490073))) (node (node (lf 1946378261) (lf 1116978477548240924) (lf 1946378261) (lf 1946378261)) (node (lf 57730333810761) (lf 8486484170782192386124) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029808136231) (lf 6494001588452941152268) (lf 61029808136231) (lf 61029808136231)) (lf 3539285)) (node (node (lf 88859811120685952419553286) (lf 128649974464552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040730831) (lf 137998641971220) (lf 16040730831) (lf 16040730831)) (node (lf 7449960551) (lf 972858890352525332) (lf 7449960551) (lf 7449960551)) (lf 9060220952))))) (node (node (node (node (node (lf 155653) (lf 117656804573208) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 117653516058664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712209) (lf 1130488178931875862) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 693636812966674454) (lf 7449927727) (lf 7449927727))) (node (node (lf 614411) (lf 128651921014848) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 8634103141776224976940) (lf 7449468967) (lf 7449468967)) (node (lf 1108004270019068054) (lf 1130517869235929162) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775325369) (lf 101166210400294) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 1053942375476805656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362559543) (lf 1053962166686400570) (lf 4362559543) (lf 4362559543)) (node (lf 761885) (lf 7969786148149640167432) (lf 761885) (lf 761885)) (node (lf 3277083) (lf 1071978764487606342) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 8486276978811053899804) (lf 86322065875085) (lf 86322065875085)) (node (lf 12101532535098123534344) (lf 8634112166567665778764) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 135805726941351) (lf 747674510937079820) (lf 135805726941351) (lf 135805726941351)) (lf 3359067))) (node (node (node (lf 1597575) (lf 100059182333963) (lf 1597575) (lf 1597575)) (node (lf 10920940892388331929636) (lf 1117009263874179112) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5839151171) (lf 138001058578458) (lf 5839151171) (lf 5839151171)) (node (lf 17248690353) (lf 82470351978518) (lf 17248690353) (lf 17248690353))) (node (node (lf 918828892453707908) (lf 1035945571099918422) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702701) (lf 954863182198341686) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865737) (lf 6272523563778688778248) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 8781650069469870669862) (lf 2105581) (lf 2105581))) (node (node (lf 10256632912558071889926) (lf 125351036977176) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5570617411) (lf 1035940071326974016) (lf 5570617411) (lf 5570617411)) (node (lf 778319) (lf 7969903241739952013320) (lf 778319) (lf 778319)) (lf 3457321)) (node (node (lf 204817) (lf 918820090991345692) (lf 204817) (lf 204817)) (node (lf 99740291233317385788735498) (lf 138000118751274) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500509225) (lf 999876089399001100) (lf 66527500509225) (lf 66527500509225)) (lf 3178857))) (node (node (node (lf 11074117765) (lf 981879282806915083) (lf 11074117765) (lf 11074117765)) (node (lf 128654538793122) (lf 1026915279751823404) (lf 128654538793122) (lf 128654538793122)) (node (lf 12544308438262509879316) (lf 1130496976098770982) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056403) (lf 909828290133966874) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 981870486713761816) (lf 1140957193) (lf 1140957193)) (node (lf 12349374612) (lf 8634112154473037873206) (lf 12349374612) (lf 12349374612)) (node (lf 136354006204616) (lf 666607518621007880) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178761) (lf 972878686393663536) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 963886874261880856) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295834757) (lf 1053962166686400576) (lf 14295834757) (lf 14295834757)) (node (lf 7181475939) (lf 666609715362562060) (lf 7181475939) (lf 7181475939)) (lf 3277119)) (node (node (lf 12013854883) (lf 7896161312436369653788) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285601153036) (lf 137997836664840) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130307900137643) (lf 8191029990041315360788) (lf 130307900137643) (lf 130307900137643)) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 128649974464519) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125925) (lf 8043681230626878980140) (lf 130303739125925) (lf 130303739125925)) (node (lf 47834326425623) (lf 1130534359763107882) (lf 47834326425623) (lf 47834326425623)) (node (lf 974903) (lf 765702103586127908) (lf 974903) (lf 974903))) (node (node (lf 936845489248239752) (lf 94561892663320) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1107986675685179542) (lf 981896874993221690) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245066955) (lf 738665110377365512) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 130854232637510) (lf 3293455) (lf 3293455))) (node (node (lf 10404369013426299748362) (lf 1117021358502264856) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 98531217785703672605851654) (lf 8634058121173113978952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382426148) (lf 6125012663782550487052) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391821)) (node (node (lf 15369281669) (lf 954863182198259752) (lf 15369281669) (lf 15369281669)) (node (lf 5436465223) (lf 1130514566540247052) (lf 5436465223) (lf 5436465223)) (node (lf 1941739) (lf 101165002719252) (lf 1941739) (lf 1941739)) (lf 9059893259)))) (node (node (node (node (lf 286731) (lf 126450682494987) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 128649974513704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858317001) (lf 1130500273559961622) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040943791) (lf 8191102048734865047574) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000833945388945089052676) (lf 954873081225707592) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 100059853570102) (lf 16040468655) (lf 16040468655)) (node (lf 5973401685) (lf 1130525566220091472) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315055288) (lf 999900283486847014) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 83418980732527781374738436) (lf 116553870163992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532535) (lf 1117019159478976570) (lf 532535) (lf 532535)) (node (lf 14832853205) (lf 936849886690279432) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 972891875701358672) (lf 3178785) (lf 3178785))) (node (node (lf 86321998758028) (lf 7527091322972686172188) (lf 86321998758028) (lf 86321998758028)) (node (lf 14564270217) (lf 9150566961834990714964) (lf 14564270217) (lf 14564270217)) (node (lf 135255434215590) (lf 7453250294686092181516) (lf 135255434215590) (lf 135255434215590)) (lf 3318163))) (node (node (node (lf 873787397950718084) (lf 109960223064104) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831877675) (lf 819749694074175532) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 1130525562596212762) (lf 14295916739) (lf 14295916739)) (node (lf 1153052362329948336) (lf 936831192845123606) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1187975) (lf 1035947770123173978) (lf 1187975) (lf 1187975)) (node (lf 1466531) (lf 1035927976698970166) (lf 1466531) (lf 1466531)) (node (lf 5973286937) (lf 7969624018563054534664) (lf 5973286937) (lf 5973286937)) (node (lf 974959) (lf 972878685991010346) (lf 974959) (lf 974959))) (node (node (lf 10256777044238822162438) (lf 954873077803057176) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14161633475) (lf 981901273039798336) (lf 14161633475) (lf 14161633475)) (node (lf 122610177982670) (lf 936823496263729160) (lf 122610177982670) (lf 122610177982670)) (lf 3260715)) (node (node (lf 2617548835) (lf 1026906483658850332) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 138002668888144) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030211084363) (lf 8191264172823892541452) (lf 61030211084363) (lf 61030211084363)) (lf 3162479))) (node (node (node (lf 1351813) (lf 100059853537291) (lf 1351813) (lf 1351813)) (node (lf 26941055131661) (lf 900814488306450476) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916693) (lf 1130514568285077542) (lf 14295916693) (lf 14295916693)) (node (lf 1728691) (lf 936833390257684506) (lf 1728691) (lf 1728691))) (node (node (lf 139273) (lf 1116978477548142616) (lf 139273) (lf 139273)) (node (lf 7986405415) (lf 117653516058682) (lf 7986405415) (lf 7986405415)) (node (lf 52232909905995) (lf 675614715594063880) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 936845484885590064) (lf 3293449) (lf 3293449))) (node (node (lf 1677893641) (lf 1117009263874179096) (lf 1677893641) (lf 1677893641)) (node (lf 15369609349) (lf 1117018059967332416) (lf 15369609349) (lf 15369609349)) (node (lf 15369789635) (lf 8191020978444014092300) (lf 15369789635) (lf 15369789635)) (lf 3162439)) (node (node (lf 8338730055520019054755) (lf 8043744272225569259548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 1130525561388253192) (lf 114912724082829) (lf 114912724082829)) (node (lf 129207851638955) (lf 7969687075554907602964) (lf 129207851638955) (lf 129207851638955)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 112155286831115) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907596) (lf 8043699245025388494892) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 1130522265537675312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 101166076461092) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 954857684640038936) (lf 1812127763) (lf 1812127763)) (node (lf 4094124083) (lf 963886874261880890) (lf 4094124083) (lf 4094124083)) (node (lf 9224371956933029675210) (lf 828753600028393480) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 999913478834339920) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820755) (lf 85766202261532) (lf 120407194820755) (lf 120407194820755)) (node (lf 1646665) (lf 7896161338824648720460) (lf 1646665) (lf 1646665)) (node (lf 129757741858980) (lf 7453178237092054122508) (lf 129757741858980) (lf 129757741858980)) (lf 3244369)) (node (node (lf 56627600613411) (lf 1116992771199516712) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989323) (lf 1130534357749841932) (lf 6375989323) (lf 6375989323)) (node (lf 1941733) (lf 1071938082557181972) (lf 1941733) (lf 1941733)) (lf 85770966892568)))) (node (node (node (node (lf 548899) (lf 136347495104523) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 1035937872303685672) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724066449) (lf 1130517865746268182) (lf 114912724066449) (lf 114912724066449)) (node (lf 131407411994799) (lf 792716004769005590) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112710479126669) (lf 1117002667811340360) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071953480082866342) (lf 963870381587251254) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5973401673) (lf 138003608305758) (lf 5973401673) (lf 5973401673)) (node (lf 2056411) (lf 972868784883286054) (lf 2056411) (lf 2056411))) (node (node (lf 14295408787) (lf 126450682773528) (lf 14295408787) (lf 14295408787)) (node (lf 483375) (lf 1026930672914726976) (lf 483375) (lf 483375)) (node (lf 14832803997) (lf 1071957875511640072) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 1071978764487688286) (lf 3178789) (lf 3178789))) (node (node (lf 120956816359564) (lf 900805692213379100) (lf 120956816359564) (lf 120956816359564)) (node (lf 50032947060803) (lf 8412697199984778100822) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731273498697) (lf 792710504929165324) (lf 57731273498697) (lf 57731273498697)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 125353386082344) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 8633895976193365557292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134419) (lf 1130496975964553252) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 1071939182069088278) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 85764591550488) (lf 1302663) (lf 1302663)) (node (lf 12416606373) (lf 7822338321638029361206) (lf 12416606373) (lf 12416606373)) (node (lf 136903762043093) (lf 6124985639985762959368) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105593) (lf 93465468256298) (lf 2105593) (lf 2105593))) (node (node (lf 118209782210711) (lf 1035937872303685656) (lf 118209782210711) (lf 118209782210711)) (node (lf 15369576643) (lf 1117009263874179136) (lf 15369576643) (lf 15369576643)) (node (lf 122609909481630) (lf 1071931485487693832) (lf 122609909481630) (lf 122609909481630)) (lf 3457325)) (node (node (lf 6644097059) (lf 7822320292945868685340) (lf 6644097059) (lf 6644097059)) (node (lf 1053955576194228418) (lf 1130484879457419272) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076604459) (lf 972854492306014220) (lf 61030076604459) (lf 61030076604459)) (lf 3342703))) (node (node (node (lf 319495) (lf 4295442443) (lf 319495) (lf 319495)) (node (lf 59926672416805) (lf 981879282807078956) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832803989) (lf 1130534359494672422) (lf 14832803989) (lf 14832803989)) (node (lf 958549) (lf 8191327230915257237530) (lf 958549) (lf 958549))) (node (node (lf 663569) (lf 109955994943512) (lf 663569) (lf 663569)) (node (lf 135802102669479) (lf 128649974513722) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625000986) (lf 675614717875765256) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244301) (lf 936845486496284720) (lf 3244301) (lf 3244301))) (node (node (lf 10330573011789929414664) (lf 1053959967663112216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1026932878649868420) (lf 7822338331533634011208) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15504007331) (lf 6124994649384040972300) (lf 15504007331) (lf 15504007331)) (lf 3293511)) (node (node (lf 55528088969221) (lf 94561892663336) (lf 55528088969221) (lf 55528088969221)) (node (lf 14832771277) (lf 1130484879725854732) (lf 14832771277) (lf 14832771277)) (node (lf 9224435015574619766954) (lf 747678906701889556) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3441021))) (node (node (node (lf 900799099506311300) (lf 117656804573248) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 8043735273822407524396) (lf 3288719403) (lf 3288719403)) (node (lf 135804653084887) (lf 138002669437008) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781943) (lf 936838889426518052) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1116987273641295896) (lf 10403094675) (lf 10403094675)) (node (lf 3959840795) (lf 1053958868151468090) (lf 3959840795) (lf 3959840795)) (node (lf 9224371956382669815962) (lf 8191102041038283653128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 122058139566174) (lf 3277079) (lf 3277079))) (node (node (lf 119857237680274) (lf 1026906483658653724) (lf 119857237680274) (lf 119857237680274)) (node (lf 57730333745223) (lf 8634031101774372962380) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273252903) (lf 8781343810401557757964) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)) (node (node (lf 88858040197222780681601030) (lf 117653516009512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 1130494775867523092) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 7969930269934786052116) (lf 15906676909) (lf 15906676909)) (lf 100064618266648)))) (node (node (node (node (lf 1335429) (lf 981870489734168604) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 963886874261880872) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 1130493676758532122) (lf 1728595) (lf 1728595)) (node (lf 17248936145) (lf 101165136936982) (lf 17248936145) (lf 17248936145))) (node (node (lf 112711552966797) (lf 1026937269984591883) (lf 112711552966797) (lf 112711552966797)) (node (lf 91880723694654925561987088) (lf 1053942375476838454) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882073) (lf 5534653800828964536328) (lf 66526426882073) (lf 66526426882073)) (node (lf 1711431637323710524) (lf 936839988938145830) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14295408773) (lf 112155286831128) (lf 14295408773) (lf 14295408773)) (node (lf 532529) (lf 954875276826345536) (lf 532529) (lf 532529)) (node (lf 6376087639) (lf 999873890375745544) (lf 6376087639) (lf 6376087639)) (lf 3260711)) (node (node (lf 122056462254230) (lf 981870486714007580) (lf 122056462254230) (lf 122056462254230)) (node (lf 58829979607107) (lf 137997837049864) (lf 58829979607107) (lf 58829979607107)) (node (lf 57731273269289) (lf 972878683977744396) (lf 57731273269289) (lf 57731273269289)) (lf 3424613))) (node (node (node (lf 10000343173) (lf 94562295316491) (lf 10000343173) (lf 10000343173)) (node (lf 95669055742114) (lf 918828887084318764) (lf 95669055742114) (lf 95669055742114)) (node (lf 1744981) (lf 1130517866685792292) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 828755800259641370) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 85766202163224) (lf 1695903) (lf 1695903)) (node (lf 12349489316) (lf 8043744286519220420662) (lf 12349489316) (lf 12349489316)) (node (lf 119311374647496) (lf 7453151213295266594824) (lf 119311374647496) (lf 119311374647496)) (node (lf 3252619) (lf 8191327239711350259754) (lf 3252619) (lf 3252619))) (node (node (lf 963870386419851398) (lf 981896874993221656) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14295867593) (lf 1053959967663112256) (lf 14295867593) (lf 14295867593)) (node (lf 729169) (lf 6124985642184786214924) (lf 729169) (lf 729169)) (lf 3260721)) (node (node (lf 11476967587) (lf 8412634117704157593628) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1130494775062216712) (lf 1679437) (lf 1679437)) (node (lf 13355938164705535279146) (lf 828744804740546580) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3252619))) (node (node (node (lf 1368199) (lf 119855827861562) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 1116987273641459756) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48934106587159) (lf 1130514568553513002) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 828753601907441700) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 126450682626072) (lf 14026940557) (lf 14026940557)) (node (lf 828762948696850582) (lf 981894675969933370) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610379350171) (lf 6125057697579801018376) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 114361557975110) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 1117012562409111576) (lf 50031738707987) (lf 50031738707987)) (node (lf 47833655337027) (lf 8486457146985404858440) (lf 47833655337027) (lf 47833655337027)) (node (lf 1876069) (lf 7969669056758351577100) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 125905692565667) (lf 1116987273641295912) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738445) (lf 1130494775330652172) (lf 14832738445) (lf 14832738445)) (node (lf 7315742765) (lf 792714905257377812) (lf 7315742765) (lf 7315742765)) (lf 3383707))) (node (node (node (lf 109960827576452) (lf 125353386082368) (lf 109960827576452) (lf 109960827576452)) (node (lf 3154468903) (lf 9150548925446248644652) (lf 3154468903) (lf 3154468903)) (node (lf 135804653068439) (lf 138002668585030) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466164312) (lf 828755801064947750) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013723795) (lf 918834384642424856) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 1035945568885194810) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 828755799051681800) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 114356189265990) (lf 3522841) (lf 3522841))) (node (node (lf 1946378253) (lf 774704901707366428) (lf 1946378253) (lf 1946378253)) (node (lf 48933703852041) (lf 8634058123372137234508) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214782563847118798918) (lf 828753600296828940) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359063)) (node (node (lf 88859811120685952352403462) (lf 136347495383080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 1130514567077117972) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833871) (lf 999880488116797460) (lf 61030076833871) (lf 61030076833871)) (lf 4295163915))))) (node (node (node (node (node (lf 286725) (lf 119855827861528) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 119852807749672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465225) (lf 1130493676490096662) (lf 5436465225) (lf 5436465225)) (node (lf 13503516619794991923246) (lf 6494001593950499291158) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 128649974513675) (lf 1155085) (lf 1155085)) (node (lf 909359) (lf 9150611975841031946284) (lf 909359) (lf 909359)) (node (lf 1108007568621101206) (lf 1130525565817438282) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 141303956054201) (lf 909828290939273254) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220629) (lf 4295442456) (lf 1220629) (lf 1220629)) (node (lf 4362559535) (lf 1117012562409111610) (lf 4362559535) (lf 4362559535)) (node (lf 6241820749) (lf 792708308187611144) (lf 6241820749) (lf 6241820749)) (node (lf 3293467) (lf 936859780147445834) (lf 3293467) (lf 3293467))) (node (node (lf 121506572230805) (lf 9150359765465805717532) (lf 121506572230805) (lf 121506572230805)) (node (lf 12101532535098593320968) (lf 9150639015030982262860) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 135255904018658) (lf 6494019602851450667020) (lf 135255904018658) (lf 135255904018658)) (lf 3391835))) (node (node (node (lf 1335443) (lf 9060171816) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331929608) (lf 1035953265466703912) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5839151123) (lf 137999044624410) (lf 5839151123) (lf 5839151123)) (node (lf 140753462198480) (lf 7969903249436533407766) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 647185) (lf 1035945568885194763) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 963870381587300406) (lf 11879686289) (lf 11879686289)) (node (lf 48933972287513) (lf 6493884492663606050824) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105565) (lf 7453277332776530870314) (lf 2105565) (lf 2105565))) (node (node (lf 10256777027746147745798) (lf 126450682822680) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1663171) (lf 1053954470104891456) (lf 1663171) (lf 1663171)) (node (lf 6376087639) (lf 909801898499457032) (lf 6376087639) (lf 6376087639)) (lf 3162411)) (node (node (lf 532505) (lf 954848888547180572) (lf 532505) (lf 532505)) (node (lf 120410416455883) (lf 138000521404464) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196222757368004680) (lf 76972793839628) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3228009))) (node (node (node (lf 1155205) (lf 1026915279751708683) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 1035922479140782124) (lf 1417261) (lf 1417261)) (node (lf 12544308438262711230484) (lf 1130500274633703462) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2056371) (lf 972878684917268506) (lf 2056371) (lf 2056371))) (node (node (lf 139277) (lf 1026906483658555416) (lf 139277) (lf 139277)) (node (lf 1499191) (lf 109955995140154) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 6124994647185017716744) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 999900284157935664) (lf 3211529) (lf 3211529))) (node (node (lf 1677910025) (lf 1026937269984591896) (lf 1677910025) (lf 1677910025)) (node (lf 15369576581) (lf 1117012562409111616) (lf 15369576581) (lf 15369576581)) (node (lf 7181492323) (lf 7453151215494289850380) (lf 7181492323) (lf 7181492323)) (lf 3309887)) (node (node (lf 15235080355) (lf 8043735265026314502172) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285802504204) (lf 1130514566271811592) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 131407411962059) (lf 675621314945531924) (lf 131407411962059) (lf 131407411962059)) (lf 3473785))) (node (node (node (lf 40134926016521) (lf 109960223064128) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 8633977040986658373676) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 138000521019440) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 828759099465662500) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 94562295316504) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 1026932871938015290) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066907) (lf 7969732104954111623176) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 972888582535184458) (lf 3326223) (lf 3326223))) (node (node (lf 87421711769747) (lf 774704900767809564) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217821732469624815622) (lf 8486529204579442917448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134604257418583777316) (lf 6272586616372495335436) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3457357)) (node (node (lf 1026915284114751620) (lf 981884780365135912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1130517865075179532) (lf 6376005711) (lf 6376005711)) (node (lf 15906726117) (lf 936830091722801172) (lf 15906726117) (lf 15906726117)) (lf 9060024331)))) (node (node (node (node (lf 548875) (lf 128651921014808) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 136347495432232) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448525) (lf 138001058545686) (lf 14027448525) (lf 14027448525)) (node (lf 16040911055) (lf 747680008495218710) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 963880280480464968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 900819985864540214) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 138002668781648) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905708208312) (lf 101166210678822) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10182981044251920580612) (lf 117653516009496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 532527) (lf 918844280247222336) (lf 532527) (lf 532527)) (node (lf 14832853197) (lf 972878683709308936) (lf 14832853197) (lf 14832853197)) (node (lf 3211553) (lf 1071971067906293840) (lf 3211553) (lf 3211553))) (node (node (lf 120956816408724) (lf 8412535038512355262492) (lf 120956816408724) (lf 120956816408724)) (node (lf 119311039013001) (lf 8486529211176512684116) (lf 119311039013001) (lf 119311039013001)) (node (lf 135255904018598) (lf 7969759128750899150860) (lf 135255904018598) (lf 135255904018598)) (lf 3375457))) (node (node (node (lf 1089541) (lf 116557292929064) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 819749694476828716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 137999044902938) (lf 14295916691) (lf 14295916691)) (node (lf 140753461969072) (lf 8191327228716233981974) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1302673) (lf 1053962166686400523) (lf 1302673) (lf 1302673)) (node (lf 1466515) (lf 1053942375476887606) (lf 1466515) (lf 1466515)) (node (lf 8120901657) (lf 630578721601978376) (lf 8120901657) (lf 8120901657)) (node (lf 974943) (lf 101166479114282) (lf 974943) (lf 974943))) (node (node (lf 100615985488019) (lf 963880277192015896) (lf 100615985488019) (lf 100615985488019)) (node (lf 15235375299) (lf 1026937269984591936) (lf 15235375299) (lf 15235375299)) (node (lf 1004422578034032798) (lf 8191327221019652587528) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309867)) (node (node (lf 2885984291) (lf 1035913683047809052) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 138003608412254) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030211084331) (lf 8781559983183671934988) (lf 61030211084331) (lf 61030211084331)) (lf 3211631))) (node (node (node (lf 1105927) (lf 1035927978913873974) (lf 1105927) (lf 1105927)) (node (lf 59926672416811) (lf 918828887084367916) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832836821) (lf 1130517866820010022) (lf 14832836821) (lf 14832836821)) (node (lf 1126035161941164210) (lf 999883785980395546) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3288473609) (lf 100059182333976) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 119852807749690) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 7674521149379438624776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 972874282441424944) (lf 3326217) (lf 3326217))) (node (node (lf 5972893717) (lf 981902372551442456) (lf 5972893717) (lf 5972893717)) (node (lf 15369674885) (lf 1053968763756265536) (lf 15369674885) (lf 15369674885)) (node (lf 15369789603) (lf 666609717644263436) (lf 15369789603) (lf 15369789603)) (lf 3211591)) (node (node (lf 1351717) (lf 8412697168098940895260) (lf 1351717) (lf 1351717)) (node (lf 14832738507) (lf 74774643277832) (lf 14832738507) (lf 14832738507)) (node (lf 9224444023324234498250) (lf 693635713455046676) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 116553870213127) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 8412634126500250615852) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215052822) (lf 1130525564072607792) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 972867685371658276) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 963864884028997656) (lf 3422773267) (lf 3422773267)) (node (lf 4094124075) (lf 981901273039798330) (lf 4094124075) (lf 4094124075)) (node (lf 9224371956933029675162) (lf 747672309632122888) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 114361558171728) (lf 3162391) (lf 3162391))) (node (node (lf 86871888846994) (lf 918820090991149084) (lf 86871888846994) (lf 86871888846994)) (node (lf 48933703852103) (lf 8043735291414593568844) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 7674539165976971395084) (lf 1892455) (lf 1892455)) (lf 3342673)) (node (node (lf 30239724216359) (lf 4295442472) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 1130485979774369812) (lf 7449731147) (lf 7449731147)) (node (lf 1941709) (lf 7674755343157132083220) (lf 1941709) (lf 1941709)) (lf 85763786211339)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85765799510027) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 1117002666804314152) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027432081) (lf 1130525562327777302) (lf 14027432081) (lf 14027432081)) (node (lf 1076488969238724782) (lf 101165136658454) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112711552868493) (lf 981896874993221643) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 981884780365168694) (lf 1450033) (lf 1450033)) (node (lf 8120901719) (lf 1130534363252768862) (lf 8120901719) (lf 8120901719)) (node (lf 893021) (lf 999890383050162214) (lf 893021) (lf 893021))) (node (node (lf 10537312389) (lf 128649974464536) (lf 10537312389) (lf 10537312389)) (node (lf 1432179869768663086) (lf 1035937872303685696) (lf 1432179869768663086) (lf 1432179869768663086)) (node (lf 14832738461) (lf 909801896486158344) (lf 14832738461) (lf 14832738461)) (lf 3162407)) (node (node (lf 10671579287) (lf 918820090991296540) (lf 10671579287) (lf 10671579287)) (node (lf 58829040083011) (lf 8634058128869695373398) (lf 58829040083011) (lf 58829040083011)) (node (lf 57731273498665) (lf 7969786150348663422988) (lf 57731273498665) (lf 57731273498665)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 126452897726504) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 9150404810258172526636) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569923) (lf 1130500274499485732) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 828753601236353050) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 774704900767711256) (lf 1433735) (lf 1433735)) (node (lf 12416606357) (lf 8486421108292781178934) (lf 12416606357) (lf 12416606357)) (node (lf 136903762043081) (lf 6493920521460625080328) (lf 136903762043081) (lf 136903762043081)) (node (lf 3187075) (lf 909820590197129258) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 1117002666804314136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14295867587) (lf 981902372551442496) (lf 14295867587) (lf 14295867587)) (node (lf 1004422578034032798) (lf 5534689831825006821388) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178801)) (node (node (lf 3422904355) (lf 7896107269240841109532) (lf 3422904355) (lf 3422904355)) (node (lf 1053962173398221003) (lf 1130485978969063432) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 58830516477995) (lf 8781650055176219508748) (lf 58830516477995) (lf 58830516477995)) (lf 3482023))) (node (node (node (lf 581639) (lf 112155286781963) (lf 581639) (lf 581639)) (node (lf 90671650296583557193433100) (lf 1026915279751872556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990910679573217428) (lf 1130500274902138922) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 972862188887408666) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 116553870016536) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 136347495432250) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955624935450) (lf 693629114103578632) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260685) (lf 8191327243009885143088) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 1117010363385823256) (lf 1269787) (lf 1269787)) (node (lf 1026937276696379524) (lf 8633995070778330677320) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15772442819) (lf 6272568601973985820684) (lf 15772442819) (lf 15772442819)) (lf 3342663)) (node (node (lf 10773096719422698307588) (lf 94562295316520) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906513101) (lf 1130485979237498892) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 747678908983590932) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 900799099506311300) (lf 117653516058635) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 8634031084182186917932) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881943) (lf 138003608961118) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577650871) (lf 8191327236412815376420) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 100059450884120) (lf 12013707411) (lf 12013707411)) (node (lf 3959775259) (lf 1117009263874179130) (lf 3959775259) (lf 3959775259)) (node (lf 1810525) (lf 747672311913824264) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 972888576092618822) (lf 3293463) (lf 3293463))) (node (node (lf 119857371898002) (lf 1035913683047612444) (lf 119857371898002) (lf 119857371898002)) (node (lf 48933166964745) (lf 9150539935839179931724) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808365607) (lf 7969732107153134878732) (lf 61029808365607) (lf 61029808365607)) (lf 3473749)) (node (node (lf 88859811084653856798556166) (lf 119852807700520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 1130496974890811412) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 936830093333495828) (lf 15906480301) (lf 15906480301)) (lf 9060171800)))) (node (node (node (node (lf 1597573) (lf 1035913685262712860) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 1026937269984591912) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839167571) (lf 1130494776270176282) (lf 5839167571) (lf 5839167571)) (node (lf 17248936113) (lf 936831191234428950) (lf 17248936113) (lf 17248936113))) (node (node (lf 774704907479523460) (lf 1035944471588290644) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11215841098488869093392) (lf 1116992771199549494) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385289) (lf 5682227753418909384712) (lf 5973385289) (lf 5973385289)) (node (lf 2105595) (lf 8191327237512327004198) (lf 2105595) (lf 2105595))) (node (node (lf 954848892909928580) (lf 116553870213144) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575921) (lf 963882476215304256) (lf 4362575921) (lf 4362575921)) (node (lf 778331) (lf 74773770584072) (lf 778331) (lf 778331)) (lf 3309863)) (node (node (lf 4362313753) (lf 1053928081825677340) (lf 4362313753) (lf 4362313753)) (node (lf 99739700883462732043010058) (lf 137998105485324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 101164465848332) (lf 66527500738633) (lf 66527500738633)) (lf 3457381))) (node (node (node (lf 11074084997) (lf 900814492534374444) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438178) (lf 954857684640153644) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12544308438262711230546) (lf 1130525563267301412) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023635) (lf 7674611231267590848538) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 900805692213133336) (lf 1695919) (lf 1695919)) (node (lf 12349489300) (lf 8412697182392592056374) (lf 12349489300) (lf 12349489300)) (node (lf 136354006221012) (lf 7674512142180183867400) (lf 136354006221012) (lf 136354006221012)) (node (lf 3318163) (lf 972870984980430890) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551422750854) (lf 1026932871938015256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15369609417) (lf 1117010363385823296) (lf 15369609417) (lf 15369609417)) (node (lf 1585318752055656528) (lf 6272559594774731063308) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3309873)) (node (node (lf 12013838499) (lf 8486421093999130017820) (lf 12013838499) (lf 12013838499)) (node (lf 59928820162635) (lf 1130496974085505032) (lf 59928820162635) (lf 59928820162635)) (node (lf 13355929156955920744490) (lf 675621312663830548) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3375481))) (node (node (node (lf 1122313) (lf 119852807700491) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 7527172396562072010796) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 1130517867088445482) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 7969741127546529169444) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 128649974317080) (lf 11879456905) (lf 11879456905)) (node (lf 1107986675685277862) (lf 1053952271081603130) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733439179) (lf 6272631650169745866760) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211535) (lf 118759604551750) (lf 3211535) (lf 3211535))) (node (node (lf 10404224881745549475850) (lf 1035953265466703896) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 56630687899719) (lf 8634031099575349706824) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418583777378) (lf 8191029985643268849676) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3244363)) (node (node (lf 15369281699) (lf 100059450884136) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898132620) (lf 1130496974353940492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 101165002440724) (lf 7315693645) (lf 7315693645)) (lf 3408255))) (node (node (node (lf 106507) (lf 125351036977163) (lf 106507) (lf 106507)) (node (lf 385067) (lf 8412697176895033917484) (lf 385067) (lf 385067)) (node (lf 1108007568621101266) (lf 138003608223814) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1693419988264583272) (lf 828759099599880230) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161207443) (lf 954863182198259736) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 1117010363385823290) (lf 4362575917) (lf 4362575917)) (node (lf 6241869853) (lf 7674611221371986198536) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 999917870841004102) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 774704902110019612) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874249) (lf 9150566957436944203852) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 747674508655378444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408215)) (node (node (lf 100617059360931) (lf 109955995140136) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040714443) (lf 1130517865612050452) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833839) (lf 1071938082557460500) (lf 61030076833839) (lf 61030076833839)) (lf 109960223064088))))) (node (node (node (node (node (lf 548869) (lf 125353386082328) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 125351036977192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448841) (lf 1130494776001740822) (lf 5436448841) (lf 5436448841)) (node (lf 16040943847) (lf 828753600967917590) (lf 16040943847) (lf 16040943847))) (node (node (lf 42334217805837) (lf 136348502523968) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 8634112148975479734316) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 138002266128458) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477912) (lf 936849888703545382) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 46731190542357) (lf 109955995090968) (lf 46731190542357) (lf 46731190542357)) (node (lf 532539) (lf 1035953265466703930) (lf 532539) (lf 532539)) (node (lf 6241820701) (lf 101164197134344) (lf 6241820701) (lf 6241820701)) (node (lf 3326235) (lf 8191327257303536304202) (lf 3326235) (lf 3326235))) (node (node (lf 121506572230797) (lf 819740897981153308) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564335817) (lf 8043744303011894837332) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365720846502) (lf 828755799320117260) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440987))) (node (node (node (lf 1597587) (lf 3892641803) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331913224) (lf 1117018059967332392) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14430150867) (lf 1130514567479771162) (lf 14430150867) (lf 14430150867)) (node (lf 140753462198448) (lf 909809595080851478) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 647215) (lf 1117010364392734806) (lf 647215) (lf 647215)) (node (lf 97318457409680) (lf 981884780365217846) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865689) (lf 828739306377019400) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 7969786166841337839658) (lf 1941725) (lf 1941725))) (node (node (lf 84023517546404981246148614) (lf 128649974513688) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1728707) (lf 1117004865827602496) (lf 1728707) (lf 1728707)) (node (lf 122610245099727) (lf 7969930263337716285448) (lf 122610245099727) (lf 122610245099727)) (lf 3195179)) (node (node (lf 1297071878934036496) (lf 963856087936139292) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 120410282221763) (lf 16845283398) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196222757367775272) (lf 1071933684510670860) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3391851))) (node (node (node (lf 11074183301) (lf 100059450884107) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 1053936877918699564) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564368595) (lf 138001058676774) (lf 14564368595) (lf 14564368595)) (node (lf 1859795) (lf 101165405372442) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1035913683047514136) (lf 3288473613) (lf 3288473613)) (node (lf 3691405351) (lf 112155286831162) (lf 3691405351) (lf 3691405351)) (node (lf 52233044189259) (lf 6493929528659879837704) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 101166881767472) (lf 3227913) (lf 3227913))) (node (node (lf 5972893719) (lf 1035944469373550616) (lf 5972893719) (lf 5972893719)) (node (lf 15369674957) (lf 1035953265466703936) (lf 15369674957) (lf 15369674957)) (node (lf 15504023779) (lf 7674512144379207122956) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 12013887651) (lf 8634031075386093895708) (lf 12013887651) (lf 12013887651)) (node (lf 14027432139) (lf 1130517864806744072) (lf 14027432139) (lf 14027432139)) (node (lf 131407411962027) (lf 693635711173345300) (lf 131407411962027) (lf 131407411962027)) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 112155286831111) (lf 40134926082057) (lf 40134926082057)) (node (lf 792728653582860428) (lf 9150485875051465343020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 65426780905495) (lf 1130514568956166192) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798647) (lf 7969786163542802956324) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 900814488306286616) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1035940071326974010) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 738665112659066888) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 111063023288394) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 819740897712603164) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789605) (lf 828747003226963980) (lf 15369789605) (lf 15369789605)) (lf 3490125)) (node (node (lf 1368103) (lf 1035927976698888232) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 1130525561656688652) (lf 7449747535) (lf 7449747535)) (node (lf 15906726093) (lf 972858889278636052) (lf 15906726093) (lf 15906726093)) (lf 100064618266635)))) (node (node (node (node (lf 286739) (lf 128649974185995) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 954873077803057192) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448521) (lf 137998776188950) (lf 14027448521) (lf 14027448521)) (node (lf 16040911023) (lf 765694407004733462) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743109) (lf 981894678989979720) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 918834384642457654) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 1130534362313244752) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754200232120) (lf 1071957877524906022) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10537312403) (lf 119852807700504) (lf 10537312403) (lf 10537312403)) (node (lf 3959873583) (lf 954873077803057216) (lf 3959873583) (lf 3959873583)) (node (lf 14832853149) (lf 999900281473581064) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 999917871512141912) (lf 3244321) (lf 3244321))) (node (node (lf 120956816408716) (lf 8486322014807327686684) (lf 120956816408716) (lf 120956816408716)) (node (lf 118761216090248) (lf 8634103163766457532500) (lf 118761216090248) (lf 118761216090248)) (node (lf 1108016365720846502) (lf 8191120057635816423436) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408225))) (node (node (node (lf 872488965) (lf 116553870016523) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 7527091331768779194412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 1130534358689366042) (lf 14698602707) (lf 14698602707)) (node (lf 140753327751344) (lf 972859989864153110) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1433745) (lf 1035953267681312868) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 1116992771199598646) (lf 12282388643) (lf 12282388643)) (node (lf 66526426767385) (lf 5534689829625983565832) (lf 66526426767385) (lf 66526426767385)) (node (lf 909407) (lf 909820588183830570) (lf 909407) (lf 909407))) (node (node (lf 118208171532435) (lf 981894675969933336) (lf 118208171532435) (lf 118208171532435)) (node (lf 13758963907) (lf 1035944469373550656) (lf 13758963907) (lf 13758963907)) (node (lf 122610177982622) (lf 972852293282758664) (lf 122610177982622) (lf 122610177982622)) (lf 3326251)) (node (node (lf 2886000675) (lf 1053928081825726492) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 138004682154094) (lf 129207314768067) (lf 129207314768067)) (node (lf 59930564976683) (lf 936825695286984716) (lf 59930564976683) (lf 59930564976683)) (lf 3285391))) (node (node (node (lf 73735) (lf 1116992772206690358) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 954857684640202796) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237781) (lf 1130525563401519142) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 84669375234074) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 3892641816) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 125351036977210) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 7969669054559328321544) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 96764003139632) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 1026938369496236056) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026937276964864194) (lf 1117019159478976576) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 15772475619) (lf 8781316788803793485836) (lf 15772475619) (lf 15772475619)) (lf 3227975)) (node (node (lf 55528088969251) (lf 9150620974244193681436) (lf 55528088969251) (lf 55528088969251)) (node (lf 15906480331) (lf 137997836943368) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234498218) (lf 6494001592850987663380) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3391869))) (node (node (node (lf 79791760605869320014209030) (lf 116557292929088) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062946280693858444) (lf 8633995055385167888428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110882003) (lf 138000521297968) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130743) (lf 90166933372964) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 1026915279751708696) (lf 5570256915) (lf 5570256915)) (node (lf 4094124059) (lf 1026937269984591930) (lf 4094124059) (lf 4094124059)) (node (lf 9224371956933029609626) (lf 7674593206973476683784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 999917876880851032) (lf 3211543) (lf 3211543))) (node (node (lf 981871590655615122) (lf 954848888546983964) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 57729796874311) (lf 8412670172889455689804) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616135) (lf 7969687071156861091852) (lf 61029942616135) (lf 61029942616135)) (lf 3375445)) (node (node (lf 56628540153895) (lf 112155286781992) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 1130488178797658132) (lf 6375989319) (lf 6375989319)) (node (lf 1941677) (lf 7969903248337021779988) (lf 1941677) (lf 1941677)) (lf 9060024344)))) (node (node (node (node (lf 1106053) (lf 85770967187484) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 954875276826345512) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399313) (lf 137998776467478) (lf 14027399313) (lf 14027399313)) (node (lf 16040960209) (lf 972878684648833046) (lf 16040960209) (lf 16040960209))) (node (node (lf 95118293049477) (lf 963886877550231636) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622121) (lf 1026920777309962294) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973401625) (lf 138004682096744) (lf 5973401625) (lf 5973401625)) (node (lf 892989) (lf 91266445000742) (lf 892989) (lf 892989))) (node (node (lf 117108525670533) (lf 136347495383064) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575921) (lf 1053952271081603136) (lf 4362575921) (lf 4362575921)) (node (lf 995415378645057692) (lf 936823494653034504) (lf 995415378645057692) (lf 995415378645057692)) (lf 3211559)) (node (node (lf 14966579355) (lf 954848888547131420) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 9150621013826612281444) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 792710507210866700) (lf 66527500755017) (lf 66527500755017)) (lf 3375461))) (node (node (node (lf 2483134469) (lf 136348502523944) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 94562295431212) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 137999715713060) (lf 14698569875) (lf 14698569875)) (node (lf 13651122103079349665842) (lf 8191102050933888303130) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695879) (lf 819740897712504856) (lf 1695879) (lf 1695879)) (node (lf 12013838485) (lf 8412670160794827784246) (lf 12013838485) (lf 12013838485)) (node (lf 136903762026697) (lf 828743704423596040) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 936842187961401386) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 954875276826345496) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15369609411) (lf 1026938369496236096) (lf 15369609411) (lf 15369609411)) (node (lf 778329) (lf 5682263784414951669772) (lf 778329) (lf 778329)) (lf 3211569)) (node (node (lf 6644129827) (lf 7822338307344378200092) (lf 6644129827) (lf 6644129827)) (node (lf 1053962173263995074) (lf 1130488177992351752) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13355938164705535475786) (lf 6124994653782087483412) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359091))) (node (node (node (lf 1122439) (lf 116553870163979) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651620) (lf 1035922479140831276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761367) (lf 138001058709546) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 8781650062872800903194) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 117653515862040) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 954873077803057210) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765561280206010400794) (lf 7674539163777948139528) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293453) (lf 972874283515314224) (lf 3293453) (lf 3293453))) (node (node (lf 50029725442067) (lf 1026940568519524376) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026937276964814980) (lf 7896161336625625464904) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15772442787) (lf 7453160222693544607756) (lf 15772442787) (lf 15772442787)) (lf 3457353)) (node (node (lf 10773348923200854310916) (lf 954857684640038952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027432077) (lf 1130488178260787212) (lf 14027432077) (lf 14027432077)) (node (lf 7315742821) (lf 6494019607249497178132) (lf 7315742821) (lf 7315742821)) (lf 3506557))) (node (node (node (lf 109960357789828) (lf 119855827861568) (lf 109960357789828) (lf 109960357789828)) (node (lf 401455) (lf 9150539918246993887276) (lf 401455) (lf 401455)) (node (lf 135804250415255) (lf 16845832296) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117028512710705334) (lf 972867686445547556) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161191059) (lf 100059853537304) (lf 14161191059) (lf 14161191059)) (node (lf 4362575931) (lf 981902372551442490) (lf 4362575931) (lf 4362575931)) (node (lf 761947) (lf 8781397851398063046664) (lf 761947) (lf 761947)) (node (lf 3326231) (lf 111057654333510) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 1053928081825529884) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 8486466156383682871372) (lf 57729259986953) (lf 57729259986953)) (node (lf 65428391780391) (lf 738667311682322444) (lf 65428391780391) (lf 65428391780391)) (lf 3490133)) (node (node (lf 88859811120682653817520134) (lf 125351036928040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966989007) (lf 1130500273425743892) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 8191327227616722354196) (lf 1957999) (lf 1957999)) (lf 3892510731)))) (node (node (node (node (lf 1204359) (lf 1116978478555529244) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 1035944469373550632) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 1130496975293464602) (lf 6107603027) (lf 6107603027)) (node (lf 16040730801) (lf 972859988790263830) (lf 16040730801) (lf 16040730801))) (node (node (lf 918820095555379332) (lf 1117009264881107028) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11215908654132681342992) (lf 900819985864589366) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901717) (lf 6051162634893771505672) (lf 8120901717) (lf 8120901717)) (node (lf 2056429) (lf 972868785957175334) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 117653516058648) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 981896874993221696) (lf 1597507) (lf 1597507)) (node (lf 6376054863) (lf 1071931485487415304) (lf 6376054863) (lf 6376054863)) (lf 3326247)) (node (node (lf 237593) (lf 1116978477548388380) (lf 237593) (lf 237593)) (node (lf 99740291179273090748661770) (lf 137999045009434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738601) (lf 909804095509413900) (lf 66527500738601) (lf 66527500738601)) (lf 3506533))) (node (node (node (lf 1122437) (lf 918828887084204043) (lf 1122437) (lf 1122437)) (node (lf 128654538801323) (lf 963864884029112364) (lf 128654538801323) (lf 128654538801323)) (node (lf 102762974726248130400632852) (lf 137999715991588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 8191120065332397817882) (lf 2023603) (lf 2023603))) (node (node (lf 927837191354318982) (lf 918820090991050776) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101167016476820) (lf 8486484158687564480566) (lf 101167016476820) (lf 101167016476820)) (node (lf 1117012018962530504) (lf 7969660047360073564168) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3350935) (lf 101166881488944) (lf 3350935) (lf 3350935))) (node (node (lf 1677910037) (lf 1053954470104891416) (lf 1677910037) (lf 1677910037)) (node (lf 13758963845) (lf 1026940568519524416) (lf 13758963845) (lf 13758963845)) (node (lf 1859683) (lf 6493920523659648335884) (lf 1859683) (lf 1859683)) (lf 3326257)) (node (node (lf 15235063971) (lf 8633995046589074866204) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1130500272620437512) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 7674521155976508391444) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408249))) (node (node (node (lf 40133852209157) (lf 125351036928011) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292621) (lf 7822320301741961707564) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 1130525563669954602) (lf 52232775720983) (lf 52232775720983)) (node (lf 974951) (lf 747687705076613156) (lf 974951) (lf 974951))) (node (node (lf 14026940553) (lf 136347495235608) (lf 14026940553) (lf 14026940553)) (node (lf 1107986675685277846) (lf 1117002666804314170) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733439131) (lf 6493992579054663139336) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244303) (lf 122058139484230) (lf 3244303) (lf 3244303))) (node (node (lf 10404368996933625331722) (lf 1053967664244621336) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 56630687883331) (lf 9150539933640156676168) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076773038304280612) (lf 675616916899020812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293515)) (node (node (lf 11611185285) (lf 100059853537320) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 1130500272888872972) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 936849887495585812) (lf 7315693613) (lf 7315693613)) (lf 3441023))) (node (node (node (lf 221195) (lf 126452897726528) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 8634058105779951190060) (lf 7449468971) (lf 7449468971)) (node (lf 999917878962176150) (lf 16845176902) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1693419988264583256) (lf 7969786164642314584102) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 981884780365135896) (lf 12013756563) (lf 12013756563)) (node (lf 4362575901) (lf 1026940568519524410) (lf 4362575901) (lf 4362575901)) (node (lf 761941) (lf 828759097586614280) (lf 761941) (lf 761941)) (node (lf 3195163) (lf 118754235842630) (lf 3195163) (lf 3195163))) (node (node (lf 1946329101) (lf 7527046286976412385308) (lf 1946329101) (lf 1946329101)) (node (lf 57730333745161) (lf 8634103159368411021388) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214755541699262988326) (lf 7453232280287582666764) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424599)) (node (node (lf 127005875298467) (lf 112155286831144) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040845519) (lf 1130525562193559572) (lf 16040845519) (lf 16040845519)) (node (lf 7449960527) (lf 7674539171474529533974) (lf 7449960527) (lf 7449960527)) (lf 112159246352408))))))
set_option maxRecDepth 524288 in
private def p37901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f5c860cc1b2157036413282a6a0cf408c5f79093043a42ac611503181b209948185023a182306c082869121862edc02b9023007a412483389af060e2672861c691029642fa860c1050c8a073416050bf922a42f61838926a047015c35081912046412285dc1c1051a090a85ccc15216f1abc60c50b58512080a859c67d21631a6c3df87d10f9d1c8e3da87229f4f02a47d3806aa15f006401c90ad832605ca855c2b9183542a605680b32001429e29c8c28a14b147426950a3a10e423a360c6c10eed42861448f9ea13b1a8405c80ad213a0a9a84fc6570cf942761328192a137086c61650998fba1e163e887848f831f0c3e050978dc602a284ac7810f2a1f82849c6912126069446e47718fa21dc2849c6911415422606e9000a10f1a448449086a11f1a4484750918d22291c1838a58a11f4224569508d985e422e3578c2aa1130c4434883071559421e1858a9aa10b1a44120823f004a02e47cc50838b223caa7d9c1951f65420634980f3030605ca83fc3d7014141f6012801903ca0b0283dcc1f0b66309a83cc03d20c93cfe79f8bb695032a042928a7aa0ef0fe405f507584e609d4621507387fe14c2838c321002941be0288bbd18c231640a2837700dd41b601d9064a0d70fbc6245069843230c27d1c0ad1f45419e8338bd302f22f5a833c17f02f62fba832c05720c71a7434f807101be18ba830c2b917653fc67f880530dc21c6c054860103f53f3e0548fcf0e4d1c963e48724a0bf1a7c34e84030c55417681e8c0f005e0514034505b835e15e40fd505980a63ebc0fc857918b1415e3dd8718a0ab30245fa8bbd20a705040915051841a084c5dc504f8e1e41363dd86c6a077014c109903aa09716cc625504981ae01c2823c145034d41161f88c48a08701440548ff702554106349845708ca14d4627503f8ae215e463f503d8d261a441da8be1079631ea801c6d120060a7281dc03100d140e662590378af231e281ac7cb0da13ea67d4829c9e6318dc34d8f310f6d1f6634d8f310fb140ce06d903180860272817c7cb0e4d3fd67fa8718a05b014c809502b82f602a404590298db61f243675027808a0282812c039013901ce02c807320471a8401c803b03211ad601786bd00da07d436180130d6a1d2c1b14fbb87ea3eea810c3ed07e231e235fc75501521afc37246bd8e2a1c7435a86bd0d861d4c7f6501f8dbe02a235dc0a90db61b7c35a86bb0d861d3c7f6cfed00d9407605483630dbe406e3dd874ea033014c02a8c48a02f0fec29a50158352090a809c1af03e94046632857906420da27ddc6930d223eea807c32108ca0da2806c0250485402e1f88c64a01303ac7f9500780d2000c091500581aa0f9c7f750038f961cda800c03b00e13ffe1fa80be9ffb3fdc0544ff39fe602a27fdc7bb0de13fe602d80709fef1bc47fac7bb0dbd3fce3708ff19eba048a63bcbc1043e31da7f7c0a90dc60a7c39ec6bd0e793fb600383629fd701fc0408c1e9fd31f243764fe780a200cc06581451fcb01a47f1c0a91f4f3e9c36147038f5e1c0a7f0c6910382090a7efc47d026d3f067e087149fbb1f2438a4fdb8f961bfa7ecc26f1faf06ec1214fd587f614c27e9c7c90e953f4637f8fcf8f961b727e6c69302e13f2e35a86c300d13f2607881349f8f1bcc3d7871a9f8b048c0348fc38dda3f063e486c29f7f069c084870d0dd31f2c3744fbd81a6323a7ddc3cb07693ee635e871c9f6f00e403847a78fa21e9a7dac71d01521af43714fb38d263eb27d8c38b00ed3ebe0d781f29f5b03e40ba4fab85363ea605487351f4f1f2436d4fa582ee05e40bd8c0117d63e8e020809c9f430fbc6404f9f8372080a03bc05700ed3e7617386889f3700fc7a14f998d2605d27cbc0bd0a613e560e181c50c993e4e25b86868d831b043e34f918cb2165c33d4f8f8cca0d742344f8d85520af2345c66f0d153e2e33786b30d170b9c3454f898d661a1a7c3c1bf00553e160dd804303c93e0621384b31f013e0e21385131f03046422a4f7f817a14ca7bec53d0ee21f443c7467f8c9e19fa7bdc5ed1ef314343544f778a2a3dd62f686a88ee71f0c3b946f98d821be27b9c76f0f071f6c3c1477b8fb61dea7b8c64d004a009c2ac4f6f83920a3c11e4f6d8cd2125c090846a9ed70a3411e47918a7a1f043e187909ed3194c246841d08793d9e00c802706a13d9602b80dd00e13d8e7b18d2706de34627b1c3791a560dcc68b4f61815a02c4298437986f20db468e4f5f8ea23d763d786f29eb702dc0154f598d361e6c3e187d2837f06f40df864c9eaf0fec1dc4f558cda14aa7a9c6250c5e0a2c1ff80be9ea303dc21c44818c76191c2404f4f8cd61a327a6c05700e13d2e078811c9e9317d43544f4780ae037403a4485890a18f423f4f3f978a13345e5452f864a3cfa295c52f017614aa7a2c3f70a613d0e02b8f4181be0e240394f3f878e3cf61fa83b09e77078c0ee802a9e731974256867e9e6f14543544f3589f60e5c2ec8f3389a21a6c3c18f318fb61f32797c28f047d3cb60e0823a9e57193c33e855f1e531efc3ccc7d10f31095e12b87338d361ccc3da87d49e4f192c08a82bc9e4b13dc2694f238f7a3c863ed87d89e3f193c32d849b0cfd3c76323863d0b16161414882029e3710ac216802a9e330704146820a9e2f13dc28d8f158842134233dc64f0cf5) (ReplayFast.packedGroup 6 0x2a2890d023050a09dc6318c550c3e443629c8c5ca16f17ec0a290b70e1943e62fd81450e1a013c06590b704fa02a285bc3090bf6013c36f87bb0de24432386d023061217ec0cb80ad0172013c3498c5f01960514040827d0e1a02a436d86df0f921eec367870b0de243e4091831b01ca000c0738c6d02e62ffc1538177210209140448be68e1b065c05d86930d2242da184c5fb072a065c05d86930d220b141848c4f2046317c040827d1f3e30f43868fe7216f42dc88fd115190942de1f48c7c8e1b0c240cb82c5072a313c7cf8c3d043a324a368c5b319090c262fd8395017602e402786930d2242dc065814520d6447488d8c43210a090c1228025005206ec0b983b9186205dc625808306121f2c368808917b64394622831b04ee08647d543098dba1c340548309034d446e1ca911d20d617ec0a280cb02aa308c027808104fa02a436d87c90d86446c62585b318a63144034806b043e0df4622861f18994476017803117b642045f9511b817644663498691222b0c941dc50b781761a4c34890b721fb0fac1f283ef18f231ec87dc3c7076942de87e8033216e1d2c3e486c3204617ec02791150196051487d8068a22f0a146315115a16e1d3c3dd86df009e445287ed0b70e9e1eec36f82c5009e43f488ac08104fa444e06580a8a21f0c6c15050fda0463e7c61950b7a16e408c16285fb017602e4059804f0d261a441018025005205cc1dc817718b6032c0a2808104fa02a436d87c90e160c2c0d350b7a0460b142fd81551846020c85b85b3050a3e7c6198fe721f708746304f9f817202cc7cf50b7858a17ec05c80b3009e42dc87d90fd0ada403c7cf8c36a1fb02ec05c80b30d22082c30a81b9188143ee04190230bf602ec05c869121fa18540419023009e15b480790fb18b143f663190fb84fa3f9a85bc0b90166013c1018209037215b4807909d986e087463f4fed8432087c61f45fb9f66065c60a90fb072a301c8118c0904fa032c027808101521b7c3dd874f0db61f2436185fb216e02ec05c804f0d2218542b68c0f182e0ddc7f645fb9f6617ec605821f182d17ee7d98197182a1abc60c861f0a72304a1cac1971f6602ec05c804f0d220e542fd8c1501960a0487d909d21fa02a436f87bb0e3244141078c0521ae30240d781fb0ada185485b510581721a447d781f3202a302284ecfb30bf60a0406583950c8a18e40f382e5009e302c109831b109642722fdc0cb220a0e547d986450c72079c17281551846065c05d80b9009e443c109820f18da30d42fd87af0de61c44884910b21f1443e1ca8281028a3f1602790070f161c740f9800f000a3f12882c395032e02e40278691220a0a04065910f028a401c3c5871d1f5e07cc80a8c5ea00f013c36586f5200d44461f98fa0a21f14748874ff59fea07e2887d105072a3ecc322863903ce0b9434989e4a21b14840945105a20a02e4107821701960e547d986450c72079c17281551846065c05d804f220e17ec3d7910b032e4424649510b8d260c1c54a51098de6013c0a2851b02514416107821701964414883cc3f21ae3182882c39502aa308c0cb80bb0172013c2fd87af0de61c4487cc04f0d26051409181a701ca43e21cac2c91f66013c0658281072a43d4109831b213a440e1888852a13b3ecc18d8197182a43ec05486db0f921cd415043959f66065c60a90fb0502032c0aa8c23017602e402786930d2243f405486db0f921b3c84e8bd5005e0e540a58bed01e605cc0bb808b01120eec12283b5210a304460483bf0b664406609861f18310e567d9909d17aa00bc0cb8c1521f60a04065804f017243f405486dd0f961adc36d87c90d861b3c0aa8c23015a1a4c03481e9072a05cc0bb808921ff091415343959f6602ec3498691004e039407983b9002a2fb4608839502fe022a84ecfb3032e305487d82810196013c05c90fd01521b6c3e486c321022fb4018814b00d2083c602909d206143f6040807d181243945ea50fb87de303a87cc17702e543de1f580a8a1eb0b24605509d9f66427460245fb84f606bc04086910dc21c6c05481fb0ada17ec30a8fa1192943ce075808105ea0b240ae90d121e33fec38050efa10e2b4a396c78b0e5930d63488c351fae3152876c28b0c2943a68748c2ea1af06ec86b50eb80b2066423a8136a1d30bd463150e78772319a3aac7470ea94396348825f047d40a681480a8a1c71f2c870c6dd01513f4617a80a91fa2057286fc28b0c49437607480e7183a3ecc60350db85ea315286cc0d9054d435e348825d0481435617a815c97e300bc0188bf117a640c45fb50d3a09a1b4a868c0eb0245433e17a822ca19b13dc210851b09a5432e02d90a0a19302041164223a13e088c39187c4a13f193c84f50c78c1a42fe32086390b09424e350869305120a9c05680d902e23e640798192a0cf0a2415350238d2242ea7f0c04f0196069c0918ffb0e1d308e5f78fb32146191431c82df17de428c84990bf1f661a4c32286390d3e308c0a5814517da302c84080f305ca05d414480ad1fc20a9c15c826c984708640a5814517da0ae46024befa146424c8338c2117de2edc1098c23183a0b446018145217d2fbe833902320da2fba833d02317de419c844c0572111419e8338bb68db31db43a386d8a17f1a4485f5067a0ce30b2862c72d0f161b5a861c02f0066)) (q (ReplayFast.packedGroup 6 0x87c13b8c09221e442483747378d3a1a7c0fb862f0612408c7f5804f220a09ac7dd873718c2316462d821f07d209dc7d447378d3a1a7c0fb862f204644141358fbb06123fac02782730e6e0c6c6128c2707d23fba39bc2730d3a1a7c0fb862f204644141358fbb0d220c247f5804f0d260c6c17a8fef053e2b3456987390e6e0e643dd87cb190e31e43638727043e0ddc116800500d944160fb902306120c6c4ea821f185a3184880c31b05ea28da63bc6930d3a1a7c63b83eb07de18bc2978c7898ef146418481f720463fac0278c7704ee3fb27cfc2d11f3d41768118c6104e63fb605486db0f921cd48874c7783ee0c2402e8fed18ee3e7c168819a9f4302e438e4c359fd6307c0d786d683ef02ec05c869103ee1c7630a87158c8218e42c541f783ee1b8e142828118a507de06581f7061202e402786910dc6314c6178c951f4201fc05486db0f921c4c38a8c63048608fc0d481bb048a3104107803303a91c561848c2f00fe013c7d080a90dba1f2c39386ff017602b4349869105ea06bc11682451f4a0584266911519111b8e06581f706121abc6278c2b0dc6317c17a871507e231f238ac6e318be06bc1848c2b00fe02ec02786930d2202a436e87cb0e4e08cc2d9911e8dc70c24615807f017602e402786930d22090c01481a903760ee461e8c85041e0fb436b857918f90b2e16582c71e611b5e7da81f483ef07dc0cc8c070dae085c60b46d783ee066460386450c720b9405d80b90c821a4436b90872216440438a8309180601fc14080cb0176013c61a871d0f161b8c36580a907320f9c1f8905d182130d61408741861607ca36bc1f70332301c38a8281017602e402786910dae07d42b68615183215e4607471581721a440d481af0486302236bc04f03ee06641848c03180e032c3a082810e2a1f2439a86d7054243d236bc19903ee032c1848c0300fe301c140804f0e3a1e2c37180a90e321eec39486d7017602e432086390d2230d460481af05ea08cc2ff91018e1a306261ac3090332300c03f80cb01721a4411f90e5048a30d45ea474180fe0a0405d80b90d261a44882871d0e2a1c643c587c90f761b8c39a874101520c5417a8c09048608fc014824507720a6c6088c0b07da0f84880512b848a08fa894c51d15291ee63e887b90c6d449e18389dc987f06bc61f5125848a08b2886c30b1525442e185910aa20f1a4c879caa706222b327f0c2451f450a5e027820f006601a20fbc297220e07da14bd107023e0c240cd8297028a032c05c804f183a03ac86890f31fc21bc45ed817702f21eec5f987411f464434621912384fa448617a8314a20f047c184819b052e051406580b9059230748798bdb220e05dc0bc8bf31f464434621911b85ea2412886c245009e43941308c45186209dc10c8033053601a4884d04d0e71441e8798bdb0612307414b8145019602e40278691034e41d4388830f05ea1ebc621873b048608fc87281bb048a31146188219053543ce1848c1d00fe0a5c0a280cb0172013c348817b034e41d438882f50f5e310c36a823f048a00bc044507581d601fc376815ca08b0f5c04f472b87ae1062376c6930e021eec3788125072b115c2954297861605140658309009e0e540fb8c1d00fe434437686f30f921ebc36786c30dc21cac0548297186200cc034821d18a10a5e06580ad009e0a5c034802d005e2f6c818809d188a098483a42978612307403f80cb015a02e414b8c4520620a9c5ed8245186b00bc879472b817602e432086390d224114629870d8b1618520fbc14501960c2487e870d184207dc60d90d7183e09ec7e28217185907de0a280cb061202ec05c804f0d22083c0d58fc5200e0a0c3c58c2f0e3a07da386d0fd0e1a0514065804f00fe434437686f30f921ebc36186e10e361cac5ef8c35005e083c03450fd828a032c10982751f891cae027814521a21bcc3d7871b0dda1f2436180cb017602e4348872b21fa3f140348283000a00cc86e81f783ee15b430a50fd841e085c88350f382f6022286ecc6321ae3102395c04f028a434437987af0e5601fc05680b9035e09ec85bc2a7187f0914867470d828a032c05c804f0e1a01fc86886ed0de61f243d786c30dc21c6c85b8213041e085c61a90ab187d30d605d80b90d2230d40d7827b015207ec805856d21831854638439586121a840c783950e1a01fc3508309031e013c0a2870d21a21bb43e486c30de61ebc38d90b7041e084c37887bb0e0203ac0bb80b902ba430461a822921b5430605c90e5215643cc61950b7828a032c05d80b9009e1a447e2806904ea09ec1418005006630d40fb90e50ada1854631470d828a032c18480b90e1a3f1413a827b1842439460f470d861202e4109820f0bf7430461043958d420c240c78177028a032c08f80bb009e1a4c3488c1d00fe03ac86886f30de21ebc3dd86e10e0205740af839518960f441da439580fe191431c82e5210e0c141cc80a8861302ec05c86930c8a18e43488fb3032e0e542fd83090e1a0b940658c4f223a446c621908504860914012802902e60ee40bb8c4b010642dc18d910b188a442487287af17b61b5404450b7828a447406581a71fc21c4486e87af17e61b54840808917b51c3605d86930d22408c38690f921fa42da87cc08100fa020c5ee8c5b1f76443285bc70d009e43e40659121216e) (q (ReplayFast.packedGroup 6 0x1a44811828f0e19454e1f784cd00fe1a4c348914122a30ff488a5147851e090a8a0c04f0d22316c64180cb20460a3c1218371189606ec1408c39224b02a41078033213b1b7c826806ca0eb148457b503198ca187c63d4fa3992a119460c4bd997ce3eec6454737a2923222376cc5f17ba31742668fbb18b50c2662a861f18b907de065830917b207dc61246c7983203ac17a816283ef1cdc37681f717b202ec818912483ef07dc5ec8737228e06648118c590dda0bd4363473783ee1cdc5ec91468e6f41d40fb873717b2450484e830920463fac02780a90dba1f2c39386ff1fd63e8c0b082f518e53e8e63982f51f451b4635786d0a29f3e9417a8245229b058c007822c8dcb1b9405451498d5e321289ec4fd05ea16cc26684cf21ce08c4119839f175a1aac180913ca1ab30542668c10a1831abc63e509da1824274376c19917b20c240fb90231fd6013c60790d501d60514376514784fa408c62c50d5981e316407590d4a13b43040cc8159224a029c3638bd9017640c60bd8c8107ce0fb481e8c7898ff1eec35c46c782ee2f6439b830903ee408c7f5804f0c3e31fc6078c5918f60df40bd81451f462f8439490310f7642743635125a18206648a34fa382ee05e40bd8bf917c240c47d19125186d451e0bb8bd90e6e0c240fb90231fd6303c62c817b04fa2f84818909d1fce30da363c6c700dd450689d911118f944ee30f8c7d07ca31ea860cbd920ea42e663e86af190141d65ec87370c3e2ffe63e853918f52f665ec8bfea0df3fac837816301d642e2837d0e905ea4172822c451097531ce82e8c6297ff31cc05d86930d22445489d4bd9861207dc8118feb20de013c63990fb01521b7c3dd86f10db61f243858bd917fe41d46314bff97b20c240fb90231fd641bc0278c7321f602a436e87cb0e4e1bfc17a8bff02b93f8622884c298670eec1da4bf182f22fd25eccbd9061207dc8118feb20de013c63990fb01521b743e587270dfe2fc417a816317ff003c8a04bf182ee411418481f720463fac837804f18e643ec05486db0f921b0c39b8c5d06e205ec5ee9031186600cc0cf806a97b305dc18481f720463fac837804f18e643ec05486dd0f961c9c39b829502b243040bd8bff000a00cc5f88c3317b23f841164bff83ee408c1848feb18e643ec837804f01521b743e5872702b21b7c3dd90c102f6055c0bb86f10d262ffc0cc852b08ae451c8a4514b828204928a4c17921a22fb28a3c30903ee408c7f590d118122f546028fa3224b06b489250d1809e05140924bff98e641bc18481f720463fac02790fb015241140ac815702ee1b743e587270d6e02ec05986a10d261a7c348819b02f205ec5ff80f1009243447a58335077200ac1ee81a91f4600541228321045a316a5ffcc010d5e2ffa8a1c04908a20472868c0bb015a1a4c34883b5013e2f8c2668be6a18307dc05c80b30c8218e40dc9142a08b0c240fb90231fd641bc0278c7321f602a436f87bb0de21b6c3e4870b218244ec8a38c6321a2411483ad07520b941160fb902302ee05e45fa80412089451e63990c122760c240fb90231fd641bc02790fb01521b743e5872705ea451c8a0c22d048a45028a3cc7303ee02e405981a9228b190431c91438b0a08128a0c737227f02b405c82a6a27b06dc0da85e11e6144ee0fb9023061244e66119137a0f630ba89acbe317d61334899c5b3074541160569044a2630bcc1778f30a0eb0c240fb9023183e013c83a50d183ee408c1848c1f009e2f740bd86af18be41d60cc8c09028a434483a91178606069a87dc27d222d430605d86930d2243ea850c2c5040541be63981f720460c2402783f107de0f8c6068c2f18c632546478fbb03322fac17a8c1902f6051483a4c738e6e02ec34986910c3e31cc1f483e3222a320a639c73701761a4405c861f0c2a15b40fb830920463fac027869318e63184646827d06e202a486086df08121eec1dd874f076a0d8c1908c8698e7013c05d81f720460c247f580b90d2218542b683770d2631cc837874f0ea21eec3d786df0de602a413e8c1f18be06642958c0908ae05140758124a0df013c349836706c6115c190852b20dd31ce05d81f720460c247f580b90d2218542b683770e6e187c0598519033614e462e827d0d76087461d8c7305a24282860c6930d221dac3b687bb0e8e1d3c372836301520c7c190827d0772316a39bc1f720461cdc62a8309184202ec35086930d3a1a7c34882f5218218bc6378c6506ee0fa463383b51f7610440c78bdf02f6264a860c73721823192897c3011e61439e13e82f50022004c0b1839b0465430618481f720463fac39b8c5504fa013c05486df0f761d3c05d86930d2231bc1bb90c106c60c7c19090e6a18302ec05c86910ada15bc860512d8d5e31b288fc21f22370ddc35dc04f0d75441635f8366a0df02ec3498691223d41763578c5ea04311948214c77828a4342606d02119020fa4644473798ee1cdc8378247181a41727cfc6db015130360fb8c0d033230f47cf8c74a0bb1cdc837830920ba087c14c911b1859417639b906f0496091434e869f03ee18bc18490231fd6013c896910518fe41745f483e91f76321a896d06f04e61b1c3dd8739221d30360a2814b180a2fb415c8c0ca20b02b4027806f00d20ddc016907f17c141be0fb8c772046017462f8c610332) (ReplayFast.packedGroup 6 0xff405b837107c6055c0fb804f0dba1b7c3e587bb0dfe1d3c5ec836122e6115c5f8919fa33e15cc6278465180d467e6498465182d2fc609b80bd00fe1a4401280e501e2090c0b1815f05ea2fc25ecc15700fe0044190816305ea2f628c8c0a91fee04920abc1570d2607dc8c88530a33b02a436d86df0f921eec361874f00d6001c1b0519b8d3a1a7c315470d8c8218e434882710e19466618f83212326320a8cbc6410c721a44386519581b246228c9c6930d220ee28c8c15707fe0fdc8c7c69d0d3e18928c6c5b31535462e1fb8c7aa313016c14480be8727320c64785b30725460e5f2825318b906d637f87270eb606d21c9c6410c721a441c98c4c9e670c6c5694ba18c8218e43489182973b1a4c0fb83df0a611bb603f86ec86470ffc64041b78e4e1bfc03f801100260c8c0ae8233045a13f418085ad1e6506d617a827d00fe133c26490e70b660e7c11982310776178400781ad036e06d412286ab02ba05dc18080871e622e745d091878086028a8c2c7dd0d61460e145870ca3030fdc1ff8c8ea2ef013c3499176a2ff1a4c0fb8fd4a2f345e48bec1f722f71a4c29851798642408c027869307ee31748bbc371072a0d820eac6db0f921c4c348823f048609140d481bb186200cc10c81d4a2df0c8402780a90dbe1eec3a781f70d261a442bc917106d2115c29a80bd07ee090c63481a922cd45b60278579041e1b5a8b1c28500fe013c05486df0f761d3c62d8c4318b207dc0278693064215e41b4917108ae31741fb8534a2b3115c82150dd8dbe1eec38c8c632046314c37181f7009e1a4486e8287041e06ac12181f30042009416282c9026a30628a0c2c91f8944f68728c7918b20f848aa8c7aa1cb0fa41f18c5b22aa320a82fc277050231127ddc69d0d3e0a3c8ac862e97b3316c8aa91408ddb03ac0adc2c92085055e0ad851d02ae1bb4430cbd900fe0bd44304bd98186033c5ec4861992a09fc348869318fa0fc402780a90db61f24367886118da417c6458fbb07ea458c5f34861a1ca325463e83f104fe013c05486db0f921b7c3dd874f0e32218402d86dd0f961c9c3b481f70512456c645913d22e615b410281a90bf208ca89ec6930d220c7c1db8c3d87761022430cc9504fe31f41f881f7009e190431c8c4f0b1e06bc2bc81fb10c20d9c16282c908ae04ec60a46ed82b6147464a815718fa0fc403f8c5f2046313c1418579187a147462f8157019a1bb41438c6c987b408c62790e518fa30f435d821318d943963498c7d06e214bc6454c3d98fa07dc143912522b60dc464541578196055a2bbc56f161115d66278c950c8218e43488c7d0727163c18bc5791611094e14390e482af1474642815b0a3a32541f6807f009e0a1405486dd0f961bfc393875b02ae408c62f85b305ea44f4119800f02b9055e0ad851d192a0fb403f804f050a02a436e87cb0e4e313c0ab8c5f0b660bd40d7823282af1474627815b192a0fb403f804f050a02a426484cf02ae31b41098252858f16c47984253850a02a436f87bb0e321b6c3e48735175a1a441508fa9062e091412081a903761b5c0f98c3d0aee15d416382531e61055e36e87cb0d6e1b6c3e486cf0a3a01fc0278691050e439411f824317ce09140d4802f22a202241c981570029458e1258c3322a1456e349869107ea03848ad83b88ddb07dc34880c1019a030c06786ed0486008405f83f518d243945f25151805e0232394c6af1911056e349869122a2056a165d04d0e5109361fe86930d22458a0adc51d00fe013c642815b04e20a2c148828f18da313c62f80cd035e084c63e83e90dae15cc649415b82b60fe428e8c8500fe07dc30f8c6d22b2324c62f82730d2218542b68c7d049303341f4911e82b7147464284c9099e2eb40ad807f009e322c06783e122da09c41458291051e31b46278c5f042606bc05486dd0dbe1f2c3dd87270e323ea41198faf049a09242da82caa2db14746428c8b07c245b48b78c5f0a3a45d4642517187c2013c1909170a2eb1a4430a856d07c2033c03f804f04fa02a436e86df0f961eec37f87270e9e439c63e9173809e45c61b88362a2df1a4428e8c8b019e01fc0fb804f204608fc1218c4f048a00840dd80bf187a0a941078c6d04ea3ea28b6c51d190a322c28e8c7d06e202c41f080cf02b601fc027912518be09f405486db0dba1f243e587690e4e10241dd8397077e08c45f38245204d449602786912046090c62781bb0502449461e516b819a0fbc2b9911ea13b427405451698f921da4204516784261b5a8b2c69d0d3e18ba8b1c3b90046457a412c1f707f2187c8ac8c6722c6321c10f8825017d45663488243004245628b1cc6718b61a7c06d916197c609ac880c24b2201457e349869122ba0ed28acc69f0d2208fc12180bf037645628a9c3e5009e0dc428d8366a0e3115c09b415b82b6454c8af80b520e1457e34882f520e2317c0108242a2b7008c05f507180fe07dc34f869105ea317c811828f047e455c1218c4f190a06a40dd8281187a00cc8388c8b07f2456a838c04f019e0f8405486dd0f961adc8388c7ca2bb105405f5153899a0bd48a98c5922ae31e28adc0bf0c3e456606d826ea2af1a44147824300521a4c1fe83b8a2a70bd41f784cd00fe013c349869122a6100c1fc915518b61bb41da80cb005e0eec8158277061145561fc86410c72)))) (q (q (ReplayFast.packedGroup 6 0x91c5ed9033186131ae36f87bb0e321b6c3e48735009e2eae1098faf058a442c15048ab97b22fc40ab869311563132386cbd918d60fe48aa870d17560ddc6304c6b97b22fc43488c4d18ba0a041478243047e06a41228c8e97b303b45ec8bf118d231d41fb917c97b303b45f88c6b204640c462a8bd906ee31ba635c0ed00fe013c82f80a90dba1f2c37f8c6501da2fc4634815700fe455462a90db17b2058c0b0837501ca03a40bb8c6b22862fda455c213115541c63578c4e991f01fc02780a90dbe1eec38c815704263eac0f982c5221531de0fb8fba98eb44b46384bf1880603b48b24bd980fe013c076827d01521b7c3dd874f0dba1f2c37f822902ae07dc34990db10b6058c072801101d60d848388c0a975701fc02780a90dbe1eec38c86dd0f961bfc36d87c90e6a1b0c0ab8c43042601b4001800502c607cc18182a0974f31b42328c0a91570bd44fa40ed83ee0a5445580ed229e2e9c8189111173b2e7463e4ba7a29e0f7c14483ef174e456c30f8c0c974f1a4c2988c8a81db03b45d388ab0512016c14a81f7175e40c45d59132975f462c8608c8106130fe463d40ed974e22ac144902300fe013c076830921f602a4897807f1156408c1448ba701da0c2402d81f717571abc05f80e1191d0c2614a804f0d22185430f83090ada4664646827d06ee4072076cba71156408c03f804f01da03bc87d80a90dba1f2c3ad8ba701de22ac811815700fe31dc43083f707f6460486e8c8281df0ffc1fc8c8a81db2e9c455902302ae013c5d590fb00fe013c05486dd0f961d6c39386ff174e055c349869117b20bd4581816302c21abc3568011001e03bc0768baf191e14bc11687290602176c2da8bf107392eae03f86930d220ff41fc8c8317563174190827d05ea02a458186dd0b5e16d435687cb0dfe1c9c3ad816318ea05825d3cba721ce14e4899d17d18f9439e5d388ab204601fc027853921ce43ec054912f8dba1f2c3ad88ab204607dc349853110c3055c03f8c9518be218486e8c84a1cf0dc44558289204645f40ab86930d22317c8ba82f5190a2b6c1da832f077143761909132a0eb1a4c83a4ba7974e100c8c74c77a046317c1fd86df0f761d3c811917918b52f6635790dc974f22ac811815700fe013c349869107fe0ff45ec8ba718b231f463c82f504fa2c0c05485af0b6a1ab436e87cb0dfe1c9c3ad816102c6439c63ac39d0a12003c07780ed225e08b25ecc07f009e31d4054827d1156408c5ec8c5698eb2f641ff8c7507fa0dc429091a497b30ff41ff88ab204601fc0278bd9015214e413e8c5e97b322ac144805b009e1b7c3dd86f117b215b410482c505a214e463b8c1497b31b7c3dd874f0dba1f2c37f8bd922e5453e1ef83e322f6469a7facff5015142e613d8fae97e3142479848ab83ee1a4c45583df0a622fc48888c9507e242e25f8c3df174122ae4558bf122fa055c34986410c720fdc1ff9181231631342c78579160240561838b40915740545d091a900fe013c80a8ba10dc602a43718bf102ae07dc34986410c72163c85c914f0af222ac58082f50d5e46bc62f514f8dba1f2c39386ff02ae01fc64790dd01c20bd4837d14f02c140565f8906f0dc6405485c516399161abc64750158c8218e42c791a900fe013c05486df0f761c6405e81570d261a448b1857916020bd418886af18be40540fd516380fe013c05486dd0f961d6c39386ff02ae1a4c3488c95175e323c86e83f50e520bd40d790e7160605840b1822d073a16bc2da86ad0a1203bc076912ea0df2fc403f804f07fa0fe46418c4d18f60c8414080a90dbe1eec3a78c3f06c60ddc6464c3f8ae6323261cc74d186f1f2c3ad4bf197e20f7c1f183e7174232025f8cbf103ee1a4c2988bf100fe013c1ff83fb0dc602a436f87bb0e9e30dc6248c4b064245da61bc07f009e02a436e87cb0eb61c9c36d87c90d9e0fec05e81570d2230dc1b8832318f230fc1d0839d0b66001c8374c3780fe013c05486dd0f961d6c39386ff0db61f24361863907fe19042c783fb016e055c61c8c79187e30dc1ce4c3980fe013c05486df0f761d3c36e87cb0dfe055c0fb869318720bd40b18b0101ca0044075857906c241c460c4c3980fe013c05486df0f761d3c86e91630af2435c35d9171041e30e28d3c3e518f92fc68d38bf1174242e28d7c287235b1a4411f91ab854a02fa8d3cbf102ae013c8d390b8a353313c3578c52a34f0f7c05e807f0d220ff463c8c49050202a436d86dd0f921f2c36786ff0e4e1d6c61f839d000e439c837cc5904a608fc5f08245011930fe14080b100fe0eec1df8be104a6011462c8c3f014130de03f804f000e439c0368c59041e435c61b4bf197e22e8437183e300fe013c83780a8a347310c1298bdaa343314c892c573192d41be5d086df0f761d3c36e87cb0dfe1b6c3e486c3224a0dc41f1906f22e615e48d151258a723252837c15700fe013c8d34bf186e20f8c03f804f23421b8c05486dd0f961bfc8d4845720de02dc0ab81f717e141be03f804f01521b743e586ff017a055c0aa869120de3e8c89290d70486119460281a922da301a8d4c6df0f761d3c36e87cb0dfe1b6c3e486c306e20f8c0ab807f009e0d848d3c007002201ac0cf815ea34b013c36e86df0f961eec37f874f17b20d828d0c3e300fe013c8d080a90502468e29c8c4ea343) (ReplayFast.packedGroup 6 0x41ec1fd908a8d6b027402790d704a6306c5eb820f0d6917ee04e908c86270c4c30f8ba122fa02740fb9189054a424c1cdd0a718550c4e1cd861f019602740fb86930c72190c1ef83fd07fe30cc2fd8c2901de320c7d981750106304c24380e508ca2bdc1898bd8986702741ef80b701960a2c0fb804f0d262f84612808104fa3ecc0ba80a9181e039407986df17f21eec0a086f102463eec1648c488bf702741ff83fd07be0e6c065828b03ee1a4c31c86430bf62fa46138c85010209f47d981751822121c072846515ee2f6618890428bf72f6481183ff07be02dc065828b03ee013c34985fb1f6605d401280e501e608142b6917102ae1d4413e87af18be30245fa86f3175711948a545fb81062f648118371013a0f7c065828b052a013c60f827d175602a41df86db17ae1f243618c2d218617ec10e806c97b302741ff83fd07be032c14581f70d262f646258be9184e3214140808118dd2f661ff83df051607dc349869117b23ecc0ba8025048630cc61fc27d0502310a619c32101060dc4065804f02ae02a436f87bb0e9e467c1b04bd9813a0f7c0658c1d0502055c2b98c2c8737187c065828b013a07dc350869307362f646148bf19f9a05d400f80f318ee02fa5ecc0cb073602740fb86a10d262f645f88c251f9a05d48c480f318ed2fc6065839b17412f66348828b01960e6c30a856d17e209f4040804f0d260f8c1b8917d01522f6436d86df0f921eec3b4874f22a610246198c84873702741ff83fd07be02dc5f8827d0102187c0fb804f0d2602a436f87bb0de20e6c7dd8c3f185203bc7d9817518260394079900b88ca452c5fe4fbb813a07dc0278693184a3ecc0ba8c0f004a03940798bf90282048c16290b4987f02740fb804f0d262f646138c851f6605d460880e501e611948a58bfa87372fc4040827d07be013c05486dd0f961adc1fe861f0736323c6268c3f19050e6e040809d184607dc0278693184a312463c8175035e0e6c07280f3002a00c45fc4c8f813a0ffc1fe83df03ee1a4c5ec8c27190a312c637cfb302ea30440728c41859240825f8c61f051602740fb86a10d2631045f8902318ba307c8a78fcd02ea03cc637918918ef03640c94c6f813a307c7d98c090d2607dc0ba80f317ea05040188c23009e0ff41ff8be918be2f841cd837108ca01ac1b08c579fa61b0a5f8cba118820a2c1fe8bf117c22fa41408c3e9883030c0679182987f020c1ef809d009e02a436f87bb0e9e2f6461480ef187e3ecc8078c1297c302740fb86930d2230945f08c5897e302740fb86930d2230745f08c4297d302740fb86930d22309c62d8be1a01a05d25ecc09d18460e5c5d5c08306e2013c184c0a922d21b6a0abc04f01061afc8b8409d8196027418481570d262e7617a80ed86362b3204ec0ed18ca027407683e907de319c8bf8c6c86130274076815706124444363886107e22e72430c69318c6408c629821306362812363d00b18e10c2604e80ed03ee093462c83ef21ca45fc62f424d87be3eea04ecbd917e203b40ab807f009e09dc05486dd0f961bfc393824d061202745d7827700fe1a4c34882f51606058c0b0919b001e03a40bb822d048a092c123903d0d8e07562d98c78813b0c24126807f009e2f6407681d5204609dc05486df0f761d3c36e87cb0eb61c9c37f815703ee1a4c34882f51606058c0b08011001e03a40bb822d048a092c123919b013a1b1c35785f910c20da4386c4570a691b1e6008beb1882011c386409d80fe02c41fb83f510c244d4357809d1802011c620430983aa408c62b8c59061207541268bd904ee055c0fb86c7104b442c88346c7a04601fc34982c505a231cc604853501d64562184c1d520462fc462e824d18c601fc0278bd904ee02a436e87cb0eb60fdc3578860849b2fc403f804f17b2075413b80a90dba1f2c39386ff06120a4402d80ed02ae01fc0fb869105ea058c007822d049645941fc824d0c2a02fc412856d01b62fa41248be086130a44811869118ba0fe430a856d18b2447c63041d597b201fc02783090dc602a436d86dd0dbe1f243e587bb0e6a1bfc393871903aa2eac0ab8bf1175e1b8c03f86930d220bd45818163001e08b4125903d0d8e216e8258c528d8f01fc0ab82f502c60394349885b03ee013c1098faf20260b1463781350d8d31ae1dd84189757075462481d500fe013c18486e301521b6c3e4873517b2055c1098c6b17563204637c6930d2217e45818307054131ae0ea8c58975702a436d87c90e6a1a447fa86d7058a06a48858241048a0a6a0eac07f009e0c2437180a90dba1f2c39386ff17b203b48cd81d505ea18e4320858f02ae01fc34986911606058c0b08b01001e03a40bb85f9045a3004122824b00922fac386c0db01390756184807f009e1b8c0548bd90e1a314c62181d522fa41c20eac0bd03a91c360ab83090c7219042c7807f009e1b8c05486df0f761c6436d87c90e6a2f6434882130e1a3ea415082452216090416281a903e51c363498c6320b215e41888b0086130c2413e8c6b17e201fc027830904fa02a436f87bb0e321b6c3e4873517b2055c5d58c4c86132fc4386830917b203b403f804f04ee02a436d87c90e6a31dc62188ab8426443a386c70d115609f4635cbd902ae01fc02780a90dba1f2c37f872718d60bd40b18161001e05dc11682450496)) (q (ReplayFast.packedGroup 6 0x1bc43a088a50b663e8c8a58c00914b013c5fa8bab18bd1d065ec8c188da3013c62d8c1117f63214040814108ca464235acc6718aa16cc63844cb824e0c4c37184cb0d2607dc0ba80f301ca00947d980cb0d6a14c418986e3024e132c7d980cb0d2607dc0ba802501ca03cc35a8c0d009e229405486df0f761bc43a08313024e1b8c2658fb3114a1a4c0fb817501ca032c60686d1174e42145f6c24517d922963218639090e19042c7808319123044642903908ca22925f6c213009e3ea25d3cc6721ea302c5d3808320851b462658fb301961a4c0fb8175004a039407986b5181a013c3688c731fee319c04081af2072459a35ac691017a090c7dd44cb981a02746178323184e3074041809d184203348b7908a8627049c04e81f70d260c4c35a8bed00b645941488c251f9a05d405f80f309952fb6189869303ee14c45f64bf993aa0c1c4e94bed824e0c4c35a8c331f6607dc7e680cb0d2605d400f80f317da0a3c82f804f17f23114621911d180e2fcc6278081028241ac0548c510db6087c7e54bf9824e1ad46198fb303ee032c349817501e6417c5fe82130de7303c3798bf897fb049c6324bed83ee1a7434f80bf0c5e132e3508bfc898f132c2638f308d6b0c4c09381f70d421a4c35a8fcd02ea007c0798bed22ca0a4405f8bfd81b6064a5f6c3130d6a3ecc09380cb0d2607dc0ba80f320be465c14786d118ce2fa66258c1117f6084c379c2c902823f12368c32107d2020c82f869303ee05d407980e51f66013c05486db0dba1b7c3e487cb0f761b0c35b86f10e321b443798741980e2fcc820914a8de71a4c0fb817501e603947d9804f035e00540188bf717da084c1648fae8da31a4c0fb817501e63ecc62a8bf518121b4462146b58626049c04e86911842309c13b80830d6a0a4430a856d049230b235ac127013a308404e8c1d0426465c1478c1f035e0fa40418277019a013c05486db0dbe1f243dd87350e321d041504313824e07dc02786930d2202dc05e83df01960c4c7d98175004a039407982430e361ad46328c79181e2fe4041814101521b6c36f87c90f761b0c378903b0246428462446b5824e02f4348869303ee0c4c0ba802504861c6c0798fb307f202dc35a82050ada1bca38dc27d04ee3152379cc77191a31746418c690102092235ac0bd0d221a4c0fb8127062605d4012824301e603947d983f901960f7c027905f17d2020405486db0f921b0c35a80cb189a304c5fe8c690da3050481d46b5824e417c06580bd0d221a4c0fb831302ea00941218fb301ca03cc5f480810c8a18e41728c8f10490c4e04e83ff07f20e6a0eac5391855049e18981f70d261a440ea812720460a2435a91150645049e0ea809d03ee1a4c34886d1024e0ee4612802702e9049e36883130dc6075404e8c2303ee013c3498c331f6605d435a80e501e60a1c806853508ae3e9c80985b3189630445fd81af0592050409386f30f5e1c6c81b81faa0272fc462d4fa7809e30646318c5305923e9c37987af0e363ebc10b8c96a01b0a1c8608ff697e31a4c0fb817501e603947d9809d1846013c04183ed0b66310c5fa8c0902820b245f881229fef1a4c0fb817501e603947d9804f18c632547d3808122222fc637987af0dc2444a368c1d50d2607dc298831303aa02740fb86930d221b441dc80271f324232368c3130dc6075404e8c2303ee30342fd86b5050e31cc04086d10d2607dc0ba80e51f6630647d18c530592032c82146b58d421a4c5f84323813a44e20eac1d5064602f405b831320461ad434981f702ea00948a24ff18102410a35ac09d184607dc6148c2f22b641ea191c09d03aa2f8405e831303ee1a4c34886e3064630947d98175004a039407982430d6a456c63d4be1817a027461181f70d261a441fb918107f630a464181750b6600941218c5c86470c4c0ea80bd03ee0c8c8ad916286470c4c37180bd03ee1a4c34883231f6605d401280e501e6090c35ac0cb1f750c8e1ef80bd013a308c3488c2f183a309c83d808321ae094c1218c1b17ae06a4061916c83ab0c4c0fb86930d6a07541918c331f6605d4079902321f6033c1ef804f18e6020405486db0f921b0c86080cf009e30646008c97006205041be806a86471ad418986e31fe1075605e809d18460c8c1fd81d517c13fc606783df017a07dc02786930d2230cc7d98175004a0394079824318b231246078bf901020b240a08ff29f770f7c04e8c23009e2fa404080a90dbe1eec3788fa70b66312c6088c6f17f53e9e0278c19180231bc6294be987be02f4027805d17d2310c6048083059202a47fb90549867027461246b5817a02dc18981f70d261a4435a8fb302ea0094079824321f6216c102856d18660fec63bc371019e0f7c05e804f02ae2fa46088bfb010200c40a08fa698670c4c61986b490b702f4348869303ee05d4012824301e603947d98c3307f6216a5ecc5b31811216e87d80cf07be0274611804f17b22bdc04080a90dbe1eec378885b009e15e460c8c0118df0b248294bd9819e0f7c05e804f02ae32246258be918222f645fd4c33817a1a4434981f702ea009412190fb004e0dc4067840307be013c20083b7077631cc040830897b302040d782c902823fc257bcc630af2310a35ac09d184630bc35a902315ed1ad604e8c2f050a0dc406783df184630742bc86b515ef) (q (ReplayFast.packedGroup 6 0x1a843498c53183232041648c970ae62a6455f90e902b2094c0c7898e8737312c644903907360b9460882c90e6f2a641838aaa873706648a4431785920c5c17a8c0885e31a4417882f523190c8e03c80bb174202e4348819915260c8c39b8c7280f30e6c04e8bb700f21a4414387378e6e090a1cdc0790d220a1c121802121ae094c11f824510b601fc1cd80dd098d2b0e17982ef0d563cc21cdcc0d203202745e2839b15262aee07083f7017d1cde06e8736952702745e889878d5e2f2a42dc0790d220a1c121809d130e02c442d8737176d261e3488287048600848d6485b80fe187c3488079050e08fc122825321ae08a480c913d10b62e840588691050e1cdc121486198fe1b4a42dc09d07362f1239bc021098f006c038439b813a2eec5e38bb917620a0401b83bf019203be814808c80f318e407786410b1e0e6c0db864500f20b9417a84c718963044644903905922a62263c39b01de06dc322863900f20b9426346ad930e0c2c4c844c785ea131c31c86410b1e1a4418b8c530b6643ba18bc6910592303c60c8741062d131e31c86410b1e1a4454d8a990b66314c8928c80873703bc0db86450c7201e41728c5b1886302416482f198c62e8c34986410c721a4462c858f15ee2a6455f8ac303ef0bcc17784cf09921aac2d885ab1e6103be322863900f20b940778c27183e307460182c917de16d42d78b9f0d2618e432181f7184a121c615846515262aec0d1c6ad05da0bc426340ef80f2068c322863905ca30fc7f581f71742187c17a86430c72121c1ef90190736435407780eb189631e464285fb18810e6e3498a9520ea313c1648c1481df0f7c26690d5189e03bc07582c901a602a436e86df0f961eec37f86f102ba067c09141a38c8a18e41728c5b188630241648c090d2618e432181f718b2121c62f8465099a2aea03cc39b034606dc03c86930e6e3224357853119091cde3498531064515d6624856f18a10c8e17a83230b661abc2ba43238c7219042c78c81192a133442d41b7a26e2fba03cc39b03460c8c1ef80b100b230fc7f586930c8218e439b851907ee40642c788611752312c63c85fb19120bd42bc80a916021b7436f87cb0f7606dc3a7807906c521860d18feb07360c8c39b83f7187e40641ef80b10d261a4417a839310c22c0c2d980d301521b743e586ff0e4e41ba1c9c39318f5218617a901907be21845d34bab81a602a25d3c3df0162016462981af01a602a436e87cb0dfe1c9c1168233048a0e5c7d2815d000603a48158c0117d60104824486181a6438c0da47378802100c39b8861192a0bd42d9857490c318e4320858f099a2ebc42dc69305ea1abc8d08b008647027432086390d222eec5e28bd105ea16cc2c783171785068e30f8c3f034630a406983231741068e0d18ba08de714e464141a38c3e0e6c61f83230bf6068c06980ee8bf7034c64141a385ea1a4c26681a3121d132e04e80d3178d0e6e62d839b18c60fb46218053013a2ef406e8059187e3fac26585fb01520314368cfb717b917ee63183ed1886014c34986df0f761d3c639853518b2115c1908af706d1132e62d8c6307da310c0298c3f099602a40698c5d07ee4172265cc6307da310c029809d177a037436f87bb0e9e31641908af706c60dac03dc03f00f50e6e02c8ba118b6187c62e83e11886014c04e8bbd187e3fac1ff84cb015203241cd44cb98b631641908c1f18be13341f0809d177a3fac36e87cb0eb60e741df839b97ba00fc824432387fe187c7f5831307360f7c80c80a90dba1f2c39386ff07fe02c414582a7048a0bd4116800f035e058c62584cd189d01e61b580788627317429c8c5e83ef0ffc5d041d587fe0752093c04f0152013c36f87bb0de24284091409d824e07dc189832320461c6c2fd86910d2602740fb84cb190230940ba802707720fec86044cb8d221a4c0fb804f0da2132c0ba80cb004e039407983b9076e0f7c1fa83fb07761bcc054808121f2317a379c04f0db61b7c3e487bb0ed21bc43798c132016322a379c37108111b467d984ca8bf7016c1fe829122be4592191c12720be1a4c04e81f7064631946128c49019a3ecc0ba821301e61bca191c31306461a4434981f70bf605d401383b910b60fd41fd91628bf70c8c265d11907f617ea191c3fd22310c4e2658c7906261b4481183230d2607dc0ba80f3024e032c7d9809d18461ad487d84cb009e020c3a0886101520fb41cc8c0102820c6c4904861813a308c811874110c216cc62c48618db61f24361804f180200c40a08069043e325a368c1270626132c3718c330d2607dc0ba80f301963ecc3688be918c91b4618986e3024e132c619809d18461b441148ba70d8e0fb41cc8860974f421412280830d2607dc0ba80f301ca3f340bb80cb1f66013c05486db0dbe1f243dd86cf0d861bc45d38bab223a301c5f9808902822f6c034826120d12eae0418bec974f013c6058bf718de3112368c69303ee05d407980e51f662fc47d344cb8626049c04e8c230996408c06586b506461a4c0fb817501e63ecc87d8c0d009e1b445d38c5b18222fec0408031028202a436d87c90d8601ac1b88be10a612e9e87d804f010602a436d87c90e1602746118fb30e8207dc7e68177028a229618d81a68da30c8c34981f702ea03cc0728fb3181a0274611804f0da2020c05486df0f76) (ReplayFast.packedGroup 6 0x1cc144869100f20ffc30a856d0c3e408c7f5823101ba0a9c12682f304a609f4122861f0526037414486910c2a15b414a805b01a603141639031062600e419081ad00ea433c1b5872f0eaa0d8a129c24504a50c4e61d826517c90bce1ff805100aa303c0cc918884a70bd413e829304a602a436e87cb0dfe1c9c867800f03420572126c2932046016c1268c5c858f034c0628be485270fa41f08c7a84a709f406e805b01521b843d7874322420b1426390b4849b318462c80d306de015419083630e961f243b48409077e1b42118c09d177a132c5e38bc3179e09f41f0805506420dbc80e407980f232143948c850c3e1bca03cc07300f22a4c06e828900b6190431c8585045b131c10241f79f9e08ca03cc07320463fac30f8317045a0a2406e82a7048a408c126807903ee02a436d86dd0f921f2c3b486ff0e4e08c46458c5d099a0bd48a64231a04614e462f8c9318fa0bd4867836f0462003c204839702c5093613e8312845b0fa489d41f781ba016c06980c51f6e2f9203cc05517fd01ce0398c2700f2417c6108c1d03ee0fa461241f78106034402980a90db61f2439a910f042a30b2076c05701d905662958199090503b601e807480e701cc03c905f00fe191431c869101da02e40ac8c4b18ce3224029831b01a21ca4642819905ca304484782c915160bd42ff8c5b22563fba0acc0ed017201e4039869103ee14640cc822d047e093412286450c720b94412905f00fe056418d80d1211e0e641298c0700a23fba129c0531fdd0566322863905ca20942678c45174a31c487a82530632421c79a8307151e026c2fc871502b1094e41284c9099e1aac847422d8c8a18e4172905f045a209426484cf00fe0c6c068908f07321d0402880a90dc21ebc3a182530b6616c42d58ba318860b243768a8b0cc244c2129cc5318c60b24890422d8d221ad486d90ee83ef01e403981f718e903b603c807320be01fc34980ed1896319c644831b01a208b43948c8505e614c41ef8392845b319c18d809d178a015c34e869f0526316c42d82f501ae0b1c43040ed80f201cc0768253045a07da355c5b10b562b0c545422d8d2614c434e869f04590e4e0298691017a0fdc11f824504c240147d5820d18750bce3498f97049907de03981f701de2a4a0fbc6a1031e1a4c348831b05e61abc5d68be702f626a44c881f7135d0bce3498c9517d613340bd89a884a7417c62286c718e21abc63686e304a50bc636f87bb0e9e01d41b5836284a7014c03f869317be031405486df0f761d3c12680bd0a6a115c808424d8d3e1a447ec823e81db1a7403c80730d3e0a4c12682530e3a015c07680d7058f02fc116c3f70c5503b603c8073049a1a8434f826b031e0b1c4c782530d263d1403c8073049a1a840c782c705ea03b412986930a6206bc02982f520be01fc1ef822d0f961b741788392845b0bd403f8727036a08b41258bea858f1a7c13586930d22318c5d18bdd063605ec4d4897d132226bc27b84cf0bb60be417986ab058d1c7604e869117a22ef42d982f51e65093682f86930d221ad46228c5521b61b1c638886316062b4c18581b50f961c5c82d8c6480e701e43488073051e093405d871c849b1a7c348828f047e090c0dd826f0042006c122905f00fe02741268abf07fe02fc06b8af7177d2afe82f807f157e412457bc09d1776034482880531f512afe04e8bbf18da035c05f83f90a7231a2039c69100e602ec7d0498fa2022f6a2bac69f04d602745de8575177d01ce03c807318b60bd46338693063641cc430c693159a1474642485b98b6319c34f916080e701cc1fc86930a62094a371c09d01de2efa2bac09d22022ec2191c6e10151094e03c825301de1a8434f826b031e0c8c17a857501da13348808be681db1a4c07645758d262f7c636817b099a266a191c69318aa2f7462f817b063613344d44253813a1a4c5de8bbf1e7e2e72039c07318860bd403c8c450d260c6c56684cd20e6313a077c03900ae4122039c07901de417c349825320e6035c029807f06260bd40d783230dba1f2c37f8727045a0914812807302ee05840ae80eb21a90c8e1788c691916034487b42f187c22eaa039c0d700ae1a8431c8643204a063403980f107163f7a129c6a10d261a7c1ee818f20e61a4c18982f5064613344cd81a1159903be3499073062d01e6348807901720bc46138c1d0106014c1408575036e30bc86b8253047e090c1f68c1b17ae091400d80370dc6031407746e3813a2edc1df8f43185115d660e828100a6309c04180bb01721a4430f8615185a30a42b683e10aea435c129824318362f5c0d482110dc515d6613861f18520f8405c80bb0d2218542b68c2d183a02745db885b019215d45eb485b8502014c04e8bb7186a08442bb8c1a8dc7032436b4577807a3d922bac0391ec90e6e89389de86472f9c645817b077e265218bc09d179614e45e342f18c7201e405d8ba10c82163c322839b00f202ec5d086e30c7219042c78c0d203201fc05c86a10c8a1a4419182e510b60bc411490d704a608fc121818f048a06a418b85751892301c8d18c31064203ac0bd8037018a005443080888aeb0b246078c0517aa15e40628c1704221b5a18bc1590aea40fc0acc69315322afc0ac898e85e318e4320858f0d220bc418b8c491886314417a85b30aed216e31c86410b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7604486d30dd60422165c0db20fd08be11782cb00d11236085848d02491e6e19483270c991e56359868e8f2700ec7a6478b8d361cbc29e42e385c604da3c4c73d05411e0617a82328eff051436842e38cea0b7216dc2db0c7e0b8a093c05b024d1b5e02986d68eef014c7fa4249810609223b6c27522d5055e1f481568d7b015435e47678102433a3b2c08321b91bb614086ec8ec7015482d476187d6403a3adc3e322e51d6603e9150813b027479f437986f60de2036c04f00d901a6027806880d7013c035406f809e01ba2b0c6510ac1158e328856282bb01fc0ae41f380a607ca046c07d011908be040822e82bf01fc0af416380fe058a1b2c05506c90d8e02a8362811301f4044439f81060e7a1b0c05506c10da602a836886cf01541b3416180fe05820fdc05303f507d602981f483f3014c0fc412b80a204aa092c051024904a60288128873b020c1ce43a181060e82045c07d011511063298440888b194c22244438ca6110a21fc653087d08ce04082328747020c1d1467d8c9e19f2340c64f0d0110f6329843c8acb19442b2455d8ca215722afc6510abd1d5e02c90008e9f1f0c3bf474b8f861e6a370c7d10dc11d263e887628e631f4439847098fa21c2200ac7bb00291d1e3dd87a48dd71eec37547458f923e7a3a1c7c90f551d063e487588df71d2437d472f8f2a1e4a394c7950f111c9e3ca87808e3b1e543bb471b8f2a1d9a38cc7b50f411c563da87648e231ed43ab46ff8f6a1e7231bc7db0c6d1bf63a387b28de71d1c3b646f18f161ec2371c7af0e211ade3e586b68d371f5c34d46e18f9e1a6a36fc7cd0d351b763ea869a8d731f4c34d46378f6e18da00ac6b900291ade35b80148db7014c85c46d181d6048e02881228d8f19ac7c946b58a263e02101c05b0405173e34885ce8417016c105420780b6081a102c05b0409082602d820889db1a4c27645d38d22174a277c69309dd13c634984f089d71a4c275413580b204d209dc059027504f602c813c8273016409c413780b204da2e8c6910ba1173634885cc80eb015c03a44f38d2613ca355c39100e117fe3358f888bf700f47a345b580b63c622d7c09d179515d604e8bc8899f02745e244cb813a2f0a264c09d1771131e04e8bb4873302745e7439580b23f221c9c07f01d205e40ae43178aaa00aa189c31b04ee0a82179c0cd207508b625a866d0d0d07562988533085e13c20dbc78b0e89068e2908a7880f31d1c3b040738f921bf2038c07300f201c412940a980fa031c1288037011101e6039809d03aa01e40db90230e3601cc03880831f6602745df80d1176a014418d81a31766039c09f822d032e2f2c1f580a90dbe1eec3788123024a0b1428d8824845b02747d98bb500a2020c3498fcd02ee069c38787110f761ebc37886e1024a02a422b83df07d614d45e541a3813a2ef45df8b9b0d261a7c84080f3176209ac7cc824b2122294c0cb8a370b5e16d40d18bca836f01cc04e81b703ab01c45e241b780e63ecc322863905ca01e40db807185e608b402b86a100e2412405681d485e703cc8548f98836f209485183990106417c7d981b7013a2eec5df80d1176a0b2418d80a913be1b7c82887bb0de24184118c0e7027e048a03cc07904620374039822d1ff10b1e0138356846301e4144805b00e602745e2823117a20b1c4c382f1832e2aea163c09d20462ef42d983ed04fa3ecc5da805101060a245e384cb01521b743e587270eb6424c122822f002606b41cf8bb9077e42ac5d8423181060a24811805b0d261a4430f82310ada185410280bb052700940ba4253813a2f02126c0f3005508b601d86a10d2642ba0eac1931f9901e60398fb30c8a18e4172807901ba015c350869300e23edc00c803b215906de0288053180d01e68518fb3013a1a445dd8bc5176a0a04164807917a216cc5de8287048600947cc8197130d01e60418053013a1a44145861f178e132c1f080a90dbe1eec38c807903f606a40d78243177901e604e8bcf0ae62f0a039c07300f206dc610831b013a2edc83c8c212046307c34f8c1b04d2091c84d89d4836f01e46138073204606dc612832107d20a4460f827d1fd6187c6148c2d06de015434880d301521b7c3dd874f06c615b40ea861482b311541ab407980f201cc811809d02b22f1442d803900b6418a0dac1b903c90566039807902b2016c0da803f1e8106d603c916482b3408c04e86930d222ef45df857505ea0c6c5698acd22ca0e5c1eb8ac680f30934039828900b60274320863900f22f141638585040a006c7a14079849a01e4039828900b61a4c32086390c86094c06e829305e206d42c28205003601d455d838d02b106d617a80a501ba408c87d828900b61a4c3488fbd0b662c0c0da87cb0f5a18142b6822c85e3408c06980c518ba2f7401c8f42852701cc8118feb049a094c06e90fb0512016c17882f505261b743e58727228a06a485b42f181ba408c87d82892046318463183ed00b6190431c8c590b0a0154190856f040a02a400d82f0858f09348c742938d223034054805510c616cc6404253a04643ec04e86930d222f445de83ed0b660bd458181b50f961eb45e183ed013a18142b78bce849b01cc144869100f20ffc30a856d0c3e408c7f58693049a316c64185fb18f2321c13e805507c60dbc05486df0f761d3c1ca8366849b) (ReplayFast.packedGroup 6 0x2dc2998cf321163c4c781884c9e27016402b82c919a13c0e6798059028a228e10b8e30909b069441448218d66424405980b7096a14cc67990992126213441081ef2115213605980b70a6601644268fc9114533ce02d805900ae33cc0a28e0a9d473c0c7508e950ade3a8a781cf131e0215c47814f138ae615e478950938cd6313a848d0930fe7426484887f2a133016c02c82daa127424417387f2a1230c2c3fc508f8bda1ffa846c20d1a09422e0d28848a0c341847b64db780b601640a2814b1b6e36f42b98dc4a10f1ff40d28864a1030694439507f87a61aa283dc05b06ee085c7485079a0d2201a83ac25d054d41c628786a8a0df376c65a82171b9d41ae40081a510dd0b8602d805905520b82834c05b20c7151c2c54ebf80ae341c1098ebea0c31dec3c6482190521a24337830b1041417e364875106e20d84003806aa0bb17242e58584a0b709d45ec505984ea1b5a35ec6bd03e94156323864b0395414e2878192a0a30a0c0fa5029807240a2825c03f1f614126308854f0b09410605880af0c2940fe1e8903d864a0ec281dc70b034d40e613c80c7203d13962728174a06f3e54101475f873e1814378875e98f70bd4125903702ba000c0078c7aa06f1c14381872d0daa1d9c0028088a06713340b14c7b84e631ea818c0eb025540ae196864c8c5b09ec0fd46298c521a8c31643a58a1a0e945dd47af81d605e409f87aea053035c03a502587fa171419683b2a0431efc3cc855ca03b196433d5019884e404e33a864ca01b17748065011807601da807c5430ab940362ce855ca01718d42b14c338ad6012c61950058a9208d42e750018dba1c541e24ffd855a044c1604ff989ee14742684ff78bea026c1354ff586660d1401542c780320b1a7f5c5df05fa074414c825a9fbf01140514fd983de3a327e8c76f1f9f1dec2354fcd8ad6192415d4fcb83a215927e4c1211c313f1628a83dc9f83181c3134fbd8dc23eee3df86809f3f17cc7cf4fb78d4e09aa7d9c6710905358e6a882c91ac52f865f086b89f5f150c2af4fab8d721f045fe4fa7883e10fa7d2c41d092210fa7d1c02f00d13e8636e86ff0ab92f2e1f48bca9f3f07841364f97885e13c27c9c6c1087d3e060bf81791ad92ffe5ff86b8985b30b421e4bed8c9e2fb27a3c28d038208127a1c2891e693d06318863508d13cfe0e381c90c993cd60dc82049e670fa4190836918720e8a798c3ed064215e41b44f198af20d9a626c3b3077214346264dad81060fac3a24c97843e3a3264ac281203d324e29b853b1a51323e06c825f01413236143825d191706ec11d4c898b2e3c4474f85791dfd321e794867c990b01642424c838a86158a640c04b0f952efe5df836098ff42642694c7d877e022a63dc24b011243148644c79a1a6022263bc52f1a8931d607380eb1a6d31ce07f817498e301448c84c6f809600aa636c55118d319cc3264c6787e215bc1b14c65832a03e409e4c639ffa04a2630c4ff18bb14f43c787710889306628a8c1898b33c843584c55932e0bfc5644c538a82157a628c41d091610fa3f0c72f0fc1313e3598688989b10bc2764c4b81e605b2624c5e30d5131162f786a898871d2c3d44c41985a11121acc5eb0c5d0d3e1a7801d06b130fe35986a89877036c0504c35808a0f44619c32506a130c6343863b0ad530b638e869a9857142c214845497d7175c5f54c298ee21e642ae86350879308e28283c2984317ac3544c1b83c20b0260cc09b0325305e2fb86b0982b07842b54c138cea121a608c67505bd303e323856b00960c9c1a84c0d884e1152605c7bf17f930262a485cc980f14341d584ea980b1dc4290878f0a7922062a6802a9017202c0d2888089ab147426a4c038e3a30063e3867e97ff1dcc21f4bfd8cae19fa5fdc54d0a9600aa5fbc49f087e2fd6082819297e710a42754bf1854646aa5edc4f917b52fbe08c82c097db42c433d4beb810602045ef4be98f821ea25f3d0cd17cb1e1c5f0c7c10cfd2f7e2a185bc97b7107c26b4bd980a61d4c80d8fb9203e002c0fa4bd781060fb43a24bd58a1a13c25e8c045013d2f3e10f8bcb86420ddc5e4c36318ae01b25e3c05108ca1d847af812a978700d402880c5178608c45e2cfe90d9d2f0e0bf80889783153c2e6431584ee0c6c84b81b706292efe62b806a977b36b42bc8d9e9777149c21784ea9773065407c816c976f15bc3024bb581fe05b25d9c195026908be066821304f606bc1174bb183ca0aac15e4baf82da05c408084ea8c3318643544bad871a01ea5d5c03300d90c5e2ab8316975313142954ba7898a14d25d2c5590c992e8e28986a8973f020413e8fd083ef020413e82f503ed2e763cd835097370a2c8554af79f8207ca561c2a905752afe0bd81a69527434c0454a79833204d24c7c5ed0c3a1aa24c3c5e70ba51f262f187c890c700647a6486185160a9a42dc6230c421aa2412d0ff01111f6e13f901e8faf038415387d5817a10623e9c5110d511f4608e80f505751f3e30480be8f9b115c09b47cb8f360d523e4c5490ba51bae37586d28f871ba408546e78bc6174a084c6e70211123682686eb1ff6123403547bb8a2211523dbc2b30c991ed601483528f6706fc0f246e79fd21b9a3d8c46502551ebe09290f102bd08be125802f045d1eb601e8f4c8f5717a413447a5882218ba3d0c5e70d51)) (q (ReplayFast.packedGroup 6 0x41fa858c5af216122be2cb859d115d42c635485111c3d4166323863b0905344e02d858906d60b8402b8d1320b242c441b88b10b3642368468cf4a163016c2c48057095232246978cf120ff084441a505980b60b8402c84c105d219d480ec2a905c9344e02d805719d6344c67f81ab07e215e410680d10fca416270fc01f002e3cdc08e481f903e06844434deb8f5e015c6f58f631a55318e61b87168fc715042ae45ab850245022c6c58d0f5e0b842d58c631bd6387c3f18e318952127424988a7113e19c48504e1f86d602dc05583751e163c3c20c83bb078e305c7844deb86d60b847f04dd3819a084c13a81452281318e1b582e106fe0ddc7f087e3816e02cc77e85330ce238c22d8c61b20fd16ae2c685ab0b620dac1708fe106fe0b8402c8e1f028a20442cb88088b630dac1708e9500b2388c02d8e9705c2013477f84c108ae032c0a2880910221f8c80e86590f7a3c84358860118c516ae1ba82e106d616347f08377016e02ac3d78f0b08320f4c789805b1d3e01642d585af028a20242bc90ad1e2116ae7f08e2e8b1b1ebc1b582e1016e02ac02d858d06ee0dd46fa8dd51bf6106478983c707a60eec6f883e90642305c6e98dfd050615e43af88b10b5616c46308681113a1efc1a387990aba22ba6e9c5af215936de0268db71fc9305e19083e9016e02cc2b685330a62115c2628c1706d116363d7836b0b5e02dc055805b1bca374c6f484191e26085c1e9858d1bd642b630d86a88b1b37a402d8dd30bee15c441a85898b1a18ec2c450999bba42461bb8de2905b3184416508f80b63a0c10b8ee0a117115c25c46eb82fe1baa843c17f02f235a2668c6810a86175c810480d9fd2048a3d7c7af19a20dec1b582e1016e02cc260853321691ebe668837b06d60b8440687af1fc242c23d7c80d19a20df43d78059210e050471150878f5e3344840c37d1bd12036668837d06f61ebc203836b05c220443ff86810f7e1f143de87990e323c8440688071dfe0d1c2614f018ce241a2406cf0110122034835c5f71fa3195c3584f018cb215042bf8561041e1fba406c05b0ce2163c29f854f0aba175c4064edf87561732631c2c90502318a668c2e119a23a5625484ab1021346e22b853299c7139c2984cd186d60b843d780571a32130c02c8ccb080e34747f08cb9027e20443ff859d068e201a3d7c405080e0dbc1b8805705c20dac1b68d2f1fc2330c68d8f0108ae200405b80b30a6204fc3d74c398046005c2f685eb06a51ebe1b7837100ae0b841b5836d1a5e3f8466188011a36131407387af024a336437784e7186e21346924c1798720e72426c321073920ae059801f1e6e05ba410c50b0d511f9e02682c905021f9c63145af816e02cc02b86930a6216ba3fec7f3193205ec65847f382fe05e464e46eb81161bac08546698bda178c1d942e1905620843f982e1096a12cc84387fd100204fc2208ba10cd221325d0c0571a0e0dbc6884669803e005c08e805700461a1415c866907323ddc1a8466980b6015c1b78ce3042233b2220c05719860dbc65c42e1982e1fcc0a28c1717421fcc415848905c2421c0a584b720d64204334841d1fa211025e4c013000a2f2260bcc1700b2015c05980b70a66334260bc7f305c2048484042e18fe60b848454ba18166208405b85331a35200602c805719a60dbc66547fd80b20df41b881451c451fce41587fd0d0a20843f98d1b016e02cc29886931dbe101c7bc87fe8ffb1fcc3598e948fe71fcc41586830d0a122441087f90ffa12d425b88031002107427f843d0ede3c840d087eb0806305c28a80b700b617b43d2862517421aa260bc4030046005c1ab9069101217ac3328c170c493f2e2ef8fca9e0302dc05985329dbf101c8474e0b80b2015c8484d1b80ae382c780837d1a353a5641080570d123a5476f8e0b86e20dbc698482ba16e208420180571056426485c90ad00b6382c74e50b9a15a015c84c8d2ca16f42b44109099216b015c69683711df942c602c8371028a387a857c41d087920ae1c7882a85c319bc17382e0a15b14ec41050a980b6015c1b6837b19d9429e245849d1119426e106820f1a05228e85390a32142426a410c8a31d2a208471850a7a1461ff4850849d100138c605b80b300b214cc7188530a147428c24b84ab1119428e3fe84931005428602c84270905426e25084ab11153a5605b80b30cda14ca451c82111460164716909b2142051402d8e9d0fde382e10b8f0e9147208484d8e952142016402d8e0b02a2228c3f74e95a136118441090a102921fbc02d8e95042e3c02850c05900ae34b466884611a35426e02c8821090a21cc0d28802a13302dc05980590a6614c43368e31885e120a687c5331a1d34a66868147199120864108e311a5142466dd8cb700b2015c7bdc13f199136ee0a2814b1b753bae0fd8fc7025538c605b80b30a621a4c29984b308e6313c3428f7b0046005c1a84e218d2602dc05584191e263de2694d091104238c4775868500ae16bc7108d2919e63c4c7e4c44f0d513bae71880570b5e208405b80ab1dd6106478986b30fa53c4e05b80ab0bda1062718c821097619b462788212122015c2d780b70156007c00b86851c4234a467984191eee0472710c14500b238c47108377210d33ce02c80571e063342410d091096a20841738cf29e0704fc6604cf38166) (q (ReplayFast.packedGroup 6 0x1a436186c5206a20146c98da704ea0f1c5eb8d9e9037052c0188da51d9e201486982f28dd702dc055836b0e55123605b80ab06d610643b081b300b63a0c24683d71af9123602c805b1c12039c05b80ab08320eec789814b019600c402b84cb02fe201437586d308763fec24690d11d26115c25c82e10d0a146c3548e210a2a206a3b0c05700b2332c0d9876101ce04fc09286ef06d620c468b87af8a721eba418c057016e02ac20c8835006a20c241ac3bb206a015c418880582fe2012418c3d7195120b604081af0d6d2016062808a8fcf19d417247618366115c02b836b2146346426082e10ec214e468b476188ae015c8518d1909820b8428c84bb00b2332c05b80ab0832144409f851b100a10a41e384ea8eb3016c338858a813b146405b80b300b2015c011801f0c8618e434984c723263e642438465013a2282227c671090d11060a287ee86f7032c0a287e683670dec1b580b70156008c00b81b3089e0d44228844106e20ddc20c8df48883015c1b58023002e0d4422880b70156110420c8cbc889f20b41bd844f0a320dac01180170eb211444578355057215ac2288641112e22c434284be8eb3015c0d9844f00b21d642328caf06ee37123acc831089e06cc3b083770ec20eec1f7805b1bea37541e383d71be235340418321005e030c3ac83691e6237f430f8ddb042609d46db47598186020c02d8dd5016a0134010874d203630dc81a901f073e1d6413d85a9048a08f46ec476180ae0eec1f780b300b60164026801f197a32bc65983d3078e0f5c65d8321198615cc3b0874d186e0e7426284cd1962064c0b748318366015c1b8836f198506ce02b8835106206cc6f2489d835607ca418c057099620b41bd836b0046005c228883106a11b063608680912f016441bc6470c76121a41ac36b00ae132c416837b089e146405b80ab08320f4c1e38831106a111c27580591b7a015c65c81450a3a201241ac057099602dc055841907a630e43548685098520c67f08685116120b61b5805b00ae094c418882d1872225c683908f0d521acc30d8ee1106e162441a4897905a0dac44b8831089e227402b8023002e0d441e38d091a22015c02c8cc900b633ac1f78253009a15cc3b0885b19fe034410a905a913b0dac0118017112e0d4402b825306f6424445886b30985225e02b837b08a2426465b482d80ae225c44e882d1a15227644b83711741225e02b8d071db60df4770483180ae094c1b5837b0d4a113444b8831113a377244bc05704a61134352889d196d20c61b58023002e0dec226835107a60dc4416c3771dd91aae325863f090d16be32d867e86f70dec355836b016e02ac1e9841886f71aac2278519190a305c2d7882d1926340c1b58059214e0dec70e845308be225a416c519190a0dac41690a708ba114c44b482d8a32321402d80591c620dc474c8e2905721194738820f10611aae22786ab18b220b473680571d2920b628c8c8500b237ac4168d0306f63874765845f1d7d340e29c8ef898b3113c3558d031c2a14646428f0100b6016462c83771dae3a7c7e48e2e98b314646428f0106d602dc055841900b601346f38ecd1d2603341098275078e0f5c77a8da101060fac7d4825118b1385668186ab089e1464642805b00b2385476e8e171d123b0c7e4c4651d7f084c4184e15889e1464642805b00b20dd470a8e831d7e117c4184d038d56113c28c8c8506d6428c1b580b70156106402d805900ae01346818d19199e33c41f78d2f0ae608541e383d71a4632ac3b080c720b53c061b590a28b5f16bc7808de706f63792780c37506e237ca2d7c0570b5e32e260bcc171e020dd41b88ee89e033b741bd8eda8d57015c3558e6d0c6e3a567b18d1c9cdb015c6f58f631c3e0db469546ab8d56216a6f5c3751bd538c602b85391a4d324e28c80571926346270fc0571ec634ba6f5c37106ee3c2a689c1af0dad330613d902c98b30ae4736489d8046005c44e4c1780ae341c686836d1a1520d62cb88349163114470f88af88a2227a355c0b700ae008c8c984cf8d56133a453c4f91f4d227e011801706aa17c41a8489d86aa0d442f88e1e909f19ec62c87bc905b016c74990a91d2118de31b837b06fa3bfa31bcef906fe3bea0d9d081197106c60d981b10c6d16be65f836d19791636360867a889f015c3d7858d05c2213c2278cbd198216bc65f481f8ea2406c7ae901f001204922d7c36b016e02ac20c83bb00ae130c1a383c71976015c02d8cb31972330c60b8573115e22c2227c84f0b5e0b842c687af06d6016c02b882d1a2e346478984c3089e207c85685891012069443f481f80ae0dac68c84c300ae046440f85971a39213e170858d016e02cc02d805900ae1224254849d092638c444f88a71162121485085310cea30ac427882d19da07bc41b482d85c23a54416858d113a0dac1708fe11a2522762c68057113a3442689c05705723392630c5430bae157a44ec36b00ae16343d78d0d00b633ac1708023002e15cc22884b906aa3c04630889c9067204433f8f910d021954404859d20f120b62c687af06d616bc170805b00ae37ac7898d130c36187c4198cf51a0a083441b84a91a5e3f244164833839a0dac1b990b1042241fc41b859d106642d62a3856aa163016c02b8fe119e1344e1b58deb1e2602dc05584191a26188c858507f8ae6) (ReplayFast.packedGroup 6 0x346676a86af1db1343e24a84a916ad342620f8ff88c6f10cc32643798c6e0de2681c41f17b63dcc21e4cfb886604c46094ce3893e11122bdc35d0af533262a285f90b7d32f63e0909e99771b843df909e997315cc2634cb1923e0d744924cab833e248a445c017111532a624e848b1621329e24e849f09162d8264ac49d091624b2649c49512851d7e24a8be087db0fb43af4c7b84ee31ea5e7c3e9179d02762c8809c9907033c82f4c7980fa40e2635c5991fb1314606a82a0985f014c64a4bb787e22eda0abc0cf02ad228e24488a2984f0fc478c44d589ee13523d2c5ed0f491d9e13e876686270344189476587d21d923b1c27f0ec520ce0e1883285e7065c1794805806a2012612c5e92009307e2eb8c82983b13fc6284bb381f22eca118c051046126e603f8083184e30940408c1f204630748ab8c2f0c8218e44dc4c598d2605cc013869102e202ec1dc807098ab193c79c4c098bca3022272c19709c930e62e38f6e982f0a347964c0189ee140444a4bd7864a0eca5e4c5790d792e861ff828f017d26e62bc858f101522be0dc8202913f16540e885df18a5225e1448208909f4674000800d177d20ce1668206906306e4103482d8186022c869806c905719242c5481d8a9217942b5481b828a16aa408c0cd0d7b2f2435e462d835e18b2404cc5505ee0bec4d2480785ee0bec4d3480389f2141c28289b8900319cc2a385848c6f18dc7b143798c6e34ac1bc8d2e8c6f37ac31b47ff995a334c5e18cc2870b00bc1c244e5820213923f9c1bb03c91fbe21484ec8f5f065c62546eb8c9a1e6c374c5530055131e32b884e887707047b54385818631e4034437b820213a40ba42f387f6338a12ec5e70aaa0ea42e641e98bde0a9a0d9c2890409042e2ee855c813b19642a090210cf902362bc9050802f016400b810b036604141b5808d06e20ddc04e81e9021a0974715805900ae131c02d8f130d52186c6af8e0d1c6616240bf8579103909761e9825c83d30dac0f4837706e2097602c8e2a813b0dac1bb837100b202dc05584191c55023600b836b016e02ac02c8057013a1064046409d8366005c02c8057013a326c0bf810b020a0dac08687af199a3c4c1e9805700b2016c66284c70d52186c66985890ae62072086c5150325027602b801700b21bac046c8011999019615482c0804313e420f843c802f1ebc03284890366039c1b5813f002e130426188111066115c21d87c5024a1c4437786e900420d1c403859d070a00c40864021836604fc0328489002e20cc3e3872f0f8a1c44408836b0986111c26084570f5e042c05b80ab00b6016420c87ff0a0214f428c83ef112e121c3ac86751012165c1c2837b1d35005e0d9813f06d60194010810b00b2008c00b86830d0a0b8428c809d08ca200c259848706a2227c217882b0d520f4c179825d01191fae3588f230cfd1f9630385888ec3139c0b7439f81a231c212ec10b06ee0dc403281b301ce0dac22682f304ba1f0c86882e121150976011801706a20eec01886ef206a20146d741f18ee210f20a1c17f02f235ba032c36b016e02ac0a184190776042c0328375036605041bb810500b6013474f876103d23c246d983e9064207c20a1ce6d021501960d980650216050c23080591006121428c82e109522042046c10500ae1fcc0c587ea80cb06cc085810506d6015c03283e307d2349c3b08d2280cb019402b81b3020a016c678810b06d602dc055804d1c3e1d840f48d2319560c8463581f080cb04fc0d94021804206cc0828e0a8043015c03280211742342a010c1b300ae01640328cc901ce042c1b581e9194e00d43f283bb078e34241f4832100421bbc3f7402180fa016c02b8ceb016a01340108c37206a1adc416839f035633ec2d48ce1047a091412e808d018e33fa3f7c06500ae06cc02c8cc90216039c05b80b3024a115c2328d0e83e300d403e80e7100a031436986cf1ff600543a281f102451f961b5872b816e02ac20c41e9816e02ac395406583d201943f742f38046005c1ed88ae83d3042c1bb83711dda0dac0858377016e02ac0f48ee703db0f1c20c41e982160ddc3f281b300b63a341798ec7052e39ac02c8e1b01ce00c4034804d01060fa4190881b0dde08c40f481ed203d206e02d8e8d016a02ac026882d20ea3ab23f2c10b06ee0dc40d9803106d602dc05a80ab00b6016402680210d861b143a090351d1a386c77680e708320eec1e383d71dce36741f48321073e023441685a9048a08f475647c388ca04923b0c023002e147e1e3852f18560d42246c0b501560a9a085c48d1036147c3b081b302960dac02d80590f5e3a4470e8ecb01ce0bcc10982750d863fa486884931df21f94085451f8f5e147c40d848d0ec206cc08280591c3a039c0a580cb00620dac05a80ab0046005c1538c191df641ec03483510d8a10ec3e1451f90361d840d9814b0fd5042e073814b019600c402686c30d8a3fa43a286e921a2042c22b843b0a3e0b8425c481b891a06cc059801f02ee05e440d816d1c95206e0d981770ec20df4418881a9163008c00b850d115f11341a848358a1a0f72418c01f016605b240dc1791c9d1c9e32d84690e4e3002246c76103660dac05b80ab08323c4c24686eb07a6206a0f4cffb01ce08c40f4801490370eec0a580cb0062015c265804d0d52216c30d881b042e)))) (q (q (ReplayFast.packedGroup 6 0x1ac28bac5131e3600ac08884548f0f436c3c351738a321f7a3f3c5310a5606643f3512985860b0415482e8960b0c2c183912895072c1428e8a82a2d7026c7e243859a1a0e146cd4adb95b6149456c510d860e443286bc49f1521127686b8b19093a2cca86bc49f21ad1e1e8b58786992b0c6c7614b57992a2d5a427c055109d45be564831115452a761858307153945b6287816709e145ae28e8b4495fb2bf458240f581ea03dc326515b81f6193267fd15b1cfa085c67f516982ea062a57ecc7f15f9459e28784eaa2c715242f48c14a2c3448461f850f07611e1e5938b4516661e1c58c41f7835e07da8afc43709d9456e10a821f19d51f7e3ef8fd0a2b332a45948b0f093224728aad1551665455e8ab848f22ae129c48f51579652126c48e5155967a12444945153a2a6128c25388e6a2a7297c25788ea96bb127c5ae84af129145462418a7908f9453e1c78deb1e9945362a1900c907b005c41e45b78a8616da897c657225d3eae2eb86511f55452e3398586a12b198484a86b0a2930ba415d4c7f8cc214942108c7f0d6145162898454a2871254256894e8ebf193c3af46e98aa21ba28a0c04b06a600a40f25095a12a11aa375c6710dd544be2eb81d1225d3cae2a185d71e5544f606983089f9f3f3c3de513b8bae44ba89cc59f14052f9e24a8be6981b12c4606513780961eca795c59f1e5544d66db80209f273e4c34051338b3e278a7d7c1d11f5e1a02897c59f225d44c628d8a8294df1944537512f8cf63ebe7948faea25b0ba415e512b9b6e307a3a7c4210e9e134a627c2e7189d449e2598c0ca24b19b425a8f889f3b1acc3378f9ca243145488e511f896a1a32539c4ff14e5068e28e81a2929b1474290894c966b147459a511d8bda30fa2dcc5430b712d6627f84f716b1444e2508a828afb07bc2be50df8232064a3a7c74f08d5104e1fe8ec10771102e205841295071dcc86f4a6f95061ae2536ca6d14dd37be8898deea23336dc2b25113827e3892888c105091210fa887c1551a0543de148903696af43dc5ab84971255442e058853296bf12ac5af4be78cb62f9a883c0bb083144062188f3aa0c3418429e4f398c9e3ce2762c78f0fba3b1287fc4310c9943ee1738f8ca1ef124c25589429ed304540f182c0980b12746028f689efb1a24347866d09751e1e203849d1efa00823b9c7870ee60082762c6610a423b1287ac1b90b1543c63709184a1df0fec1d9458d8cb616347b450ed8a8e37f2874c1550319439e1488202a1cb17ac85a50e3834a24da86dc4ff21b51dd620f8397093a101c21e83c10e2a1dd23c8c7910cfd29d687185e10bb229d2871cb730bb629a286fc41f1e49437600d802906a1436e28084f716d931a62a38c6896a714045a94be5872e2f92852c5191ed5287e20f90a4941f287c2cb8599141d2d6e25090d2943f2d6c2d18a1ea1af12a458750d3926a12744a54d0f87f614ca653cca71a1e434a671c4ff19c5340e27c8d02971713dc5c550d5882a0f72869cb8909262d7a867c64f17c14326479849714f524b62568495095224b2861c0b10a5924ee28084f7127543061a38bd6a01301448044a89951217642ed8a7095132a242f08b84966b148459a50b98c7a111c34350b78a4a3f42858c521092a131a856c09d150d42a619283b68e9f1d3c3c350a7826a121a851c5df01392e4e28e8b92a1431acc307858921330a243134b7d89ee14045be50918ce6154c32650838c8e18f4841508f880e14f2845c59d13f9420e0ff858ea1033ca433d507f864a41ee0248352a0f3193c7d5505f8ce21932798c5d71e61416e1fe8628a0a3140428189baa07319cc375502d8bd63afa539c4f714e540ae27b8503138940863c88680990f175c643900ea00b177c3704de79bce19ea7ecc6f10ea53b163588ec50a793f262ee8c2c9ee7127421e4f6f80960d527b5c5f90cbe1ac27b1c41f18593cae0e88f2a9e73195c17e8be09e63176c52a4f2d87fa1892718ce310f3d3c8e29086b09e33141436e4f13854e18a22bdc5410cb2420a2a2c5450bf215ea440c56b06962202780d0df0c5d3be6876862e9dcf19b47c44c2d8ca630b276cc67108f93b3620886249d8b100c2fb86249c1719647054e939d260eca760c32b20553afe35986249d3342d42c486291002432a536c5d714d93a4e05e80b11d253a562a285f90b6d2dfe07082a695071d2c60f4a6f9506177c2ee8a6e95072a0c2f08b7e94db176c2ec8a6c9d270a9c70f47338e66096238dc0870d361c6c1e14e7189fe140c28089b69cdb17642eb8b809c97036c04f4e338bb2175c4dd4e318e3a1112710cc291f75387e1fa83fd0c5538561fa83b29c17164433e4e098bba02726fec6710b0937ae01f838e8abf3d642af4de78f7e1e1478b4a258b46165c51247e18fc214f2655ccab135537760d088c8849b1154192824c972714845c94893802e224a432c01710c9224600b88908ebf196c3af4dd9804a009c12180bd077132f605c80bb19792fde24f8bf70d01104e20980be9b7b10c40154bdf8bae2f7a5fbc5150f7e1dc45fb4db78e3a1e7a6d0c3fd051e32f26cec1c9037615aa65ec24300520ee25f2c657093e2f9468447df997a1f7a6c9c6470c7611f20b7c19501f205ba6bec7bf0cf935be2a38d278cd61612691cec10a723b125c3c51d0a422e1a64ac4a11929) (q (ReplayFast.packedGroup 6 0x1892667c5130a2a3bbc35280b50bd642d44308cce9ddf419c40e4861a08221825aec5eb0ad5258e05882a692b706ec1204257a35a2d6c24f82571b811dd64b1895b129624d43ba894084af0be432781cd052a419c5ae8a750456095a774ceef0a723ba2834ccbf1299419e2f5854918662bf27dec3250055370624f91ba999f145428785eb0ad61894313854b1ece038420c8351017601248b44cbf999e32fc0a28dc09e27039c0924f07893e242a667c13f0296333a75cc029004a1a4c0ba80bb1a1f464c0384c9586560ec261acc3514c531fe17e91bc986b40fc8804be1815a430a5becd0f09e12d8e087913096b334bc76b8e2f21fa3a7a59acad10b2e2b1258bc0d9208218a2582c64f1f792bf62a485eb1812174c0dd91b495bb2ab45508a2d23062a7c11584071d7129e615482e294c70aa480942e385c60b6a52fc54b00520ea48e089869473143c21b8169131e28d687784f0931f143c8b384ed076605a47ad475982ce13b20dec6a50a1e387c1da41a38c5e469c31340b5816a17ac85a8045034609140de8a350eb1224631f82a9206e162a3accc350346091405a85470bd642d40228a3903ba47043e48759194e263c05980b720d2222c4488017111a14cc31e85db1e2610748b38b591859263e0de9029008a02d40d18245059630d451c83510eb2329c2ba85470bd642d40ee91c101263cec8d78a5f0c7a10dc2c5898f20ce18a24c7c52b0aea14542b6898f06f22b6c75d8efd1e0e34b47878ed504fa092252fc10f057a31a417447598a8e17ac85a87590ce23cec8d7843300e2193251ccc35037a068c12282cb016a17ac85a80450046009c19b83271d32409c30680ad01b218bc03886a5141e329c299916702ea063415c8c95166a3bba507c67109061bac23e82a914f106f60d18245059602d42a385eb216a011424484c30a260d1c19c8451088e409c05580ad01620364314862f0bee181c34e90c1031a05540de802b235e05a43268c690caa19c45078b7d15fa2cf463f8b44941f19fc3de8f21160a45da0d1c0b50bd642d402281a3231e283c51ac3470672409c05581dd22e9096e79d91af04b5283e61a81a3231e02d42a385eb216a07748e087c9059601148148a0f06a228d428a8071131e3a6251ac1a3231e20f42f580b5216a40a41658c350a8e07748e087c9141e3cec087804506a2024c314862f0c1e183435280bf02ca0632507c33706f2292c52f8a6514ba299c51c8653093e13fc2ec865705ee2f820d1c0b50a8e17ac85a80450912130c289834706721144223918f0596409c05580ad01620364314862f0bee181c34e90c1031a06f401591af02d2193463486710346296c1858a348347068c3f541bd804a06f40ba86eb235646fa473c673234a1932451c5eb03c242d2267ca9d2321096e08782bc816b239c122804505962d8c2b381dd14c630d48e087c9098607348148085141e0a5406c82a7014202d42678337235e00ac0878379057a096c65388a305d1096e12d8bfd15bd096e78987bf0e62096c2ed8b17060e2b72507c8e7048a01141658b630ace07745318c3523821f2426190290c5217dc820919d00e202841dd833706f2283c653849d11462a3618583071519228e154903f0cea228c79d4a0f941e3c4e17c82fd1589298e16580450a260d1c19c8119204e063405580b101b200ac314816920820ec45314b638bd615ac8d98549015602d405b86151e25283e5078adf96320c1c56f4a0fa052193c32b87eb0cfe14643df87712386283c01084ff0dc210f42ed841b22ce2d8a56dcb35060e2b6a8e1cf091a5e3c2c74f8ed701060f8402780cd05020c228c0d19f07352a6e54d9180a38317ac12091b5181146fe2149166a37b0a6412a51bb89522b5a8dccb33060e2bd2530c0fd0c99239e0229029231e0b2c53080d901420d1c26183791496069447351b786de0df4683519988de11cc0df503f8cea18da530d18f059617ac314862f0d4a298461a832507a20ff48139025207e02ac2b581191e7644c60b4818c94c717ac2a485d31b3a46d2530c5eb231e0b2c31786a50d3a18a40229029107a46cc0ee8567236a41040508347066e3cec8d7810f23320af4174810f19f613048d6818d06f205540b48a6114be44c453151b58ba6182c11d51b38ad619242a5854d058246c6087802aa33346641ff819702d214c28d7c2ab055a00aa8c5c3392315469615791a48597011416551ada2a62d6a8d5c52b0852466a8d4cf110d5e3c3a8d3c3f908314696158802aa3470fdc20c518f83c2463a8d0ccd308ca34728cfc30b062227b28cec291040924ae24f84ad1255466e295850f09e2059c29983ff07ee18a28ccc3ff03aa02e430a51978d62197c585cb0b060e2d3a3f5c6570fd5462e08c918aa31f463c8cb84c10232144c2f584550c8e15aa8cbd18f1f061144894519195aa0c44557518f808a026c2f5835121a7152c2b54b5f8a32459a5adcb5b16be434a8c6c16909e12bf61838afca3173ff416082ab005546062639183062246028c1caad0bf22aaa8c0cad30bf22b4254dd09f0f7a0c1c1858f2115363dac54c47758bb21dd28bfc119058545f66ce8242a2ab455c8aa4bcf9b363b0c7728e891dba34340638573005e2f3a8bdcd111d8e084c74651798cea10cc158864c9f1f10842928f8ea2ef2cd43584b05960a) (ReplayFast.packedGroup 6 0x471a351c6a304d147b62c8857ea3d70eac5ea51e981e204e28f3c2910411447e336911ea3cb29348f1c1a511d13e4e20e848f1f25478632384ed09e20cb487751df8d26143c61f51dd87f60ec2475c4ad093e23aa8edc54f0b0d387e70f86090b9947661d784eaa3af10cc2414f798d263de28eacf5708f9474e0258fbca3a3123c5ccd1ab17f9204613a8810970b2e642ee8b84a39f0354204509d809e42728e6cf95040d363601880e902f2032c0af8d8d00d5472e14680bea3930fa419083609b7303a40af4bc5900a2f141184d53829605146dc4c9b9abe326c10b8d52a38f15242e747ef8a161fba6e1c0cd00d933ce02c8cf3029605146e151c5910e0b8433691c38a4221ca8dfc5010dc146f61c885cca37717241d951ad8bee1faa65cc5791971413e06581a7209e01aa450c5210a3a2282446c52111193d667ac810a8893193422482c0a3571efc3b890aea34f1924172519b8bde187413751919e7e090a641c3e31905314613c8c509e2704fc78951318a1e44c223fc5e308fd16de2eb85b68b73175c2dc502b89fe40aa6d0c5c91b41463e2eb900ea183143c86041db8be6076a7f9c0511fe5207e028881e977f051464183711eba43440088003177d40163289004a31713ec35c517780923d9c08e5169807601d28afc65b093619ea880c04906a143fe0e685649df33be431250d3808a01240c5505b82624162809c13109053bf67878efd06ee34b27bdd1a5207d3d8e3068dfc9d4f18f431f81028127024c1ee4e6181ae02826e0c0c718f530162878c049b7713e47b14cc7829604fc6634d8d9fb61b12681c5830c9932de18388f4980b459c2788bbb032e02fa5a9c4ff16a52b6e1fa8418816b19cc2c54023816a008c0f08ada96eb0d348c54b5b8a021d7a5a7c3b700e1076e2a681db0ad52ba6303860f04852b6e2f5826d0ad636742a48892956315345ae4a9d9f8214c253dc67521fd299e73b8d2f041e3a7a52fd0410c55224e136826f0546090a448c5210f15096e0f1825a8ee71dcc684488ba362064a086c2a918d9008e011810d16b604346e0849c907b0b5432647d98c16419c31547d78b322c523c3cdbb1ef632da1c1c0670705043608680238046046405a81928eeb17842ed8ae888ff181c2e743858bc2176c592410d870a224c01180b50bd620f423f90b503c607744ad8775066e1f5c1ee84031f3604340f1854714ee299c8d78f3b09fe30142618a7b0aea18de33886368eeb303c3ba86930f0e0aa4267478798d2133a23fc83d070a224c01180b50bd622443c3834b236607744ad87d707ba3e6c086c4c30aea216c23f82b902191f5e2f5888b12c6457a3c3c385107a224444980230bd62a245418a5f181e2b6c2b387750d26459c2788519032e130c3c387d72336298c54e47d792c61f5c2fd830b0a660de45318ab08f0f2d445998b4f15aa3dac32982f90fb11dd65418787034a1dd256dd0d322d1297e7b383251e7645a2448ca49060e296a41ec3851126152401185eb1dde297c41e87c91b3a470241ec5eb0a9202d41c883ab0ad63cec087819102aa224441e4a8389fe14045ba4891a3720c1c541483d9666340c5a24293852608ea23fceab1d86092c6cd4385816a130c448847f107a256c0bb8adb057240447788eab1d86366c686824b043e0e140d289d495b702d40118192911717ac4458e6122bd222e619854b111520f62f5856b0c92152c2a68f6909860b046c6810f107a00aa445c3b7076644c47ad447f8a92224401180b50bd62ff43df87710ad62bf4619888b07560f1c0878629032217dc179810101f206f43f584c306f211fc56d488b8a9215ac61983250756222c79d4d8d9b1a15aa730c40d20b5365634990129b1b15341208d759aea3a9c6ca824f1ccd35d66ba824704a236326bacd7504963982861c30b060e28aa809d1a51dd12cd627f8a4e95bb0fdc299488b9116005c010888e953713fc2808b1a9123008c05a85eb1122258c246910100e21aa442d8a9b0c3a3a6254dc861227e063c1ee8c0f00e21234809896322ee009c2a5817522ce14642998a6315362b74185830721852b7659a831115b945de8b48f3b021e064a8b4c56b0c923da41a851018bd644048afc337077244c479d8880a263043c0b48190a2030ecc2a58c32a18727742cc8a98a18305a48af5013850e08fa774c42f2025258e05e89629123008c05a85eb0a92224483382a7015610541ee83a9031e064c774856aa0cf0a1c14585ce9dd303cc79d4bcf991a173a448c5490d2217ac354861d1866302212bc287047506f601f80768047144c01181a3893a37045ad4023804617ac12b851520ce06f486081e30a26143c35086a5016a303c0d1862f0c4e3ba405580af015a037c2a388911ece0d443cd86eb02ea160c25c818b05722f3a011d0c103c6095c28a85130a1e1a8435280b50bd6430c2a38f6706a2303c0d18023015e02b444881750dd6062c25c90fd85723bc2861c5eb0d4a145412b8ee920cf430428a851320cd430612b85150d4a17ac85a881d1dd137061838dc09f8302b48834ee9834641043134ccf832a04da507c5eb1f81095e28a85130a1e13d435086a5199e430c12b84c303c61f5c2f590c11ece0d446078023141e14ac77450c19dde1f5c2f590c0a18744fc667850f0a26145405a82b903163d9c0ba50c190c2))) (q (ReplayFast.packedGroup 6 0x337a3e4c7c9138612944da47c9893212444d94655802e178c359865507ee1a1c2598d150a563f040cb922a8e57339c10d821d042233a2390c21519b509662f082588da3178c833860b0c4d1b3e336863d07ee3d542998fc1032e47aa00bc5e30d661b3c34380170cab20847aa40178d661a442f186a90d9e1a1c336866f0caa005c31285f70a323d5428691850ee22d4c5468b0f19521b42367c5e30d661b3c295882109751b4658890af161d1b3e00b866d189e10165468297953e0c4456241b192320c2c47c415da34e178c348864d055e46d200bc6b30bc618bc44785e30d6618bc3e48691002e113461f40178d66178c3128607080a005c0ae81b106ee0dbc3178f010f92065c66b82970975119e1838a98852f115c259872b19de15cc14082c920621bd437b8fb90eaa18b40fd8cfd002617241b483e91a41005e35985e30c4a181c202815d03620dbc1bb862f0f92182478080170b52345405f872b01b233bc2b9829708ae19b43448cd50a62012c262881d1e660d3c1d58d20852f1acc2f186250c1214ca0aec297080a05741bb836f1999057614b840502ba0dc466942978d66178c31786250f9218240cc84750a6506c635985e30c4a181c202815d06e218bc3e48f0103620b2467a8ccb1a2106c6202815d06e2344435985e30c5e189430384050f921a0c00b86091e0205741b880d3179a0f8c02a8295199633d414081b119b2065c68a80bf01b232b466a807d0092407c6618ffb046106c6140805500fe1bb480f835d08c6119c82b877703f606ac0d88721044d057600b85e30d661894780862f0c0e1f2469580cb1dda22c47a98199032e38ac72881450d9e1b447ae86c902ba36bc8558e73052e332c74d415d828a032c017817b02ba2092367c2c5059248cc74d415d81d61b4c36786d51ff601cc37186d1222e0572458c6b30bc618bc31286070f923bb434180170c123c0406580ad01b234546658daf19aa3a6c017804b009220747398df5069e083c0a5817f07762a4c03447c9911e0de2202c7c9002e178c35986250c123c0431788b106f2181c2028ee11a2a02fc06c8da51a3a1a0c6658e9719aa0064025804921d620747378de91c460d3c107813f077623441858bc49a2b12cc2994cd58d2233542a4923720e533561a78355064a20d429844058f923bec4588d1d06f2178c35986250c0e3c043178199032e388c7278ee11996101474b4ccb8d221cac2239216880b033c0a280eb00fe0a0416484051fe522c62f186b3111e18ba3e4c5e30d6618bc3e4888f81ba01ea3e4c5e30d6618943048f010c5e181c3488379111e345c3e48c3e914330cc1a747c981a61134446872b1a2a33b41f087c90a6214ac0cc819708ae332c3768cd4911f178c35986250c123c0431786070d220df406586a9089a1cac7488217111e14c40cc881b1c39223e44687c98a1a0d3c40e8c8d0f9122361e684d9241520ce0ee881c8e571a447a1881d0e56082c00d802906a91cae3378689040a20cc00d87ca802f015c2f186b305c2005c3369253111a228439583790d2222c4354401785c2146402c8017111a1474243842f111d494e17085190c7a19b460388a09b97109c82f41438286372a928c27d1fe5373e10b821f1b9d493e2fa8f36a10f18fc32485849cb3085c10f821d1cb1371e21084d29a3f15cc68f4d01a10e371a651cd010ae633a264fcca3249e327c1238ca4a49f092c1278cde905718fc415524d88a20d5267cc7551d8d31ee0bd8c7a9947328c66e825119f122062f88880a49718fc15d52498bde30fa923c5d90a121b824cbc50309fe265a6a9c027086a2f546a984ea934b140c4d25245a102463a921c26d01b2027a920c3010a061b82794cf290ac13f667ec836698af315c8e4523f8d8601a291ec3d717a148ee2568946a47319cc17246678bd2153c2e7457d8cce15f291bc56b0566012c0ee92358c9a1e6c21b802aa467479c44b862681230244137523180960124894522f8656138c1dc47af97aa1ebc27547b580361ed2846c02904053dee2f9856a9d033dec0154e5f94ae2d341158ad099cf397c8468ce69cbf397c109820f1cd1397e72f82191d0148b6027805100aa332a884d20704324422915c42923d5208634988209cc314747e8403980723982914c0431875489e687832500e111fe2a7847ea44b03cc07b84eca447181c5e04e41810201fc720522195a20c445554bc987e22f2290fc4611e253b1e06986e49ccb39947358ec7041a3a32732ce650436084473e4e659cca085472d521d8ca6141c3704dc79b8e350a6e5cd4902f6372a6e3c17b1b8d481e0199206a437087c0375219806601aa694cd2902a2051470b5217841208141698f94a42b00bc0445213805e00dc673521181d60492907c0eb02bd483679f823aa4170fec81e504f828a413a904c32906a54426884829aa40f0864034520586420fa41b15203805e01aa900c3f517ad47fe0b691fd803247f26a9c19702d9331e0cc813a996b354c6638cb49acb020403f8d64a3fb009c1a94bad81be2eb24d6c8c7034a26b27a2c1991e8947ee0e0828d040547e645791f7807a47d60578f4c999f03e46674b8d971a127c5cb51f397b20d8c8f8c00d00261b5a4d3c521123f247c0d281a11181247e48f819f134d47be19290ee9fb33f6430243f387e60f9c29e51c78bca) (q (ReplayFast.packedGroup 6 0x34ec10b8d430ae60ddc14091f29cd73f0c037481b828a34d20e1c54f0b92161a052c1291a76085c05281c306e731dc6a541c3825234ec0cc881b1a6906a66a285c9048504a60948c67038504a669a81a9015a0dcc0948e6b0e4b051464c4373815a006c7a68d351932051439241a9835234d405680b906e632647a6801b18ce080a1b9c1a91a6a02e46a0845f05a222ba0d4c373193205140d450078dee1d541b34373815a35347378d3f04361eb469c41a99a9a326405c821d1a72350445782d1200d04a605c82051a9a350c10182c50ada06a48258c9906ee0dcc6a583ef18ce34d423287811ebe04a21b9c199200d06a66a68d49015a0dcc6a581991a6a39ac0d443739a8602e410183ef08ba0dcc46b81331a69401e0d48d3498ef0fbc6a1445f9a7208746a6437388be02e410282030ada0b146a18d4d02520dcc37b87550f011e261f88d428f0311941b341c38172070c10147259a9a06a664c80cb017202cc5e990471a9e1e240d4821d1a7235040dc88af1e860b4c16682c50ada16046a1864d06ee430c6a581971a6e1dfc37b8f5d0eaa1b24637806b086e001c3ad83631a8e0fa463b41a98f12411c6a78c99019602ec05c804f17a6401c16290cb1a7200cc8f3820323f601a42b68583035234f4361904d1f2a350c13e8cdb0e4a2f2c1f78d451a9648bc0cb85a90f0234da803cc990196350c1bb90c300de352c36181971fd21dfc69b4789a08e353c64c80cb017234fc13b831b043e08f41628789200d08f664c821f063609dc06588af1a7200cc8848245048e34f40e085b5047a350c2b685c917963512823cc990196411c69b819719413f9e7f390d7a3f6020469e50c381960ddc23283ef109e2efc14282771a8e353c837c61f1a7d411e1428c9900fe350c2b783f106ee1aec823821d037234e2823c0eb00fe02e40934f53858a080a789cf4d1931345e1398d171a7d3bae13b82851dd509fe139827f1dd734fc6a780e107f24622748d1fb1a7939be06e8e6b807e3d3272cc5391a95393e654821d1a72350416890ca9c3b016c16b864d0f3603f478d84389c0b0c841b14dd58d5e353a68ac2911a9e02f405c86af1a29373e17a81629b4b01441648d85203e410c82b800f03f53616004800b1dd535e622b856d06d6350c02a91049ac709c41448d3b035e0b24690c1fb1f8e40c2530c0fb14c1345e0708d471a26350c06e8c9901c2351c06080b1015a2efc23284571a2b14cc6a54d1387c6350a67fc145026a34d265ac45708ca32d267ec3771a9933a62d4824299cf015c06e80be99c305dc0b64cdf84ee1d1266dc08104fa407a637c79b18dd335e6a08cd585a234d2666d0eb1a91332e0cc8136998b00fc1b58076996f15cc6a64cb5827a34d20e1c1b903860b02659c53b1a8d32a6067806c994b19e48944c6785a23502628c3fb245d2ede02986e50dae01e400983a28ea702046894743842a353239fc3c724011bc67a38d3c853f09e406a83e300aa0dbc14f8c67063e003419086e50612351437e853907762edc6a585a921dd0a7e39f831b18a2085469d80d504f20a7c12283e300aa1d4c80d86f1203e2edc04085a9087634f239fc56f06de09e41f187390e6a1cfc80d87430de6319c1b38bb7239e0c7c19085210b520eec6a290ef1a95328e6a682110aee34e2650c6af1a9524ae254892a99370aec7c680470239313e4778bcd8bc224f25e2c5dd11d12d4e24f8b2c95df2cb4562c30715dd2a7e54c8aa9153b0c445674a9986162a361838a9688cf488418584669387430c5168311146d26d626789b393660c1c18590d69367127c8b748c78a8247b2458c0cb208d223e8d28c108eb3143c3ac47ff84fa361236cc14502511b3e23081288d630204928466380960d5a32ac6d908110f6630391da82bb31c440f810980220d82083c1071cd63a341078d10820f041c10b821119c1041e72d821d19d500b667f917a802f178c34886b30a32005c20186550d521b3c3438689091226d425d845708de11d44e189b30c4e17dc30388b107b205748cc8663175a313c15982b90c9a1cac2a485c71f6e079401684db020e1ffc084817f12fa069445a41078e561ac408341099936358c073813f1e2605e408444db832e136c0b84107951a32d408382991311209665b88f68fff1cac46387ff104a084c4474825904a360a463c8c7042e087c7028bc31af1231e4638215198a2f0c65048c7996a328c652817f118d198e00b86910bc626d447c44d98bc21b820aec6b30d22178c354801707ee1b3c34389b30c4e22c454c8663015a14c426c83d904de057254ccbad0e41198e00b91a3002e1a442f186b30d5226cc1ec826f079205721ecc0db07b2468a0aec6910bc6005c35986cf0d0e26d44d986271162181c2fb8655097611d42378489080614640ae866293671a442f180170d661aa407083d3234523e64d988f88d630c2c3584a8d91ee068445b49c3802e19543678c4f0fc31f848b749b587ee477c8908a9c8fc30c2c0d288fc8d6313fc29e878d1e421ac432f92208cc726d43f08662936b13fc281896e8cc71ac432f866313cd26ce0d2819f12d523e646881a1116522c635986870d121954348860b0c0e485c23784ba8e5741bc3958cc304263752447cd971786384a412cbc31c191cae6e7821519651c86673872b1cb21c84673872b1cb2) (ReplayFast.packedGroup 6 0xa3c69e82c905ea018418a816307de13148398d4a835f07dc69d80531a6a06bc69f80d10bf506be5e380bd1a8607dc69d857900a634d407280a5050e34f40d78d6305ea0b2469084570ec6352c38b8fdb174e058a5e3cd4303ee34ec2bc80531a6a2f1c164827e978f014c69a81f71a7617ee1648d4307e2014c69a827b00fe01443728755212e3ee40fb8d3b0af203947f9877703f61d0c00981ab1a7e0d8c69c836b00ce17ec64c427f9a86014c69a80e5003e029406080d3017e351c1fb83f51a962f1c6a241f7804a09fc0fb80d1036634fa0fbc15504fe328c0128cc7051a0a2469e8d3f03ee0c52663c27f2455328e6a18053003e009405283df07e20fbc6a78d4b0522082c05f82b1020610dc2198be084ff09fc6a6431580a634d403f805105ea0c5213fc1551a86014c69a801f014a328c1488ca104fe0f7c1f180bf1a8e461407080df0d8634fc64c8fe90efe0514162823c84ff014c0aa8ca3052232842c08d3500fe350c028827b01ca009c00c801f004a02945e983231eba09fc3d890311a96115c1ff8535086e239c1014ca39d4e421c2c286470205309e0298d35014a03848c482c91a751c161098dc3000a07ca1dccfc70c5909fe0128f528467410c0fbc2c5040d018638281b70e5a1c0482b81af05921d9c0f982992245014e6a181f700c2353c1488d3b00a60a3c69e81af04f60064057828b1a7e023465b81f4811b084c789405383ee01846a782911a76014c07c8d37051e34f417a81af051634fc06880bd00fe09ec07280270e2e415c8178fdb203e08cc0b183e90b520ee2030c1f704fe34fc14382891a7a34ec613871700c215b46608ca302523262030cc270e2e07dc13f8d3f051234ec02980f91a6e0a1c69e82f5035e01fc13d878921c2350c2bc808d194632640308912984f03e469b81f704fe34fc1438d3d05ea0a2469d81af017a09ec0728027205e3f6c11981630b5216cc1dcc4c50772351213fcd43184e34ec0688cc7193233a46a080f91a6e03ec07e827b004a0b4413f820699d3087c6a64cc783ee02bc4314c278e861e2402980d101f234dc03f827b1fd92ede69d87539156353239dc5c518ed0dce1ef802507fe0ff46a18d4b1a8a13341908ce883ef446c69d805301f234dc03f827b01ca00946138ca10e761c0c0fb83df07fe0ff43728d431a96351403c84cd20660c8417a8cc7074507de39d8703184e328407c8d37223634ec03f80fd01f609ec01280a517a607dc2b68d431a9a22ac3a98d3d04860dcc2d485c91a9635141f784cd176d1d4e13d80e5004e06bc17a87531982058c1f48717098a351481783b90b5208ca455c0a5042a085c69f8ce719310dce12185c70c9a19c429941f7803e029405f873b0e06309c65080f91a6e446c69d80fd01f60394013802506e633f40fb8d451156090c7ab8d3d098a373a0fbcc2719fa350c65080f91a6e01fc13d911b1a76014c07d80fd003e029405f83730dca01e4190861500a602945e985a907461314689864d0b8e07da689c47b0a6933f66138ca101f234dc03f827b223634ec029802701f603f400f80a5017e0dcc37280790e761c0c07280251a9633f46a284cd20660bd469e82430b520e8c1908d4299fb34dc4558c7787720ecc28684ec9157014c2d485c903ef07dc69e437386e602945e98d4307c6351c45583e91a8922ae20a90250c9a11ec299473b984e328407c8d37223634ec029807f04f60c8c6898c2701f234dc03f827b223634ec0298ca10646007c05283df017e31dc6a5873b1a8e2aec06f8d3f11563262650c01f014a030406980bf07f2351a613c01f014a353c61380c101a602fc6a383f71941331e2d482431a79309e6a780f91a6e446c69d805300fe09ec3c4901f2036331c22b8d43184e0dac0de8cfd1931331e65087891a86331c88d8d3b0af2014c07c8d3700fe09ec84b8fb9058a18b40fd87771a7a06ac3a18d39191a34fa88dcc67244133a667483a284ff2f4c6818d4f07e215b403f911b1a9909ee138802504fe09ec10151859a8e038406f8d3f193205141bb921a84f70a146a78d43230a09fc05380e5014a2f4c16282b1245e15b42c086111a06353481f80fd086e34d429a8d4b0f622f1c37b8d450eaa17243c08d3d06de09ec6a3522f84fe09c4915c025040948860128202a3db47b4095520188ca1ec48f6cf5f2391479e1b88cc51931476e5e38d34a30b09c401282432309473e1028d038b02340a8d3c4370a6909fe1408d3a84f709fc13d8d3aa333029409b5083855e420c8484d21850611942bc8d20a30b09f469e5117a09a01440698cdb1a7a1b0c7e9800900221d1414082771a7634fc7378c99222e3d1a378c05101a605148bd91850d8641347e98fe9024600446a183e30eb6336c2b686f0a30b034c63a806aa2f7001c0018033024634e437b8f430eaa445e2b6875b1a8544261f38285203d370e1098dc2907b0ac407e883ca0ef0a2c83b50c3819605440355047903e0d82659cfb90c5931d61be8d4c8253085c6a640a59a8602946a381291a6a066472c4129814a351c1f181291a7632cc6a480d3218611946a581971a6e31d414082c900fe3fcc0a28c990716411a861c0a51a8e0f8c06981291a760a0465b8da4996732cc052c0a519320e2486151058ae6350a861c0a51932411e056807a814b353406580a50252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b46a18d4d04ee0dbc1f18055053a3f4c3a2800d06c50a761b783e30e6a1da43d182a1053a10242d3831d034a17845ad881f06cd09ee6a18d4d01be351c1b783e301ba34fc06080b1015e08f42b688ab04ea47ca11ecd431a9a09ec69d8573047a02bc05880c101ba037c4558d3f1a8e09d41f1836f23e508f613d82331a9e015c05281a906e634fa0d4cd3b0466353c6a68057014a085411e80bf07f206a46a3423d9a9a08546a185730466353c1478d3d047a33021cfc2331a9e015c052837380c20a2c6a3827f836e02fa13dc2331a9e0a447a3919d1e6a34f400d8d391e9a02046a180551a9a030406e80df1a7e351c139824704360f8c7d4423da0ae1ce41894233877207de7cd8d4682bb0f8c0a3836d08c207dc006815c83ef051c1b681f683f7007c8cc41f9803e14e429d8ccd1a9507de2309046836f0ffc72c41a99a8634ec13a80d307be479c65b91f282c702948c4889701c2351c0adcd41058a0b443788d34825700cc8614127870e1062046c0cb19310186070907680a73264030805320dd0186052806105162aea029c05b00a5018664c8d3f1ba634ec09382c50636326403083df014a2f4c2998531011a115c33a842f1a6e1b647ca86f5036e448c69e82430b8e3ba41668d40824f32640308145047a3532046c2f31a8a0fa46a140618522014e6e98d3a803f350c0308d37003e0fbc1f48d4b05e6351200fc0611a6e014c69a827b01ca007c052815b1a96023409581271a9e06a41ff80bf02c6351c17880df1a7e32640a2839e82c704ac0938d4f0352056c6a581f7011a350c0298d3504f6039400c8bbf18e21bb464c412782b6352c09581f7011a018469b8d4300a634d400c801f024e34fc1788d47177e3d9464c41279a86049c69d857902b6352c09581f7011a09ec0b1412b811a049c69d8d4300a634d413d812b03f607e46a7412b817a02340938d3b1a86014c69a80e501a603446a38d3f184e0a2c143812b1a9e34f437a8579196507ee04681271a76014c69a827b01ca0a3c69e82c91fe107e62bc8da4811b049c69d815b1a96350c0528457011a034c06881f71a8e34fc05e8c2705160a1c2968d4f1a7a15e43168c6304fd02366a180531a6a115c0938d3b02b6352c164808d03f2353c0d483ff196e09ec0938d3b0ea61dda0fcc08d024e34ec0ad8d4b00c234dc6a180531a6a014413d801f0af207e480f87772036415c3a181fb1a7e004c0d582f106c634e46a383710aee32620fcc15b1a96018469b801f014a020c6a283fb09ce2f8405f408d82b6352c0308d37014a02f4046808306e63512046c2331a7e02bc0938d3b00a634d4028827b0032407c82b81f91a9e0a3c69e808d0db507e66a1827b0af21d0c0fc4233824e34ec6a180531a6a014413d828b050e353c69e857901023ed43164127824e08cc0ad8d4b051a34f41488d4f010209ec1448d3f01a2014c69a80510dca01e413f901f1ff602f40728019014a1c348688d15193235e403b423382b6352c093828d1a7a0a446a7808104f60a2469f80d100a634d402886e500f209fc05e80e5004a0294386823284ff018469b8d43098a139c3b28d44824f056c6a580611a6e040407f80531a6a09ec072802517a607dc093827f1a9e340c0d4820b058a410a13fc12704fe350c0298d3501ca00941dc8c9906e248ac2b683670ea23d7410182c50255049e13f80531a6a049c2278d4f07721c92227c0611a6e040407f802517a6473a093c27f02b6352c0fb80611a6e040407f80531a6a09ec072802517a6049c64c83b91a9e340c0d4820b058a3fca1dccd431a9a39bc14f8d3e824f014c69a845702b6352c0fb827b01ca0094093815b1a96018469b80a5010635141fd837389ce14b213fc15b1a9607dc0308d3700a634d413d80e5003e00940528d4707ee02fc06f8c99028a09fc22b852d09ce3514041812684ff056c6a580611a6e014c69a827b01ca31c40418d4509ce14ba0fbc01f014a030406980bf07ee351a0adc15b1a7600940fb837301a234fc144827f0ada08121b9cd4301ca014c69a81f70f623fec0ad8d3b08ca014413d904319b634f414681a91ba907de0ad8d3b058a014c28c80611a6e040401282070406113c68a415b80a634d416481f71a7e350c0ad8d4f0af20dcc0298d3508ca09ec072827f1b0a410a1b9cd4300a634d407282871a7a0b241dc87b082b707dc69f80531a6a350c232827b01ca0a2c650815b035300940408083035234f20fbc0531a6a350c232827b01ca006406881f719320dcc6a785fb18e21bb60a38fb11a9117ee0128081010634f46a285c9228d0dce06880531a6a350c232827b062b15e40b1c74302c507de06880531a6a350c232827b042606be65b816397b247c41b4406180c206bc6a781f71a76014c69a807f1a8609ec072801f014a0a2c6508163017e339c0708c991a8e05141f182c91fe5058e0d78d4f00a634d403f8d4300a209ec1ef83fd07fe0fe43728d451a96351c3aa832108ca479c1b0406180a634d40fb8d3b059234fc03080d1035e353c0fb8d3b00a634d403f8d4300a209ec00f8025014a058c87086ed062a30dc22b84651a7a352c1b98243017e16a42e48d4506420e8c2628be082c7350c0298d35003e02941ef83e3017e351c06f8dd31931018606881af1a9e07dc69d80531a6a350c13d80e5014a) (ReplayFast.packedGroup 6 0x250213dc63d0c960b7a13ad19d0b9d09262f18c092412173211ec05b0269087632b8c2b0912491210dc3010bc21c6a043c3010bc2021c284873283f73a7c1648e2e83f3123c0db41f78c7e07d608c81f3a1fe0b020f6c513070e11520e0c33d004506de20e8505087906be2ce856483533e6c0b1c5770c5d056e087818c82570eac4c3412983be046c160412189fe2e2a055c5f522d5029e02b838b22e902961e890a880c32094185805f86222412029c3e501920efc266815f0e0e1c0c03c86d5073a001c045401f803e3aa41278e68803f09441258e6280171a940c940098bce2f02002c3d1204d000e00582c5024234ec0028d350012000c68b8e908017002400582771a7d002e00180e11a8e048469d800b000a34d40d48c99028a002405380c122f601a436191171019002e00180b1015e2edc00481a91932029413b8eeb1a7e351c0ad801e801300246a180051a6a06a41f183f107de351c0298d4e8013001469a8003018206a464c8145001204a469d4009800a34d40d48c99001634fc00490cb1a723f9c00fc1a91932432c22f400b801206a464c800b0432084c0b18d39037234ea005c003018206a464c804f000a34d4005901f20ae3fec3a2870b0d86007c69d82c90b561c140d7805f00c2350a00fc0090352326400f80331a7206e400180af0405007e00481a91932013c00180c10016007c0528cff1fc9002e00480051a6a000c05780810002002c69e80ab1a7206ec0b1812b0d863f740db88af1a7506de16481f282c7000c05781a91932084c1018d3a8257000c06081a91932007c0528cff00d102ae00480051a6a06a464c8219015634ec16488228157435c004c0051a6a000c06080ab0352326400f82c5024234ec0b180810106002469e8d450382474c69c812b1a8e038469f8145036d04ae00181a9080604ac07141b782463f0c9034163858a000c06081a91932013c3a2901f0e163fec0b181af800a34d400181a91932007c0528d4701c234fc3bf831b1a6e338445841638352326400180c10156007c5e9812b1a7e350416682d3026a34e4019821918ea427209ac1b918dd04ae0d4815b193104860028d35000603040d48c99024204a609485aa8243001469a81a90e49001600281631a7500160d48c990252000c00280e11a8e07ec22b8d4307c60a040d740059a8634fc0b18d3b04ea06a464c821303f6115c00286c31fa63f740908cb703ea004c1b24121800a1b0c69f81631a7609d40fd8457035232641ba8d49196e11d40908d4a800b007c05281350352326469f81631a7607ec22b80030156007c5e98675036e352c23c84751a920dd40958d39000a06fc63741b784ea06a464c821307de06be00180c1035d058e00f80a518ce04d2090c3ef1fa6000c06081a91932013c1b4800d0e89000e0018d42800b007c0528135059e3502001c01f014a00143e6800500b2000c1f483ef1a8a04846a540038006058c69d82750352326410980d1035d04860db8d4707ee02947ff812106d607b2090c00302c634ec13a81a91932084c0688bc91a9e353414785731a7a330438f8fdd0eaa1b0c1b280071b8500160db8d470006058c69d82750352326410980d11a6a00142b681211a9e35340fc83ef00a5048600181631a7634d40db8d4704ea034405283f1062a115c2328add1a95001669a800302c634ec13a81a91932084c068804f03ee353c2bc83f1062a202c36b87770e8a0014090923e83ef34d40db8d470006058c69d81a91932084c6a6857306ee202c408876d00a7014c6a541b78006058c69d82750352326410980d106e20f8c65b86bc82c7058c00181a9193233a4138828d1a7a06dc0fb8735062507de04080d1035232640278744836f0a443c48d4e82c7016c05281631a8e3ffc6a28d4302c6351c02d8d4d000606a464c80a5017e0fe46a7856f04f209220b1c05b014a02fc6a68d4300060a7c0db8d4e800734fc0018d4c811b0a1c83a406186e232a2001c1a91932007c05280030ada07dc0468d3b02c63d0c0308d390066350c2b783771a9e01b41fe83ff0d8635146a58fd3239235042328cd519690236882800383523264001805b1a76085c02c8d350352110464c40038352326400f8bd30006085c10e8d3b1a72350486581b905a60a72001c003011a16240468003014a46241ef8d43210e086c6a383f51dd635140d48c9901060ddc06586ba8437007c5e980d3043634e486581b90ce631ba046c1a91932023469d81631e8634e4030821b1a8508ce7ca8204843706a464c837700660f7c00f80a5179601b46a286c307f63f4c6a583670f02335c65a408d8006353c0d48c99050602346a183f103f30ddc35e406183520232001c1a919320294030828b1a8e02fc06983df07fa350c6a291710106406c00181f7179600cc69c8f43185e34ea0fbc1a91932085c10e8d3b1e8634e2001c0a500c2351c0d48c9907fa35146a191710eaa1b3480d808307fe352c1ef837d01a630bc69d85830006393c40d806a800706a464c801f17a6000c0198d39219606e463782c505ae476a0d4c1f903520e7c69f41a983ee07e41198d4f00ae02940d4829104fd07e611e82331a9e353402b801f17a602bc06e8d3f04f634ec2c181f9043634e46a088af03720a761668c6e83f3037c6a3829d03f234d214ec23d01be351c06e8d3f0182)) (q (ReplayFast.packedGroup 6 0x564339856d058a003401e81b900ae2f2c650833d0552419463780e51b1a034c6e7813f04623d7c5e14bcb86d63e6c1c582d9000a47dc79a81591146092a5e1c43b1d663bdc1f086b088770f8c718424b9e6a19cc01e81b900ae0aa4077906504d61e6c68185f51e360d5a0acc673001a0e2c01e88011baa16140da86a70bea191c2a88158800b034c02881b923f6432c1018831015e09c4148856d1c3e14ec77f8ebd1e220f8c040831b22123fbc80d8245049638c40028db285b300341c58f9b037237d47858efb027e039c23082d923f6432c1018eb71da609c4148808101a231c41f88f0c85b33e6c1b58efb07163c2c230800d1bea487c37b875523923c1401e82c50aee3d3407780af1b5e3cd45e18673048a359482e843a801b0e2c7cd82d9023e37745e5800d1e163bec23080f31ca203dc01e8f4d01de02bc6d78f3502f63ecc08788c09797051c87e400d9bba0b648fc838b06d600340aec53b1dfd003607282c502461bdc3aa80d301ee03cc15881b907c62f2c2b6836706c611840068c9102ba340c788857704f23b5a5e5cf471c822f2a6eec1b900ae474c03891f9007a37747a64e3186ce38142308f0882bb0f8c0ae8ff301d6395270fce1f1d9d37760dc8057015e38c46ee42d9a3f2015c723875701e20b5c16c80b1244e04d2723c2b91c3538c63398f349c3f3b4c0ae8ed69bbb0adc6374dd5900219cc2c2854f037200f40da82010aee03bc121826a9b9f37e46fa8de91bb609dc0ae4dc385a247e26dec35d1a0136e68d08d30829317a42ab82370b9d04960a48e6b0249369632790b29b2f016c0158205040610dc6344d8d87fa467481e84371a0536161fe91ba9af310dc08149cf939e25e42c88974939f16542cf89ce9adf00fc1ab4d659d6e36bc1258ed28f3b03a40be879c9ac7358c0c540698062032c0a580689ac7414c6244d53810209cc80f493588ae24b424b89349a9f020403e8d889a9b1414718810a96c324b44aa84ab16c12e060cb83fb1f32009c8c94a858c7e19242c34a7194e22e042f08a8494e3177c2ee8a709a970ff481e4d498b26150408541cb846e155c0e5416f82e605bc08084869a8f065c0b84d45955217745504d43893e229a3a5c59d0bba1d2a65dc6590b3219f2360c59d0d8232ea6a0c3fd076132be0a38cae9a7f08147a3828904cd34f611a85d09a7704c40814d399a72167c2d18b129a73422c5034d378c262f0269ac1db1fe934861c788649a2f325424146ad8d5a345618383111311344e0618fa299ff040c3744997934a0c1c4cb4cfd976a3dc40b649a589fe2692674c2b11fe9339e59785f9166133860d28b4699af172c3264cd5850209f473d48bd917a26860d289a0841716d41058291238d33361c39058998f18fc322864b23211c1638284f088d310842928468998314447ba48258a162092458c5dd11610a0e25682828f030fbc3c0415d81a60572367c1470d9d32ee27f8f72996f19847914cb5874e354a463c659118d0336066921a9967178c70f4a39804a28e264bc213192d21361f4884c995317d47bc4ca384c23e12650c03d036932660619202992705e46dc4c7580b6472a5ecc5ed17b12fce2858bf298cf178c9114c6380fa3592624c1951f59310606d923c986b3f448cb4c2f8bc646d2613c5ef112519a633491608fcf0ffc3f34c058bba29ba5ffc66b0b0d28e600c8a38943f1a4c77447d98bc61f6227cc4f9143d0abe157909097b31acc7664a258b3a2892145c4e705152f4e0238f869797081c10282c504e23fca5e4c24b24292f1e063900301112efe20785eb0c1a3a62088c11702221ba25dbcbb7033e06944d74bb79bba249a3a5c64f0d722fb43a5863120192e3e510859f171d2e9e2f78ba2971719ac6b79063216a0a444574b898cb6127c27f91ab0cfd2aee3298bfe92f73f3c33d44d3883e3e9c269810521d122c62828c28915719c4213847c912f193c65d48258e7e2fca411c693085244da40fc5d70bbe296240dcc05075a02fc3acc5290eb120462a78553048520360f091288f9f178492047cd87561ebc21b804902391ede024924c8f63120c07891508f4714847b647899c0e0514675477f85ce2b0a3bbc64b085610b479d844b05811db61548c348ed304ac32391ea8ecb12542d74763833214ca3a9c48b036d1d0e28981928e730c5c373473388ea333a392c2a90c991c7e280908e8e370f8c5df46198c3a186238bc14b1b19199615882af1fe915fe3328f410afd1c36386897d05ee25ea386c2fd05f22642385c3fb22291c1e3298c408e0b05b40b9819709d51bd600d802502391bc608a810f0dd11bb602487ca8dcb03dc6de46db855240e236cc0411c95027e020809e8daf1edc34446d5886e10d479d46bda35e343c32646bba21a2a92316c5e71dbd17ee014823b04820a3c12e45a7893e2fb223cc5570255117e012801903c9113e01e8076865b0cb41db44418a2244721dcc5e32446417423f439f8d2231221cec60b0f9d0df68d782c086e7077c1b4c11505810d9615482bb1822077c098802a863b0b340ff9227207e31ba18acead05ea391a167c2a90a8e30d487242a1959a0bec4d4429f85fe0bdc4cd429d895a0a72123c49f2475007e00f8d971aee091c6c8429d892e12845c4428d8506252c24589548517065c80b4283893e324a13fc937093e) (q (ReplayFast.packedGroup 6 0xaa333c64d062f013418b41b7821636dc0db4659926a2d82127c5e71ef106b624a87908113178c3154037806e093c0d68089218a1d9a2dbc04d022a46c22d2c1ff2295160e07881368a5b298409b44e3883a2aea269c1e10be63f32246c11917de192c22a443b8426383221ac4ff0a3a134a209c6591b49103632b85091b490f3e15c8cbe85c316543f140578a2e1aa2026c05700990866172864b0905013602683070fe902de1f1836080b7026c2fa826e80b317742a08f5880af0694026c219039a20a402c887f00b621942c48607110602dc32b804d00ae00b4246861f11460e3c43d848922750866026805b00ae041c414405980b2013402d82db109202dc6358828816f221c359804d238a1a22059c21919e101361e7886500b20b84443804d10e602cc28c851d10ee10bc20940b390ca0b844438657079e10ec0268873081a122433f87bf0ee212c443784ff00b60164059847310a20c4480e8848816721bc3fc8cf3020a1112026c865016e02cc22b8533171221bc08c804d0a020cec434404d8eca1f1c39784950a421fac14281770fd2013421a83f301a61d14679903a85c344948e182e08877219420888690a02100c32b843510de127c3c885190a4221cc1c38c84886b195c43284350f22146429088730962321221ac4ad0ff1104e60982e8881b015c69043cf902e067c3fc43bd8a062fb21b3c367077a2e5c2d08b68877b166c2ca8b6686cf2854513859314510cae324863f0c8a192c2c590f7210d0b660258bb0853b17342e9828f24190a362ce85a313ed09f6206915c84f7081c139c54d037215aa131d18f188616da001c17b02f2000a130c17b1b81092e1aa83510be242d2002c005089d08c603e80831ad505f603f900882bb138c1fd8c9482b319d424190590c86192c0864135810201f40418d8a821b29ec74040fd853a0a3206ac6932469014e21b843500550146195810c801b191c67f4005807a015c7cd857723f23d340578f350ce60aa4832813502b200f47a680af1e6a003406a800523f219cc02b82a90aee419409a80b1015a03bc1c58f9b02ba05f4028805301fa469c68140fd82ba200407e81b5058e098c41a852c80a300f47a680af1e6a00348fc867300ae06e42bb906501de0e2c209805101f9014e07286291a06040429d81431c02356c71280531c5905f602b803d1e9a02bc79a91f903720aa42bb90651f363c6c681862882b303d42c08628800b015c01e81b91e9a02bc0588f3523f219cc15492270f3600140ac86470b0a181c12141599022239a028d05d048500168fc803d1e9a02bc79a867300ae0aa40589227026a047c06080ef0aee0e2c07e85811a0603d408080d5082600141f183e11c92367c7648c7b1d5d00168fc803d1e9a02c491380af1e6a19cc0028057055204d41c5857701de047c07e858101ea0b7c0be81e105ce340c08084130ab6318c06a842d01ca0574028856d01820b141b58159049608c413b901f053a406c6f792051d61092e0c5811f00a2030413e8cdb20861d1c18485a5092a1d94280864f1bde050c3df83bd0e1a1b82118c13f1bad05f601e843a82b3015c01e838b0aee47e40778f4d015e3cd408f80b1244e03f416281230dde40d406086b10ce6340c09a80f7020203546318ff304ee1ffc71c8ea502fa375a07ec673210e20042c282df026a06d432382b91f6e115413585f5058d035607e838b1f360dac01e80570aee47e47a680ef058a02c4060818b02b2003406a8231027e3e047fd870f034e0574460824b06363b42125c46106363b2a0aec6731f66416418e827a81ab37fc7148e111ab2053418d80d482b303bc0c591f9058a3e6c0dc803d00ae3724001817b02b236fc6e18dde82b337946f9811f01d611840a391ed118237b47d984331f7903f67cd803d00ae47e42bb8f4d015e02c479a92270ce618a42c082a90c9a040409a400d8372370c0ac40059f36001400680fd1c5505667c682bd040620c4148908681fb3e6c6e18eec81ab05e407480c5006a3efa006c005001a0e2c01e81b900ae15dc0ac919d0522160c45780d5036a0914125826105523d348328f8d18de340c0608dc3020237147178e031abe00d40a6879c81ab056414888af037246742c0856d0b0615dc16c836b001a00141b383e3007a015c199833d01fa408c6748ff522f2365c0ae8e1d1b8a389c7098e031c0a03543a6903502fa357c130803882fb00d40be8c7c81fb0ccc0ac8291115e06e48ce85810aee0b640028367007a015c7fa827301fa01c44734273a33a15b41f1805506d6389c7098e0f0106381406a82730d7d056601e81b902b215dc16c836b001a00141b38831079e421c15e43cf906215b40dc820304e20f8c02a8dc31c4e020c67c8e0485b306e401e832508260b648fd8203106202f436781b50cce0ecc1e883cf04d51b3e19286ce85b306e401e815982b20b62367c33d238e0eca209c325007a015c0dc8fbd1f36467414885830b0222bc8b288e7234a10dc6c68413067a417421dc24b03690d9e7118dc31dc10b668fa820482bb0ccc7fa810111cd0016006838b1f360dac01e805705b200141628bc320463d1c2b681590b021b3c11886f70eaa05742b683e308761e041b383250b9211844738c511e1d1b3e6fc8de907c61b3c2309006978715dc8fb8f3506d63e6c1c582d9000a) (ReplayFast.packedGroup 6 0xcb42c2419b8c1a1002047cb871fa1015e1468673011e015c05e80b1081e18348638cf307f6412431490830b0a421c0f4855106ca189424486a5017a02c40f48963081e137c7ad82c707ba02ac855864280af023c28c86730cf2015c07e819b0c9246b42c2419b8cf2015c25e843f03fe023c146867303360d942958deb01a9066e33c805701fa10fc0ff8201011e146414686730822105c05f852b032e0b1c8d685850336153c374831d054d066e67c8c850b09015e154828d087e07fc047867300ae066c2c28607143e14c4237913f09be489c086446f8ce616140ff91651b6e04342378dea83370a3402b843f06ca12242c08629011e066c2a7864103fe1d8c0cb913f09be003408286e50c2d1d8e2a786790b0218a41b28489232a1fe429892310dd2079489886438582041430bc99717fa1efc3b88445171e20247d58aee80af0a3421f81ff0402023c3398411082e02fc0998529032e0ee41da80710c8604342c2861b0c2e015c3728dc30086062a321c28d0822023c201851920b2122486d86570f2110fe047843f055219cc3b182e4887f0a342c480b51056183c3f380bf082e48e40cdc13108ea37ac374408f851a19cc33c808f097a066c207860d19e60d942c2419b8cf2023c25e828d0ce6066c154843f03fe0d94321838f1bd600147a680d501ba489c6db879b1ea244a226fc01b063910fe33c808f087e0a3425e819b0552137c05a473b9b1a0c1c57c859f13e5137e3238551071e37ac0778d6f1e9a17b406e862f0d4a0f7439d8ccf247110fe33983d90552066c04786790b0e18a491c84398aa60aa421c913f025a0c743744439826e1fe4078845f22510d962c0838f1bd63d94314419b8ce60ee4154828d082219e404784bd01fa19cc1b2843f03fe190c30f82c7033610e41938d5b005510e632682bd20da15d20cdc28d011e104420b843f06ca080405f8643058e185c30d82a90ce60b4421c86930c9a066c34984df0d5110e61da80710c9a0c9c21c46438ce6161221fc365016910c67a8906886cb0aa414684110aa615441b282c7057a16dc64d4365851a104420b85511c2a154c32382a906ca08042c082d1017e0b1c374831d054e33e427582a719f2066c33c843102e6328483e44318aa2154c2db8165032644a402186e886cb023c1468411082e154470a82a90b12183c30d8617247202fc3208647199e04b427986e90d52434c28b431d83be0b0411ec041184d023e1468673011e103c7b1860d19e618a42a985511ab20d944b1408f99f619cc6cb81ff1b7e08f42c08dc10c8604346ad828d1b2e19cc6df823d0b0207fc10086071b82190c0868a1f067e36542388431083612245748cfb063a370c0b9819b017e023c327843f1815370e37282c0887f1dc486d8a6d0dc20b0408285b7087e202218ec67306392fe617c8bf89b83489c531423d8ce636fc67d90bf1bfa3564168823d158536fe32582d7090d36de8b28d029b2b3b642428643026604346ca80be9b2f33ec33c80b524621ba21b2c2d106c9365620b8dea9b1b280c2cf8b36849b34841264d6b8c8e154422a8c95823632526b2c5331a73065c2784b618c8e14ac2998199032e2d848f04bb1933214944cd428d9a720c1c1468bb09abf0bfc3864d5b9e4e326a047c5ef011e077c13649c5a48e462c4e24d598c8e121a69ac5811f6604cc16b8a1f20e53486024845499ff195c27b851d0f2133e635386a50c4d1f9e29487e699e718342c44ce9834a253a650c0f302e53256089802a990b153c8f046f1822a1bc42d280d48dcb0aa408a86f10dca31f60ff80b498f705a46bc42af8d2610a4157834306760cc401588810a9e28e25b7c50109fe2dba638c6e901a91b6e02986da98df03c40a14c518a4212543f54c1390921932372c6e520bd1bae21886ea97f703cc08e48a789f205e44534bf1860240125e9c6911889264e0d089929797026c28a818e942b1a4c7bb4743942a1152309d1fb0b1110ae215809b0e8518463088613017d2f0e79f8240976306944834ba183a215ea5cbc5031b492dd602587e896cb16645b24b69884e1baa5b3c7e908a92d86081834900552aee18d8d0494f7006c11d442b8a2611542158353008a064a530c1d90fd128a6667818c942b046450a4a2781ce480250ac64b2259284e37a82c0809b01345d04159809a056213ec04d04f9035602680d480a70134029400d809a0032086c04d021924c60268bd2911f013444748e7809a34d23bbc04d0eed044602681109037013440d4739809a1ce2332c04d0cc90b3e02682ce86fb01341be46d5809a1b5218ec04d06390d9602683648dcb013437246e9809a1ba2375c04d0dd51bc602686f08d7b013435e46db809a1b6a1cec04d0739222e0268ffe910f01346374883809a474a440c04d11cd21fe0268bfa90f701348d94877809a3ef2439c04d1b2921be026888a84b7013412d476d809a1db2434c04d22e9219602691ae90a301345ba4849809a4692205c04d081520a60268880902f013481c424d809a09323ffc04d1fe91fe60268bf085e3013417847f5809a3cea05fc04d017d00ae026802a8fd3013478d479d809a3c723c0c5e116b51d1e0d289308c6730b431990ce8def129c35846ef8722319a345c68b222243ea367c5f5013609b235fc59f0b22284a358c8b11f751a26026805323b2)))) (q (q (ReplayFast.packedGroup 6 0x14c27542cd8a960b3210bc205051209a20b2c547069a0c720b1c6e1248e176c8f240a3999a18a203bcb1b0bc2293a006c00d00ee0d044558679001a01dc19e85eb11aa05943488549103a1db40ee83330ffe12f405185b70a5a085c8988d6302c514b60f0922922623cf457e40a38cf2003403b88ab02ca207434885490eda12f40ee87ff03c2078c46a833d014614b40d988f90b3226b2296c52d001a059440e867900ee22ac2a486910eda12f446a881d071e15dc31485f70cae19fc3de8f210cf2269c61a452d8a5a003403b88ab0cf2059440e86910a921db425e865711aa0cf45128389197e19fc3df877111f216644a390af12a114b60068165103a22ac2f5854903ba09d415c82da84eb3d1c13a41659156003403b867911aa0cf436c81e303c207743ff802702ca12f43eb85b704b616ac66782d5031a04b435085670a5916ae2f587ff004e28e42d58163042f03bc1c741638016058c10b45ab8bd61ffc0138a39082e48a47a682178a56002c65f89cf129a3a746d88d2d1c5a031410b85aa8367333c6374165801a01dc36c81dd0ffe009c455833d0cca19d4219813105be0ae408187d7147205940d9840f0a6233ea3ebc00d115601dc36c81e111aa0cf451286430c9e23e45fe90790b321efc3eb88bd16461f3c52b46d9801a17ac03b834510f60ccc19e8ab11156289c1be8c270db2260a513c00d00ee22ac51386570bd60d1443d833d11aa289432190cf14ea474448f4a27801a01dc45589cd156204c42f5856b199a18ec33281b28c13182481e4a258fce13fc2808599142d28463b886e1088a29d20d9ca11036618a2508d19d05c9273e102919d2131273655887fe91ab091c2cc849f095a23520d9c1b305c90a96152862893072c5c5e848ab8cf2003403b833d0cca0d0433990e50a8e2efc1a289bd03ba035486d88ab097a03f42ba8c69083620042fb89828b0f19cc30782010b0d26f6002906283e32ff483c87bf03e229d24c1cbfd0fd61efc0f88b8691b319d480948bd834226b23ebc9830bc226f203bc00d00ee19e401188d9139a1f5c0ce88bc939b168c47c4999988218a23ebc7d713f9066e33a8427033510c63248430928b03c416049338e4223e246cc8d90b32168c49948d991a6165c46d44318c760b7a16bc7f50a961db2166c54d19290406144921680ef19e4006867321ca151c02588d9098224b403b83390b1607fc0028575063901de46c8679001a17ac01190e5020224b4260804b0a8e19cc16288a1181e3d9c03b811d0aea418c4008c690bee0b3416b8edd1dca34346f08e170fd60ddc513410191b219e400690e50096151c3398023068e0cdc25c8ca70b1621240ff800501aa00ac2ba852b01ea31a470e8101086237dc72988f902f2168c45e48d9801a19cc2a3815721ca22ae91385470ed921a61e98c2090570bf417f8980904b295417c8ace8fcf13fc2808b708ec7295c17c8ad08ebf127c4a24759866221a239dc5dd237d003600685638e66158c39d859919c11cee0d28a068e6716442cf870d91b6069450446e58dca16442cf84ad11b51b9625685628d7f2d1c2cc8a068c871c346af82fb060228da30bc6790b22167c4e781a11411158e46c859912b90f7e3f783fb04410d962178758865b091c2cc8591095a236214aca250d7e28945b28a10851b47fc3f742218852142c0f3c70501e613c20abc60d0b0904d6056910a80af178c3038624801b015c00681350552046c08986e90ce610042958dcb1ec6489a09ac00d0552015c14681350ce6055c1c3834318561ba482d852a82af10042958427096237f469a80b4826b00341548057051a19cc09a84010a56109c258819a826b015c146833b00ae0a343238641001a0aa41a18817026a14ac258905a826b0aa432080570c8e0a34006854f0aa243bc2a9853f0a320dac339856d0cf2142c2788c2b055e30345b087330912412c32b80bd01620f7c3068cf3245a46445e8862903ce04d48948295039a19fc3df8799065a1f1c39787bd1e421f143918fd10ac60a1429e80d311f22edc1108157061216cc1df8d88835b04a4530419b8c9a1a8422a400d80ae0a3419d867300ae0aa4006840106ca06b41dc819b076a01c42c0c4470c99003602b828d06ca12c432b84890cf214fc2a785530aa232540068bf3055e0e4419d9129039a158e33f87bf0f320cb43d3891f11f22edc2cf85630ebe16f418c82ed159d158e71985d908df068421fc19f123510e617f8998865b1a542b19050801b015c2a98551192a19041468365096206b41548679065a08042c08629057a44a416890ab068600340f28155089a17bc354800b123e2f9c47c859f139a2cfc0ce8956865b153c15486730cf233cc1728439065a18a21b2c673077219cc02b82a9035a0a34455836508020cec0cd83b500e219341a18c7d0fd10d961548057051a19cc33c854f0aa60d946b58cf305ca1a9c35284390c5d100634984290c990cb62fb8c510e7506b602b828d081e10440d68607104a0ed4038860f03d20cb463e80570ce60aa4146840f082206b43038825076a01c430781e9065a19341a187e8865b0aa433986470b020b940968343102d06b61468387051a19cc02b858903fe100c45586570b0a0cb46b584f5123e14840d6432d8c8e04440f6431d8fd222020f4c40f082e02fa0cdc60d0336) (ReplayFast.packedGroup 6 0x55c1de880d045626246078a2d0bb63562115c80d077a19e41748157045627444f185db146217646b78a2e93c7055c4f18b6513ba2c146b78a9c93c7055c16c89c305fa2d8451b8b0493a319e44e882fd0bb62c144f1825b004600a401387fe93c70b6427f89e2845720341de867905d2277c516815716c22aa412d802904822a2c1158eac96c3176c7d7480d999620341de819d16c1332e1de880d033e2622560c1c1153920360d283bd0cf20ba40ab868119a21efc554877116ca203412d8aa3020a0cdc560844496cb0ce412d4831a05240440c943bd8616055c33c82e91ab620c411e865d0d5a067c64d88e50bb60ef211ec1e1101a0aec5b2823c926f0ce443248319ab619e4011867905d2356c51c84d31ad6256c0ee81571de23ab425e893710623a341858cca9adf0cdc12d4ccb9cbe07bc66589ec9ad717ac33c82e91f991f461a08022847b44a4509823d0fa1358e43b80aa85b345fc08c82d89ab7356c54f4d5f833e1ab26adc1570cba49126acc503160923c60d288f096e714045b94d3585ee0bf451d4d0d949a0be4563487b8be615ac324887a9a1737e40a58d2e90f73da443d4bf38bb64902523c775148d2d865f989888d6317b45b04367893e1ac214ac29506cd11a633084689793030c5e4471b81961c6a414c337105116962a985a4891b144c2464cb58a1a32d2118c07f04612fde27f8bf68d73194435c4cf9809e3f923e6c50d0f99086e284821a8b4f13fc2d340a7807e029a40dc42f1035337e0688cde8f5f14343d74669a32619a2602c5051809096e12d8a2a99572edc2eb89ab9356068465549ab935606944624bf3834a22da403c0490fa110e6403843917e533ce17e82f711c533866708a4f05f22b22670c2fd05ee28f2650c1a51221302e60582ff05ee22e264dc8bb06022392607c989060228b2605c8bb05f624125f9c807159528fe8578a3e94b32fcc52c82f915a52fce17e82f7148d2efe2f8856a92ff25fc4d18301149925fe17e82ff12fd26be5df8ac705f6268a4cec99d15a60bec4d7499d85fe0bdc4ce4bbf85fe0bdc4ca43df84420ecc05d8c4b07bd2db607e8ef096d701241ab428d81760a32572c64d0f36112c8804ab7953e177c4e14ab589823bc2543c7b117dd29160a08e2e8e1701c4385848694670cd45194a3789fe2ada519c34910c9272e27b8aec938f055c44b49bf82ae2c12372c5130dc9269627f8501142d24de60790e721d9126e49b849b16d523f624f84ad11f9263627e8b6c9307260c4e38505137d260e283850916e5235610a88f890573254894415782ae003433c84d319351d8e3b182fd05ee2912412c9831049080e27f8b2c82af055c10185eb001a235433c85631ed2269443d456385560ab43ff415782ae158a372c1191819185e4158ae51355080e101815711aa185c1a086e48d7f1afc2c8859f1411185e10188d50682055c30b86bf10560034185898d146526ce51b896b05fa25924bbc96d0bb225da101c00d1366190c46a8203067a39c40ab800d20f20e1418591810b322a1c55a42038c86003432b820313951d7e256875e8e87312c15e467182321d0a277c5130ce1055e00684ef02ae23545cac67916ab0ba451cc119057a1ec61a1833110c919c633884b1084e1ec460644ef9936439446a833302ae0cf427790db14721fd202fc05f11ed2b062828aa0953b140427f8ab294c30d9421790c1214d290e17c88e494570aec161811510c9289e2db82c08fd716dc43282bc89df00344d987eb02ae2354006867909de43944d2c33314c113be53684ef0cba433c4d28ca1153a0be460549e997122b2a4eec9dd05fa0bdc51549dd95160be451649cba19e28cc5a449a585fa0bdc52147eb91aa0cf464d44ef97e6277417c89e883e323f428388b682af055c46a84ef06820cec0f844ef82ae2354277833d1ce113be0ab8203934a0c2c27f8b5483e341442cf81638a02140c4b641578c86326c006815711aa0cf41a081f11936080c006815711aa2efc19e8333076643941a085eb144e14cc3528baf09de26cc0b14203801a055c46a90e503ba0cf41a080b9040616240f8c5f7001a26cc00690790fd60e14290910c82c7193c83c81f117fa29d420f841d0f7e2e540b189ca94670c2c83c8a31958228c42eb8a329583176c2ef8ac0999b0c445634b49903e3cc45a44ccb8456275264dc00d19364602650c9ed0b3e2b3a64dc59f153d3216307858893d327a45f98b550bb631ba521c9d30b3e290a509c2ab14251e7687a879c93bb00344ee859f152d31be24f9078981f19c4831498d801a140c4c64c0b8b3e27525f9c00d1462167c4e84b55801a44cc55b49e9801a2b042cf89e889a70ba42694a878bc217645434ae98a26046419c848d08aa10b43fa4a65844230aa52ecae914ba17645324ae98bb617845aa48d595d223525c7c5f50fa52d9619c82ab19292666132899896c3144486a4b17a36e342c1bb8eda95d3168c0069180951b2a345544ae586022952558c50115c92986174825a82af43940ee85470ce20cac0ab92270c9a10cc4434a3786020bfc4ea4a278c4e432c2c44a2580a605ac5ea498385ee0bf452149478b3a101246ac00d080922ae0788cca8b03159c2c042179e8e085a3ebc0f502391b6604a83dc8b57010c0238192870b0e148f285d914b1059619c81648a5b)) (q (ReplayFast.packedGroup 6 0x295c4728383149513ee5918b1d161a0e0c48d44f189e213ea523cae522510e0e1ae8382838719e40e14829894600823baca470eea20a269ac81d02ad070e0e184ce985f041c7b28e64838735ac8a482ab0c9218fc02f8c2f1a6a11fc8fd81c2865b3694196907883cf13d40f34d35899e2a7c4e190a308cd199e3488666916f06340c980431a69091e0ab88b7048e2c12505c9d50bb6282a4bdc79b1749237632d897a882723a446e42478826091a4bec6a523c123b60cf897c816712f41538793016515de47690c8816703f405988f881df03bc2bb826a8cc71e6c3314ded9a0646725d2c1bf17492d8e2878b629bd707640ef82b301a937a608c8343066237961be802a94d3140427f8a68970b12b478340918bde02425b2cb85140d21464288b6515d20acc2c04b8593fe0d9c5004b6b9cda2e12331cb6b0cc60b022afc1d10abd37862a389370801201e1748806901b12b44064ddf82520aec0ec85709bbb12b424a890c9baf0c2c59f4dd583ba1ffa13dc5e504f523b625688ec841b3a7c73b8a67041a422476b4dc181c21062460c45f11812dee53a85e10bb600845bd49b182362da247dc1931b820632374c8fb13620bec56a44498dd211224aec8c512ba36f44a74bed8582145464d80990325079e0f383b321de02ec62584ec933f15541a94983981a47f247dc2ff05ee267a401c64f17da19ec4c188030f7e1f0447d4dcf8672325214ec5490bca096c15d8325064e18fc14e4dcb866a32525b6c4bd16d937161ce85ce89e30c1c27845fb862e17ec0154dc38226046c3cd802a8443088464a4cc39986261a6e0c0451a6936fe27f8ac89b6f140c45a481b8c0e153c6fe40938a2a0eac049881a9b6306944ae4d97834a36326cac59316b13636494819f136136262828fc899ef114454b4cc3804a1c12465ccf711952d665f88b59198530b60308139197d29266168a489adf05ac08142bf910e0afa54bca9715c1356e23384cf00c22a7c55b87e30cae12bc8404d5982d613b249bc34d126d2f5e4ca819d12112a3e5478ac786220c2c5634a8f951e0c1c550428da15247bc1468bd69a6b064c05080ad02e930b617c82fd15a9252649482f7122d1f9e3f385f91291292652482f714b51bfe34990708dbb1b7461686ff201533b62aa85fb8bf633b2686cd351a1934962e482408d771aec188910d159531de2a0856096e7490c13449878bce261c5b985cc979b177c5e64ac189da13cc3538ac11e5a31da67bc1a112511e8634887a0993721942fd8cf68abf19442af4927924e326a68fc51d124130be2f18c2f0b990ebe45e892484430ebc1104cf78c9233b44324cef894e126a676c3a9130d2df65be84ec97770eb45dd4a2b889e4044160426784ce09bc2f491908fd728ac0ec81df0fd5339619c87f4948b37e45228d2e8b673c242d98ebc9997306c0f086491ef5327e88082c0981f13346924bf1829605146e24a778d22153c31b46eb8bc618ba31bc6370dd600aa1bfc6910a9e372a00fc01f06fe327a252d15314ee12944794b75804e0d525b0cb61069e1ed408c848d16ea11525b0c5130a2a0d3a5acc13f19a5184e303861308fd2b4e660835293370c0444b41fb83f62d623bbc50917e119662498ef08ae71ddc63445258a4a33aa249c4930cb115c6432899a892724b4249456f8ade15c42b98ee28adf3a0c2b78e8e93b72b4c676856f19ed27664ed8c5113b123063f98b608a4b3a0c1b88e868287050c77e88c10a4a230a5b9c28f04752d8618b85ce96bf34bc0a28e2e816702cc84d8ce50426399a059ce7f0166397258bc0490fad2b86024835495b70f4c5ce43c987922b6a1b7cced06de33ba569c5711a3d2b061e48e14953b38641648e8a8b6716cc7884a97804e007408e4a3b91060c940ee8354946b012402582c28f3b191c31e879c89572c5c51a44938956124c4aa4a359a223bb41b88ee0936f19242a885531337325415e498d85760af40238f4a900f078440382c291fb21fc424901891f71a6447e898d136d13ee47d850909f6266a47dcae309fa2652278c8fb163e13f44d141f1885207c419284f0946332d44244a2f80b61b3c143919093c71a5474a8f6b07222d7a470c4ad11c127460e68560938b2a4454b8367151d252627f8b728d7319f43e086b892071e643b8855d0c6a110a3a1cbb50e8523f62ec89c491f7142427d89a8916f127c67040918ff2024405f48298bb228ea338c50115c10df60ec837c881b0cdc3fa8828847b026c5fb41f1885228d43f7405f80be07c4338823d093e252211ec05f03e2122433c823d176d017e0f8805f11fa017c33888f703e2055c4e8834711f6176448188b705fe10324e8c05f0ce2055c4808657190d017e185867100bd23a62ed85d911d123b624a88ec924f0bfc17e88b49207122433c823c91c3127c48e480d892a2302338c4ad03e108f6289867083e307c411e8aad077b0694481423d83e208f44938303122908f60d2823c85b32d9416c423d83e208ae1888ad283e3055c32783bd045623dc46686810f7e08f447082fd0bb62d845828901101a22dc0f89247068e23ea11ec157077a08ac47b867905d2203445b82ff13a208f448049d1916e175c6ac480d877a08ac33c8157101a334448087d115822c142ec81c111f520361de822b11ee0bdc47a422b901a08ac0ce86ac901b) (q (ReplayFast.packedGroup 6 0x67c4d0436f8b360eba108c06716b20dbc2cd8211117a397c66e40038ffa000c1b88d009363013c02a8d06935f0ac47b8499d8fd20e2c22a49919d060fbc745498b800a0b72001c0031f023722086c8490056043462c873385621cca4c2c50d07561c122e3cf2f0b8e34948e044818d2612024bcc5490c5909d60dc827492e319bc1a684470672304a4b3c1131361237e46f819f12f1254e2f1839d0c491cee328873a929708dc015493b89fe288a1ecc67308fe305c1ec40e3812a038a497c4ff14011b7632886dc8127179c04948bf9296067c4e441e783ce22fc0b68019133d23ce479819f13090166328850500b124ae3dd8352920713fc599424f8a12093a45fc50b117d23f679f8b7291b3301c316812b23d604d40cb804c917f10a45be4877895213dc49d833b125d1b6627f86d88eeb1a443ba46db8d261b6a3dcc2370d111cce2198d3a822f025c08b40518d22014463342eb85d61ee230ac0b901761852161c64b02190a4e2d6829300be1a4433c82c3249e186c12e887a858716b4149805f0cf202ac1d4887a852719e402f8293082210142ce861310ed0a4e161805f0b5a1454399854f08fe181c314862d227e0a1c86c8293031d0b0e33c85ad00be427c3df87990ab60ba416181cd00961fcc23f8467156e314a43dc2e90fd50b0e8a482c3022a326a43bc55b1ab5200e323831702d247aa36cc4f716551a2628790c10d110f3e1e78d28854310bc150427f8cf212b413f455f8bbe157a308c1a10d5916f61888ad08b5b1ab40cf80608a130eac28685e7085e0e947cb8c07032e14241ee8095017e0e7469e45098bce186c69e827c8817153c2f3850d067e0eac65a8d37001204ac11b802b0b5a184420586d888df140c44b44399cc212bc7fc43df88520a863168c070bee45ca14fcb21034226ea114c3910452174a110c0b3135611bc4d7846f0a120aa4160887702360a844018643181610e478f87bf0f7a1e143d38f21044226742f7809f16e600a411483df17be0e5c14f422185ee0bfc21c864302363ff434c85e9062e2dcc11b8221053e2ec485b84af1e290a86237850905520b0443b811b10061a5c0068643181610e48af87bf0f0a1e9c43d899d0a8617bc04f8b73005208a41ef85bd072e0a8243dc643023617a45b982370442067c4c889a905de4332401c8770a1211bc43d800d1005027e04f889290f70aa4160811b1ffa1a4418b901890ef11bc284800d18161bdc4044803981626742568cd088df21dc401846e90ef200c4d18807834a22fa401c5010a1217743f3c00d112d1dd62a788808a1314243ba82ff0d591dd6284877505f634523bac5091322067c60545098eea14243f3830317ad1f9e0d0898a8eeb14243a5cccd1541142628085090bba167c44b45098a1227844ff830313dd14262ee85090b22017c059874b034225d440d8b5b12e11d2e02f86bf10362d6c50145098dea14244b3831112d11bd62ee88968d73193c35c86311f411b06254874a8c13041448141f18a1607c21bec01b06f916b600c8a248b1b078443d457398b233f22a5c49f0d81029e19880a68a8b12542568952870317746a4850109521c7c203914d0a3a14841e08f33070114b6254871e89f7313c5e68bc48947128c2c644f190ee14b226fc6750262475a257c5f72379027e020809e893715242f285d30c12471a240c42711b20d3419c88fc83cf10a428581e70801045e2898117032510c62998add07fe18aa1a5c4310ad50a7624d8cef091e24e2134c23504d1037606e826e83cf2ed45be41c38d7610141ae84668167058c33c81c3055202cc49b8806838702cc1608679053a0d1c19e834b09be017c08e80f703ce02cc160834b09be0a741a3811d1426309c872833d1a6a427c3df877101ee017c082867907a21ebc7f0902b11b211145c381c286970a7419e834701660b0408290e50be619e469a86910a920d2c7f09149142624ac80887cd042e0434340902b0a561efc3b88445170e39d474e8d2d041e23e214ec0b3058217cc40e84df03b6309c04fcb73013e091e057824283cf122446c8ca682c72d74324854b0a9a289a059c0b30cf2058c15482c1021e27340114163816619e48a4805f05d2191414e40b3a1ca02cc0b186791a6a0d1419e81e7091220745ae80fd194a047407884810a321f7c3f388e1048e0e0e183877483cf02cc69a8163067a20745ae86470666190c3278657194a041433d87bf0ee212bc0f38a108387131c34087c50e32195c673830715e62bac56b854515e102ce05981c302c619e41c1834b194a047407b84c311b112be4018b7b14ea008453585d914fd02ce321881d0cf2058c69a84bf194e0e0c1a58ca5020a1bd45fd811d048203dc257850d09da2df409a80b9040a02ca257c6810f7a3c843df87710a5640ac44b8445170e023c75d85ad176d0e0e33c91772251058e0e18341068e0aa433c81630ce6151c6f0838305521a442b94383a15201c45234163903a190c19c8341068e34d40b184890706225c27883df18550e0e52e8775095e23a485e41639a6a20743218339068e19e40b1889709e20f7c894416382c634d440e81c306820d341a382a90eea0e0c27d89779ffa21fa27dca1f2032104e85480708707427c3e28711060e0e0a0b1cd35103a190c1a38163112e282c4bb819d08250e0e27d85e114a2) (ReplayFast.packedGroup 6 0x471c35280bd01620fec0f884ed186610dc47382a6825b0ecc2a48bce81f317ac39f881d064a0fd481e815d049a03e409786730366220c09680f1244a1a9415c89cf05b504b640e804b0d1219bc31e854910e6199420b8341070e0e242f5812d03d20e746e2906718ea0af416a80fd1a3223e40fd8215043d04b60968d6e836720cc39f412f903a012c192854907ea04ba07cc3f50e7e152440e903d064a012c07c812f8daa1af207cc24d082e1cfc2a48341103a0fd481e815d0c7a06e40ee87e50c7a0e1c02583f5207a220c3448c4101f213b435286d103d2082c09787e100c21aec35684910365082e2428ea70cee0ae43ca40f982d603e40f484850da21acc33b41b9a19606e41058883141e11fc3528d5918e909362f5873f103a012c19283f5207a05742a4869111421f54214850b0fde0a6c0dc824d115e25c443984c0853717ac39f83f5207a152445086910a16122c14d91c689331fbc28584290982132a245c48b0bd61cfc3488549103a0fd481e88a1085205743f782510cde012c19288730a163674260824c891717ac39f83f50d22152440e903d114210a40ae87ef04a21f9420c80e101be142c24c8c650cee13c426584510d06122a278c7ef18ca13c422886830f0e00b427944f18fde142c21484cb83ba093210fc21f19e1126639f881d03ba17ac39f86910a9220741fa903d114210a40ae87ef04a219b420c80e101be220c07980f905d200b43c388cf06222332245ca9d005a1e1c46642518c9a06fc07f888282bb207402583f5064a15241288add02ba122c23986bc89170fd481e85eb0a92122c4508c2b0bd6152424588a10d22223414d85490bd6173c6ce8dce891709441fa903d09ce207402583250a921a440ae8519080617ac1c38341082e07a456e839d1b8a08e46128ee710e6220c021848b08f6456a245ce7123ae3a9c08287e1136a3172128c88d0d22094414dc61b1841094605c881d0a9217ac2e781e119150866506830713f5067633a82188153034412880a9033a0a6a226c79b126111260cf89ac8883068452a442d80a2055c006861280a3014402f84158ce602ba1f7c5131856451421688fa815f046405785130ab619e489483ef081f117c41188b687df19e408c805100be44a40e682a903b204a43f491450912412c1cc864d0a7e103a057c0af0c8e19043248349022230641f7440f9e521a021f7c55b0f662fba057c0af07de103c19a834911020a4a207c4110692105403a839887df0d242f683ef015e1c9414943ef8d3a0e647b2862e875318342c740af86920a4c3f481ff0b1501463098051015d0c7663383a9015f153c303869107b2169408b831c811b03f474e8f0f11aa3b52044c40f12a5010e04487f30086011c005808c811302bc04481bb12b61ffc57e8b630a5d02be0dd8c8d0b8e18a2044c08d0d4a022401185ab0fe502360dd823b191a256c30585e30c4d02261f780af0d6606ec046823b12b6182c04443ef815e1acc0dd823b12b602f434885e31e6e1062057c0af19150dbe24a8de68657073489442b58916148427f841d196e42543ee8771027e3e92146c6531e31098e3cc8fca84231efc3de87851e4210e20f3c66d0d19031e0638d5282e71acc7be41099fd23f4c23283ef02121f0a0b6ccbf029a0544657400385d2000c335816d0c8201c4693858b07fa0a44846919282db0ba4001866b02da1a140b982110c8e151c2a881e700960d4c5c787b2842319ac3ce86d682e705cc001832b0581079e25d816c82e70ae415a82e9000619ac0b684bb1ffa046c224416d85d217fc001c0030c8a28ac0e184ca80070ba40b686b3000605cc89081e7174e45020f3c2e902e644840b6834e82e7000c159816d05d205cc341804b0f361f2c220835282e7000c15c844f05d205b40b98441080a12644d041738a2e04e43e4806080070ba4359816d11a6000c8908119174e144c7fe87b511f6144c08c8193204e011409a84f0800706f40b9800305d2234c202816d08823f0409d806108ce365454f417391b6000e17488d70d06234c20286b302da33dc2268447188a47340b985ed146618bc3128f010c9a44fc2fb82a7241a436409d86b1072217142b9800303ce22cc4ae88c906de098a0b9c6b302e5079e5ac821112e6164c4ba41739fbe47f40b98705051a079c89f86ea82e705cc00186ac91af234c17486b302da235c49b8933134347f4616493789321012499d0b90f75126624c806091af235c46dc8d305d205b422084530f6a216c103893291af0de4202449989321aea469c2e902da234c890834e91a7234c17484bb0b01234e0b68a968b031acc160863f0d0d145e00c8b7487a73b041d841b18d4a1a1a0b6c2e9037a17ac359816d23be448461f852b0a2612ec7b38b57186204e41e7894d1dfa06c20b6c2e902da1a0c82284bb19961acc2f5844d126e0ce41a68347088e1604326881d10fe234c7498fc102762b745d7810282db0ba435985eb0d0e30c431d81dd03c20ae461f816d0da20f4c77783cd130d13ce29088d687a707841a38c2b1916126a0b6c5eb187e1acc61881e10d0e18fc31e88d30e7e0f4c46d8f670a2e3f040b68add09e5236e6728c2b1f8204ec0b881028fab02bc3ea48d3a05a21841ac48bd917a234a3e4ccbf22b206743e448b391a6235c46d8dbd116522f60d289fc8ffb))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4402808b109a036a189c2f100da035c06c8ceb1cfa09bc18980cd1d190c4e06b80d91cfa1b2c39e802d06250dde22b84750e36381a137c26f19d50bc603480c71d0d02de017805d00da01a474380ad188e406c8268c9921861e240a582131d123744078858308ae19d423880b7063e24c456140e1898a40f206dcdd105e23a12063c5391d1501b61b58069037a1492034c0e101b6037c73e8d7b19d601b40348c971a2501a606f827900d102a61ba8e8280d301a474780df01b635ec0708e7d0182031c05442f182ee05ec71a80f30ec1031e3629035209a33ac027873f0a5e172473d8d53179226440bd84e71c6902a67428e8301523a243618fd3209a01a474780df19d6013c06d8d7b01c239f405683e923924814063845708ba15b473d8e8b2082170430d843081533a0c36486e30d863fa403680df19d6013c06d8d7b01c239f406080a907d2264474282f108ae11d4703921106370bcc71a42f1851638d418d8abe81531b0c03e8cde80db037c675804f01b635ec017807d01c239f405681510f12052c7448dd10b0611d44c882f1015201b2178c0df04f333ac741827386ee3a32036c0c1192e01b2137c789029611d44558dd080d3038473e80df19d6013c06d8d7b005e01f474183f100d23a241ba90c30153337c36140699d060fc40708e7d04f2037c675804f01b635ec017807d018202b40548c79209a325c67c80690f12160c6e840a99d060fc40708e7d04f2037c675804f01b635ec017807d018202b46238c7921c21d1482690350e6a09bc67c80690f12084c0548dd108e211dc0988e5b037e0adc443426f81be33ac0708c971cf9097629b8e8a842733ac3c4814b072a3742101c27321cd06ee348912103810486090831102420c2c6df4121824209bc183848b0243084c7ce8121001a0eca090c25d132e07041be83b705e2080c4cb825d093204841228ced03a211ec24d8bed009606ea24dc16709320eac2f681150b6e060c39c823904fa20d223dc25d07560484122899709ea1da47cb8043097a03f473b42f185e213fc1838b30876f04841d986571e56080a1d9c4cb060e240a1bec37d060e24ba1bec4ff13e10bc627f8af284df13fc5484267813612641d586930bea18b40a485d10c8e192431d823523d60bc44438266837717ec0dd84788243048412eca9b060e09ba090c25d076e0484267425d8766126c149812184261a4c4cb83b304ba026c89884f5076e0aa42c68c45024200a40ec837d0d9e016c84481c910b6287c25e838f06a9097608a8c1884271b64183847a8243265c1d9809b076e04840bb802b1ac6188c208861b1fee016c22781a30986097485d82431a5e3a7c6d98ed704e200bc1098bc68937265c2c6820389fe2b141014121932e126c2c6812109fe2e42090c99709362a0c04d81210d2613d426e8c45055244c449d8595161619cc27081df03b231c2270c6730552026c60c919b0de1137624d8997150624ec2d08405065e21ea265c4ff15e912be029918d0055126e4cb84f5001a055c2f4849b0db22a6c2c6809b0756080c1ee859d0822101224dc997093612bc2c68b6e895f126c2cf89a4893700344cb858d05260c2c51b43b387660c1c59a449982d210dc8f5448b89fe2a8a137c4ff0ce1025e2f4826f0f56025c3dc447383322b721dbc4f50d660edc924869308e611ee27f89ca88e713d49248693060e1b621fdc6450c720b9c3bf898b04a50ede4cb8a73142a29a21d9c4ff14790ebe22483ae869b19041a642f18a2a02ac17884ea876332f47cc43598382126a1a8c42913090d360f08b5c854f152428683ab085e330a14dc51d1a1212bc8784275808611fa130c4e723b9040e3238649020509462238354849b02043ed421f80862d72105c8351ec107a60f080b283731d1c58941b385ce000a0b5c6b30c4d0576309805e825b2c441838ad8811b03e4192808d076e0ec440e80bd01620ff424d90750c5102362f5832501f204b431483fd204a0ecc2b5860704ea17ac07c812d0c5240942b5804b064a0ff41d9860706b21acc046815d02d610a43f781dd0d7a1fd464a867708f63a9a0b5c15d011a0c9407c812d0c52361481283fd0766181c2f5856b00960d441ac86b30d4a1b540f086bd0ac61fd40ad84ed230e19dc239847b1af20ae44da8ec31d56366c1308e4482bb02342f580f9025a18a4812856b00960c941ac86b30d4a21cc0ae8351097a1b548a780ad16f905762f580f9025a0d6431485f7204a0c94359808d0ad6012c43987ef068204d401184c101da05aa046c5eb064a03e4096862907fa0ecc34990250ad613a4128863f02ba287c17983590d6602341a0849882d70de40b5408d8bd615ac02583590d66077434484bd134e02320b5c16b1622314458c416b860e264a0aec0f9025a18a419283590d664094179815d218205ac174874282bb17ac3fa856a825b0c940ae8c8d0d2604b42708619238e0ecc0f0896282bb2d740ae834d12ed05762f58b5d064a20741d9854d0c9204b427482f3193e20740588345131e2f444498962825b17ac0ae856b025a057619286470a9243bc4be8ac0825b078407c812d0c3a17ac19283fd0766015c7a1882118661a4c30c84dd0dfe012c89f87f50d7a158c0978ea705720b6c2d6412f81e20af416a82e9224a04ea096c5eb064a323407c8625025a) (ReplayFast.packedGroup 6 0xbe01a8e8f000e3a2401f8e85010600046e8802f19d600c406590c3008a1b2413b8cd50dc639f40208d7b0a76097c1658e86805f3e6c017404180023744007817f00de004201ac0071d1200fc74280830002374414280411af600d40628011009a01b4022c04f008901360038e89198a02a46754041800e3a2402080a90181010614280071d1200fc7428083000237440208ceb009e00c406580459fc6430a020c0071d123a2c034853b1d0e0fdc1eb8389083100be0178007800e3a0c825827319d5001e7458007000237440078069008233ac01880cb00d61b1481a804507ee10641dd83d701a1011600780011ba23a2c0208ceb0062032c03586cd0de61b0c0398fe9209a00fc7428e8307d201540418e87002235ec022807b1c0e039c0918745009a065c71a830f072501ee74580111af601147438e83001e00046e8804119d600c4065806b0d861b34379904d0332013601f8e8507d2015404180690e8a09c413b80bf1cfa0ffc747824d1cf601ec2044041800e0102008c00100223742003c36b007e3a14741832107d201540008dd1001e01a41c3838b1d0e33ac74680d3006201ac00386c30e023f4c7f483630ade336c73d804d032e066471a8e0701d205e41c9904f0606048a063cd650a55030667580b786d640a2045c5c91e5d01ee1dd8c8e807f00046e880c11af600fc008c17f002100fe063803f018235ea01fc08b1d160c6c0008dd102fe00fc008c011005f02dc7444011802201a41c5807a80233a1c0008dd1006a003c6758525193200bc36183bb077e01cc74280110a723a2c145920b1c6a131464940c180d20f445e883250fd6409a008c32508ae003c060836b07160e1c7418ceb1d0e033c64c83e3000e1b0c3b58fd3002103060608e87018f0f1c06640c18182010467540c18192030474183e30002374401a832508ae003c03586c30d9a3f4c379801186c200440728e0708ea031a072c00f19063d741f192110f8638d47458c3d04c103062018e8306da0304292406f8c3e01ba066c3f500d2049a01fc0011d12033401f8cea81a320146bd406f80de39f201fc325007e0e2428f40cd8002374429d8e870a5e3a0c26283750e2d030e262852e80df0344452406d9f3633aa017cc9901862a4a000c00101d60dac017800f00920e1c1c48e8919d63a0c0368e0708c201bc742814b239235ec3a88c411eba060c0a6406f99d63a0c7448e0708c20334037406d80020124017806d078e01be19280f906ad01b603480eb00023a0c74283e9071233ac06583871d120dac00785371d160fdc0cc80bf04e2346c42740019d0e000403640079d1a33ac007901b209a3264035806f1af6001c01681070eb62e6c2b740019d0e03940008e0701e243ac063400181d63a0c1f1838b136233ac069836b001e1c6c22b84651d1604943648c9900d601bc6bd8001005a041c19182712155049629584c502ee003c381920f1c6a03cc0cb8a7900c103960758e8307c60e2c4d88ceb0092034c1b5802f00d204745fd80e501ee03c471a8e0700fe1c6c22b84651d1614ac26281250e06057c0bd8d7b17a20f445ea412599d6003c364832304e232640378d7b005a42ac08340eb805e05cc075802f098503ae744802f0346079c744802f16ad033600783d7078e35ec0b08e84805f1144744802f016d022e29b8e88805f00bc2288e891d06069c1b5838906820cc4746808b0a5e1cfc1fa8795019a062412e8ceb1d12003c1308e35033214a470380cb01d6253c4aa859f024906262d48e8300d202fc1ce82711d1e15bc1f88fd8819b115c230845d0312381a045c1a71d1a0e24675836b1d061144744845308963a1429b8e8b0116115c2958d3915b9022e0078c4723921d5436680cd0115069e017806908a201247e087d50832222c1fc82491d1a1e542c4856f02ae2c2a0c4c4731d1505861ba814a829b484471a414b98ae3262017c02f188e3302017c4511d123e6c1eb833b078e33ac6bd8e85005e3a0c1ba832107d2430c3618fd306c21acc49a408b90b639f201bc0c90caa022a007c069001e33ac01b8e07027e1e4c6e84037801e33ac03480371ba20534744886321d63a2c020838d01b50106034807a806f003c67580690ead003e007805d02a23a240a58dd10f1200dc228898c806f03c462382bb023200dc2388477089900de09c84bd0cde0b72007c2a9001e35ec31f805d02a23a241378e8b029637443c480cb04262ecc8f480b91c6a115c741899102f60104530803700ce14942978e85099a27944fa8303140900de71a8e8b00920adc4328e5b063e0c9401b83611d0a39ec3a684cd198e30dc2d483a28083311c324863f08a22c5a007c6490c7e01740a88e8904de052c6e8878901e2032c0278c47008205840ca8e35055247a400784510fad003e4c88e8308ae01fc0208c4702ee062400781c700560c7c0d383612036407c13b82851cfa186474741a780d20dac29283d7220d003e741807f1cf633545cf8cdb212e0044007901b0e5a1d9c1b08245059614920b0c2a90425036e29c8e868183412c744406d8a763a22034c06d1d1201a405bc53b1d0d01b682583131d060bc46bd8ceb005e01a4743806d016e0ddc13786d30e021c3c3ae8c990d8601f40348e8707c601540608be1098a036c1df8e8509ce38d40bd81a702c20c143a240db8182)) (q (ReplayFast.packedGroup 6 0x12b428084a9092a04b419d893882fb078415d417b896612dc0d940f981f222d40d088e481f3069447640eb892e4182060c90501820c2c47a40c19f3a0042057c1bd0731024e0608758808b19ac1dc40118022243448b8045012602bc85889150bee30241c88107121e25e40464093922203ac02280f90f7e00444868917120a37740578c51034224542fb88b902f6024c133890906321cea049c905122e0044486830d0a420b1407c890f012610845f38cff07c22374069817c82f7004402280f9122e37740d088b9015e245407587bf0f32238c67985df1e7205ec39d812112260c74484417b913e057a075c8f506162412022c917001a0182008c91700222444075804502ae05e430389130b32057a022c04501f21efc07589090022244448b864f004622e43e781e911c5011607c87c50e321efc3b880111222245c07589090bd6140405789150a920d0440d807312162e144898333008a10f4487863510e623d40bc85f70afa057a0bcc08d181103e684f891681d7245c07580af122903ae0088911122e03ac19e816f0b46057a075c01112221524075890b0be2245c0f480b303ba261c1d5909f008a243a075c011068e2442008c91702f2427c3df879901d603e414982a90022109c5f781cd015e158448a853f0d22298a008c91702f2195c0bd801111c6242c07580f90a2a245c0bc909f0f7e1dc43d0817f02de20a4284890e82ff03e4075890b122e05e484f87bf0ee200f44878b850041004648b815f02f2004484f40f982be245c0bc909f0f7e1e640bf80f91f96238a0bfc9170cae05ee643891481f303ac48b8179213e1efc030869112120aa4081890b02521b9407c9018820717743cc85050c1207ca075c91702f2427c3df8799117216b415480eb121208842ee8777039a238c6308c5303b2077c48a8a77122503ae60588b9122e05e484f87bf0f0a1dc4075890b0a0e487480285d711c624545c2824f114e243a075c9170b5a22e40bc8657172e109c33a82a90bae177c48a88e30d2204a480c8667049e044c09880eb020505e60ab85911036244a0b9c00d0cf902be0b980af02f605fc0bc85d703d223140d0892282ff05e42eb817f0b1a02a20bfc173015e05e42eb817f0cf20704477417f8bb2175c47481e9127905e60b981790b521e640ab900e82f7238c18388e482f305cc05786790c9e05e4477817b0fa204843708cf311c905ee0b980af02f2193c6db89270dc105e60f4891103d205ea0b9c6570b52055c6be40af8c9e05cc5f980af060e22ea057c5a90c9e176c0b982f90dc2048405781790cf21f440bdc307124505e62d48157023208720b9c64f17e61e9c2ed86570b52055c33c817301a21ef479088b9015e05e42d386e1121610a44f187d11226105448841738b52017a057c5db02ae05cc32780af121e13dc370817985fa2412057c5db0cf2193c17c83110dc2048443b84f7098e23fc2fc89590fa219cc057895682e7147448783071a3d05be48c8307120d031e1d580c7180d0586500859f213e1efc39d87bd1e4220240b085f718a21f7c7308b2902de1f8459582ab03b2072c0e28a1e82c328042cf909f0f7e1cec404814902de05843ef416f8a32148428e8b291656143c5dd83650d121fe40ef809682c30484500859f213e1f1c39788e107e616a4438886d20420a1476386fd1c1218120afc8d1060e233a0a6c0290cd1052e32d867b0f8e1cbc85885210c06180489e853c825f17ac5c54127884e06fc6e141258d260ec2085c9bd216904261938250820f196c1b741018a0a110a07dc55318f903e62a4899e81d7351c0b740e986d61292073c04b1475039625091350215036e35986b5174e000c16c40d1801a427a066c7710041021e04382290435032e7098d050282376a064c2e70cde0aa40de8253146a1f2a062c4b31dcd030625b807b016f245c183892880f701ec00685ad00f60034051407b868201ec054c923060e2442051c4b716a901ee19d807a81271efc3c28f17121e0c1c490407b89121a04049807b0f7e1e642ee8099a1fe2a1a049c7bf18161cec03dc91b060e2422039c04b0ad501be5bf862480db176c44b406b92c632ca034c40d06a901567678e971c46374c68e404f81b2297a026c1570731011620f8210808312641ef8349062d00fe24c83ab0bce20d4055809301320c5c2fd8239025500f619f8803054100d65698f6e805f003409088968023098c3df400f96ba17ac1a2802f001e0d2c098887e801f00bc0088b5d0a9a439400780350e42467416880a2806b43945ae86470c82040401783450c76192443f803182620b92017c00f00222d742a690e5040e041c89282e8802302cc8928218801f003c5ae83450716192482c894510fd003e6ea838b0ace15a419e8433007a44947a681a9015a02c434e86a522f20234007848508fa03ec097400f85d214c40ea81690e85001e0cb81030055000600380db00023e6c13c4001802238d4017819500da00fc742800707d600046e8800f00d2013c01880cb00d61b0c7e987411b5a09c405f83f91d1e3a0c19091c9240a146c2fe83a2805f001c0008dd1001e381c7cd8ceb0062032c03586c302123a0a008c007007e3a140008dd1099a1c5c0364007807e3a1400383e91d05001e0038e89005e02a46758035002202dc6bd4035800e3a2401780a900d9) (q (ReplayFast.packedGroup 6 0x3435c844918150446042800d02422cbc57882f70d710276042800d09521a043df8799035e073433c811922510216088809d008e195c2d684050a021774289859d080e19f43df8749078a021486f409d808e027408883670b3e167445e409d813a049c1498116824f049c0238404824f027409083190d81027609080470526017c33c849d024e2c6c5518b0f0bba1974203809d0cfe2cbc3df87490dde0f02093c2930e96251c1b34047824e054402382930e9604c48b74047808e049c0b0c2930b5a19e458e8b55165244e41b34151972a16b2093c5ad172a011c14981270b3e054414e8a190b5e1efc3b882930b3e04848578a1682a3167c090864f0bba054409887650f7e1b8417b89f082a3286c2ee812113e60bdc63741318cb607e42478c02824f048418c86f50221011e02f8111024e011c0a8881b026105462ee859102420a4c2ad889705ee0c2c4e24131808e049c088830b15720d9c2cf89e6824f04442ee85ad01da049c00e84ef013a295a093c0ed024e293c088816100bd049e08885dd013a017c1b3859f13da0c4440d8aaa822f0c2c559411185262a3a086c59d094503ce24a86810f8e1cbc290852d0f7a1dec858828508d2041c7c7835b07d903b607985df0cf203b4086800d01a21efc3cc811921fe44a2086c0ed01e6091433c82e905b1028e08c80a307dd03b62d680d10f7e1e6400680ed021a3f2c4b5410d81da04341838968821b16b406887bf0f3200347e540f38222091407982fd05f227a467040f38cf2091408685ad00be03cc303847f04ea47ec54291488223044408682fd11c2044408682f905fa27b4088810d001a1a043df8799048a44bc44f8a5910361d8a086c00d0219044602f861301e5043609085df112d03ce14980f30cae04842ef855b065903ce2ef855b05fa03cc2c8857b03a22d92079c55b165e2c8c35f836681db05dc2d685df0602003423740e381c616b400685dd0cae14043218da481c7038c220898081c717841dd90510c2e193c37087bf01a22a7a06bc01d000e16b205fc9c103422c9a00ec119003a01d6289818c803b04640038095003a01d406b8c19017d035e2899127012a008a03ac513224e017c1748bb3066a0ce45b58193010a40a43c3816f128225842808651080e2524800401d8a26449c00382e9012a17a45e987d1183202fc00e83250492186c20284ab00ea03b406b800a817f025408b8352812b001c023c6e50b59001e071800706760cc40238693169d011e07980e3055206c40038675084e06fc258897b1f6604c44434007800e03cc0d881270552038c33a842712f600c614a844f0731001e07981df021a0aa40038b690cea00c2003c4270cea03cc08682a918da406400385110a16011c35286a71a060af416888371ec2468c3124047837e011c15c8570800f043433a80f3084e06fc0d8804b012a0aa4681901918da0d4c4b380f30096080415482bd05a220dc003827d054a02fa04ac67501e6109c0df81b100960aa46368f5b12ce33ec4c18c190129043607980e3084e489c34986410cea02c4076825307520b4438540f382221b94088815109620cec15480e3084e04346908331033603cc0b8419b8d26104a0b8c0e3067606c41548675084e40642f78170821b04440a8833b01c619d421386a70d4204320a8c4b1067606c415480e30cea109c60683310336451435386a1068600645b4817082230aa416085ef02a219d42138451090503ce2139019102e044407941518362049c15480e30cea109c0988451009201d40e390190f36205c1a9802b1e7e0714367826d18820a541bc88bd02de299c0a8853b1a55071e3498071064a4752086c10d013d06c61548c1b05520d341669018824f06c415491270cea0fec093877e836312cc33a81b082e315645d2810d803623f206ec5cf1a82174a03ad02901ba01d2071c5e90d2219d421382a90252298c1bf8557021a038c33381310e660bcc17286911e8e37b42e8410d8d22109c53185550aae3252071ccfb084e0aa409486750ccd02560798733032e149c07981710e6500660798733086604c433a8487032e043426f84b1058e00641d281708033006404a810d01e61ccc33a843318b20ac43d982c0812b009c09880f30e6619d42198487032e025405f84df021a12c416384b5070e071c62c82b1004a17d46a384db09ce0f74894826501c626643078ba4812b137c08684b1058e0e1c33a813101e61ccc2198487039617d404a82f30415072e08680f30e663164219867500321ecc26f84b52251038e2f3819718b2038c05f823505ca09ac6f683d10ba1071e1c591d6821b003c0798027003200942b3810c81e704c433a80f323ad06566cb88ca81e7071c2588019004e10cc01281310cea0ac4243819505ca03cc00782c7039608143ba84b50912041409089ab195607543748809001a38820eac121137e1c1c45f41cb804e02e405e82011a1e14c48f589ae832b04c415882b91821051e5af81470329071e00c8131004e223c098867523ae0b9c7f041a98a8216542af41a79aba11846d1419582a2334a0c4c6a1106215d2080d119020105fe57c8307166d04b6096848902ae19e4141817f0a8a450c57481e9101a15dc2ed899a82ff15142eb828302ae24b40bf909f0f7e1e6404c417f8bae04b40ab8897101a0bec6ee412d8242) (ReplayFast.packedGroup 6 0x49c282813d022e02cc42282fd09b1045e39881cd022e04c209ec08b00d607a40c341278e6201ac44d80b3039a045c0f48840822f022c03e808105fa0962088c749027a0296045830710ad01ce039806b00be029409340738116045c035805f00e61ea43e080d080e7022c0a6880b00e6061c035805f0a8e43942c3806b02ae020c0408fd7011a3ad2039c06b00be0534405867900fe020c04085ed033214fc318863502e61efc3c2818b03820d1c87281750222048403983370bee135c44085bb0bb61b5403581e9108506660a6880b010602042df85f702ea062e0458187860e217a0bac06b1002017a0a6c0830102332209ec08300fa177461140a581a22fa45f5408b80d6053440c80a5039a04f40ba887d010a003415482c117de0da4082810f01a221c40908f93062e1ef4045819a82eb07340b5c0b300d504f605281cd00d6221409e87bf0f4e2fac059887c814b053440c806b0cf2020c03e808102d622140ab817510fa02cc0f4802303ba256c3ff8e411b223ad40b480a4827b04f43fd417598c2310c5f5416b80d605ac43e808501da20ec0a6881900d6178c03f808301a21efc3c284d510f21bfc0ba886b0136099c1d5861b1f8905d63a4808300fa14042ee83c282d7053440c806b0cf2152405981e90046077410f87ff16c60d6209ec06b095a3154340800d109501ae09e814d00d5022e50f887480d701ac045881882a3205427e885c829b067c3fd413d834201ac045c1a50fd901ae0358889034a204a035c12505ce0494035807f010601f46cc808b1c850496092813c80d701ac09e806b024b0c1c092406b829a01ac179866f137201fc03e90fb021e0b9c154877f1ace3b043fa8ca2829b01ac179807f0102030409e82e71c7504f609e885281830c1c060413d8622212a098c83b034a1fc2060c1a50181049e4428117834a203a045c18321f501ae0b5806b0306049c87d811680d701ac093808b022d049e1859102822f212c1838846811701f404082e71b0d01ae0b5811700fa421460b808b00d608fc09880b902d213a45e1866d0cde19ac09e880b024e05443578da71ac2119435d4127822e060c093406b80d6170c08b808b0d66189c1fa814d04ad01ae2e581170d661f6411d802900d619a20b5c11702ea022c08b8175182e01fc0b5823f048202f401481c9189a2ffc40581870a42071a0c3ce571c6e15e4726416b82ea045c03f807d0b86172c0b58d71030e172c0cc86b30da229ea0b5c1750b86045c0c5816b050e2dfa0ccc3cb1875062e0ba85cb0b86045c03f807d0a7235b40c3c6b30c561f6486c417580fe020471f8c63022e01fc0408539059638f208bc1990396045c0c382311892062c041807d1b56069c3368485090e12d421981751f8214e46d441a7822e01f404181870462072c6248d57031636ac0e384651b3d0666041818700fa045c5f19120830f062c0e58117033201f40408bdd2242020403e8c63189235546c78bdd030e353c23281c68333062c0e5811700fa36840d3866d0cde19ac40585b50332054462481e6834f072c6d081a7033231cc1bd81310d22335a0d3c1cb1b4232f434885e9034e1a4489041a78316072c08b807d033231240c381c703ce069c600819b0f1a14f42018ebe83cf071c03e86af1b4e11946b041998316045c03f807d1ae21abc6b9418b8396045c03f807d1eaa079c05680bb032e06641188bcb0316063c6a88d690a56115c68b84b522d20f2464e871b1ad9079e0e581171faa3d54041807d17c608c40ba8c7309ca0094326853103ab01f404180811b1602f41ff881110162ef41028d7e83971a4c2879248838f21d41838858837f0ae43f541178bde477c08b89b90d662e9c090809b03361dbc0df889510f2217444c82f70ca61b7c2ec85dd115a458c45441bf8d6606fc42988710622107c345884a837f0c1c0d287f6822f1acc08b419b833606c643c81af860e21720cdc78300fe020c26a4187989219b4355848707a602ec1bd4171860e215208bc18717a6045c92441519b0236d42bc8da2826332f46ec8174822f020c03e80810d2626e40988bdd022e2f8a098c9b91d721a4c04d8131048601c405e83b4826326e4041808118b643e45c08c5e824f256c12082ab05810496429830b108d045e6ec8124822331644dc403d807a030204ec12d1de101060138ddf08bd00f618383af05ce2c2c06887bf001a0aa449284ad022207a404e8041162a045c591809b06762cbc0668b8917ee2d0459c841b0d2619d401e8a2f065e2e9208bc7990bba0d9c0fa8b2e82232c2c52b876301da2d1c05981110d2215240e0876d16461e0459c41119616295c0768b470ec6193c5a685db0dc204363e88120813b36c45a34041810a0dac2ad86790082001c08c84c10855010604e86950bae17740208085001a043408b811109521a043df8771088a041460c411796ee128c5b8410d813a1a542eb85dd00821754042800d09521a043df87710f3204345c18b710a9620a431a8b790ac2143c1b28bbb039a1fe41348090821b021400686810f7e1dc40869015105204461838b2e821b0c1c1278b4c8083021400684a90d021efc3b88ae716120104578810d10522bec1278b0080832c24006800700822bec0798b00813b021400684a90d021efc3cc855d0c6a152c088809d022e140c4d64117810a)))) (q (q (ReplayFast.packedGroup 6 0x113c0128f9d001a006c56f401f855200c43bf82c1202200d40208023052a007a020c01b005100d600d816f0ffa00c4451867305520b045f7877f0346130c0c486ec80631dfc00d8adf003602cc0dc816f01da069452540298ffa05ba012c01b02de0e64014802509263e0c0d140298982130c33a8427000e214489b40259de20ae4685401f85520aec3bf82c1004a006c0b782a905821dfc15d88bd000e1304249801e804b006c0b788bd0986068c00fc20d05a2051a00dc01b037a0124339801f004a0b4483140258a8e19cc154825318d23e34154879b0896096c58b401f809219cc0de82a901f6007c12982bb00520afc0208c80803f012402580fb0ce6006c15482d1016a190400f80250062039c64040258092006c16880b50652007c3db86410c8e19cc031401f8092006c16885890bee02d41948641004a012c07d8673037a0aa41bc861f0c3600d4018872118720b2c415834f003e09f46ba813313b1018e1548054809719cc0de82a905ce03247a78253088e26dc3264049809601240de801b05523e7403182950732019408c87cb0cea0b545b64065803606f47ce806319ee0aa4032867505aa1962032ca97089606f467b837907321e6c326907b078e29947a28d93092634bc77e88f900ce2532031c0f10092008c7f0811d06f2112c1a38fc1026e19d423e83f7090214c2025c01b05523e74025802300c60af40ee85671f3a008c0de82a905aa06540068399107a221a031c0b30329012e7ce81bd00360aa414a83991f1a0b543cd804b1ede0b02025c01b1f1a0b540de8f9d052a0e64154804b000e109c02ad1370581012e6678075199e0a540de84c106f230ac62084931e8a342c0a14035809600d2014c79b005100f607c80ed135500c63cd88a3225200a664a86ec8037006c3398031055200a45f7836904960c94038879a805300f4024801b01f600c415490e5152e372c089844b20fe01c440b40258402321200dc0310552006c01284510581009600d81250049006e0de83790062009417382a9058a00f403282e5033a18e431d801b00d606f49168029194e01542db832516ba0a5474f8a671dfe34bc73b8f090502057c031889d07d23ed202aca97177e45da014cbef037a373c6e582950442051c05b401b8052006c5ae8453037a0a5442d805480cb00f40de8379004a0aa41698065040a00a40e2801b08961004326852f00e101967a38025007a0b4c02481bd06f200c417382a9017202f414481fd244e05643cd85b7192a00ac6208c4b15c22e74653808301ee34fc5ea80b31aea14d45408efc807b0194018c02505ce00c433982d30cea0ae40de803d09820de430f8068807b0094018867305a619d40de803c80d305b402a800d016d00f617384c109260f3c05b8c89007900c60de802500d20b9c018809d03ba159c02582b905520b9479a919d017202f406a92270eda12fc6538535235200340b680b6813b07742b3804b05520ce41728f35017a1fa435e4031804a0b9c034804b037a0aa4018879b19020d4c04e83c706f2111c3d980e7800e130204ec2a900d2009417380311902012c3cd8353052a0ae40de809d036a1fcc3d98109084e0de41eb83d50fa6186c288885b09263b5c5228ebd0b6634bc74f822f1b65027615480311902012c3cd83530a22001c0ec84c116cd01a602582a900d2039c28b809d0f95039e034802500960ae417382a9024e001c0ec80af01ce0c94260892a824f012c07d81e481cf009403482b90552076407391fd00e2221a073c2a9015e0b9c00384c10f7501a6154856703ba16140348401068e352c038816480d3159c2c281dd055201a4443809d81ce01c2034c02700d201c41fe8d0e80d33d9c2b380250ad20b9c0de876d097e16c41bc40258552009433982de804b06f415482df18220b6c3378f472496012c79a8291004a06d48e384c11a5202dc006809c804b06f40be82951dc234441ba8ab48037009400d806921b9049617384c281d318dc2a381e4803f007c0744117833e06844904111a2561d4a07fc1db0bd645f48a382a30c4d02be09487e8814b07640ff823720a9024e2f680af1e6d022e0bd909281070f1c880408199ea34742bc8d3280fb2a1c51c82b302522fbc0ec809280ab051c0fd805502de0dd455d8cb080e7148c30087de80d701ac03987bf01a20492039c0830e1201ac04081e9031603fc413859f00fa07640ef87e9039a062c3cc807300d6022c19a82930eea31dc405408b83161e6442a807f8bba159203ec06b0cf23ff48948073011601ac03f807d020a0464110881506a20bfc0a881808103049c398808b00d601f404080b3039a03fc41c8c7f104d020e04180a481ff0c1c04540838222045c3c2807f01062f6c09880ff027a06c403985e9075607640ef8ca900a647ac60381970a1204d446c8533073a075465185d0827b05c404540ff811605c4041807f0f0a2f6c04581af00e604f407f864b0f9a0b0207fc3ab0a1a47ac38287af01fe0b0209ec50d00e61a442f486a90136466c1334131822e07a403541178f0a01cc03f8083024e15240b581cd02622f6c08b883f108625e4095828f1915045e0e68731011601f404082fd04aa0a6408b41318e62022c03e808110820bf412a8299105d049e0c58731011601f40988feb022f022c1838826822301ac045864f0222) (q (ReplayFast.packedGroup 6 0x34c0258a7c80f3032c042802f81b200bc05d80ca805f036403c80cb01a600bc036810d012d00be06c80790bb6032c0698acd15fe0bf43e8802e80f301e406e40d980f2036406eca53060e290206cc0cb00f2034c06c804b01da025a06cc0f3168501e606c809700f2037419d801e81bb037403c80e7019503ce1838b0281cf039c1838ae281cf034c06887c70e5e1f1438887bf0e921e6400685dd0702026404040dd80f2032c069842d1682382458f407981ba03640738aff01a6032c06887bf0ee21e640068aed00f218d46718561020a0caa073c0dd01b22bfc065800d01ba0aa406887bf15c6040c57640dd81b2034c06580d10f7e1dc40068307167e004c06e851501362fd467140dd8196248400986f7163d036e2a485e5043e037206cc1e90195000e00f80028097152402540cb968a069405b409781962bfa01ac035012d0136610839f0099034e0698117034a230a069c9a9033e2482036c5a902ae0be403640cb860e2cfa05dc5a90cae055c64340b181c625fa027c01f009e2832044c0bb01620222064c75f01da23aa05ac1ab041e2bdc5d540af87ce00da051cd8d0dca2cf43308a39150e0acc08c85130a420cec5938501014607646f481df00fa267424b8a29031a31ec0aa8b450a561d3c0a28f0281470cec5938501150e04642898341169628345248a5b0146117c0d488b7055e2c2a04ec6870d1e19b40d94097803e017a032c49500c900d60f4801f0c2600d2040c01f080901e6006823c80ef23bc2ed895e80eb1cac0a0843b019501ce7848f0f099a3952031c1210dc1013e18589ea8097087c1ac40358062008c00f8611003e017c05981cd0a9217ac3278031004600d445e896b13aa282428180870952165c4ff8f91068e1efc00987710946008450182a7140900d600f82970062168c84f87bf0ee2008c059801f039a12a402585bd003e00c401180b3039a168c84f87bf0ee212a401a804b80be152432785eb145a2624043850315420d1c00991d100422a941538aa6806b00c400f805f04f60ba463540319f3a00c2019c9db010100c6019803112c61acc2f59227025e013c01a8c310096018a01ac04f006600c44b192270d6600d4031c8691b8100d635980330062013c031913f1f3608b41c3803480c7077415c8dcf0d1e0e1c7be404f825e00cc0188963205a489c430881d15fa1acc04683cd1841012e35985eb103a0e1c77c404184562ab2019c5eb0d6618bc3138033186217fc77386870d1e19bc15c80031f361e9402080310093023457e40418c2a00d609d816d00c100ce2f586b30066189c31783f9244e3082019c5eb0d66189c7ce82030c5e2eb401984b5096619b47be91810e420acc0f186a115b500ce2f586b30c4e3e74101862f175a00cc0168387000500ce35985eb0c5e0e1c7ce86a10976036c47c40318be6305435985f30a92151c07f803303c2058c0188f9e80671acc2a480ff0c8231141ed8f9e806331040278bd0805325440d28b38802703245998013015e048404e8b2f19c22b2450085990622225c5518077002b0cf400f401381922ccc00981cd0051004e009852116521474595851901922ccc00a80e7013a339c59880c91666193c0908b2f1c161efc3d385d70b721b841768ac8802b093c11080970a1e0d945dd87f8802717bc0648b33013a2cbc500859919761f7c3e287c70bee339c38c86f902921f8400a86750052073410b80b3165a0aa489482e5123a2384082811f0026054c10788c6805302d40f48b2c8027027459780c9166628042cc87df0c0601cc43681210cbe1e4406980310e26012c3aa82450052005422b8cbb0f8a1c8c65c8223044a00cc1b8804906c2382400981d6802b0324599809d165e28042cc87df19ce2b241888cbb0f8e1cbc3e287230bf2180c03982450cbe04844368b2922ae1e44069804b00c600a401a8079209a3fec06c836b008232e41af8223044a073401992190166051459688dd039e109400a40419666280465d87bd0ef61f1438c87230b3221b439380750afe108c2128123028a07ac020822703a60734073c0b3165903660648b3322ae2ca404e8b2f161e12e438f80f306ba2c6c59583a107563bd2064cf9d0fc102d63f080b51f3a2cca05ac09d165e15042c88f2901a102be5968a4f0bbe02745978ba11401027604e8f9d22dd0276599809d165a17ac0578673004a00340858399059d02be0ae8b32813b2ccc04282a9015e2b0c04e82c0815f021405785a501a21efc3cc82a90ce603b45278a010b3e07340ef8c611662319c2a7881b0722035459481071655027659980af05720272057cac9010a03443df87a7024217dc3038b310bae16e417689c6813b2ccc4708085003e16942c482d1013a100c2088cff04422cac08a810f0db5027648e8b331402167c3149089013a12f40a3409d9402167c32b881b190e2cc2037c06f0c4d020e06c902680eb196c2364071947e28f2012c02500d70d0400f40258a8e19cc00686790166007c15481dd068a009415c84bd01fa37e464880d50f3614ac0158f0f107a253409f8e2e80d30aa405280ae80cb01ac0a5406380d64422025c06b1d8d01260358308808301ac35b403580d64382018c06b0e8900560358014805301ac7f7402586660d1442486730a8e03ec56189bd04a61ffc07a82bc803f006c0148f9d003e) (ReplayFast.packedGroup 6 0x43c005407d80ca014a02dc6790021014e029801b1355014e06980530036016c036cca1159d016e02f80d10f7e1dc433c8307150e004c894810519c5014e02d805f00da00bc0298de9067605a40f8405380b617bc0ec805f00fa01b4017850f03be014c15486930cf202148b684af22ce1e6c33a84bd15ba0e3a042c1df03b2220c19280b1058d01f63d6824701dd01b606887bf0ee2055c26281d900da01dc03e81a5021501f600d80a880ef006c04a8513023201f45c9852b014e28a45f88d3080db006c244812d1f061d7a02dc05f01a6006c06887bf00da0cec412805a80db01b406887bf0036193c09088250dc101b600d8077034a2d2202dc01b0c9e29b4370850115620c1c590405180b6039c028805b8036012e0258a0680a3014409081e900b601b44f889d3093e021431985db0bc227e40dd89ee810b01b40f489d305fa27b2036c05100b607a45fc806c80e32f94017406d816607a4069812100ca01b46ea802716c6036c183838480db02cc0f48049138d019619e80d280b707a4069812112de26cc4b2849f0c66178419e896c80a3006c0bb805113660bec0f489f680a3048400d805113ee27c406981e9093e41e44e985e1067a27ba028c01b00a20684503405180a2068424f81210c66034c05981e9067a012450540518242006c3278a1d0bd6034c05981e9039a275c19e806d142e28842a48086806b017c01a833d01ed00f61a08120804b03a4012401d83c602ca00dc08500e2006c2ee800d01a21efc3cc80d30132016c87f822080370144038805b007a02ec00e842d015e219c58e8b23213e1efc3cc80850fc61a5400d80648177016c05d8051860e016c03880af213e1efc3cc81a1132a0144573854101a6274454340af801a0212038c071010901fe1548a2680e301c4057800d01a21efc3cc81cd00b601fc06481a1100d032602d80af001a03443df8799039a01c403f80bb887e268a038c00d01a21efc3cc80af039a01fc630805b00e22c940d2893e80e302bc01e81df03b201c406080ba816b1a4415480b481771a4415480d10f7e1e145c48029016b19d405d8667021e1ccc0aa816901b102be06887bf001a0aa4160810500e2040c09080d10f7e1dc402d827f0889004618381a5002101c602d80d10f7e004c05782f700e102be0d2890a80e31cec871405b81a60cbc149800d01a21efc3cc918f01a600f414980710cf2003406887bd1e422edc01bc2a906e6026c058805b1eca03d405786cf013617d444990bb0a2a016c0bb836b058a0eec30c84110b4a02d401b83e707ca30d205acdaf1a563a6c909820f105900de05a9213006d02d66568d830502033c05a40af80b6026c28a817706d60eec2648619082235dc73c8e73242602ba058c09b0a2a0764437407181a600f4149807100330cbc19f833b0032145404d86911e92064c047c7eb057216dc8cd81488033006408e8de480e3034c197833f007a0cec1498283011e14341d58071095e102c058408f81a60a4c06887bf0ee200bc01080c907220cec3de8f2101aa17dc04740d581a600f46338293067e0aa406887bf0f3200342fa85cd0ba2191c29f863b1e8e199c2b081cd058203c417240c981a60cec01780d10f7e1e1478b8943018f069402340bd867e0352058c50d0d2228c402991eb11b2031c5dc863b017a08cc1724071846e11e2031c4eb005d00f6031855b0079018e0648071020e02c432780ed103e018a076c0ed019201c408380b10c9e048437085d711e1032607c842d00e2021400681070f32156c53680ed231e42b2038c07101fe041c05880ed0e76478a038c1070ee20424208833b0ab601c409080c9007f00fc017830702170084009403f807e0c1c0238b99002501c609080ed147a127c010802f007e01c2084c01f0109041e3df80d1010903fe058808501da0344526873b0f7d03e619d80d2816303e406887bf001a02c434c86970cf2338407f84a7185103fe0088cf3148503e607c89dc81631a5c2ad80d30676021400680d10f7e1e640588a87023207dc289840e81f30b1404240f78092207207ac6a10d3e1a444498eb9031d037606e8b4a81231a8c11a809081e70464246914507de2d843d881ac81bb06944b040d989f200ba00dc36b003503360ec8a12808f0364022cb3d005319e448f80f501a200343df80f3166e011c00991550cae22c458e80dd0552280c066802f00522944643837301360cbc59d88032262252c09540298f32074444f80450051011e0798047166d03d607a80f3166d03d60b0803481e7247c33c80d301e60ba4199825a81e719e448f80e722aa07a4528800d024203cc58285e10bb62c740dd8b3a81e707a452882f91595039e1a080d2808f247c2ad80dd150e280c19d8047039a427c58e87bf0bba01142bd802881b33e7435d4047801a011a022c7850f32036463080451675037600f8096808b011459e909f0f7a3c842f1854f0d2203b40428a51055219cc326841b00d2455425e843916da39dc6f5802e81b31e642cf8b3d008a307c59d40d3803e00d2065d0e91e4902ee32382c2806b00d404bc085153d01e637f802f805e3e74879830706162a547ce802e809706940af402f8196034c017805f00f2025c122804b1bae2af204bc0bb012e01e406581e915fd02ee04b830700f2034c2c68b3e812f01e4065802f00be))) (q (ReplayFast.packedGroup 6 0x124008808d055219cc331401d858201d408284a1088900462f7808e801f0044007801d000a0cf400f803c803b0144010801d0036074400c812100a9008600986530036007400780510bda006409081a900d2319c2a780810151003e036800f058a0122007c00f0ca6010a007c0510242010c05a80190d361ca438e86e10efa02f4183802100ea00e400c80b300ca008c2508435011a027c0078005001b0744006400f85ae003a011c075008e4554330841d1f4a04fc290846a80330064045804d007e01c42f0805f0a92008c5ae80a11baa022404f40718032022c026803f013201c4050c549043e2d7457e91c707fa038204cc019011600fc02685490132025c0118b5d1baa027e03d815a81330064038408f83b607842c6809f199500be33a80910552077c333810f00f634ea012c091005e028404c8024805f025c031802f014e0294012408b8032022c2ee85d9000a458c01440198092007c00c80bb000a177c05e40198086006405d80050bae00a4208869101fa01b428a924f01360cbc055808f072202a488781908033012405d80050bbe006405ec0110039006605d80050bae0064014403d807a0c4401040bb867a020a035c013008e044401c405594de00a2003c0d7018a001c17482d90b59001e035801f0dca109c003867500aa046c03683fb0f661dfa05bc07b0e65015633a8007084e0aa400f8c0d0d420152044c0b30a2a025c35280b70bba022400240b78a2a022a044c58d004600fc40e808901c22bf2059c0970a2602cc00880878026021c6dd40b3816602d6008803c81670144059858d000902ce28a82f70072144c009809700b601d4250877307220e5c6338028816301d405881a5007902c6177911280b701a403680650b2a025c28a85130116150402d80428117004401c400f801e008a043c4a100e9016e0728074809f033404f404b9be237ec2668dcc806b34c46078cd8801700d4005866b01163e2201ac00b00960e1c1a1806d0eb22a1c01a80fb0f39012e0258005015a013a025c341004601b2013c069000a165400d400b801601a4013833b070e0d040028595010e016a013c069015e013a005c6b32172002c0138035075e165447c4035823207b2013c0b10062009a005c0b1006a012c005870c809700c40254035806202bc056803481633e7401880b101660694480859502bd02ce4ef8595155102c639b8f8b096e007a004c009012a1152040c6df0f060a6c684865f0722319c034406780ce0202057c59b010102b62d08080805f13b401740a9875600ba053c3ad005d02960b3802e81470e9c01740a18a4e00ba04cc529005d025e287802e812b142c0174091885e00ba046c693005d021e57480f2810b17740804083803e012201dc0df1e9a2eb43d6803b0b0101f6203808080f705a40174029802200a2002c00501b9013e002804e80ef00140514075800a02da038c005017d01b6002819480d300145854065800a086202fc00511e5016e00288de80a700143744051800a2922026c00514e1012600284ce808700148dc403f800a2a2201ec00515a900e60028b26805300145a84021800a2aba00ec00514b5006e0028a0c801b140425086dc8017164c0404009885200ba002c01d03d2002c00e8005003619e4006875f00422ff43df8771001200bc01e80392252041460e8ce9005100f600d800d0ebe2ff43df87850042002c00e800503be07640608acf17120c4401480b5155100265fe87bf0f0a1dc400486a50016350c28e841f020a032a006c0090d4a034c005801d0cf22a1c3728119147237a40ec8a2905d20acc63d800d00ed008600d8aee8013002c00e80050bd21bfc01786911746006c00487bf01821dc40098b5300410026005801d000a17a43488ba30012014400d867919762e345fe40398bd21bfc2878bbb06ca00963fc8090803b00740128096806b0c44583402786220c2c5674025806a007600580050cf200742a481c1043e0234373401d803601b400e801b001600143af8121004a034c20880d10f7e1dc401f40258036209400e80d10f7e193c09086e109f600942f081a514a9009600d81a51641007600e834301a5007607c8005001619e43e885e30a26003434880510036034c54386e5023203cc514845f008606d445b88c1031a01ec39c86190716139c03a8db902fd002e005801d00360094071829e804b007411080490009007600d80d3067a26aa005c01b03d226aa004c15d055200241ec8004801300142f480250a9e19cc348864d083603440058009004e048401c854f0ce61a443268437014a007436d40398f7a3c843df8785003600bc5c984d1072241ac5e040278a9e19cc34880690c99002600280250016153c33986910c9a106c06887bd1e421efc3c2801b01a6029403480bd024200bc5c984d1072241ac00440259036001200ec37303be0882005c0050c0e034c19e8178800b017c02981e9000a13d4032800b0fce07a43218a591a1a039c287807119c1002e1c18384800b014c069833d000a014c0f480d3007a190c0f4805f0fce016c1c2400580be0aa402980b303ba00740f4807d001600e400287ad10de064c056802705720b8a005c00b00fa017c15480530166077400e81e901a6055c6ea84170732043c01290410c52020c0c9400b80fa014c0f480b3003a034c0508dd5009a) (q (ReplayFast.packedGroup 5 0x34c2007c30b0bf208ac185801d008e005401082c50bee1a442f186250806003c62284f50d5e006c030800901d5003e16285f70042178c2b69233003a005403786af233e006c00781ef1d4100260238421083a004c011800923d2005c77f845b1c45005e23184591c5d004601280110b11001600b8004805f4284002402d97b20012015c22d000900a63638004804f17fc00240258cd60012011c4b7000900863598004803f0064030401da24a0012000c0070001000e0028007096e0006001800080170014000817b001500667ce80048023001410490370c8e349a000c0051f3a001401880050032001400081bd04a61acc008800700c20d3c2f68f371abd00462b6801100030014000801d000a378c88f8061057a0ab409c813f1c350006002911f0d762a7c08280010b5a046403081210fc2124460e841d0ede1e0c3bd87a3003e3ab40d28a8b0a420bb417a83151de6371c6c484e303060614052828b15ba2a3c2ea83dc803f001400ec01b0033424c23340018b5a00148c091fb0002041488f86bb153e045408c8061185e1fcc09087e109223e940e68c8d037e10743bc802d0df601747a68153026a037c19781a50592348c5508215010900460de801f2302070c03080671a0d002e00286a5013a1a9c352800b0c5e0d0c7b2838e8017001435280070d0e00ec04a8ba90cde114c00580c30022333c0258035003201ca00dca9f0b2a460200cc14f00c1005601880048023051c030400580ea069404180770009003e05c8f7e800b02d400280190a3a0c1c00980b1010d00160078011000a006c021401189a60054008401b8092007c00e801b001e0c1c01c8411015202ac036401d8092156c00d800f0242006400f801d00a60bdc059803900ea104404d84a10156028c0108c290fba00da010c7eb0bde023435482a9004e19cc01081d9110e0ae403d8190804301fc8cd85a4803b0aa4329812100321a6c02a871d039a007200dc00f0bde00641dd85050036025c0298011000a008402a81cd00920aa402782c08043003c00d83bb0022001402d80190a0a025c029828d0e2a1a9463383910782100c02b401183c22074008401b801e0084014801b22c6001200dc3070ab60084014800f0bde02343548019003601240118069004e0b8402c879f00a61c743a98045005e0092011cc6708fe19cc82e40218a0a0eec00785a9002200141838021039a07640ef8c1f180a01ac3cb879f00a63c8438e804901220234154867500ea12842228105016e00ac40b8ec100d242940314021801e00841dd85a9002200142a1804905520b0403a810509423532010c00f060e0eec2d48011004e) (ReplayFast.packedGroup 4 0x1400e8001003e031c00a801900060ad2002c0150032460454f8061015a067c00280070d59000600c8000800f0084049400180021f82002c34f000300640108001068200a419d8007153e119c54785dd000a32dc3ee879905c24602003c0070d75000e002846700120c2c0138003153e04842fb861300420024357919f0082002c313800d054642fc008400d804200bc037400b8026009c24480210bda17bc56389c303a2307c088879f008e1cbc015807d0a790026546839b0bee001439b80270006048424486130ca2008435780610fc2002c55685d70012189c0068624801317b42f78a8f13ba0022006ca8b00c2008420186210a7a067c3c5878f13120bbc3c284f900f1002e0d280608013003451640058032005c2fb8005005a00740078009002a008434885e30d522a64183801b221a0184547800b0a82125c0db8a90802f17e400783bd00110016004800f0bf20ef42fb80210ada178c0029233002d002600780090032277a00bc6af1d450026007865f0ada17dc00c918311ee178c01080150c4a48cc55484031f3619442a085951516005c015802d008e00246a28aa1092e140444882eb1d89005e0338032801f17e4162830b001e06f48cf80af0d5e01840208067000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37901 : (runProg 6 (evenMask 217) (s37901,get4 s37901 0) p37901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h31 h48 h63 h64 h69 h76 h84 h90 h93 h94 h96 h98 h99 h112 h116 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u15 := (R u31 (R u16 (R u7 Z713 7) 16) 31)
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u34 := (R u98 Z1712 98)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37901 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4010 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R (R Z5117 u84 84) u96 96),Z961,Z961⟩,⟨(R Z2024 u99 99),Z6168,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u63 Z2842 63),Z7184,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4451 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5290,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2238,(R Z6652 u99 99),Z2238,Z2238⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7586 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4807 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1520 62),(R Z5561 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6832 u99 99),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3445,(R (R Z7830 u99 99) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z677,Z4931,Z677,Z677⟩,⟨(R Z1839 u34 34),Z5741,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2652,Z6968,Z2652,Z2652⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4130 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z991 u28 28),(R Z5153 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u57 Z2095 57),Z6252,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2920 120),(R Z7275 u99 99),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z296 u69 69),Z4590,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1207 u56 56),(R Z5432 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u48 Z2255 48),Z6718,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u126 Z3198 126),(R Z7630 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z503,(R (R Z4830 u76 76) u96 96),Z503,Z503⟩,⟨(R u1 Z1672 1),(R Z5602 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6869,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3508⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R Z4979 u96 96),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨Z1895,Z5898,Z1895,Z1895⟩,⟨Z2682,(R Z7018 u99 99),Z2682,Z2682⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5227 u93 93),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R Z2160 u34 34),Z6400,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u121 Z2958 121),(R Z7341 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R Z4742 u76 76),Z334,Z334⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5495,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6745,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3337,(R Z7692 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4857 u76 76),Z548,Z548⟩,⟨(R u98 Z1752 98),(R Z5627 u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u57 Z2509 57),(R Z6891 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩,⟨⟨(R u65 Z849 65),Z5010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u34 34),(R Z5992 u28 28),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2749,Z7049,Z2749,Z2749⟩,Z3860⟩⟩,⟨⟨⟨Z158,(R Z4402 u93 93),Z158,Z158⟩,⟨Z1108,Z5249,Z1108,Z1108⟩,⟨Z2198,(R Z6488 u116 116),Z2198,Z2198⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7508,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4769 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,(R Z5532 u93 93),Z1391,Z1391⟩,⟨Z2330,(R Z6796 u28 28),Z2330,Z2330⟩,⟨Z3386,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z623 u15 15),(R Z4892 u76 76),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,⟨(R Z2584 u34 34),Z6916,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3670⟩,⟨⟨(R u90 Z908 90),(R Z5091 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1981 7),(R Z6076 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2792 62),(R Z7133 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4030 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R (R Z5122 u84 84) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2053 u56 56),Z6188,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2854 120),(R Z7220 u99 99),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z268,(R Z4463 u96 96),Z268,Z268⟩,⟨(R u71 Z1161 71),Z5308,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7593 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4815 u76 76) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u31 Z1558 31),(R Z5577 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u62 Z2368 62),(R Z6842 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,(R Z7838 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z696,(R Z4953 u96 96),Z696,Z696⟩,⟨(R u98 Z1857 98),Z5759,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6975 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4138 u84 84) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z6276,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u120 (R Z2927 u116 116) 120),Z7283,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4627,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5437 u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u48 Z2259 48),(R Z6724 u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7641 u116 116),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4836 u76 76) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5608 u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2440,Z6875,Z2440,Z2440⟩,Z3521⟩,⟨⟨Z811,(R Z4983 u96 96),Z811,Z811⟩,⟨Z1903,Z5930,Z1903,Z1903⟩,⟨Z2719,Z7022,Z2719,Z2719⟩,Z3805⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4318 u96 96),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1078,(R Z5233 u93 93),Z1078,Z1078⟩,⟨Z2166,(R Z6424 u99 99),Z2166,Z2166⟩,⟨(R u121 Z2962 121),(R Z7377 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4747 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u31 Z1358 31),(R (R Z5511 u93 93) u96 96),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2304,(R Z6754 u28 28),Z2304,Z2304⟩,⟨Z3355,(R Z7712 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z555,(R Z4864 u76 76),Z555,Z555⟩,⟨(R u98 Z1756 98),(R Z5639 u96 96),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u121 Z2538 121),Z6897,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩,⟨⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1952,Z6016,Z1952,Z1952⟩,⟨Z2761,Z7063,Z2761,Z2761⟩,Z3866⟩⟩,⟨⟨⟨Z162,(R Z4426 u96 96),Z162,Z162⟩,⟨(R Z1124 u94 94),Z5258,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2210,Z6516,Z2210,Z2210⟩,⟨(R u57 Z3034 57),(R Z7520 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4773 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5538 u93 93),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2339,Z6807,Z2339,Z2339⟩,⟨Z3413,(R Z7759 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z632,(R (R Z4907 u84 84) u93 93),Z632,Z632⟩,⟨Z1791,Z5700,Z1791,Z1791⟩,⟨(R u98 Z2605 98),(R Z6925 u99 99),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3689⟩,⟨⟨Z919,(R Z5098 u84 84),Z919,Z919⟩,⟨(R u7 Z1990 7),(R Z6096 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2807 126),(R (R Z7156 u99 99) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3923 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4042 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z974,(R Z5132 u84 84),Z974,Z974⟩,⟨(R u120 Z2068 120),Z6212,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2863,Z7243,Z2863,Z2863⟩⟩,⟨⟨Z287,Z4498,Z287,Z287⟩,⟨(R u71 Z1174 71),(R Z5421 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2246,(R Z6696 u116 116),Z2246,Z2246⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7613 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z473,(R (R Z4820 u76 76) u93 93),Z473,Z473⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5589 u96 96),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u126 Z2391 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R Z7851 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4966 u93 93) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨Z2668,(R Z6980 u116 116),Z2668,Z2668⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4154 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,Z5216,Z1047,Z1047⟩,⟨(R u121 Z2123 121),Z6352,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),(R Z7290 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4702,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),Z5452,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2270,Z6732,Z2270,Z2270⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7669 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z535,(R Z4843 u76 76),Z535,Z535⟩,⟨(R u98 Z1740 98),(R Z5613 u96 96),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6881 u116 116),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3528⟩,⟨⟨(R u1 Z825 1),(R Z4989 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1919 u69 69),Z5956,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2731,Z7031,Z2731,Z2731⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4370 u93 93) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5238 u96 96),Z1088,Z1088⟩,⟨(R u98 Z2177 98),(R Z6444 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7390 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1375,(R (R Z5516 u93 93) u96 96),Z1375,Z1375⟩,⟨(R Z2316 u61 61),Z6761,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3373,Z7723,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z564 16),(R Z4871 u76 76),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u98 Z1760 98),(R Z5648 u96 96),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u121 Z2547 121),Z6901,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3647⟩,⟨⟨Z877,(R Z5058 u84 84),Z877,Z877⟩,⟨(R u98 Z1957 98),Z6028,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2769,(R Z7097 u28 28),Z2769,Z2769⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4431 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨Z2219,Z6532,Z2219,Z2219⟩,⟨(R u121 Z3058 121),Z7557,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4780 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u31 Z1458 31),(R Z5546 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2346,Z6814,Z2346,Z2346⟩,⟨Z3425,(R (R Z7764 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z4912 u84 84),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1825,Z5712,Z1825,Z1825⟩,⟨Z2620,Z6929,Z2620,Z2620⟩,Z3708⟩,⟨⟨Z928,(R (R Z5105 u84 84) u93 93),Z928,Z928⟩,⟨(R u7 Z1996 7),Z6116,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),(R Z7161 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4071 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R Z5139 u84 84),Z982,Z982⟩,⟨(R Z2078 u112 112),Z6232,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 Z2908 120),(R Z7254 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z291,Z4559,Z291,Z291⟩,⟨Z1193,(R Z5426 u93 93),Z1193,Z1193⟩,⟨Z2251,Z6713,Z2251,Z2251⟩,⟨(R u62 Z3193 62),Z7623,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4826 u76 76) u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u31 (R u16 Z1609 16) 31),(R Z5596 u96 96),(R u31 (R u16 Z1609 16) 31),(R u31 (R u16 Z1609 16) 31)⟩,⟨Z2401,(R Z6865 u99 99),Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u71 Z749 71),(R Z4970 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1885,Z5858,Z1885,Z1885⟩,⟨Z2675,(R Z6995 u28 28),Z2675,Z2675⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4199 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1062,(R Z5223 u93 93),Z1062,Z1062⟩,⟨Z2131,Z6380,Z2131,Z2131⟩,⟨(R u121 Z2954 121),Z7332,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4737 u76 76) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1328 90),Z5468,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2289 u112 112),(R Z6741 u99 99),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3321,Z7681,Z3321,Z3321⟩⟩,⟨⟨(R Z543 u76 76),(R Z4850 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u98 Z1746 98),(R Z5620 u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6887,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3547⟩,⟨⟨(R u65 Z840 65),Z5004,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u69 69),Z5976,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2741 u61 61),Z7042,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4387 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1101,(R Z5243 u96 96),Z1101,Z1101⟩,⟨Z2191,(R Z6468 u99 99),Z2191,Z2191⟩,⟨(R u57 Z3020 57),Z7490,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4762 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,(R Z5523 u93 93),Z1387,Z1387⟩,⟨Z2323,(R Z6777 u116 116),Z2323,Z2323⟩,⟨Z3380,Z7729,Z3380,Z3380⟩⟩,⟨⟨Z609,(R Z4878 u76 76),Z609,Z609⟩,⟨(R u98 Z1764 98),Z5664,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2556,Z6912,Z2556,Z2556⟩,Z3661⟩,⟨⟨(R u90 Z895 90),(R Z5064 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1965,Z6048,Z1965,Z1965⟩,⟨(R u62 Z2780 62),(R Z7116 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4439 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z5277,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2228,(R Z6632 u99 99),Z2228,Z2228⟩,⟨Z3071,(R Z7566 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R Z4801 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1509 62),(R Z5553 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2354 62),Z6818,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,(R Z7823 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u16 Z653 16),(R Z4919 u84 84),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1835,Z5727,Z1835,Z1835⟩,⟨Z2632,Z6960,Z2632,Z2632⟩,Z3715⟩,⟨⟨Z942,(R (R Z5111 u84 84) u93 93),Z942,Z942⟩,⟨(R u71 Z2013 71),(R Z6144 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2836 63),(R Z7168 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z3998 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4014 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R Z5118 u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2030,Z6172,Z2030,Z2030⟩,⟨(R u63 Z2843 63),(R Z7186 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4454 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z5299,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2239 u99 99),Z6656,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3107,(R (R Z7590 u28 28) u99 99),Z3107,Z3107⟩⟩,⟨⟨Z436,(R Z4809 u76 76),Z436,Z436⟩,⟨(R u31 Z1554 31),(R Z5562 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6835,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3446,(R Z7831 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z683,Z4932,Z683,Z683⟩,⟨(R Z1842 u34 34),Z5743,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2657,(R Z6969 u116 116),Z2657,Z2657⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4131 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z992 u28 28),(R Z5155 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2097 57),(R Z6256 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u120 Z2924 120),(R (R Z7276 u99 99) u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R Z298 u69 69),Z4602,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u120 Z1212 120),(R Z5433 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2256,Z6719,Z2256,Z2256⟩,⟨(R u126 Z3201 126),Z7631,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4832 u76 76) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u1 Z1674 1),(R Z5603 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6870,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3512⟩,⟨⟨(R u48 (R u16 Z776 16) 48),(R Z4980 u96 96),(R u48 (R u16 Z776 16) 48),(R u48 (R u16 Z776 16) 48)⟩,⟨Z1897,Z5906,Z1897,Z1897⟩,⟨Z2686,(R Z7019 u99 99),Z2686,Z2686⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4223,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u69 69) u93 93),(R Z5229 u93 93),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R Z2161 u34 34),Z6404,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u121 Z2959 121),(R Z7356 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4743 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5499,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6746 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3351,(R Z7693 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z550,(R Z4859 u76 76),Z550,Z550⟩,⟨(R u98 Z1753 98),(R Z5628 u96 96),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u57 Z2512 57),(R Z6894 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3610⟩,⟨⟨(R u65 Z851 65),Z5012,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1949 u34 34),(R Z6004 u99 99),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2755,Z7050,Z2755,Z2755⟩,Z3861⟩⟩,⟨⟨⟨Z159,(R Z4405 u93 93),Z159,Z159⟩,⟨Z1109,Z5250,Z1109,Z1109⟩,⟨Z2204,Z6492,Z2204,Z2204⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7510 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4770 u76 76) u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1392 u95 95),(R Z5534 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2332,(R Z6799 u99 99),Z2332,Z2332⟩,⟨Z3388,(R (R Z7753 u28 28) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R Z625 u15 15),(R Z4899 u76 76),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1788,Z5683,Z1788,Z1788⟩,⟨(R Z2585 u34 34),Z6919,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3672⟩,⟨⟨(R u90 Z910 90),(R Z5092 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1984 7),Z6080,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4031 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R (R Z5123 u84 84) u96 96),Z969,Z969⟩,⟨Z2057,Z6192,Z2057,Z2057⟩,⟨(R u120 Z2855 120),Z7224,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z269,Z4474,Z269,Z269⟩,⟨(R u71 Z1165 71),(R (R Z5418 u93 93) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2243 48),Z6680,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3120 u122 122),(R Z7594 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z462,(R (R Z4816 u76 76) u93 93),Z462,Z462⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5579 u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u126 Z2380 126),(R Z6843 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3469,(R Z7844 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4955,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u98 Z1859 98),Z5766,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6976,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4142 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1032,(R Z5208 u93 93),Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z6284,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 Z2928 120),(R Z7285 u116 116),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4630,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5438 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u48 Z2260 48),Z6727,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7648 u28 28),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4839 u76 76),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u65 Z1703 65),(R Z5609 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6876 u116 116),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3522⟩,⟨⟨(R u1 Z814 1),(R Z4985 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,Z5934,Z1905,Z1905⟩,⟨Z2722,Z7024,Z2722,Z2722⟩,Z3818⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4319 u96 96),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1079,(R Z5235 u96 96),Z1079,Z1079⟩,⟨(R u98 Z2171 98),Z6428,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z2963 121),(R Z7378 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4749 u76 76),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u31 Z1359 31),(R (R Z5512 u93 93) u96 96),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2306,(R Z6757 u99 99),Z2306,Z2306⟩,⟨Z3357,(R Z7713 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z557 16),(R Z4866 u76 76),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u98 Z1757 98),(R Z5641 u96 96),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u121 Z2541 121),Z6898,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3642⟩,⟨⟨Z859,Z5021,Z859,Z859⟩,⟨Z1954,Z6020,Z1954,Z1954⟩,⟨Z2764,Z7064,Z2764,Z2764⟩,Z3868⟩⟩,⟨⟨⟨Z163,(R Z4427 u96 96),Z163,Z163⟩,⟨(R Z1126 u94 94),Z5260,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,Z6520,Z2212,Z2212⟩,⟨(R u121 Z3046 121),(R (R Z7529 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4774 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 Z1448 31),(R Z5542 u93 93),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨Z2342,(R Z6808 u28 28),Z2342,Z2342⟩,⟨Z3415,(R Z7760 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z638,(R (R Z4908 u84 84) u96 96),Z638,Z638⟩,⟨Z1818,Z5708,Z1818,Z1818⟩,⟨(R (R Z2608 u116 116) u122 122),Z6926,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3691⟩,⟨⟨Z921,(R Z5100 u84 84),Z921,Z921⟩,⟨(R u7 Z1992 7),Z6100,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7157 u99 99),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4043 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,(R Z5133 u84 84),Z976,Z976⟩,⟨Z2069,Z6216,Z2069,Z2069⟩,⟨Z2864,(R Z7246 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z288,Z4506,Z288,Z288⟩,⟨(R Z1177 u95 95),(R Z5422 u93 93),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u48 Z2247 48),(R Z6704 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7614 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4821 u76 76) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5592 u96 96),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u126 Z2393 126),(R Z6847 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,(R Z7852 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4967 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1876,Z5790,Z1876,Z1876⟩,⟨Z2669,(R Z6985 u99 99),Z2669,Z2669⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4166 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,Z5218,Z1049,Z1049⟩,⟨(R u121 Z2125 121),Z6356,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),(R Z7292 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4733 u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1316 90),Z5454,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2271,Z6735,Z2271,Z2271⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7671 u99 99) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z538,(R Z4844 u76 76),Z538,Z538⟩,⟨(R u98 Z1741 98),(R Z5615 u96 96),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6883 u116 116),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3531⟩,⟨⟨(R u1 Z827 1),Z4992,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1920 u69 69),Z5960,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2735,(R Z7032 u116 116),Z2735,Z2735⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4371 u93 93) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,(R Z5239 u96 96),Z1089,Z1089⟩,⟨(R u98 Z2180 98),Z6448,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7392,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4756 u76 76) u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1376,(R (R Z5517 u93 93) u96 96),Z1376,Z1376⟩,⟨(R Z2318 u61 61),(R Z6762 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3375,(R Z7725 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z570 u28 28),(R Z4872 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u98 Z1761 98),Z5653,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u121 Z2548 121),Z6904,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3649⟩,⟨⟨Z880,(R (R Z5059 u84 84) u93 93),Z880,Z880⟩,⟨(R u98 Z1961 98),Z6032,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2770,(R Z7100 u99 99),Z2770,Z2770⟩,Z3876⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4434 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1132 7),Z5269,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2221,(R Z6552 u28 28),Z2221,Z2221⟩,⟨(R u121 Z3059 121),(R Z7559 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4782 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u31 Z1459 31),(R Z5547 u93 93),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2347,Z6815,Z2347,Z2347⟩,⟨Z3427,(R (R Z7766 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4915 u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1826,Z5713,Z1826,Z1826⟩,⟨Z2623,Z6931,Z2623,Z2623⟩,Z3710⟩,⟨⟨Z938,(R (R Z5106 u84 84) u93 93),Z938,Z938⟩,⟨(R u7 Z1997 7),Z6120,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z7163,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,(R Z5148 u84 84),Z983,Z983⟩,⟨Z2083,Z6240,Z2083,Z2083⟩,⟨(R u120 Z2912 120),(R (R Z7255 u28 28) u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z293,Z4567,Z293,Z293⟩,⟨Z1203,(R Z5427 u93 93),Z1203,Z1203⟩,⟨Z2252,Z6714,Z2252,Z2252⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7625 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4827 u76 76) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u31 (R u16 Z1614 16) 31),(R Z5598 u96 96),(R u31 (R u16 Z1614 16) 31),(R u31 (R u16 Z1614 16) 31)⟩,⟨(R u48 Z2402 48),(R Z6866 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3503⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z4971 u93 93),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1888,Z5874,Z1888,Z1888⟩,⟨Z2676,(R Z6997 u28 28),Z2676,Z2676⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4203 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z5224 u93 93),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z2136,Z6384,Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z7333 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4738 u76 76) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5473,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6742,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3322,Z7682,Z3322,Z3322⟩⟩,⟨⟨(R Z544 u76 76),(R Z4851 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u98 Z1749 98),(R Z5621 u96 96),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6888,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3548⟩,⟨⟨(R u65 Z843 65),Z5006,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨(R Z2743 u61 61),(R Z7043 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4390 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1102,(R Z5245 u96 96),Z1102,Z1102⟩,⟨Z2193,Z6472,Z2193,Z2193⟩,⟨(R u57 Z3021 57),(R Z7491 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4763 u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1388 u95 95),(R Z5524 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2325,Z6793,Z2325,Z2325⟩,⟨Z3382,(R (R Z7749 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z618,(R Z4881 u76 76),Z618,Z618⟩,⟨Z1767,Z5667,Z1767,Z1767⟩,⟨Z2560,Z6913,Z2560,Z2560⟩,Z3663⟩,⟨⟨Z897,(R Z5071 u84 84),Z897,Z897⟩,⟨(R u98 Z1968 98),Z6052,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u62 Z2781 62),(R Z7126 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4446 u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z5283,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2234,(R Z6636 u99 99),Z2234,Z2234⟩,⟨(R Z3092 u64 64),(R Z7568 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4802 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1510 62),(R Z5554 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2356 62),(R Z6819 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3439,(R (R Z7825 u99 99) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u16 Z654 16),(R Z4923 u93 93),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1836,Z5728,Z1836,Z1836⟩,⟨Z2634,(R Z6961 u28 28),Z2634,Z2634⟩,Z3716⟩,⟨⟨Z943,(R (R Z5113 u84 84) u93 93),Z943,Z943⟩,⟨(R u71 Z2018 71),Z6148,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2837,(R Z7170 u116 116),Z2837,Z2837⟩,(R (R Z3999 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4018 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R Z5119 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u48 Z2035 48),Z6180,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2848 u56 56),Z7216,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z247,(R Z4455 u96 96),Z247,Z247⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5301,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2240 u99 99),Z6664,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3116,(R Z7591 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z440,(R (R (R Z4813 u76 76) u93 93) u96 96),Z440,Z440⟩,⟨(R u31 Z1555 31),(R Z5564 u93 93),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u62 Z2365 62),(R Z6837 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3447,(R Z7835 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z685,Z4935,Z685,Z685⟩,⟨(R Z1844 u34 34),Z5748,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6971,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4134 u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z995 u28 28),(R Z5178 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u57 Z2099 57),(R Z6268 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u120 (R Z2925 u116 116) 120),Z7279,(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4603,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1224 120),(R Z5434 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2257,Z6720,Z2257,Z2257⟩,⟨(R u126 Z3202 126),Z7637,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4833 u76 76) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5604 u96 96),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u63 Z2413 63),(R Z6872 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3517⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R Z4981 u96 96),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨Z1899,Z5910,Z1899,Z1899⟩,⟨(R Z2687 u56 56),(R (R Z7020 u99 99) u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3795⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4231,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1076,(R Z5230 u93 93),Z1076,Z1076⟩,⟨(R Z2162 u34 34),Z6408,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u121 Z2960 121),(R Z7358 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4745 u76 76),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1341,(R (R Z5509 u93 93) u96 96),Z1341,Z1341⟩,⟨Z2295,Z6751,Z2295,Z2295⟩,⟨Z3352,(R Z7694 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z551 16),(R Z4862 u76 76),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u98 Z1754 98),(R Z5630 u96 96),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u57 Z2518 57),Z6895,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩,⟨⟨(R u65 Z853 65),Z5013,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1950 u34 34),Z6008,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2757,(R Z7051 u116 116),Z2757,Z2757⟩,Z3862⟩⟩,⟨⟨⟨Z160,(R Z4422 u96 96),Z160,Z160⟩,⟨Z1114,Z5254,Z1114,Z1114⟩,⟨Z2207,(R Z6508 u99 99),Z2207,Z2207⟩,⟨(R u57 Z3032 57),(R Z7512 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R (R Z4771 u76 76) u96 96),Z387,Z387⟩,⟨(R Z1393 u95 95),(R Z5536 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2334,Z6802,Z2334,Z2334⟩,⟨Z3390,(R Z7755 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z626,(R Z4904 u84 84),Z626,Z626⟩,⟨Z1789,Z5693,Z1789,Z1789⟩,⟨(R Z2586 u34 34),Z6920,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3675⟩,⟨⟨(R Z913 u84 84),(R Z5094 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),Z6084,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2803 126),(R Z7153 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4034 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R (R Z5125 u84 84) u96 96),Z971,Z971⟩,⟨(R u120 Z2059 120),(R Z6196 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2857 120),(R Z7225 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z270,Z4478,Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z5419 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2244,(R Z6684 u116 116),Z2244,Z2244⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7595 u28 28) u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4817 u76 76) u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5587 u96 96),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u126 Z2382 126),(R Z6844 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3470,(R Z7848 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4960,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1862,Z5774,Z1862,Z1862⟩,⟨(R (R Z2664 u99 99) u116 116),Z6978,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3758⟩⟩,⟨⟨⟨Z35,(R Z4150 u84 84),Z35,Z35⟩,⟨Z1044,(R Z5209 u96 96),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R Z6288 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 (R Z2929 u116 116) 120),Z7287,(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4635,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5439 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u48 Z2261 48),(R Z6729 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R (R Z7650 u28 28) u116 116),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z531,(R Z4840 u76 76),Z531,Z531⟩,⟨(R u65 Z1704 65),(R Z5611 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2449 u112 112),Z6878,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3524⟩,⟨⟨(R u1 Z817 1),(R Z4986 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,Z5942,Z1911,Z1911⟩,⟨Z2723,Z7026,Z2723,Z2723⟩,Z3820⟩⟩,⟨⟨⟨Z88,Z4350,Z88,Z88⟩,⟨Z1080,(R Z5236 u96 96),Z1080,Z1080⟩,⟨(R u98 Z2173 98),Z6432,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7380 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4753 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,(R (R Z5513 u93 93) u96 96),Z1369,Z1369⟩,⟨Z2310,Z6759,Z2310,Z2310⟩,⟨Z3359,(R Z7714 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z559 16),(R Z4868 u76 76),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u98 Z1758 98),(R Z5643 u96 96),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u121 Z2542 121),(R Z6899 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3644⟩,⟨⟨Z864,Z5030,Z864,Z864⟩,⟨(R u98 Z1955 98),(R Z6021 u116 116),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2766,(R Z7066 u116 116),Z2766,Z2766⟩,Z3873⟩⟩,⟨⟨⟨Z164,(R Z4429 u96 96),Z164,Z164⟩,⟨(R Z1127 u94 94),Z5262,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2214,Z6524,Z2214,Z2214⟩,⟨(R u121 Z3047 121),(R Z7548 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4775 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u31 Z1449 31),(R Z5543 u93 93),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨Z2344,(R Z6811 u99 99),Z2344,Z2344⟩,⟨Z3422,(R (R Z7761 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z4910 u84 84),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1823,Z5709,Z1823,Z1823⟩,⟨Z2613,Z6927,Z2613,Z2613⟩,Z3696⟩,⟨⟨Z922,(R (R (R Z5102 u84 84) u93 93) u96 96),Z922,Z922⟩,⟨(R u7 Z1993 7),Z6104,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7158,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4067 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z977,(R Z5136 u84 84),Z977,Z977⟩,⟨(R u120 Z2072 120),Z6224,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2877 u127 127),(R (R Z7250 u28 28) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z289,Z4523,Z289,Z289⟩,⟨Z1182,(R Z5423 u93 93),Z1182,Z1182⟩,⟨(R u48 Z2248 48),Z6708,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u62 Z3191 62),(R Z7615 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4822 u76 76) u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u31 (R Z1574 u15 15) 31),(R Z5593 u96 96),(R u31 (R Z1574 u15 15) 31),(R u31 (R Z1574 u15 15) 31)⟩,⟨(R u126 Z2394 126),(R Z6863 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3498⟩,⟨⟨(R u71 Z742 71),(R Z4968 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1877,Z5792,Z1877,Z1877⟩,⟨Z2670,Z6988,Z2670,Z2670⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,Z5220,Z1053,Z1053⟩,⟨(R u121 Z2126 121),Z6360,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),(R Z7322 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4734 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1317 90),Z5459,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2276,Z6737,Z2276,Z2276⟩,⟨Z3318,(R Z7676 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),(R Z4847 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u98 Z1743 98),(R Z5617 u96 96),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2453 u127 127),Z6884,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3545⟩,⟨⟨(R u1 Z828 1),Z4993,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1921 u69 69),Z5964,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2738,Z7035,Z2738,Z2738⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4379 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1097,(R Z5241 u96 96),Z1097,Z1097⟩,⟨(R Z2185 u122 122),Z6452,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3018,(R Z7393 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4758 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1377,(R (R Z5519 u93 93) u96 96),Z1377,Z1377⟩,⟨(R Z2319 u61 61),(R Z6772 u99 99),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3376,Z7727,Z3376,Z3376⟩⟩,⟨⟨Z599,(R Z4874 u76 76),Z599,Z599⟩,⟨(R u98 Z1762 98),Z5659,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u121 Z2550 121),Z6905,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3651⟩,⟨⟨(R Z885 u26 26),(R (R Z5060 u84 84) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u98 Z1962 98),Z6036,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2772,(R Z7105 u116 116),Z2772,Z2772⟩,Z3877⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4435 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),Z5273,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2222,(R Z6560 u28 28),Z2222,Z2222⟩,⟨(R u121 Z3060 121),Z7561,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4799 u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 Z1461 31),(R Z5549 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2348,(R Z6816 u116 116),Z2348,Z2348⟩,⟨Z3428,(R Z7819 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z4916 u84 84),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1827,Z5715,Z1827,Z1827⟩,⟨Z2626,Z6955,Z2626,Z2626⟩,Z3712⟩,⟨⟨Z940,(R (R Z5107 u84 84) u93 93),Z940,Z940⟩,⟨(R u71 Z2007 71),Z6124,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),(R Z7165 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R Z5151 u84 84),Z986,Z986⟩,⟨(R u57 Z2086 57),Z6244,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2913 120),(R Z7273 u99 99),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z294 u69 69),Z4570,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1205 u56 56),(R Z5429 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u48 Z2253 48),Z6715,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u126 Z3195 126),Z7627,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4828 u76 76) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u16 Z1620 16),(R Z5599 u96 96),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R (R Z6867 u99 99) u116 116),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3505⟩,⟨⟨(R u16 Z770 16),(R Z4975 u93 93),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1893,Z5878,Z1893,Z1893⟩,⟨Z2680,(R (R Z6999 u28 28) u116 116),Z2680,Z2680⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4206,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u69 69),(R Z5225 u93 93),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z2157 u34 34),Z6392,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u121 Z2956 121),Z7338,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4739 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5482,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6743,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3326,(R Z7683 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z545,(R Z4853 u76 76),Z545,Z545⟩,⟨(R u98 Z1750 98),(R Z5623 u96 96),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6889,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3550⟩,⟨⟨(R u65 Z845 65),Z5007,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1927,Z5984,Z1927,Z1927⟩,⟨(R Z2744 u61 61),(R Z7046 u99 99),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R Z4391 u93 93),Z141,Z141⟩,⟨Z1103,Z5247,Z1103,Z1103⟩,⟨Z2194,Z6476,Z2194,Z2194⟩,⟨(R u57 Z3022 57),Z7497,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4764 u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1389 u95 95),(R Z5528 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2326,Z6794,Z2326,Z2326⟩,⟨Z3384,(R (R Z7750 u28 28) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R Z620 u15 15),(R Z4889 u76 76),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1773,Z5668,Z1773,Z1773⟩,⟨(R Z2581 u34 34),Z6914,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3665⟩,⟨⟨(R u90 Z899 90),(R (R Z5088 u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1974,Z6056,Z1974,Z1974⟩,⟨(R u62 Z2789 62),(R (R Z7130 u28 28) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4447 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5286,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2236 u99 99),(R Z6644 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7578 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4803 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1515 62),(R Z5557 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2358 62),Z6824,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,(R Z7827 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4924 u96 96),Z657,Z657⟩,⟨Z1837,Z5730,Z1837,Z1837⟩,⟨Z2635,(R Z6964 u99 99),Z2635,Z2635⟩,Z3718⟩,⟨⟨Z954,(R (R Z5115 u84 84) u96 96),Z954,Z954⟩,⟨(R u71 Z2019 71),Z6152,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2838,(R Z7172 u116 116),Z2838,Z2838⟩,(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4026 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R (R Z5121 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u48 Z2041 48),Z6184,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u120 Z2852 120),(R Z7217 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z267,(R Z4462 u96 96),Z267,Z267⟩,⟨(R u71 Z1158 71),Z5303,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2241 u99 99),(R Z6668 u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7592 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z453,(R (R Z4814 u76 76) u93 93),Z453,Z453⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5572 u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u62 Z2367 62),(R (R Z6841 u28 28) u99 99),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3449,Z7837,Z3449,Z3449⟩⟩,⟨⟨Z687,(R Z4952 u93 93),Z687,Z687⟩,⟨(R u98 Z1855 98),Z5753,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2661 u116 116),(R Z6972 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4135 u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z996 u28 28),(R Z5181 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2112 121),Z6272,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7281 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4614,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5435 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2258,(R Z6721 u28 28),Z2258,Z2258⟩,⟨(R u126 Z3207 126),Z7639,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z517,(R (R Z4834 u76 76) u96 96),Z517,Z517⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5606 u96 96),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2438,Z6874,Z2438,Z2438⟩,Z3519⟩,⟨⟨(R u16 (R Z779 u15 15) 16),(R Z4982 u96 96),(R u16 (R Z779 u15 15) 16),(R u16 (R Z779 u15 15) 16)⟩,⟨Z1902,(R Z5926 u99 99),Z1902,Z1902⟩,⟨(R Z2691 u56 56),(R Z7021 u99 99),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4315 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z5231 u93 93),Z1077,Z1077⟩,⟨(R u98 Z2164 98),(R Z6412 u28 28),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u121 Z2961 121),(R (R Z7360 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4746 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u31 Z1352 31),(R (R Z5510 u93 93) u96 96),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2297,Z6753,Z2297,Z2297⟩,⟨Z3353,(R (R Z7695 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z553 16),(R Z4863 u76 76),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u98 Z1755 98),(R Z5638 u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u121 Z2535 121),Z6896,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨(R u65 Z854 65),Z5017,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1951 98),Z6012,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2758,(R Z7061 u99 99),Z2758,Z2758⟩,Z3863⟩⟩,⟨⟨⟨Z161,(R Z4425 u96 96),Z161,Z161⟩,⟨(R Z1123 u94 94),Z5256,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2209,Z6512,Z2209,Z2209⟩,⟨(R u57 Z3033 57),Z7518,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4772 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1424 90),(R Z5537 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2336,(R Z6804 u116 116),Z2336,Z2336⟩,⟨Z3412,(R (R Z7757 u28 28) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z629,(R Z4906 u84 84),Z629,Z629⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨(R u98 Z2596 98),(R Z6922 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3677⟩,⟨⟨Z917,(R Z5097 u84 84),Z917,Z917⟩,⟨(R u7 Z1987 7),Z6092,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2806 126),(R Z7154 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4035 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z5128 u84 84),Z973,Z973⟩,⟨(R u120 Z2062 120),(R Z6208 u99 99),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2858 120),(R Z7236 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z285,Z4482,Z285,Z285⟩,⟨(R u71 Z1171 71),(R Z5420 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,Z6688,Z2245,Z2245⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7596 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4818 u76 76) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u31 Z1564 31),(R Z5588 u96 96),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u126 Z2384 126),(R Z6845 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,(R Z7849 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4961,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5775,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R Z2665 u99 99),Z6979,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4151 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5211,Z1046,Z1046⟩,⟨(R u121 Z2121 121),Z6292,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z7288 u116 116),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4674,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5441 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2262,Z6731,Z2262,Z2262⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7667 u99 99),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z532,(R Z4841 u76 76),Z532,Z532⟩,⟨(R u98 Z1739 98),(R Z5612 u96 96),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6879 u116 116),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3525⟩,⟨⟨(R u1 Z823 1),(R Z4987 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,Z5950,Z1914,Z1914⟩,⟨Z2729,(R Z7029 u116 116),Z2729,Z2729⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4362,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5237 u96 96),Z1082,Z1082⟩,⟨Z2175,Z6440,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7381 u99 99) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,(R (R Z5515 u93 93) u96 96),Z1370,Z1370⟩,⟨Z2313,Z6760,Z2313,Z2313⟩,⟨Z3372,(R (R Z7716 u99 99) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z561,(R Z4870 u76 76),Z561,Z561⟩,⟨(R u98 Z1759 98),(R Z5645 u96 96),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u121 Z2544 121),Z6900,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3645⟩,⟨⟨Z868,Z5049,Z868,Z868⟩,⟨(R u98 Z1956 98),(R Z6024 u116 116),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2767,Z7096,Z2767,Z2767⟩,Z3874⟩⟩,⟨⟨⟨Z166,(R Z4430 u96 96),Z166,Z166⟩,⟨(R Z1128 u94 94),Z5264,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2216,(R Z6528 u116 116),Z2216,Z2216⟩,⟨(R u121 Z3048 121),(R (R Z7550 u99 99) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4778 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u31 Z1450 31),(R Z5545 u93 93),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2345,Z6813,Z2345,Z2345⟩,⟨Z3424,(R Z7763 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z647 u69 69),(R Z4911 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1824,Z5711,Z1824,Z1824⟩,⟨Z2619,Z6928,Z2619,Z2619⟩,Z3707⟩,⟨⟨Z926,(R (R Z5104 u84 84) u93 93),Z926,Z926⟩,⟨(R u7 Z1995 7),Z6108,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7159,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4070 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z5138 u84 84),Z980,Z980⟩,⟨(R u120 Z2075 120),(R Z6228 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2907 120),(R Z7253 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z290,Z4554,Z290,Z290⟩,⟨Z1187,(R Z5425 u93 93),Z1187,Z1187⟩,⟨(R u48 Z2249 48),(R Z6712 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u62 Z3192 62),(R (R Z7616 u99 99) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z484,(R (R Z4824 u76 76) u93 93),Z484,Z484⟩,⟨(R u31 Z1608 31),(R Z5594 u96 96),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R Z2396 u112 112),(R Z6864 u99 99),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3500⟩,⟨⟨(R u71 Z746 71),(R Z4969 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,Z5855,Z1879,Z1879⟩,⟨Z2674,(R Z6990 u116 116),Z2674,Z2674⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4182 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R (R Z5222 u93 93) u96 96),Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R Z6376 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7329,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4736 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1322 90),Z5467,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2282,(R Z6738 u28 28),Z2282,Z2282⟩,⟨Z3319,(R Z7680 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z541 u76 76),(R Z4849 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u98 Z1744 98),(R Z5619 u96 96),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u48 (R u16 Z2461 16) 48),Z6885,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3546⟩,⟨⟨(R u1 Z830 1),Z5002,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1922 u69 69),Z5968,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2740 u61 61),Z7040,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4383 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1098,(R Z5242 u96 96),Z1098,Z1098⟩,⟨Z2189,(R Z6456 u28 28),Z2189,Z2189⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7396,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4759 u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,(R Z5522 u93 93),Z1381,Z1381⟩,⟨(R Z2320 u61 61),Z6774,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3378,(R Z7728 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z606,(R Z4877 u76 76),Z606,Z606⟩,⟨(R u98 Z1763 98),Z5663,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u121 Z2551 121),Z6911,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3656⟩,⟨⟨(R Z889 u26 26),(R Z5063 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u98 Z1963 98),Z6040,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 Z2777 62),Z7107,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4438 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5275,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2225,(R (R Z6564 u28 28) u116 116),Z2225,Z2225⟩,⟨(R Z3069 u127 127),(R Z7562 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4800 u76 76) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1504 62),(R Z5551 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6817,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3430,(R (R Z7821 u99 99) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z652,(R Z4917 u84 84),Z652,Z652⟩,⟨Z1828,Z5720,Z1828,Z1828⟩,⟨Z2631,(R Z6957 u116 116),Z2631,Z2631⟩,Z3713⟩,⟨⟨Z941,(R (R Z5109 u84 84) u93 93),Z941,Z941⟩,⟨(R u71 Z2012 71),Z6128,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,Z7167,Z2825,Z2825⟩,(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z5152 u84 84),Z989,Z989⟩,⟨(R u57 Z2089 57),Z6248,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2914 120),(R Z7274 u99 99),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z295 u69 69),Z4582,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1206 u56 56),(R Z5431 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2254 48),Z6717,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 Z3197 126),(R Z7628 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,(R (R Z4829 u76 76) u96 96),Z493,Z493⟩,⟨Z1659,(R Z5600 u96 96),Z1659,Z1659⟩,⟨(R u48 Z2406 48),(R Z6868 u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3506⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R Z4977 u93 93),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨Z1894,Z5890,Z1894,Z1894⟩,⟨Z2681,(R Z7016 u99 99),Z2681,Z2681⟩,Z3782⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4211,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1073 u69 69) u93 93),(R Z5226 u93 93),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨Z2159,(R Z6396 u116 116),Z2159,Z2159⟩,⟨(R u121 Z2957 121),Z7340,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4740 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5483,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2292 u76 76),Z6744,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3328,(R (R Z7690 u28 28) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z547 16),(R Z4855 u76 76),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u98 Z1751 98),(R Z5626 u96 96),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2507,Z6890,Z2507,Z2507⟩,Z3551⟩,⟨⟨(R u65 Z847 65),Z5008,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,Z5988,Z1928,Z1928⟩,⟨(R Z2745 u61 61),Z7048,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3859⟩⟩,⟨⟨⟨Z156,(R Z4399 u93 93),Z156,Z156⟩,⟨Z1105,Z5248,Z1105,Z1105⟩,⟨Z2196,Z6484,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7499 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4766 u76 76) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1390 u95 95),(R Z5530 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2328,Z6795,Z2328,Z2328⟩,⟨Z3385,(R (R Z7751 u28 28) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R Z621 u15 15),(R Z4890 u76 76),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1779,Z5670,Z1779,Z1779⟩,⟨Z2582,(R Z6915 u116 116),Z2582,Z2582⟩,Z3668⟩,⟨⟨(R u90 Z907 90),(R (R Z5089 u84 84) u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1977,Z6060,Z1977,Z1977⟩,⟨(R u62 Z2790 62),(R Z7132 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4450 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5288,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2237 u99 99),(R (R Z6648 u99 99) u116 116),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7584,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4805 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1516 62),(R Z5560 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6829 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3443,(R (R Z7828 u99 99) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u16 Z663 16),Z4926,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1838,Z5739,Z1838,Z1838⟩,⟨Z2637,Z6965,Z2637,Z2637⟩,Z3719⟩,⟨⟨Z958,(R (R Z5116 u84 84) u96 96),Z958,Z958⟩,⟨(R u71 Z2023 71),Z6160,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2839 63),Z7183,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4006 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37901 ok37901)
