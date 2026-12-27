import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s38840 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7453277329477995986980) (lf 90117)) (node (lf 15235113123) (lf 1117019160485757030) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 109964048269376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 6051252709085342334988) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552868493) (lf 3342703) (lf 936849889374634032) (lf 112711552868493)) (node (lf 97318390292621) (lf 9150566931048665137180) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 136353669906516) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648386740299874350) (lf 7305631310497920057364) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14161240211) (lf 112155286634507) (lf 8560226109981379395658) (lf 14161240211)) (node (lf 12550824099) (lf 1144040757645852712) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726246480931749908) (lf 720658412006014998) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956185305) (lf 7969732112650693017622) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86322065875085) (lf 12482723851) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719620923834398) (lf 109956934729780) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6241755165) (lf 1103509463866605616) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 6125057710773940551712) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3342663) (lf 8560199067492894195748) (lf 1204359)) (node (lf 56627600613411) (lf 1116978477548240924) (lf 56627600613411) (lf 56627600613411)) (node (lf 8486430125394151096454) (lf 9372062987713613070400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8781695141208057757862) (lf 8560036924712169029644) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9961593105864873607178) (lf 3219847) (lf 8560289146082511536176) (lf 9961593105864873607178)) (node (lf 8707709974640019669132) (lf 102258474123304) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 126458467762266) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 8191102047635353419796) (lf 1007699) (lf 1007699))) (node (node (lf 954848892909928580) (lf 837764092583575563) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259559) (lf 8043618180232095678508) (lf 12819259559) (lf 12819259559)) (node (lf 103367511432038939215151174) (lf 936836691275677728) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105589) (lf 972878684648833046) (lf 2105589) (lf 2105589))) (node (node (lf 2080595991) (lf 12886007872) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 6711590964) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530023070) (lf 134704133701700) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522841) (lf 8191102054232423186464) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 891813892429758502) (lf 4630618117)) (node (lf 3288670245) (lf 981870486713958428) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 139651399532616) (lf 5973352521) (lf 5973352521)) (node (lf 13282196222757367775272) (lf 909828289194442764) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1187857) (lf 9060122635) (lf 1044943977549987910) (lf 1187857)) (node (lf 16040468655) (lf 981886979388424232) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 720652914447876108) (lf 16040714439) (lf 16040714439)) (node (lf 1108019663920054450) (lf 7674737328758622568468) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 729121) (lf 116557292929076) (lf 729121) (lf 729121)) (node (lf 34638576050203) (lf 116559775957036) (lf 34638576050203) (lf 34638576050203)) (node (lf 991321) (lf 1103509463061299236) (lf 991321) (lf 991321)) (node (lf 141304358756543) (lf 7305631313796454940698) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1318945) (lf 13690830859) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 1144050653250650164) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040483) (lf 1103509466953613406) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 1044936279357980704) (lf 3309863) (lf 3309863)))) (node (node (node (lf 221195) (lf 3342691) (lf 8560262118987189125158) (lf 221195)) (node (lf 12550758563) (lf 9371810766343270563868) (lf 12550758563) (lf 12550758563)) (node (lf 12175256455500821782538) (lf 136353133035596) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15235375275) (lf 6272568606372032331796) (lf 15235375275) (lf 15235375275))) (node (node (lf 14027202705) (lf 85770967367708) (lf 972886377069330500) (lf 14027202705)) (node (lf 106114751783085) (lf 1117004865827602472) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 1103469879568367636) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 6051252714582900473878) (lf 16712130791) (lf 16712130791))) (node (node (lf 6862900449933387776138) (lf 864793392096739386) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 864793387331960884) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 1103512761730449446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3219847) (lf 7674638252865355120666) (lf 3219847) (lf 3219847))) (node (node (lf 105563922071696) (lf 1106006) (lf 105563922071696) (lf 105563922071696)) (node (lf 5033746499) (lf 981886979388653626) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280612) (lf 8191020978444014092300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 6494001601647080685604) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3506497) (lf 8560081973902582349860) (lf 286731)) (node (lf 29140078370853) (lf 16644137080) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 8043735284817523802176) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288199) (lf 7453205258689818394636) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552966797) (lf 3473779) (lf 1071957878195994672) (lf 112711552966797)) (node (lf 130303739125925) (lf 9372062967922403770396) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 14630469718) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911055) (lf 8560009907512451268628) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801122323) (lf 5771689995) (lf 8560289163674697580624) (lf 46732801122323)) (node (lf 1387172460461703188) (lf 837764092583641132) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1098997070630109332) (lf 134702523662358) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854497302812360920) (lf 7969741119849947774998) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103914654638221) (lf 1144016568389681163) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405471) (lf 981896874993221684) (lf 106115691405471) (lf 106115691405471)) (node (lf 6376054863) (lf 134703731900490) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 738678304382681120) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3342667) (lf 8191327236412815376420) (lf 1597579)) (node (lf 1324114368627277863) (lf 7084324429206577840156) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7305676342096147333132) (lf 1908841) (lf 1908841))) (node (node (lf 1433745) (lf 3441021) (lf 999903583229689918) (lf 1433745)) (node (lf 3288719399) (lf 116553870114856) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 15435874404) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 828759098391920660) (lf 679987) (lf 679987))) (node (node (lf 5838725143) (lf 981879282806915083) (lf 5838725143) (lf 5838725143)) (node (lf 16577454247) (lf 105564659515436) (lf 16577454247) (lf 16577454247)) (node (lf 66526426882133) (lf 1044923082735419424) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007229) (lf 936831191234412566) (lf 2007229) (lf 2007229))) (node (node (lf 6375596055) (lf 1144019867529101376) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 139646433148980) (lf 175926223028272) (lf 175926223028272)) (node (lf 6376071249) (lf 1103496271203270726) (lf 6376071249) (lf 6376071249)) (node (lf 3277083) (lf 828759099197227040) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 999900283486847014) (lf 11074183301)) (node (lf 10920940892388331929636) (lf 1144000075715215388) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128107132035271) (lf 9150539935839179931724) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638249672) (lf 7453340366678639755276) (lf 15638249672) (lf 15638249672))) (node (node (lf 5435957261) (lf 774704900767711243) (lf 999910180299456586) (lf 5435957261)) (node (lf 12819226791) (lf 918839882200645672) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 765688910721662988) (lf 5436448841) (lf 5436448841)) (node (lf 958549) (lf 7969903248337021779988) (lf 958549) (lf 958549))) (node (node (lf 50031738740763) (lf 5771788299) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957843482) (lf 11543429164) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16644776148) (lf 1103478676869480486) (lf 16644776148) (lf 16644776148)) (node (lf 1153061708850118878) (lf 6493992588950267789338) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 270365) (lf 116554004594699) (lf 270365) (lf 270365)) (node (lf 141300197695649) (lf 105565599039546) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892579) (lf 5903624713299868942348) (lf 1892579) (lf 1892579)) (node (lf 3195179) (lf 1044923081460056096) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1269899) (lf 3457381) (lf 7674638261661448142890) (lf 1269899)) (node (lf 26941055131661) (lf 112160655638556) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 116554944135252) (lf 120410282221763) (lf 120410282221763)) (node (lf 129757540335786) (lf 7969669061156398088212) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1812111379) (lf 10469212171) (lf 972891874627551300) (lf 1812111379)) (node (lf 97318457409680) (lf 14227767336) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 1103478675661520916) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 7010483406417541988374) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539877081226) (lf 918836583665713163) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 981886979388424244) (lf 12953559197) (lf 12953559197)) (node (lf 122060489179290) (lf 1103490771766001706) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326211) (lf 936849887898239002) (lf 3326211) (lf 3326211))) (node (node (lf 6644080675) (lf 139646433148939) (lf 6644080675) (lf 6644080675)) (node (lf 15235342531) (lf 981886980059775034) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 6051207673089068548108) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 8191102056431446442020) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 972878685588357156) (lf 548899)) (node (lf 55528894341157) (lf 774704900767809564) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504451858498) (lf 1116998268757917760) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 131407143526567) (lf 828752500785184780) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980976582794) (lf 3375481) (lf 972874282441408560) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 918828887084204072) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756332400842) (lf 139646433263702) (lf 129756332400842) (lf 129756332400842)) (node (lf 140203773452495) (lf 828752501322055700) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704687637) (lf 1105960) (lf 5704687637) (lf 5704687637)) (node (lf 12416606375) (lf 94563771777068) (lf 12416606375) (lf 12416606375)) (node (lf 52232775720983) (lf 1103500666028621846) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854496202495295672) (lf 828759098526138390) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 846764701413228684) (lf 954868679756480523) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 140200686117039) (lf 1144026463994478644) (lf 140200686117039) (lf 140200686117039)) (node (lf 52232909938767) (lf 134705745166440) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 7969732118148251156512) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 8781650068370359042084) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 774704904525938716) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 1144024264971305032) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 8560054939110678544396) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695883) (lf 3359103) (lf 114361557975108) (lf 1695883)) (node (lf 4228243499) (lf 126450682724392) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 139653412798566) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 891813891221798932) (lf 2007251) (lf 2007251))) (node (node (lf 2214780949) (lf 102258474123275) (lf 2214780949) (lf 2214780949)) (node (lf 1107989974287270054) (lf 918828887755554860) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 729175) (lf 792723702625468452) (lf 729175) (lf 729175)) (node (lf 69826438225983) (lf 7969930271034297679894) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819112095) (lf 109960223293512) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421881) (lf 1144034160575987764) (lf 106115691421881) (lf 106115691421881)) (node (lf 5973352481) (lf 1103512763877933126) (lf 5973352481) (lf 5973352481)) (node (lf 3391773) (lf 8560081971703559094304) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3539291) (lf 972868784883269670) (lf 1630343)) (node (lf 10994520702001000833034) (lf 837755299309240348) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 118761216090310) (lf 13690912844) (lf 118761216090310) (lf 118761216090310)) (node (lf 16040960227) (lf 7969903243938975268876) (lf 16040960227) (lf 16040960227))) (node (node (lf 3288604689) (lf 837755296490422283) (lf 1044949475108126800) (lf 3288604689)) (node (lf 1450033) (lf 105559827677224) (lf 1450033) (lf 1450033)) (node (lf 114912791199944) (lf 1103486371706159116) (lf 114912791199944) (lf 114912791199944)) (node (lf 2023543) (lf 8781587009179482718228) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 126452897726516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 9371927868729675431980) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1103486373450989606) (lf 1794139) (lf 1794139)) (node (lf 1148553160883421374) (lf 7453232287984164061210) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4362346513) (lf 14228185172) (lf 4362346513) (lf 4362346513)) (node (lf 9445602264933595545760) (lf 8043699252721969889338) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859747) (lf 6493920523659648335884) (lf 1859747) (lf 1859747)) (node (lf 3391789) (lf 8560181050895361425440) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42334217805837) (lf 3457383) (lf 936849888971980842) (lf 42334217805837)) (node (lf 59926672416805) (lf 954848889621086236) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698504387) (lf 8486484175180238897236) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 6272586620770541846548) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 94560953106443) (lf 1044953867785797700) (lf 10134659219)) (node (lf 1466419) (lf 704552) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1103492969312894996) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 8191075027137100775446) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15944730714125) (lf 954865384912748602) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 1144016568389681204) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869909) (lf 134702523875376) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 1044919782925172762) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 1144034161180262490) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 1116994970223149114) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808365639) (lf 7453160222693544607756) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391803) (lf 7305676355290286866468) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 936838887815807012) (lf 1204357)) (node (lf 11074289796) (lf 981870486713860124) (lf 11074289796) (lf 11074289796)) (node (lf 127007083520195) (lf 12885721152) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 6272640659568023879692) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 3473785) (lf 8560181059691454447664) (lf 385041)) (node (lf 6936768500368374268044) (lf 94564711235624) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756332400780) (lf 17046683734) (lf 129756332400780) (lf 129756332400780)) (node (lf 974947) (lf 6494001592850987663380) (lf 974947) (lf 974947))) (node (node (lf 85771907383428) (lf 139647037456424) (lf 85771907383428) (lf 85771907383428)) (node (lf 16577454265) (lf 1144008871808237612) (lf 16577454265) (lf 16577454265)) (node (lf 65427317907527) (lf 1103473178908606496) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007725) (lf 855785094336987158) (lf 1007725) (lf 1007725))) (node (node (lf 2214846491) (lf 105562445103168) (lf 2214846491) (lf 2214846491)) (node (lf 17114325179) (lf 14227767348) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612319) (lf 1103496270666399806) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293463) (lf 828753601639006240) (lf 3293463) (lf 3293463)))) (node (node (node (lf 303109) (lf 3375445) (lf 7969786164642314584102) (lf 303109)) (node (lf 57727112241189) (lf 900805692213329948) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028807) (lf 13422592072) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738601) (lf 7453277316283856453644) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433759) (lf 3506559) (lf 909835988728627270) (lf 1433759)) (node (lf 7449600047) (lf 864793387331960872) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1103463281961631756) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 1044936278552674324) (lf 2023603) (lf 2023603))) (node (node (lf 729111) (lf 105562444922932) (lf 729111) (lf 729111)) (node (lf 1107989973884518550) (lf 9371864818334892130348) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 729173) (lf 1103490771363348516) (lf 729173) (lf 729173)) (node (lf 14093884496544365527102) (lf 8560289131788860375062) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966579355) (lf 954875276826345483) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744825) (lf 15435874356) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585318752055590944) (lf 1103512764549021776) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3162407) (lf 909828290536620064) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3440993) (lf 8560181054193896308774) (lf 598057)) (node (lf 102815948431523) (lf 7822284264148849655836) (lf 102815948431523) (lf 102815948431523)) (node (lf 127557846040777) (lf 13691027532) (lf 127557846040777) (lf 127557846040777)) (node (lf 15906463915) (lf 8560262104693537964044) (lf 15906463915) (lf 15906463915))) (node (node (lf 11879456909) (lf 918820090991050763) (lf 1044957171689521246) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 13422362664) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912791167120) (lf 1103512759985618956) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800679) (lf 5903651740395191353366) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407060603027) (lf 136348502523956) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 126455380754476) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357895706) (lf 1103500667102363686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304291852480) (lf 7305676349792728727578) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 88521290514576) (lf 1144030862041055243) (lf 88521290514576) (lf 88521290514576)) (node (lf 1597507) (lf 8486457139288823463994) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 7305577262904345001996) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522861) (lf 8560226086891635212320) (lf 3522861) (lf 3522861)))) (node (node (node (lf 86321394720901) (lf 3244399) (lf 8191327239711350259754) (lf 86321394720901)) (node (lf 11068532859376786292772) (lf 9371900838335818137628) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59928820162635) (lf 14227898452) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906480301) (lf 6272613642368306118676) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 102263641554984) (lf 8560226107782356140102) (lf 10403111059)) (node (lf 3959840803) (lf 819240) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 1103509461987557396) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956299961) (lf 6272631657866327261206) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10478164980977407000588) (lf 981886979388424203) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956063) (lf 105559827677236) (lf 69823350956063) (lf 69823350956063)) (node (lf 761933) (lf 1103496269726875696) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 8560199061995336056858) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1138788) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 139650460008506) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 7453178237092054122508) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211583) (lf 8560054952304818077732) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 7674638258362913259556) (lf 286725)) (node (lf 8338730055520019054755) (lf 1144040758250029158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 7822338327135587500096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726957799) (lf 6272613637970259607564) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293049477) (lf 3482023) (lf 972878686393663536) (lf 95118293049477)) (node (lf 130304007577771) (lf 10469802012) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 139652204838996) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538181550126) (lf 7674566191972782178324) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7748434236364146507923) (lf 116557292929064) (lf 8560262138778398425162) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 16643981352) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400518164) (lf 1103472078725873686) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303956185273) (lf 8191093041535610290198) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186381) (lf 1116994971229945914) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732696719070832476190) (lf 13422362676) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1826911) (lf 1103512762401538096) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 6272631663363885400096) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3162443) (lf 7969930278730879074340) (lf 1335431)) (node (lf 1324083581899038754) (lf 1144000075715117084) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1035937878814244998) (lf 7822338331533634011208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076843046387410583718) (lf 8781397853597086302220) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187979) (lf 3375485) (lf 909831590682116158) (lf 1187979)) (node (lf 8707709976289488437388) (lf 105557411659816) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 136354072559706) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 6494019607249497178132) (lf 1007667) (lf 1007667))) (node (node (lf 116558702747780) (lf 918828887084204043) (lf 116558702747780) (lf 116558702747780)) (node (lf 12819259543) (lf 837764095402262572) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215151126) (lf 1103500666699710496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105581) (lf 999900282413105174) (lf 2105581) (lf 2105581))) (node (node (lf 4228112411) (lf 12885426187) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751483038) (lf 126450683002932) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 139652943691934) (lf 134704670638148) (lf 139652943691934) (lf 139652943691934)) (node (lf 3162395) (lf 8560036935707285307424) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 909828290939273254) (lf 4630683653)) (node (lf 57727649128485) (lf 85768618278940) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047094345) (lf 8043735291414593568844) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 936849886958714892) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 139277) (lf 102263641554955) (lf 1071965575314260038) (lf 139277)) (node (lf 11745452199) (lf 102261292744744) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 1103472078054785036) (lf 16040845519) (lf 16040845519)) (node (lf 2007157) (lf 7969885233938512265236) (lf 2007157) (lf 2007157))) (node (node (lf 1261056276323024916) (lf 116553870114827) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 32439015923739) (lf 9371900847131911159852) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762026697) (lf 1044925281758674980) (lf 136903762026697) (lf 136903762026697)) (node (lf 140204310388959) (lf 7453205266386399789082) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4362346527) (lf 1117004866834595916) (lf 4362346527) (lf 4362346527)) (node (lf 106115557105825) (lf 7527136375461634375738) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024067) (lf 1103512766159634536) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 891800691847757856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 352267) (lf 3375461) (lf 8560289140584953397286) (lf 352267)) (node (lf 6862972516324592599178) (lf 109961632350236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 139651667968076) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857723248842) (lf 6493929535256949604372) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 936845490254913676) (lf 85767678558219) (lf 1044943972181000260) (lf 936845490254913676)) (node (lf 106114751766673) (lf 116554004594728) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 720657312494387220) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 6125039690877872898070) (lf 2040055) (lf 2040055))) (node (node (lf 8043492070650799079562) (lf 864793387331960843) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 918836583665713204) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 1103478677137915946) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 101165405077530) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 704523) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 102261292974138) (lf 6644359235) (lf 6644359235)) (node (lf 107598678058756990325784612) (lf 8559955859918876213260) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3375413) (lf 828753601907441700) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3522881) (lf 855785095276511268) (lf 548875)) (node (lf 55528357437477) (lf 17046757502) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883331) (lf 116561118134336) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288167) (lf 7674566187574735667212) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 6346382602072256233604) (lf 3506547) (lf 7674701315354766327856) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 94561490010152) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 1117012562409111638) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 6125057704176870785044) (lf 16040911023) (lf 16040911023))) (node (node (lf 3557007381) (lf 6711214091) (lf 8560289168072744091736) (lf 3557007381)) (node (lf 11363716796102272647188) (lf 864785690750517292) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134154714497172) (lf 134700241289238) (lf 134154714497172) (lf 134154714497172)) (node (lf 9445854497302812360888) (lf 8191102048734865047574) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386137229) (lf 900825487650652224) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117051) (lf 112156897542196) (lf 140200686117051) (lf 140200686117051)) (node (lf 8523604055) (lf 134704134553680) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 7305649331493499338784) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3391821) (lf 8560262117887677497380) (lf 1335443)) (node (lf 1324114368627269666) (lf 7527046286976412385308) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 44535120453701) (lf 981894675970048072) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 7453250294686092181516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695889) (lf 3473789) (lf 1044939579503476798) (lf 1695889)) (node (lf 4228259887) (lf 5771788328) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 16643981412) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 7674638249566820237332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1252047977422446610) (lf 11543085067) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 16577454231) (lf 9150449846254446313516) (lf 16577454231) (lf 16577454231)) (node (lf 5973401685) (lf 1103473179177041956) (lf 5973401685) (lf 5973401685)) (node (lf 1941693) (lf 7674737329858134196246) (lf 1941693) (lf 1941693))) (node (node (lf 6375858207) (lf 1144019866924613643) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 119853479051316) (lf 175926223028256) (lf 175926223028256)) (node (lf 6376071201) (lf 1103500669249847366) (lf 6376071201) (lf 6376071201)) (node (lf 3293467) (lf 7674638256163890004000) (lf 3293467) (lf 3293467)))) (node (node (node (lf 90169886736517) (lf 3391835) (lf 1044936279760633894) (lf 90169886736517)) (node (lf 1400875) (lf 7527109337371195686940) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 9371900864724097204300) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355080093896) (lf 7453376395475658784780) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 270353) (lf 85770967089180) (lf 1071967774337515594) (lf 270353)) (node (lf 16040452263) (lf 954868679756480552) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 1103478675124649996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958517) (lf 7969930269934786052116) (lf 958517) (lf 958517))) (node (node (lf 85231410240267290920763402) (lf 9328836660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104749883086422042) (lf 1144008871808516140) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136354006204616) (lf 101166210785318) (lf 136354006204616) (lf 136354006204616)) (node (lf 1153061708850118846) (lf 7453223280784909303834) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2214830097) (lf 981901273039798283) (lf 2214830097) (lf 2214830097)) (node (lf 141300197630113) (lf 9150449853951027707962) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007363) (lf 6051198665889813790732) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 7674737335355692335136) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1400971) (lf 3506533) (lf 7969786166841337839658) (lf 1400971)) (node (lf 24741897609229) (lf 9150503880653881835548) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 14227783764) (lf 13758980291) (lf 13758980291)) (node (lf 130857051963562) (lf 8191029990041315360788) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3422724115) (lf 1116978478555529244) (lf 999913472794427460) (lf 3422724115)) (node (lf 864788446912544912) (lf 1117009263874179112) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 134702523645972) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 7305631311597431685142) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 918836587893719098) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 102261292744756) (lf 12684992669) (lf 12684992669)) (node (lf 120410617757850) (lf 1103503965905731626) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 999900282681540634) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 119853479051275) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 119859250413626) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 6272568601973985820684) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506485) (lf 8560036937906308562980) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 9518817198302440800260) (lf 3227973) (lf 999900283352629284) (lf 9518817198302440800260)) (node (lf 94569074278532) (lf 85765396955164) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736550504854519879) (lf 119859653066816) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 127008828350631) (lf 7305649320498383061004) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 7674737344151785357360) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 954857684640038952) (lf 130304007577741) (lf 130304007577741)) (node (lf 114362968260748) (lf 15435874390) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773452463) (lf 7305649324896429572116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 327691) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416606359) (lf 981879282806980652) (lf 12416606359) (lf 12416606359)) (node (lf 48934106488855) (lf 1103509462121775126) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 7674638250666331865110) (lf 1040507) (lf 1040507))) (node (node (lf 846763051944411276) (lf 954868683447631936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140200686117023) (lf 116554004594740) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451415) (lf 127555697860712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 8191093047033168429088) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3244369) (lf 828755801064947750) (lf 1089541)) (node (lf 1035923583015338118) (lf 94568469331996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 119860189937736) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 8781415867995595816972) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1302663) (lf 3383707) (lf 118759604551748) (lf 1302663)) (node (lf 7449468971) (lf 426024) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 9372063008604333998182) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 936849887495585812) (lf 2007219) (lf 2007219))) (node (node (lf 188437) (lf 102263909990452) (lf 188437) (lf 188437)) (node (lf 1107989974287270038) (lf 8043699245025388494892) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8120901719) (lf 134702523777060) (lf 8120901719) (lf 8120901719)) (node (lf 14093884496544902529118) (lf 8560226081394077073430) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966595743) (lf 13422911560) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421857) (lf 819252) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585318752055656528) (lf 1103503968053215306) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3440925) (lf 855785095008075808) (lf 3440925) (lf 3440925)))) (node (node (node (lf 335877) (lf 3318163) (lf 7674737338654227218470) (lf 335877)) (node (lf 10994520702000933650442) (lf 102265050841116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 127557309112518) (lf 981896875664425036) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040960203) (lf 8191264172823892541452) (lf 16040960203) (lf 16040960203))) (node (node (lf 5436088337) (lf 837755301926486044) (lf 999917876880851032) (lf 5436088337)) (node (lf 35737416622121) (lf 12885426216) (lf 35737416622121) (lf 35737416622121)) (node (lf 941365585509941392) (lf 1103490769752735756) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 8191327227616722354196) (lf 8523817079) (lf 8523817079))) (node (node (lf 102815008792731) (lf 1105972) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 11543543852) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 134701315031078) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067257) (lf 6494019610548032061466) (lf 17249067257) (lf 17249067257))) (node (node (lf 106113677910173) (lf 14227767307) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 918836585276473402) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731139264549) (lf 828743704692031500) (lf 57731139264549) (lf 57731139264549)) (node (lf 3440941) (lf 7674755349754201849888) (lf 3440941) (lf 3440941)))) (node (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 999900283755282474) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 8486457122796149047324) (lf 59926672416781) (lf 59926672416781)) (node (lf 8043708269824413548682) (lf 119860995244116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 7453178241490100633620) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 94567328481320) (lf 1044957166320730180) (lf 10403094675)) (node (lf 3959857203) (lf 136347495612456) (lf 3959857203) (lf 3959857203)) (node (lf 981901281160872082) (lf 1103496267847827476) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1693419988130267224) (lf 8560009908611962896406) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 18143888187405) (lf 102263641784378) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 900825483422728244) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241869901) (lf 1103486374122078256) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 7453376403172240179226) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 1144034160575987723) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 1144016568390025274) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 6272586616372495335436) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440955) (lf 7453250307880231714852) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1044925280483311652) (lf 1335429)) (node (lf 94569074278532) (lf 85768618180636) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007486189767) (lf 126456722931776) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 828753600296828940) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 3506553) (lf 7969930285327948841008) (lf 385035)) (node (lf 8707709976289488486564) (lf 11543085096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 1144050653250650198) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931))) (node (node (lf 954848892909928580) (lf 139646432772107) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416508055) (lf 7527109346167288709164) (lf 12416508055) (lf 12416508055)) (node (lf 52232641372183) (lf 1103478676466827296) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007709) (lf 101165136642070) (lf 1007709) (lf 1007709))) (node (node (lf 2214846487) (lf 981890280943468608) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 1117009263874179124) (lf 140200551866543) (lf 140200551866543)) (node (lf 139652943790286) (lf 999903578733396030) (lf 139652943790286) (lf 139652943790286)) (node (lf 3326231) (lf 7305658338692754096160) (lf 3326231) (lf 3326231)))) (node (node (node (lf 565253) (lf 3391829) (lf 8560081975002093977638) (lf 565253)) (node (lf 3288670247) (lf 918820090991247388) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1117002666804543560) (lf 5436416069) (lf 5436416069)) (node (lf 57731139051561) (lf 7674638245168773726220) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695903) (lf 3539327) (lf 936857586492899398) (lf 1695903)) (node (lf 11879702699) (lf 900822184887795752) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 666609718919331852) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7674701299961603538964) (lf 1859795) (lf 1859795))) (node (node (lf 270357) (lf 109960223064116) (lf 270357) (lf 270357)) (node (lf 16711688377) (lf 954857684774584364) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 909817292937314340) (lf 8120901717) (lf 8120901717)) (node (lf 141304358953199) (lf 6051252716781923729434) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12819095703) (lf 981896874993221643) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 1117019159478976564) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585318751787155488) (lf 1103509466550960216) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3211559) (lf 936849888300892192) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989886728896516) (lf 3490145) (lf 7969930279830390702118) (lf 1188989886728896516)) (node (lf 11611234467) (lf 864776896133988380) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 1117004865827799116) (lf 1663051) (lf 1663051)) (node (lf 16040878283) (lf 8781695091172493295628) (lf 16040878283) (lf 16040878283))) (node (node (lf 14026940557) (lf 954848891969896476) (lf 1071978769453793374) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 954875276826345512) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912656949392) (lf 1103464382010146836) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800663) (lf 6272586621870053474326) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073885339) (lf 136348770959412) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 136350985551916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584816600607743361050) (lf 972868787232243750) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162371) (lf 7453250302382673575962) (lf 3162371) (lf 3162371))) (node (node (lf 105563922088092) (lf 119855827861590) (lf 105563922088092) (lf 105563922088092)) (node (lf 4765294659) (lf 116560715481146) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 7453151215494289850380) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 8191327234213792120864) (lf 3178801) (lf 3178801)))) (node (node (node (lf 95117487743109) (lf 3260783) (lf 855785096081817648) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 85768618557468) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921869) (lf 1117009263874310228) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 6493974571253223391252) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 105562176487464) (lf 8191327255104513048646) (lf 12013723795)) (node (lf 1532083) (lf 136347495727144) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632900) (lf 1103512760522489876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775456473) (lf 6493992586751244533782) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478164982626875768844) (lf 102261292744715) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 69823216705567) (lf 12885426228) (lf 69823216705567) (lf 69823216705567)) (node (lf 761885) (lf 1103500667773452336) (lf 761885) (lf 761885)) (node (lf 3326217) (lf 8560226083593100328986) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 139647037456484) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 9372062984415078187066) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 7674539165976971395084) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244351) (lf 828759099465662500) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 7969786163542802956324) (lf 548869)) (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 112163071557696) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 828750301761896460) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479093893) (lf 3359091) (lf 999900284157935664) (lf 112710479093893)) (node (lf 103915460059301) (lf 1144000075715608604) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 9372062998708729348180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538181550126) (lf 7969714097152671875092) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220629) (lf 116553870016523) (lf 8191327260602071187536) (lf 1220629)) (node (lf 29140480991253) (lf 17046683688) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 1103473178237517846) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303956054201) (lf 828753600967917590) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521223348365) (lf 1116994971498381370) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575611) (lf 954875276826345524) (lf 12953575611) (lf 12953575611)) (node (lf 6376087639) (lf 16443179076) (lf 6376087639) (lf 6376087639)) (node (lf 3326221) (lf 6493992592248802672672) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3195211) (lf 8191291207615796346916) (lf 1204363)) (node (lf 10847144907794660253730) (lf 774704901304713244) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1035941177416278150) (lf 112163608428616) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870068535266164902) (lf 828755799320117260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187975) (lf 3391869) (lf 936853188446388286) (lf 1187975)) (node (lf 1433647) (lf 109955995041832) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 139652607492186) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 828755799856988180) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 954857684640038923) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 102266124582956) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 972865488697360416) (lf 1777753) (lf 1777753)) (node (lf 2105533) (lf 1044936278686892054) (lf 2105533) (lf 2105533))) (node (node (lf 6375596059) (lf 1116998269764829248) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 704564) (lf 1581121) (lf 1581121)) (node (lf 1144036915530023070) (lf 134705744511044) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195163) (lf 828755800662294560) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 936849888703545382) (lf 10000375941)) (node (lf 7046766629) (lf 10469408796) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 954875277900152908) (lf 7047159881) (lf 7047159881)) (node (lf 136355080093896) (lf 999900281742016524) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 2214731789) (lf 136348502523915) (lf 936859785516154954) (lf 2214731789)) (node (lf 12819226795) (lf 12482723880) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 1103473177566429196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 991349) (lf 8191246162823429537812) (lf 991349) (lf 991349))) (node (node (lf 1269787) (lf 116557561364532) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 981879282807259180) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354006204616) (lf 1103512761596231716) (lf 136354006204616) (lf 136354006204616)) (node (lf 140204310388927) (lf 7674566195271317061658) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 270367) (lf 1144026463994478603) (lf 270367) (lf 270367)) (node (lf 106115288670369) (lf 7822284280641524072506) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 5534689831825006821388) (lf 6913024035) (lf 6913024035)) (node (lf 3457321) (lf 972865486348386336) (lf 3457321) (lf 3457321)))) (node (node (node (lf 614411) (lf 3391845) (lf 828759099868315690) (lf 614411)) (node (lf 1417261) (lf 7822338307344378200092) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 9372062994310682837068) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857723248810) (lf 828744804740546580) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1204243) (lf 981870486713761803) (lf 936859778536783940) (lf 1204243)) (node (lf 864788446912544912) (lf 981901273039798312) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 1103472078591655956) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 6493974572352735019030) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043618172539944263818) (lf 864793392365174842) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 954865381221548084) (lf 12685107357) (lf 12685107357)) (node (lf 122060489244874) (lf 134702523826218) (lf 122060489244874) (lf 122060489244874)) (node (lf 3252619) (lf 891813891624452122) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 136348502523990) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 12482953274) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 8781316788803793485836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 7674593222366639472676) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 891813892295540772) (lf 286739)) (node (lf 29139809902597) (lf 17046683659) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027664488512367419458) (lf 105559827857472) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 128108608413863) (lf 6125057699778824273932) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7526974222789667537028) (lf 3539315) (lf 891809487940780080) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 837764092583575592) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 819286) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114718415) (lf 6272631656766815633428) (lf 17114718415) (lf 17114718415))) (node (node (lf 5704491029) (lf 126452897726504) (lf 5704491029) (lf 5704491029)) (node (lf 1387172460461588500) (lf 918828887084269612) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 134154915848340) (lf 1103490770423824406) (lf 134154915848340) (lf 134154915848340)) (node (lf 9445854497302812229816) (lf 6494019608349008805910) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 720662262378037388) (lf 918839882200645643) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575599) (lf 13690830900) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 134704671424600) (lf 6376054815) (lf 6376054815)) (node (lf 3260687) (lf 7453223284083444187168) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3490125) (lf 8781623046772594769956) (lf 1597587)) (node (lf 11745419427) (lf 7822194192156302082076) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964805) (lf 13422477384) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498697) (lf 7969759128750899150860) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302667) (lf 3506557) (lf 108863999754308) (lf 1302667)) (node (lf 7449485359) (lf 119852807651368) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 17046683748) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 7969786154746709934100) (lf 2023669) (lf 2023669))) (node (node (lf 10671546515) (lf 11543863340) (lf 10671546515) (lf 10671546515)) (node (lf 16577257623) (lf 109962706092076) (lf 16577257623) (lf 16577257623)) (node (lf 5973401673) (lf 1103475378200330276) (lf 5973401673) (lf 5973401673)) (node (lf 140753864851644) (lf 7969885235038023893014) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10805829787) (lf 109960223178824) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 14630469684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6376005665) (lf 1103503967784779846) (lf 6376005665) (lf 6376005665)) (node (lf 3326235) (lf 7969786161343779700768) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1237127) (lf 3440987) (lf 1071957877524906022) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 7822257242551085383708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668971721) (lf 981896874993303628) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080093896) (lf 8560181039900245147660) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 401425) (lf 85765396856843) (lf 972891881070067792) (lf 401425)) (node (lf 16040583343) (lf 105558888153128) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 792710508485935116) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040053) (lf 8191291198819703324692) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 119855827861556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 981879283478380588) (lf 105016045559979) (lf 105016045559979)) (node (lf 16644776136) (lf 134702523793446) (lf 16644776136) (lf 16644776136)) (node (lf 1153061708849987774) (lf 6272640667264605274138) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4362346525) (lf 116557293060180) (lf 4362346525) (lf 4362346525)) (node (lf 7121298999747529801888) (lf 109963645616186) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007331) (lf 6124985642184786214924) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 7969885240535582031904) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1663115) (lf 3539301) (lf 8560081977201117233194) (lf 1663115)) (node (lf 59926403964965) (lf 9371864809538799108124) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698520779) (lf 1117009263874195540) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 8559964871516177481748) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 1144000076319801372) (lf 1044949469739221060) (lf 1812127763)) (node (lf 105564995960976) (lf 1144030862041055272) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916691) (lf 101165002874900) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466164312) (lf 7674566193072293806102) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888236565) (lf 954865384644313146) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787617948) (lf 12482723892) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999919527894007962) (lf 1103509463463952426) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3449251) (lf 7453340374375221149722) (lf 3449251) (lf 3449251))) (node (node (lf 3422871587) (lf 14630838362) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 9150566947541339553850) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 6493929530858903093260) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522869) (lf 6494019616045590200356) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1044936279626416164) (lf 1106053)) (node (lf 11544076450) (lf 864776894657396764) (lf 11544076450) (lf 11544076450)) (node (lf 12027736550504854511682) (lf 9371927879724791709760) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805726941383) (lf 7969732107153134878732) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 3424633) (lf 7969885249331675054128) (lf 139275)) (node (lf 103915460010125) (lf 94563771711528) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697804) (lf 1144040757645852758) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1144045712428351662) (lf 7674584206371291693076) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117108525670547) (lf 1138728) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819308711) (lf 11543150636) (lf 12819308711) (lf 12819308711)) (node (lf 52232641470535) (lf 1103509462390210586) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007707) (lf 7969786155846221561878) (lf 1007707) (lf 1007707))) (node (node (lf 846764701413179532) (lf 105562176667712) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325103) (lf 116554944118836) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418639) (lf 134702925643838) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 8560027928508030550048) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106501) (lf 3293521) (lf 828759099599880230) (lf 106501)) (node (lf 26940786663461) (lf 837755296490618908) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416071) (lf 9371927884122838220872) (lf 5436416071) (lf 5436416071)) (node (lf 57731273269289) (lf 828759097855049740) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1433735) (lf 3408255) (lf 122058139484228) (lf 1433735)) (node (lf 4228243495) (lf 136347495333928) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 139654620758136) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 972878684514615316) (lf 2023651) (lf 2023651))) (node (node (lf 270359) (lf 105562176487476) (lf 270359) (lf 270359)) (node (lf 1107986675349635222) (lf 112161729380396) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 5973385289) (lf 1103486373316771876) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902529086) (lf 8191327228716233981974) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671579287) (lf 1117002668079775816) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 136347495727156) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986931216839938277408) (lf 1103509465611436106) (lf 12986931216839938277408) (lf 12986931216839938277408)) (node (lf 3490077) (lf 101165807730720) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598021) (lf 3375457) (lf 7969885243834116915238) (lf 598021)) (node (lf 102816082665643) (lf 7379562406379015110684) (lf 102816082665643) (lf 102816082665643)) (node (lf 127557845983430) (lf 119860458373196) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040960171) (lf 8560199054298754662412) (lf 16040960171) (lf 16040960171))) (node (node (lf 5436219409) (lf 864776894657298443) (lf 1044953873154637912) (lf 5436219409)) (node (lf 35737416605737) (lf 1116998268757737512) (lf 35737416605737) (lf 35737416605737)) (node (lf 941365585509941392) (lf 909804098797781004) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 8560262109091584475156) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 425995) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 1116987273641754668) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961290) (lf 1103490771497566246) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249067201) (lf 828755800259641370) (lf 17249067201) (lf 17249067201))) (node (node (lf 106113677893777) (lf 1117009264881107028) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933327044768) (lf 112162668904506) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 55531981545509) (lf 7010429357724455305228) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457325) (lf 7969930276531855818784) (lf 3457325) (lf 3457325)))) (node (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 972870983906525226) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 116558702215196) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 9150566961834990714964) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 7674539170375017906196) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 9060122664) (lf 7969930297422576746566) (lf 12013707411)) (node (lf 3557187619) (lf 119853479051304) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 1103500665894404116) (lf 1744981) (lf 1744981)) (node (lf 141303956300009) (lf 8781370837496880168982) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10478164982626875818004) (lf 102260353220619) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 69823350956091) (lf 918839882200645684) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869853) (lf 134701986119728) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 7969903251635556663322) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 1106020) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 126456320278586) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 828747003226963980) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 7969759141945038684196) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 8191246171619522560036) (lf 1597573)) (node (lf 11544076420) (lf 1035913683047612444) (lf 11544076420) (lf 11544076420)) (node (lf 127007486173379) (lf 136352327729216) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 7305658327697637818380) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647199) (lf 3539321) (lf 8191327243009885143088) (lf 647199)) (node (lf 8707655931444491223180) (lf 1116987273641295912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 14630551642) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7674593213570546450452) (lf 974899) (lf 974899))) (node (node (lf 116558702747794) (lf 94567060111404) (lf 116558702747794) (lf 116558702747794)) (node (lf 16577405095) (lf 7822257251347178405932) (lf 16577405095) (lf 16577405095)) (node (lf 65427317907479) (lf 134702523744288) (lf 65427317907479) (lf 65427317907479)) (node (lf 893021) (lf 891813891356016662) (lf 893021) (lf 893021))) (node (node (lf 4228128799) (lf 981890277923356683) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 1144030862041055284) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610177917086) (lf 1103509464806129726) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424537) (lf 7674593220167616217120) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 855785095410728998) (lf 1409392645)) (node (lf 57727649128487) (lf 954848888547082268) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973286981) (lf 126457259802696) (lf 5973286981) (lf 5973286981)) (node (lf 66527500509225) (lf 7969786150348663422988) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695919) (lf 85770966892555) (lf 972886383511928902) (lf 1695919)) (node (lf 11879702695) (lf 954865381221548072) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1103464381473275916) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7969849205141493235732) (lf 1859763) (lf 1859763))) (node (node (lf 5972959253) (lf 109960491499572) (lf 5972959253) (lf 5972959253)) (node (lf 16644571321) (lf 8043735273822407524396) (lf 16644571321) (lf 16644571321)) (node (lf 8120901705) (lf 1103500666968145956) (lf 8120901705) (lf 8120901705)) (node (lf 141304358887647) (lf 6272613645666841002010) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966579351) (lf 981896878281670732) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744801) (lf 16643981364) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585317652275527712) (lf 1044953869060997208) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3227943) (lf 972878685319921696) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138699) (lf 3514795) (lf 8560226090190170095654) (lf 1138699)) (node (lf 12550774955) (lf 864776897073512476) (lf 12550774955) (lf 12550774955)) (node (lf 99739700883462732043010058) (lf 1144026463994675276) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878251) (lf 5903633724897170210836) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879587985) (lf 954848888546885643) (lf 1071984267011932264) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 112156897542184) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1103466581033435156) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7010456384819777716246) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073901723) (lf 139647037456436) (lf 120409073901723) (lf 120409073901723)) (node (lf 846779546229620890) (lf 139649520484396) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066955) (lf 1103503965637296166) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 8781415875692177211418) (lf 3187075) (lf 3187075))) (node (node (lf 864779649745649808) (lf 9060515926) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033730115) (lf 9150539925943575281722) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 7674512144379207122956) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211569) (lf 8560262115688654241824) (lf 3211569) (lf 3211569)))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 891813893100847152) (lf 95118293082253)) (node (lf 11068532859376786243596) (lf 981870487385358364) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 42336231399437) (lf 1144030862041186388) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 828750302298767380) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 105557411561483) (lf 8560262136579375169606) (lf 14161207443)) (node (lf 1466531) (lf 139646433263656) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632852) (lf 720658411603361814) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456441) (lf 828752501456273430) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88521223397525) (lf 1035930177937129530) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893935505438) (lf 1144019866924613684) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6241820749) (lf 972874284790382640) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 8191327230915257237530) (lf 3178765) (lf 3178765))) (node (node (lf 15235080355) (lf 139646433263627) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021381) (lf 7527172407557188288576) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777123) (lf 8191048000041778364428) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277119) (lf 7010555471708161441828) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 155659) (lf 3440961) (lf 8191147092427720228900) (lf 155659)) (node (lf 29139809902627) (lf 16643981323) (lf 29139809902627) (lf 29139809902627)) (node (lf 47833655337027) (lf 954868679890862144) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777063) (lf 7305631306099873546252) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835717) (lf 3391859) (lf 1044936280431722544) (lf 112711552835717)) (node (lf 95119232770189) (lf 136349911810076) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 119853479051350) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 8191075026037589147668) (lf 17114718439) (lf 17114718439))) (node (node (lf 3556941843) (lf 9060401192) (lf 8560262142076933308496) (lf 3556941843)) (node (lf 1387172460461703204) (lf 1144050653250650152) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 134154915848402) (lf 1103478675795738646) (lf 134154915848402) (lf 134154915848402)) (node (lf 136904835801273) (lf 7674593214670058078230) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914654638229) (lf 1144016568994218042) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691405487) (lf 112155958018100) (lf 106115691405487) (lf 106115691405487)) (node (lf 8523604059) (lf 134703463465030) (lf 8523604059) (lf 8523604059)) (node (lf 3162383) (lf 828752502127362080) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3244363) (lf 8560226089090658467876) (lf 1335435)) (node (lf 1324114368224616482) (lf 6862963500321660567580) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1035941177349128326) (lf 954873078876897352) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 7010528436916257636364) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 3416479) (lf 972881985465417790) (lf 1302673)) (node (lf 3288719403) (lf 112155286732840) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 9372063002007264231514) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 7674611227969055965204) (lf 811059) (lf 811059))) (node (node (lf 5838659603) (lf 94563771711499) (lf 5838659603) (lf 5838659603)) (node (lf 12819161239) (lf 864785693166534700) (lf 12819161239) (lf 12819161239)) (node (lf 5973401685) (lf 1103509462792863776) (lf 5973401685) (lf 5973401685)) (node (lf 2007277) (lf 1071957876451164182) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 1116998270033264704) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 136347495612468) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376103969) (lf 134706147213380) (lf 6376103969) (lf 6376103969)) (node (lf 3244315) (lf 7305676353091263610912) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 972878685722574886) (lf 11074117765)) (node (lf 7046832169) (lf 1116978477548339228) (lf 7046832169) (lf 7046832169)) (node (lf 119311039013063) (lf 116561923440716) (lf 119311039013063) (lf 119311039013063)) (node (lf 16644907238) (lf 1044936278015803404) (lf 16644907238) (lf 16644907238))) (node (node (lf 3288473613) (lf 139647037456395) (lf 972888582535184458) (lf 3288473613)) (node (lf 16040452267) (lf 1116994970222805032) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 1103475376589717516) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 7674755343157132083220) (lf 958565) (lf 958565))) (node (node (lf 50031738724379) (lf 9060401204) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909018) (lf 94564711579692) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564360392) (lf 1103475378334548006) (lf 14564360392) (lf 14564360392)) (node (lf 140203773386943) (lf 6272631660065350516762) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4362346525) (lf 116557292945492) (lf 4362346525) (lf 4362346525)) (node (lf 141300197695665) (lf 864793389747929146) (lf 141300197695665) (lf 141300197695665)) (node (lf 13060754226330580041762) (lf 5682263784414951669772) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3162411) (lf 999887084515262496) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155211) (lf 3424613) (lf 7305703380186586021930) (lf 1155211)) (node (lf 26941055131685) (lf 918820092602056732) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 981901273039814740) (lf 13893214411) (lf 13893214411)) (node (lf 130857723052202) (lf 7674521155976508391444) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1543675923) (lf 10470088732) (lf 1044946171204288580) (lf 1543675923)) (node (lf 105564995961004) (lf 116554944118824) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586627) (lf 1103473178103300116) (lf 6107586627) (lf 6107586627)) (node (lf 2089207) (lf 828750302432985110) (lf 2089207) (lf 2089207))) (node (node (lf 8043618171440365453450) (lf 900822189115768890) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559213) (lf 102260353220660) (lf 12953559213) (lf 12953559213)) (node (lf 122060489244826) (lf 134701583466538) (lf 122060489244826) (lf 122060489244826)) (node (lf 3318163) (lf 909828290133966874) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 139647037456470) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 1144016568389910586) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304034852) (lf 5903633720499123699724) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424565) (lf 7969741127546529169444) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 936849888569327652) (lf 548883)) (node (lf 55528894308389) (lf 1144050653854679160) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347394) (lf 12885606464) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407143526599) (lf 6493992581253686394892) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 936845484885573680) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 864785690750451752) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 136347495727190) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 6493992585651732906004) (lf 17114718383) (lf 17114718383))) (node (node (lf 3556941829) (lf 126453166161960) (lf 3556941829) (lf 3556941829)) (node (lf 12819308723) (lf 954857684640104492) (lf 12819308723) (lf 12819308723)) (node (lf 52232775721031) (lf 1103496267982045206) (lf 52232775721031) (lf 52232775721031)) (node (lf 9187586568371679461560) (lf 828755799991205910) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 846764701413228692) (lf 954868683179196480) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 17114341567) (lf 1117004865827602484) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 118759604838488) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 7674584212968361459744) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3178833) (lf 8560289139485441769508) (lf 1597603)) (node (lf 15503515811) (lf 8043555121041219354652) (lf 15503515811) (lf 15503515811)) (node (lf 57729259987013) (lf 1117002666804428872) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498665) (lf 8191120057635816423436) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433739) (lf 3539325) (lf 111063023042628) (lf 1433739)) (node (lf 3154468903) (lf 6711312424) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 136354877866086) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 101165002424340) (lf 2007267) (lf 2007267))) (node (node (lf 86871553228934) (lf 102263641554996) (lf 86871553228934) (lf 86871553228934)) (node (lf 855785096216887446) (lf 7822338316140471222316) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8120901719) (lf 1103478676735262756) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 8191246163922941165590) (lf 2089087) (lf 2089087))) (node (node (lf 10805829783) (lf 981894678989979720) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 1117012562409111604) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241853521) (lf 1103509465343000646) (lf 6241853521) (lf 6241853521)) (node (lf 3375389) (lf 8191147090228696973344) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3490139) (lf 936839987327434790) (lf 1368199)) (node (lf 10994466657705893576714) (lf 8043618171436002656284) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044953874766045382) (lf 112156897624140) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16644907208) (lf 8781541968785162420236) (lf 16644907208) (lf 16644907208))) (node (node (lf 663569) (lf 85771235524636) (lf 999913478834339920) (lf 663569)) (node (lf 8781505959783715651750) (lf 981890277923356712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724066449) (lf 134702523580428) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007253) (lf 8560226080294565445652) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897477251082) (lf 119852807651339) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916399583387) (lf 119858310889516) (lf 103916399583387) (lf 103916399583387)) (node (lf 136354006204616) (lf 101166210834470) (lf 136354006204616) (lf 136354006204616)) (node (lf 1153061708313116862) (lf 828753601236353050) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 532513) (lf 116554944118795) (lf 532513) (lf 532513)) (node (lf 9445602264933595545776) (lf 7822338323837052616762) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859779) (lf 6272559594774731063308) (lf 1859779) (lf 1859779)) (node (lf 3375405) (lf 8191246169420499304480) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155085) (lf 3408231) (lf 909828291207708714) (lf 1155085)) (node (lf 26941055082509) (lf 8043735265026314502172) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 981901273710936148) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 5903651739295679725588) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422773267) (lf 1144000075715018763) (lf 999917870841004100) (lf 3422773267)) (node (lf 105564995944592) (lf 6711590952) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 1103486372243030036) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 7969714098252183502870) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888236557) (lf 954865381221548043) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1116994970222805044) (lf 1564735) (lf 1564735)) (node (lf 761947) (lf 1103512761998884906) (lf 761947) (lf 761947)) (node (lf 3514795) (lf 936833390257668122) (lf 3514795) (lf 3514795))) (node (node (lf 6644097059) (lf 14630469643) (lf 6644097059) (lf 6644097059)) (node (lf 1017928978064261315) (lf 12483067962) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 57731273252903) (lf 828744804203675660) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 828755800930730020) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 7969849213937586257956) (lf 1138821)) (node (lf 94569074278532) (lf 918820090991149084) (lf 94569074278532) (lf 94569074278532)) (node (lf 113812943986883) (lf 1035933474257403968) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941351) (lf 8560027917512914272268) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 3449251) (lf 8191246178216592326704) (lf 253969)) (node (lf 130303739076749) (lf 981879282806915112) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131049612) (lf 16643981398) (lf 129756131049612) (lf 129756131049612)) (node (lf 1007735) (lf 7969732111551181389844) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 136348502523944) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819308695) (lf 1116987273641361452) (lf 12819308695) (lf 12819308695)) (node (lf 47834326425623) (lf 1103472079396962336) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007675) (lf 8191147084731138834454) (lf 1007675) (lf 1007675))) (node (node (lf 1302559) (lf 105558888153099) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1035944469373550644) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612367) (lf 1103490773108179006) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 6494001599448057430048) (lf 3277079) (lf 3277079)))) (node (node (node (lf 172037) (lf 3342673) (lf 7305703377987562766374) (lf 172037)) (node (lf 2751782949) (lf 864776894657495068) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 1035937872303915080) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738633) (lf 7305703363693911605260) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695879) (lf 3441023) (lf 127555697705028) (lf 1695879)) (node (lf 7449468967) (lf 139646432870440) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 134701181263908) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 999900282278887444) (lf 2023635) (lf 2023635))) (node (node (lf 5972959255) (lf 105557411659787) (lf 5972959255) (lf 5972959255)) (node (lf 1107989974287171734) (lf 9150503889449974857772) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120901717) (lf 134701180813348) (lf 8120901717) (lf 8120901717)) (node (lf 14093884496544902398014) (lf 8560262110191096102934) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095707) (lf 1144024265575612488) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 139646433263668) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585318752055656480) (lf 1103509466014089296) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3522845) (lf 891813892027105312) (lf 3522845) (lf 3522845)))) (node (node (node (lf 335889) (lf 3408225) (lf 8191246172719034187814) (lf 335889)) (node (lf 11745468587) (lf 7527136358968959959068) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874766045382) (lf 9150566957436944203852) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15906660555) (lf 8781559983183671934988) (lf 15906660555) (lf 15906660555))) (node (node (lf 10805715085) (lf 900805696441352220) (lf 1071975470918910040) (lf 10805715085)) (node (lf 35737416572945) (lf 109957874253864) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912791199888) (lf 1103509461450686476) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147479) (lf 8560289130689348747284) (lf 8121147479) (lf 8121147479))) (node (node (lf 102814874558611) (lf 1138740) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 1144008871808630828) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357961242) (lf 1103496269055787046) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018049) (lf 7010528444612839030810) (lf 17249018049) (lf 17249018049))) (node (node (lf 864779649745649808) (lf 1144030862645379156) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602263833815416992) (lf 954865382295502906) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 59930430971973) (lf 666609715228344332) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506477) (lf 8191291205416773091360) (lf 3506477) (lf 3506477)))) (node (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 7969885246033140170794) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 9150539909450900865052) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921925) (lf 1035944469373681748) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 6125039689778361270292) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 3489988619) (lf 8191291226307494019142) (lf 14161191059)) (node (lf 3557187603) (lf 14630469672) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369477) (lf 1103503964429336596) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956299993) (lf 6125057705276382412822) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10478164982626875817996) (lf 102263910219834) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 69823350956079) (lf 105558888153140) (lf 69823350956079) (lf 69823350956079)) (node (lf 761941) (lf 1103490772168654896) (lf 761941) (lf 761941)) (node (lf 3227913) (lf 8191264180520473935898) (lf 3227913) (lf 3227913))) (node (node (lf 15235063971) (lf 819211) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 136351925076026) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 7010456379322219577356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 8191120070829955956772) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 8560181053094384680996) (lf 1138823)) (node (lf 1368103) (lf 10469310492) (lf 1368103) (lf 1368103)) (node (lf 927851487757353094) (lf 139650862661696) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266394278) (lf 7453232280287582666764) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647215) (lf 3187075) (lf 8560262124484747264048) (lf 647215)) (node (lf 8707709976289488486540) (lf 1144008871808172072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 1144034160576069722) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 7969741118750436147220) (lf 1007715) (lf 1007715))) (node (node (lf 116558232961156) (lf 94561490010123) (lf 116558232961156) (lf 116558232961156)) (node (lf 16577405079) (lf 837764094462738476) (lf 16577405079) (lf 16577405079)) (node (lf 65426780905495) (lf 101165808181280) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711434936395595868) (lf 936849887629803542) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 6375612447) (lf 105559827677195) (lf 6375612447) (lf 6375612447)) (node (lf 17114325167) (lf 119852807929908) (lf 17114325167) (lf 17114325167)) (node (lf 139652943790238) (lf 134703462531140) (lf 139652943790238) (lf 139652943790238)) (node (lf 3490073) (lf 7969741125347505913888) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 101166210383910) (lf 2483134469)) (node (lf 7046766631) (lf 85767678754844) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 136352864600136) (lf 7047028805) (lf 7047028805)) (node (lf 13282128667113555558440) (lf 8560081960708442816524) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600842271574581133446) (lf 9060024331) (lf 999907981276201030) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 102260353220648) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 720652914045222924) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 936830091722784788) (lf 1728691) (lf 1728691))) (node (node (lf 729109) (lf 112155286732811) (lf 729109) (lf 729109)) (node (lf 1531963) (lf 954857685714108460) (lf 1531963) (lf 1531963)) (node (lf 729161) (lf 1103503965503078436) (lf 729161) (lf 729161)) (node (lf 141304358887615) (lf 7010483408616565243930) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966841503) (lf 112156897542155) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 17046683700) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 1103512765085892696) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 999900283084193824) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106507) (lf 3539297) (lf 8191327237512327004198) (lf 106507)) (node (lf 12550791339) (lf 105563585773596) (lf 12550791339) (lf 12550791339)) (node (lf 12175202411205714526218) (lf 126457528238156) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040681643) (lf 6124994653782087483412) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027071633) (lf 954848892238331932) (lf 936857579513495620) (lf 14027071633)) (node (lf 11215908654132681310224) (lf 13690830888) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839167571) (lf 693635714730115092) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 7453178242589612261398) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868947) (lf 139646432870411) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 9372062976718496792620) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 1103509463195516966) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 7453277323980437848090) (lf 3195139) (lf 3195139))) (node (node (lf 105563922088080) (lf 6711590923) (lf 105563922088080) (lf 105563922088080)) (node (lf 5570601027) (lf 9371900854828492554298) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280644) (lf 7969660049559096819724) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244337) (lf 8560289137286418513952) (lf 3244337) (lf 3244337)))) (node (node (node (lf 112710479126669) (lf 3309935) (lf 909828291610361904) (lf 112710479126669)) (node (lf 97318390292645) (lf 119857237147676) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140421) (lf 126458065109076) (lf 51132727140421) (lf 51132727140421)) (node (lf 1648378493358686254) (lf 7010483405318030360596) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013756563) (lf 109960223064104) (lf 8560289158177139441734) (lf 12013756563)) (node (lf 1466515) (lf 15435874344) (lf 1466515) (lf 1466515)) (node (lf 102762974708232082422267924) (lf 1103469879702585366) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905775325369) (lf 7674584207470803320854) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521223397517) (lf 12483354682) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732696719620923932718) (lf 918844280247222324) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 6241820701) (lf 1103503966308384816) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 8560262112390119358490) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 15435874315) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 900825485301841984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 8781343810401557757964) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309887) (lf 7305703376888051138596) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p38840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33425585ef10f91e2e050878b251f1ddc02d47918f220282946c0a7251702e417452898eee20ca43ec2470872206a3fec0a10f1a21f43fe837ca50f02843c6887d0ffa0e0a942c51b23f54a0e3c380a0982b1cc41d3855318294a061a08382a4ff0874112527d837a0ce2443c8a7110e1aaa93dc36f067149e622384d8a4ef012408c5275874e0b7a939c197014e02e43988381074a0bb2938c731070149be43e87fca4db0afc19847cd90a61f32935c0f124d3013409781bb0661499e0789262a4cb02f426c5263809a06f409752578346018492b525b809a03c492d4813911e204a930c21924bf07cc14f525d809a496e0d7812e904320044105259876a0bb292bc37d02961ffc42987aa8f731ee40505255808e0a1c0f98212a3d30d0405091e90295494e1e2833ca4a348d41d7524f81b20b92926c6eb0679492e3bb8780849b0d0412652498ade13942c28556a48f06dc15f83a2a47b02e491e4899a45609243e28898a4571b14915524581e60652921c2d5075d49061ba83a8a47f22d43f8c8a70fe11f2e43e87caa47b029c176523381b248ca91dc0dd05d948e641b88010f091e0e3e688530f0548de06c828f05c9484603380d9051e484291ac895100d48ce14782e8a4631bbc917c71f1126229c45247c591061f12378c6c509c214ec2b886f08edf1dbc41f522d89b616da915c6d30ddd46a645a884b914e212a44ac89711291e3e3c780a0908f211c42e88b89077229c41d516f8d960bcc18447c78f8e45bc16c47efa3521fba39bc6db0b161cda914c2f3060d489e3159128a3eb035c8fa48b1916622c48de522581da47ea911c4b7017d475e05380ad23ad486636582f32431479e12787c98142479c3e45221913e1f1a90fc1eb0bea08aa90ec88f0f791dde4478776a4370e9416f51fb814247ec0955219860e466c1a3521791661fba90ac0df03bd484e365830723761bba3eec7c90fba0b6a3bfc8a10efd47668ec82da8ee31dc439b5211808e022a3b2c0a10f161d943de8228a3ef018c0f59207049e1eec3e0c8a10f911ee63c3889f0ef91dae063826f05b51d9e41080a10ed61e423aec7b90f821d743b38773103e47da907c78b0141206e05087870f161d743b28773103647de8fb805aa41b0284207878b2417223c40d52098f82214c40f520783d60892902c3e10a361052901c07305b248063bf87dd91421f728ffc06d23fb12c405f4795911e1e528fdc795111e1e2a8fcc0a10f1e0b743f0c7670fc147de002840ea3eb019c0c291d6a3e7083c58a51f190fa1ea28f7c0a10f161d943de8222a3c347843dc51ed913e1ee23d2c8a10f49205e44f8816a3d7127c0d280a10f161d9440d8585081947a63d291e791421e223b0c14d0f4a1d848f2c7890141478e1dd83a282cb01a40b247978f2e21f43df51e1913e1dca8efc7670f8108763e080a10ece1e3a10ac215003608720b4c06902d147760f5822282d303e40b451db85b2476605087db113e1e1a8ebc0450115475602782c903e208ca8e9c6d71695474688c86eca39f007401782128ee322c43b888a391461c7a8e6c06902d1446e369911aa39702ec1d145078d9e141a8cdd19b0fdd47260fd81fd0d81461e1b49186a38f1b342a186430e111bc627e883f0de21dbe3b7889aa38b1b3c39651c38af607242db51c180fe12628dfc14702e946f6369919ea31b46343f751bb91261f9645387e48edb22543b68807075146e616883a8a36f1d748dac82f099546ce0df83a3236302f42d151a18e3e16e48d088a4a35f1b8c366875706761c328d6c85b0ede20241d551aba2b200c28d4c7711005469e0238216a34b073c1d551a3907646864538856a33f1c4c39b47e78fce0eac3b68806a33b22c48cdc8b30fc54666184915b8e3e456c3f351978d8a1bc241ec8971079212642488b30f5d465636f874a8f3f1dbc3cf5193909e21743fa51919072463e4598848a31b22cc44848439166210a8c5c7b32313225c3f3518783aa01fc0c85185858a098a8c1c3ff0026203c44f875aa30319d48bfc46d092145f637688598b66136e44a889710b1134626880ab09b545ee3a9870aa2f307d40f9835c850b07cc1428262a2ef12fc8a4517587160d628b9c0f5023144de1f29136a2e304640158218a2df227c3ed516d86c60d728b5c0a7015616728b4c75506ce1cb28b3c0ab0176076220fc051083d459640e916390fa1e5a8b0c5ff0c121b028afc0b1016e00c28aec71f10ce456e44b88a8a2b307d40fb86c0a2af014425c841ea2ab1b7c2cd515380a21c243708426a2a3130c05f514f81ee13ca8a6c4b52291452e7698e6b0a263b128a4c1b30b39451e370870e83c3161c2dc41db83c2029c0ed47118d9a1c428a2c6cd0dbe1c328a1c4b509b1450606e82eaa27f037489ec3c505d944ee36f86e50c8944e61608694a26f01b425c84728b3f06cc0ec459b8b3e02ec2cd5135896a1682899c71f075222944538804a26319e4358912f86d61cb2896c3690e5944ae0fc8262a2531b1437785e1112621964538864a24f1c542b98673224b09e4891c71f0faa220c45551218d7e1adc0da81b70665447e2b78556a23b03dc080818ea2371bbc39a91199122445e45988b0a22b1b1436b85330de1444e0808162a22314bc29b8c6aa21f13ac2768030a21b15bc38a858509ca1552376c6c50dd9) (ReplayFast.packedGroup 6 0x4d5e0d881dea6ab113419b535381c20ba29a8c03900b54b5e2e892d6a69f15442ce534d896a168a9a5c60f0c2a1b029a4d1f5030a011414981230d9e4cea9a3c6e70e914d16189831f26870fa41f386c0a3d3018c15891e88f1b018c15883410f194d068f08224a67f0afc1da9334a67b0224175533b87960f0c39653398966108299bd1e1044548269048226a66b03841765333809a06ec05f5331805604621dfc3bf0e594cbe33a8668a65b1a343a4532b87460d9498c53298ade2222993c2c105d14b0e02692c2a64b02e40eb532387764c8615f923aa63f1d543a5531d86820ac43d1922126360034129531b8682068c0a5531985f60d7298bc3b5057e0bb298ac389017d45460df9150a6271a54988c5c90cd14c3e1ed840ca61b19dc150530b825e00b420f530987b61d7a97dc4c325f54c1e25f8426a60b0aa42f6867ea2a30b348a85303897e1092904d20908254c062e48622a5ff06ec94152fd897e107a97dc74725d94be61798344a5ef120c03a4e559c9617bc72a52f58966107a979c605084d134e25984d2a5e315ac2d24295852e0a5439643b987721cb2002c85d0f221dcc410800500b54bbe28d812aa5db0b3434a52eb82d604623a0c7410e594ba60df859ca5cf214c34052e58bd2109a971d15904354b868f092a8a5bf0f6c20752c18966109a95dc2cd053b130405f4299853a1cac14c473f859a1cfc1d152b58cea1cb2957c677053d1f7615387dca5571c7c40583aaa533128c26551458ea64512949c2a704ce1f760f387dd049d4a46452885b0b6547de063803f04de47da941c0f1025d49d62258424a44b1cb414b8214a43310a42a643378e0e1932197c32f0d720cda902c22924074824207476180ca1d828f5c06123d51f1e15387c6a3ef017c901517180be4aea3b8c7130ee1454e06a92b490fb019443e511f85524a4288dc4a5255d0936031824c91670aac93a48af80ca4aaa456c2b5244922ae253920491531c4c88d48a78d9a454a450c04922e1227e02892c0912f127c949488f80be4a62446c2af23ed220e38b92189103012410945598e2a15622aac7150aa9178e36385e28bcb1b1c2f2414b80c2052a03bc05f00ed093e031824e829b01840a6415180c20542039c05f00e5117e032845e829f01840a7445d80ca1172230c06508c101d602f807486171b2c18543098d960c22186c6cb061913fe36484fe8a071b2428145018d92140227ec6c909f90c1e365830684a7018c129446380ca118a377c6c50ddd1cce3898732868b1c5c1a2455b8e2a156a2abc7150aad21de38a911e86971c5c1a543498e2e0d221a3c717068d1bce36286f289f71b2427d47358e261cd239cc7130e71094603182508bcf1b1c2f345df8d8e177a2f0c6c70bc1211644b88448f3b225c3ce4867912e219a438c8a7111920ae453882a8fa3229c3e847b1914e1ec23b1c88f0ec5217644f92828eb7227c3ad4823913e21da406c89f1045202e406880a8fef20343fb47ed901a1fb23ecc80d0fb11ede40687b68f4320343d0485b90ba216a427c85d109d20fe42e883e905b217441647b590ba1ed2434c88310e1200644188688ed322cc3b445c79002171a43fc801110121d64008874906f200441b481590022052429c85310fd21ce42988728ebf22843af48119142204238fc8af0e3d2296456871e911b229438f488b91561c7a444c8a90e3d1aae44686aa910b222c355486191121aaa3b4c8850d55171e43085c680271da400947638ec6004a3afc75f00251d6e3ad8012a5bb0d040d182b106f94b660cc92d8a55b12cc95652298d9648a2924c71524911cde3898736a38f1b848e3518580d646128bdc6cd22f5451e3669146a2e701248b9428580d60a1296dc0df228511ce03684728127019c049408f80ce023a119c04f0465098e0358262a25701ac89547098d9a1c22210c05108410236033808c8117019c045409180ce0242097c04d025d1436367850c8a131b3c284450b8d9e142a385c6cd0e151c3e366870e8e1b1b34386511380d2444a0b1c06902c50586034816082cf01a40b3442380a2108a212c0510849455e1f291568f8f1f1c12752d980c203a40b6814aa5af173c01847d591061f5296ac2ab01a20e9c16c52d3846a0b6a943c67909211ea603087a88b23164c2c89286884f014421347a982a21ea412952d18e0e15328eec1b30b451f2e8b385a28f531f2c3d447ff81be13523dec8530ffd0f5615a81a3068247741c187bd111e1fea1e6c3d50e4a0f32967c58b168920a640088288f47227c3d152cd80be031c137803f00e54b2e15092c981b20bb2963c06903724afa962c20f22514b0e0d780be8f93029c05585a48f1b1f2412940a18f1a0282960c0e1096602fa95fc0e1257b12d405f4c4d8a36313295dc7b900ed4ae605f8025025d4ade16082eca56b10d42654b018e622c02959ca8f151a0dd454f51b780c647ea3c3c0a1236e1e1a942c0e525094ac640b8772a55f01943b39294a55b013c224860d08491e2605088250f114aae1f08462a5530abc8ee52a781c24a8a952c819104b228441252a380d60aec05f52a181421e1c44f877300b6000c93f4005800a103294fc0d9253b013c15e80bea44b068c0309224a53702ac05e82e8a53300d403b529781560bb243ec0cd094a21f294ac49d07c24a4e21a840ea523)) (q (ReplayFast.packedGroup 6 0xbec19c5527839e263aa91c04f1f3a08fc7ec551f8dbe45eca91844d2a3d5496028804d1e3a04d47db5523816e029426c951faa2a547aa90c23b046e3feaa8fc0b3014a077c0268f1f026a3eeaa8ec0512a3708ec83e5519a19e545e05b80a509b15456027804d071e0cbaa89c11127dd51ae394946aaa23197c330861caa1f1d74112550d8d761afc101550b85f654261b18358aa0f06d4097442d87b610b4206550583ca540e15b8224aa03103c04f8224a9ff4a3c41954fd893a11dc22e83ff1026209aa7dc4c1084153e62e4866aa9ef1834a2454f59f6208ec7d154f3817602ac0ef54f18d12172430e54ef85860a0c17454ed8dce1d2aa75c55f239953a61b2872ca9cf154c0a854e5834203b409554e383521e3aa70c3ed0d81537e2b09136a9bb0abc11554db834e04aa9d1d3a30de5536633a91c4a9af1a1c3a554d5825e0ce29fcc36127f1236e46d810b022229c246dca43021a2e52465d4d51196044446d54d5821a042c4a052b9809a4ae2a69c04f0466009c05f54d1909205daa67c3610e5953363728748a58311549608458a9971b8c3248708a993150c28354c78d4e0c2aa62c69b0d3a51f2a39c6e7071e51caa61c1b12825530636986eca7d315dc9f454bf8322063c022808ea97b11b424b54bb905a21aaa5cc56f0b0e1552a5bc36b0cf2022414f54b58ce2082c16a827ca62301b40359310a2b71b2c8ad54b3a07e10c482054b18dc252be3ab870aa6834d0402d54ad8afe04349f754ab84de3892a54c20b0bcd529e336872ca94b01b40348568a94750542db54a18cea125aa4fc83f09f552761b49476a9371a5433554998cf61cd2a4bc8930fca45baa4ac30929271fb444e9196a923019c03594650531523e2f0948d90021fa28add15b2451522e44994898fca48a2738c06b1ce252240b781711cf15226738806700d6373c0b68e02a907019c012801700d2520aa43c539290b138427e5483823e064aa40c06d00d251d2a3fd47f021a042c4a2547f919e044446f547d89fa51ee18494798fda2102a3bc06700d20642a3ac4e90ad551ce3aa874ca8e317f4360546f86ce51b6033801700d6009ca35c219054151a644588010bbd39c6033806b00d237cc79e81731ce1519e05780a305d94dce2529372a8cb005c0138218a8c71c5c43854618c722452a2fc2f3233151762c385569bf705cc0b68dfaa8b702bc05182e8a76b4ed44445459a7b613eaa2bc6c50dda224c43288710d3e1782a2ac7670819514e16181f90465514615e944884eb1b2c3f2887104ea0c32a27c1ff04021b02a26c84b10ae16daa25c063054e1e3aa24c1f10465511e2d19445814e135aa21c0e109ad51060f2875aa87f03741e282e4a87b091c825543b808a50ea7e2cfc50b5216c47e34fc5a1de16b47e2543b81b20a0404754398db21cd2a1bc0dd286b06c405f543381ba50c60d980bea85f1304212542d85760ba2a14c2bb285150ae1328216a85309fca13c1f304c5509631b8c3ca84718c43158c38916322c4448542188f611dc6eb541f9bbe04e46e251a9a352155aa0ec66b0cea11caa0dc0df01ae3772a0cc55308b9505e024811ea5134a24265541590b62292a09c06b058a02faa08d137281f19d433240e781ce03b46e3540d81fe4732a05c75f0ee9502640283aaa80f172c37486c0a80b0a9c0f38267049d500e25685eb081d4f7e25c93dea8030d4c8c253ff86de092c1ab53fd85260bbe06c808e85cf0bbc05482e6a7f7462440353f9870a0bec1ab53f7811206529facbbd156618e45d953f3a22e1cca9c5c36f27154fc62e085e0a7df137c29384fca7d3137c9f453ed8b161cdc9f5c5b710b622e29f4c5270e6e13f441e88b6a7cf1d5c396412381e6058208ec123003204729f2c4e90a0d4f8e2618694a7c3036c26b53df87ca10829eec0db011d4f6e41f88a4a7b3161c9ebc56f0b6d4f562748508a7a720ec43285df0d4a13ea9e8c57d07f6121a9e7c4e90a154f361ba8348a79702240ad8192a793162c29785b6a78f1fcc8c4916ea78b09748b653c38b06159a9dbc529276e13f29e0c46d0ac94efe3da88a4a77b215c2d953bb82b6159a9dcc5870ab14ede41f889b232d4ed641e84fca7671b4c8cb53b1858a0e8a9d6d3ad06114ebe08b850aa72315ec9c853ad8d3a465a9d5c4c70b654ea629b84fd020a065424c81c1098e16f29d3c4e90ac94e961b1872ca70f15c49c353a3a46a0eaa0bcc11302f14e861b783aaa73f0974332539d8f661edc44a871f0d2e465a9cdc8a305e6485c1a55399a45e1bb29cbc25d06ad4e56179834aa72748bc8cb539180c2017c9c7c1cd02ed4e36924938910994e2e0e083d0a71322548cb538789c2156a9c2c81f2416477c907800904494e0e03284a910b94e0603380d7017d4dfe00c8212a30f461c1b480bf00ce0642430c5f910d221829bec04904314dee06f81dca6f31dfc40c5377819e030c0668e3aa6eb091c9b9c3e108724dc6207936fa562016a95ec4bf035a157c2ce51658366037c95e48ab8a3622ac8b2812aa6db00ec0668247087e016a9b5c5c90cc51ff615583a70ff9395e72b85f51c954da60da80f902c14d9e33c8496a6cb157c88953638bd619fa9b0c2bf05d14d7e0648041090601da0b2c16102ca04042b2535d8ee6016a9adc1af0776077a9acd349030a076a728c13f1ca1) (q (ReplayFast.packedGroup 6 0x42caaafc4352199552e22090baaa2f146c4f050e1aa2e438422290e2aa2f10f421f90fca1eb10c421c843721e13c26aaf8f089fab10dcab04f098852545c784804d086a10dc7ea81351e613c26214951700a2552c78490f4aac310d421c9106aabf02cc052955d878a077aaadc1351e6d5566a4685e6aaaf10dc218843521d155560289553a1ea10ec8705207855e481aaa8c8b12455553613791d8aa931b7c384554782b60bec1ac55298dce54a2a42c5712909524ea49916ea0ab1a74184505380a2013c82a844120a5550eaa18441088643f2aa1d0f5088a43e20f7c4292a2d07b60f781ed0ed154fe2f986ed0ed22242a53c72f0b4522e645c94a6aa3320943dd54a7a94e10dc2189519085202dc05284d921d1529e2da94a72a3210a405b80a500a2136487a553d8a9a43f2312c7e50619188631286b50c4154c621b90c0aa3b10c485855198876110421a84290b6a01442a690e0aa2b1b4c39954a988da198aa53c53d0a5a2792a4bc679011212629b8c375237945ee027804d1cbf1adc35f833893bb0f8422e49d1912626be3f2830692cf083c9144911a92e1bca45cc4290b6a153237dc0b3014a077caa345b58b6a277445c89af0e0e1bec05a80a500a2013c21a904112220bb4a8e46fb93ba26bc37d8707117202cc052804f009a008400a81df2a8e04141978335023e0dbc17d854312ce262ca8f893b0fce45ba4d7c0b3117202940ef89dd009e274472f8135026645ec2a1898b127623fc4d7830d0fca20141d782d1048e53d28bdc9dd0b6a131c02884530a8d3e7e41d88571def15dc2db4ef58022000c9b84e5f8b6a033c4e880b3117202940ef89dd016e0144027804d1cbe3bc47798eeb1dc6168c11f849f0bde1d7411482b7056a3bd43a38ee89cbf013c0268021002a547c09d8543023e39b472f823f2a7d274605988b90b6a02dc028804f009a3bdca8c85a313a2188c31286bd0e8e0ce24e8c0b3014a077c0288059120e2434a9f840908863f424d8c6df22f526be10789b091f30d94a9848d78ce252a245cc021002a22e408f804d13ba3cb4383804f065e0e14a8a87570a4a1b3405b80b30b4654f4aa395430042005408f95470382529c0108015023e551c1dd88d71282257436485770e26528a46bc0150046086446b952111f1235e36587171f3e274245cc04d13ba3cb438386fb009e0cd417886bf065e0e141b795150eae14942da86cd016e02cc2a185a32a9226b449d8967136e1b2c36d8737116a22e43f8885b068e470c0a288d706d21cb42b3866d135e15bc3b85549886a54e2a57c435087642b27cfc57729453cb6371833b295d3bde0288435088643fa4eed1af13ba244405980a503be00540118ef7046e08647cf4f0980a2013421a8f2d026a3f324fac4df09f5277648891af0166029400a802303be55244fa82191e122772aa4c531128d3c2610780a5016a0bb4026823b02723bea47dd48d060d16d6aa680b3014a077caa495190b6a0054011821913ba3c247cf804f009a08dc47d88f52a7e16ec777885710be04cc3f2880b06120eac178927a9f3f013478081351f213c2605980a503be277400a8023043202d40108f9f046e3c2408f82ed047604fc7474f9f8a62241a784c0b701664f942ce49dd9dee14c44ee4ef7809e013478481351f3d277600a80230432013c0268907128e277410781391ded552e298853f1359546605b80b32a315526aa4833b0b6a552c0268f35016602940ef954f826a3f6aaa5d54b2a9a013405980a503be0504778554d86765522aa5d549067601444f0851321ee2444027805120ae02d411d9335212d55262da954921a6014485f804d1e46144c4f05549816e02ccaa487530b45552605b80b30e1a546636f85a28b6b02dc05985b50b465462aa3c04d1ccb551c09a813b1cc9551e73e954182663b9aa93c22b0f2e04aaa8cc0b3014a5464a9395378676077aa93d5372a321c1c027804d2a4e5504785552780a2549aa8cd5372a31551609a8fbeaa8702cc05281df06d20762a93c1352a4e3f7c7e7843911fd5506028804d1e723cbc21c823f11fd54fe0e788faaa773c8c0998eb6aa6f02cc2da80b70b4654eca9b85b5016602dc2d18543014a013401080152a7e0cec0ef8ef10276047c735553f8b6a02cc05b85a30a8602cc0528021002a04cc09a833b03be047c743553d809e013401080151e1604cc08f8ea0aa771c1c22690cea7e74fcc42a553980a242faa9bc0b50166013c026832f0dc60cd4a5782fb074554d61d49533901622ea9fbc36b27ed54c60ad818eaa471f94184551f839e262a7e5c1350276399a2dad51f0e0e16d419d8fcb2a46073c02c898aaa4702cc05281df016e1364a914fcb816602940ef805111fe23ec0e795171f9610e47ec45b5aa3e1c1c29285430b6a241c4818577067623ec0e785bb10ae20eca8988f4aa5f02d405282ecaa5b08fc1238f96aa4f013c7d0823f1fbd16d63a986df0d9a0cec2da491d8716232e1b083d28b6b008400a811f016602940ef95292a4e39dc46585b52a5a263a465c96d022224ba2dac021002a047c73b85b5128216ec42b885f0fca202c9148241075d16d63648717119604442bb85b510be528c405866d248644bc48e4e77809e3a2411f8e76aa4f549c0e7952d8aee265449a89612a570444a89947922dd54a6027804d0732) (ReplayFast.packedGroup 6 0x5886ae79196ac3f443c283561d8b0a528ab0dc6db0b261dc2b0cc7132829585e0e48a5cac2b1a6c8cf44db8b6e136c37656138b16321a9c4c6d3271158461b393e6ac1f03cc08c560d8d8a1b1c5da560b8ea655da4c5c1ef1315582650596078b162782b02c6c50d962562b01c1190a1553b636b94ecac030b140db83a2a77b212c9de55ff828a4e52afec02d003a047aafdc53727521bcaafcc5370de557de0828308abeb133c05f5251a4a2465a378c1110de157ce3548306abe304140a28192abdf054c0c853a99126226c41d885b275157b608995e6abd71c5ca2fc6cb28bd46361ba922b231a4be2af4c83f10d5579e8b791bb245557963728626ab6756cc45b55e3a33a1cd2af0c5291749577e0da80f902c557768cb95db9126541e3f2883b2a0d576635484fcabaf037c26c49d193a21bcaabcc38b2af156be38995aea0ab21c444488932312415437755d5839a05ea9dfd3bf02f5574e370861caba346241864c678b0e162c63355cf8c4a224aae6d3fb075d1e1e06a8786a58b18e496255cb875e48d437753b789be4edaae4d18f10a9571e00e8218ab8b1ab439655c3835a0f4aae0c2e3054555e63aa9578a7cf1b349f355bf8172077aadec4db0de5466e9ca919b245122c64589196ab770dd45f255b98b1616daadbc6d7175156d6313861f0c86107a9dbc1130dae4edaad9c895245533ee5438113190133de8c4830899df33dc677873119f556c60d680beab5f21c4449922aa3a317bc8e84c3b86ea220a49dc1ef127514d629a8537187556b615d82ecab57224c37655a98a06568ea3c830cab1f07340ba4621889a1882abcc65f0e9d18862238620aaef1b7c3a65549839a3072aa0c5350a6e149c61741dd835a0772a96c4af22e1541e27e94fd8d520c229cdc717273553d638986d3272548be91786f2974f14dc2938ba6a9db14bc9c9539d8d8a4e729bac4a526e947a60d191e88f1b068c3c647c780c61f1aa35c72728d553ae1ee94fca9cf54b4a7a5447896a511a455c1a911554a061589280a6c712b49b151538946454a88dc0cf2235508e2639422a90f19dcabc535b81ba4d6a90cc03f243150de2bb9512a1eb04ecaa050e1a1ea4382a12c571290d4f2e0d294e6a77318aca1252f781924bda269c0e109a54dee15f9436a6cb15bc9dc521f86ca4f2a126c2b1049922ce06888b2a34f12a42315195894a22ba50dc2b3243d22a636288a883c315bc0f0445d893a11721a6c1b9143503160dc834c807b00f40625175858244fa895c0f92a0d3fde2bb93ee9fe706cc9bd488f8186223a7a3c36122e934ee3aa94ec99ab06e4a754cc98c0255da142c2c5050920b63a995488fb306e49b247d78ea646523e7c2c3225512162b78579137505de4aa86cb0cda019402f80630cee24ac4fb821104f61f64242817719aa1c7a0bbc48513ee2554ac7805f00ca19b403186771256084413d87cf242e56844c0918f08ea01843eb8f5b1fe605dc0238583012615640ad89ee8faf12144fb895500be019433680630cee24ac108827b0f9e485cad089810fb21b2c13091a71a761c7a242c9f712aa017c33680630cee24ac108827b0fb21b2c32c848519921c7a242c65913ee255402f80650cda018c33b892b042209ec3e792172b4226048c7872b00c205dc2c1855913de15847a39179234d05de032805f0cda563c031892b04f61f5c41684850f9e485cad089810f6a1f6423a86cb02ee568c4f787150e3d05de030805f00c623a40498177008e16b47fb55a78bea543aad2c15b0ad1568e395815b0ace1afc1ae55a180c2018c9ca559f8986567616380beab3708dc11d9000ab331ae41ab5597842209ea3b7c76f222956562859593820a0c32ac8c15b2afd563e33a89c0ab1b0bec198558b8e46141c35b870ca9db0e3ca7655898c5e082c33893f0ab0f00ac00c8218ab0b3bd411355838d7a188aa0ed41d0cc95606066950e88230f6c208554384ce4b52a87cef52a1d53760f594dca84710d47944fd59faa550a61bcc3b284630daa75c10129d555fe2748566824706e409151bf8aea46faabec5cd0061474636991d10e6511761ee847708b955ee30294faa68f04042b191cc94634d1c1d14a1b897615842d04a118cea173c235866287db0fb45088a25041e28c2508c2090416290a1f6ca1114360844509432580da0134196832523921b041f68030aaf3097414d55778d6a1abc35d91c92aeb0af4119557387b6127c241804126be45c43c0812924161032ab8c66f0bbd55be05980a502fa0762ab6c66f2251540e2fa9502aad715c427084faa2331ccc88c9196aad31eec1115567877e0cf2ab1c76d0de55056a0a85bc869b15840b14285869a0a12aaac77323da08a2a8bc23b122d438e1b7832e9e533ca421d843f21f13ca686f844321c522e60c4872c82e710fc6cf40c582e60312288c06303d61d7a062c0c500e907be0f78f29087e10ec45c85110852014485d92d121f1486613780769e5322e42888051215a07bc02890df0886438c3839218917310d421888b90852545c05b80a5009a136479443bf878e0efa849c1e50445414e1b281629e571fb41864f098dae465a288c8b91e1207bc028804d2aae414caaa84411e56424c2889562aacb1bbc8dd8308aac708ec4835561878a4cd2784cf0900a20134ab090bd02723c72ab0c431086e)))) (q (q (ReplayFast.packedGroup 6 0xcf419757798c9e187259bd779166d5dfe3168caea4f71b6c93d577d8c6e18e456c577b8c722b4abbcc20b15c15dde5ad8211177957ce3f695f2ae435c84451577584162ba2bb9d5330e695dc64128830aedf190c384439d86ca0e740a98358ae475c8c88a54ed8d8a53b2b55d6ab0bc155f62e5957ca4f7210c88b84e50b26148c8cf812524f55db60ad8358908f211c291576b820a1432ba4d74924915c8e4498891113620ec421885b2e4522c636988b0aed315dc57253898e6e4e2445b57678aee2e6259dc52f0a6e2ceaacad1892b294e36297938caecb116c2aa57638dd25352bb0c15b2c895d7e06a84caaebb20343be570b828a5c2abadc84311215d660e781331ddd5d5eb6580beaeab0fec1fc8c24908b13944228556a91f523c41651a98db613942c991a9233d5d4e0988522aea31d4cabb97370b395d3e0428194ae9b1a4432456638422598aba5c58519315d260a2818eae8f4fac8cf5663acc62c62ba2c21105aa09e2ba1c1050285576629c81111112466441e95d8ae8315dc0888f2aa7e74fcc2db573f839e14c4a5152cf8b0e4b3aae8c2112ba209eab88c577168150962bb971098df15dc2b78c6ea3234644a12573dacaa2b62b9dd1a52e734fec18457378ea61f5c2619576ac3b15bcb0e4845908a148ab9ac4bb0b3957d626695f4853b014414e57338c5a4fc2a47c3070c52523aa3ac15b28e95cc61088b4eae5f056cb75572da686109aab5c3fb2ad657a42f3572b831e0644b94c045023d4e3636b938cae4f130c2ce572581be077c05d84d6ae474fbc29181310b6d53d636294f4acab073cb2a871eae43463c2ab571f839e528ab80c01b2e015c762938c2cae3731ac2968c28ae33160cb8bc36f2c1550562649414ae2b0c541ab5713adde15aab88c56f18e55c3e015802f09e55c3605585a28e7321c445a8738ae1704140c757098af2311ab5ec1452d79203e29d95dc8eb71d6c4078400ae0f160c3a65705839e0eba621c5771885216642c9196988715e42b78c42984715e4611545d89c25172b81c2d5075111962d184b508ca124200fc069003e5b9ab80c02b023d5bfe8838fdd0b5a442aaa0d6df06ad31b6aa085410a6231b2b7ec56f18e95bee2c5858719115be6097832eadef1b1443856f5897612f4a5d56f38a9a141ab78c54d0a195bbe25d85a2970314fc2988b80addb5bb45d8858517515bb62c58587173d5bae1b296d506b25ba60d8818ea45f1b1491756e786b20d6c03596deadcb01a4035835aadc7130c8a456e1814602b40ef9476adbf0c041818030adbb01a40338192adb7056c1b296baadb34a6c1e951998d964662b1bd6372d995b5e1c583d0adab063c0c980d703bd5b4e06d84d8ada30d5cb67c65d0d815b363aa838b0e9946768ce8308a77b16149de910ca82b14fca0a54fda9fa155ab65c1d507a55b26292850cad8f137435495f6aa6b54d439a54d5870a0beca6a56c584120c1ab61c6230c3e5b06260841eabef57dc28556bf828a156aae8d5d10fa55af60e0818ead770bec1cc8358ad730bec1cc8356ad6f21c4b5ac805075d5ace0e6969f02f53e7e2938f9ead63162c8e1557984de0c32422c845109952ee3a994baa8f70d84abc875528f533de67b86970d465252b57d22b2d5b44a444986a7135d5aae34e88fa8117011404556a9909e19bc45256a7ab9e1bcab52c1c902e95a8e107830cad431ecc3db91890e3e1a8c185569f8d961ecc3db91890e3e1a8c184558f8af6563ab4ec4e50aa9584e2c3961298a715e42b78c5298af15bc2bc8c56ad374624a6356998dd2173436056978422083c54e56958ade15ec5405693810a1262b48c56f0af6290267bc6c519ed5a3e11d9044943315bc50c4c958daa1b5c64a53998d8a4e62ae5c1cd2b955a3635e8356ad1748b48cb4cf7a726222434e8cf6ad1304142855687a91e0c32b42c2fb072a0d5a535c57b0af229aa533c5790af6299ab41c5790af628eab40c4e92cff0124285567d8d9a0becb3dc6e30d8159e63658870acef0844b3256758ade15ec537476d8eda1bbab39c859298159c617d835eac970b44b25566f8ce221c2a4fd49f10d52a3e108820f151d59b608884fcacd31fb4b3454598cde0feca2c566b90ce201ab34c69d060d564e8c49592abbb0444aee56678d5a1abc30e566584122b9aa3dc38b2b31140ea3d8502ac9322248c49648acc7083c54f56618b161ccab2fc1c12741489e2e086d5244d59761b791b8acb752341865415839e5052b2cc2fb2caf1ba419a56559016490ab29c5630d8151663649458ac9b1b24b2688a4aca34fec186564fabb20c2ab26c83f2a25592e0e083aea9771b7c3a44487890e52ec2f256338daa58ca049c047012553861f594e09e573cac38f564984220c32b23c6b10e5959161b082fb070a0d62b21c53702265772b20c5770af615e45324a599806160452c563f839a4aaab1dc86b10da1fb441f963b061558f629b95dda98a57721d6c7b7101607341b1916d06ae05141b7938f075a01bc168829eac771aa428051bba3761bb2b1cc20f27e158de35c8f46ac6b01bc15156338c561bbab18c3990dce1d329c9c6cb27253e7e2c58f9f1fed58be2c594a2a633058c98c5599ab321d32b16c1ad03620d6ab15c2fb2c530e5c1ab562786ae06dc0b1515da2ba1782b12c4b109b1588e2c287152945) (q (ReplayFast.packedGroup 6 0x224c3f887e511ce162c47048e78d6e23b484b88bc8707231c2c189530da2465c44e880b07560e0c2bd88e711db1adc4f883751179239e46389530b161b448cb88930fca160c470c6e711da480c48c48bd91c24eec4b943838da2465c44d885b0b7a1adc2c188930f62159c0a2838311ce042cac743838dce1adc2c186d1232e227440583ab075e0aac0d584a101aa224c3d887f1117a028493787e50d6e160c9dd82ab03565e841c1920324524a4c9ca48bda72222f292bc57910e1480e35b93bb13f7261c914820f13f5074644e880b1136216c0e885bb01aa0eba463c8c7016623d4375804f004222c4501c36f2f01231e46389f18dce279a463c8f5014a02cc0ef86d1016e0144027804d0dd21b9c50189a90b46257446381cf03de3bc47d08fcf24a2049c2f7840b026608ec066935d2d4d27b60ad89b786ca0d624bfc4ad03ca480a47ac6d1136e23d4a3d86e712fe580c4f689e713e215bc2729115271a224c448889b028a1f94421885b0a4616dc098964522de261a4f6d60312fe51ec47a89b713c222c488c82b9074a1b444f691151136216c8e188911086224c3f2856f09ca4e342db8523024e04c48b79256ac13116c33156038a8226da4bfc9b70a8202dc05986e70b461adcb0489b70da2008400a919711261f944bf93bb2c0525fe4bf88f50d6e5a248b757238fe2425ab04c0b701661b9c2d1947b136e1bac0268021002a047c2a4956f9e6a04cc76955398aee5c8aa60c147249151ee3739608a3a31adca3d8564917b22f4ad093bb1185425e179834692a31504c0b48f58dce251c05b80b300a2013c02685a312ba162c4a88f2f20ae54e409a8fcf11ea0f1411d909692a3251c4ae858b136e14bc35b91d112a2530444d885b128e25742c5804f009a02dc05985a31e1604cc09a8ea11f4216dcab7856f0ace25324a8c94712ba162c29791190dd217ac4a851d1a3a21ba44a851d18bea4742bdfc43121d9276ebdf858b0b0e276ac1cc1ef135926de3718a04935b26b42c589b6b06f02cc052804d00420054475811903b207240858e5cb06b283c2c589e4868b1fc41a258338d7a1ad419a58318e2e0bcc3b454418fca1c5c17996c70ed14d7601c944126b9502ea05805ab05f224c4fac83b13e960b6028804f009a1ba4beb86bd06714e5e1b19396b0574e7c12e968ca73f19dc9cf56d7898e114ab5ac6192f894a060d19280aceb1d54b6b560d81124d9aae6c5772ce9521e1b19486a433031c90c54bd8cea52f2269c44909a555de3a99576aaf31b2cb065273857249ca3fec19d0ff9480e2fa92032a0509ce139957884eb57348b742738e3209cc13a96b4aaf321c44448805231255e41d7566f8d8e59bac14c2e305c202fac13c573111160963368888aaef1b7c3a482cd2aed608e085916eb0431b94349874ab03f044c8b7581d81be488ac0dd1bf2317462c8b7581985e6605e0859494b02b0b04a19581387260e4405f56d786c25b5ab9cd7392fb53c860e6857b0b6d3ad675a81331e41570603e95c0b02319943e78626b01f019c0368496afdb01a4036856a8fcf0bcc1ba87e6a6571adc35c8102803f0d94034806b015a02bc995801e8c2f185c3604c238aee308abebc6e90c4540b6b6f97d6a02f405cbf6902cb01b15e4a76580b89d213b48e65809a76206c40db8190afaf5f5c018580781ee064aadfc0a92b7d60160d691ccb00706540c880f3282d5b9e01881572dcd600603491cd016600c2bffd02b046e4182bfec58b25215fee2bc8aa6abc70dd4af19228863f0c7c36057f985e65fbabfbc33d21815fd60dc818c841b0834914570384125c0a9dec56f27795fce275850aafe306c4be581dea95701a4035835ca0cb1c940ca4c498aee15e46244fefa0ca52ac7f7506b8b420d347fac1bf06b138f670a906b1c7a09ac8024e159c2a099c1378e2c9c2b38541348ff4afdf0dd41a357ed8e6240a2bc9c1592f255fae2d18568afd30aec1608664a5ef010497b57e7836e47329bfc02b26fd39a6bf28e85026a39a2bf2c13302763bbabf1c3eb08e549a69348334afc313a4b7957df8b0e162c64547e78fce0c1a841d0830476411abeec2c90465556eaad8fdcafb70dd41d55703ae064fec91450a7a14e434c39890d6afb305542b357d7822a5f560ab96eaafa71ba4be486c0af67073c92154158af25052a90d7b32a423f8a124c20904915f461049228af9f0cd4be6c0fd0d815f2e05480a707455f2617e97c8af670904bd957c985fe00c2be3c1351fbd5f161658232a2331b4c88c5545aa8a3c8a808d047046e4042be1c1590ad548fe1ba919f247e0d22be0c1bb07455efe4f8858513cd5ef6843823b20955eee2c195b2af73022424a57b78d7e0cc29cdc6cb27353ef68539083074e3ef2bdac37506895c6e29c971aaf67548481a57b1837a0cbabd7cc410992318abd6c6e32f4d5eae07a80f70d815ea60888f9eaf4f0bfc19857a583620e8abd1c247047e40d2bd0c3752f3f162c4b9579da91648aabcdc70721615e660f5878caf2f013405983a3065d5e5603e8190af2713c42b34c958dde48ac64a5791971a13245c155b3ab665452bc7c25d27f14c561c39314af1b0dac03e82e3053d5e2e160874aad0f0844b435789990214ac64b578789121cb2aacd559060d5e1636986d719315abe10896aeaf07056c2b55781825e) (ReplayFast.packedGroup 6 0x8fc19e87071fa102560e880a50166077c46183470a3e01347738095047e0cf43838ef2812b074405280b303be01440268eeb0a2a14646808383068e147c45e88c30d9614c42c481ef0be6469440388030f3a07b40a1810f020e025402d877323da088c113809b0816502a04ac6cb009a34040f680511dd602d404c8095019a030c1118ee51bce1eec91b875f1dc20f8c18287688be7013405280b303be014477586cb03de0d1c1c180b7016a013c1b782b52c16152419c86bf05e217cca8780cf019a030c77692511dca379c26b933d306d17ce68085f3110a1e7cba1850a917b14c42c4858d03de0144027804d118224d4a9481cf125e1c5c46188c519fa3b9c77588bd0a3214541d583af06de0dc411d911f019a582c19c950f12b20bc4a9f48c5839e230c46085890b1a07bc028851b2a4a22f41d583af06e208ec0668fc3241e00ec94748c380a2013c0268ee30a363e6a45ec93b0a6201444038809112a216c88a89590a861c1c4a085772dae16f228fc53101660294461851f28e624d40ef81cf1179230ea3985310b0a02cc052804d004200540ef8e690232047c45e81cf12c256444cd48bd80a2013445e451f8a6202cc0528051009a147ca3981df2fca17c44d281cf117b3bbc28d8fcc8be31b5ca49451fac160dbc28f91af1341147e17980b3014a01341d2973b03be5d6228bc6d70a4a1baca49854906e704149e741d18b6a58140f7834701660294028804f009a0dcc0e888c528e654a44d281df1352260c0e781050e2e09d47788fa11f9e3f1c8b7823b019a145c093851f00760f6c3f181ed281507461b985311e121b5c44987e503de02cc0528051009e51cca9481df135a0414a4989611186073c0e88309061a49447d08fcf1f8e0bdc12083db26b90dce29885b52c0a02cc0528051009e01344ac88c11e121b5ca3995291122226c44e893503be24bc42d880b039e1c5c92883ab1de216ec7d08fcf055603341b98517024e127c7e391e503da00ec984434792a617c41c188bd068e278447385251e12224488b88930fca1b5c37580b300a2013c02680210a920cf4a6a88f50b161cdc88c836f0cf60ce48bd86bd0c4e241c4be45f1870622f41a389e111ce149478488930fca1bac05b80b30b46013c010833d29aa17c447ac9fb123117c62928f091122445c44987e50dae1b14028804f009a1c4c2c5873722320dbc19c82f10be217d47978133061117c6028804f009a415c78585f10a2e1da2473c52511ce1b5c37580b3009e013401088f50a92535419a89870d7e241eb44949291eb3c244489117009e0134871873691cf02d4027804d11ce5e5a470c5c9273d0d1e45e88f513ca16d41a398390df7008400a8543023d0d1e47a89e50b6a251c45e8347022228044e3434791ea27942da89db128e279c45e80b70166168c1c185b5016602941a387070676241c4ca81df039e39da1a3c0b3009e013401086fb065e0cd447094d506de1afcbcf8567028a4f1c1a348f591ea25644ae858b0b6923d64f888bd016e02cc2d18383009e013447a9835135226b44a681331e163c8c1e2891704763c5a4a6c9ad141e1b6c028804f009a3b14750894d076e25cc19c49ad809a26b474381351cd526b6099813b1de126a605980a5009a077c4d281cf1d0e04cc77848f5816e02cc2d180a50b6a276c2c588f503be26a437d81cf0e0e07bc48c89ad1cee150c08889d691eb16d42c5804f009a0cec19a86bf11ea1fcc41e94370a16275a4f8c8bd0042005408f89f1306a28062a1983893e316d4502497380a2013c35e82fb130645bc3f191170e6619ec2fa8627140125364ac8a0f009e0134197833506de0bc48ce873691eb013c026832f066a0dbc35f82fb0ace261c0a2909691cf0bec19a48bd8706013447388bd11ea25342988eb4929b279438687570df523d602685411d6922f647380b70166168c028804d141625cc47a894d141625cc9d9889310761b4c47380b70166168c052804d128e27c44ed93d5138e15dc734811103b2524c27e816b09ba22f24f8c04d2add25ce2a0894d929a14c44f0494d9416239c05b80b30b4601344a689e51cd202cc0529536929b014402688f58b163cd4099914a91cf282c010801511ce047a475c5772c79239e1c188e713b616d4475894713ca1b4c082804f009a23b41b7833905f625cc2a0949291db150445848eb91ce276c05b80b30b4623ac05b80b30b4616d4052804f009a23b4298905f1e6a04d47ed81df078a545c84e48ed80a2013479190d30a2642fa475c021002a4bac4758021002a0464297804d1e6a04d436d852f009e417c0268f35020a02cc0528fdb03be05f41d28f7d034203b4476814d0f5622c43de9493056a0df2476c52f0db615bcb4548eb8db616d40268959129a14bc2b78f35026a5a2a473c0b70166168cb0389e10b6a13a42b3804d11ce23b4475853102fa553c79a48ed8042005497548e78a5e13a42b3804d1e6a008400a811902fa553a470c0b3009e008417994d52f3d0e0e37183830a820e0c29889e4918f54ccbed43838dce23d41c188e1016e02cc2d185b5118e02940ef81cf067a3efa470c6e307061b9cc1a48c7934a16d436f89a90b1626521c1c8f50706265447a8383118e162c37389a88707231c1c186e713b50e0e4a988c70b061adc2b38145070607342c186d1232e))) (q (ReplayFast.packedGroup 6 0x51fc10d949b05ca54fe13582691d1d52ae1b094aaaa6f19dc988512f8cf244baa7cd1930ab5400601484269ffb01b403594f89fdb1ae435e861c9f6715ecb1f4f49a626199a78ccfb3026a3c62794c2f32e71398631484391e51084e05780a3141254dc1098e0f85da5242172c06b1cf204d47304213922a54dc05180af05ca0914123806d00ce017400b806b004e01a4109953f1ff640047a48fff1c1e3fb4119831b062a12941f08439018617a477d8ffd081e06841588766aa9f02c405694810b3954fe05780a3002e009c17282131fc154de3148f2c9fc308fc12382451fc154a617d94aaaa4b0daca3b551f80d601a417d916caa2f1ae4ac1549b80ce01ac6e78dcb04ce3742a3dcdcb0bb6375aa3cc0b1015e01b4035949aa8af02c405685a2a89f01ac034941186c20d6a76ec6e50b923b729f0c2ed05314f5e2a1850ca7a718e410795cf24554e5638e8ec58c723b1288cc36b22314e2612e8363290e0a8406c808ca6bb0dd4bb997daa67b514c6648664a51f4a3c6db5309897a4bb2977c43b1b494bae2c193c0a51f10d46d749af90ca26bc35385e2a46f15848a452058cde23d2901c0cf019a35e28fed29d0c3d47de63d820f15d5288e542820f1445478e25d84c30cc546761478214a2fb1a9c183514ba2fa1b3c8a58a92a2fb1b3cb3b517b8d9a193a8a5c20f167d447e1058b0ea23360a4bab4ef18ce23bc2871c1e505520892850c4491b49415e3bf80748a6b14d463d503b8a6a309a523ca770222291a7fac0d903293fae35880b12fda16727e7c6e906713f1e33b8fa78b92199210bc25d04c2085a7d0c20f2f393e6ea398ea11a753df61aa87d92da13d062e48f358d0e1992797c6cf225d3c8e1d0812e9e2f1b3c78ac331066a06ecbe7812e9e170e2c1e741238ad6048c2b24ef1842223d2777d79b21d13bae9e995aa9dcf1b0419086269dc709648b64edd8d0e1872762c20f11e93ad63438d3a9d43130cc0a4e8189d24f0273bc687297539ae23695a49cc7130c25d936a9c0f06e47fa4de78dca1a1c30f4d019a0208ec11b90089a033fac120903a99fb0e9c15591f696131cac0c84023805e009c011801b06ca550255ac1f126f9298636986712d5d296e2c39514941f1b5c2c2917c908f137c36d87370b16149c4234a0b96462c241078a8c940b191c4d090a09407594c1ae4a018cee09741ad83570d7a03fc062866893f7122c02293dc93e301ac163981c93cf0ad411449e58d6e5eda4f0c5ef056a48124edc4ad2b4d275e1e292b693ab030c02d49cd833a034c3c849c7896610924e1cc0f2b7632624d0c9a513422c0a4d6cafb156a084454e49a98412082c5da49a5934a2be43158afe934b18cc31c8ca8934332ac3178cae933718ec6554995828204d478a41078282041a4c7c233063a47224c5d15926f9261e1b481909307513c1314165836e0d4c0b2497d8aa2058a4b9d44f230925b6375864e92c3067476e495d87c212942074959962a45bc5924953837205824a6c06300c237ca4a3c1311ba5205640a878492835b540d7818e90eb12e41f284268c7f17b4a8287c310ea18fa49dd385081e24d6005801124fd24be0e781c914b524660e781c914c1245e16092972271241e25784a30b65240e257868491ff11b42b548f591ea1a64b5548f5ad5a1bba479c58527ad239e24e84ca918b15eca5148c38a5e4e22460c6c728ae1a6434b915c917b19d49f345958b2a0282442c4710ac91e8e3f692288f3b186422a46fb8d8a1604ad745f389164f822f8c5832e2e0eaa2dac529305e4eca28fc2a92b0114761b283590d66146633a94e88a2f06b403480df23f910b60d891e287c706040b143b380d6019c14c88f2870712ac216434787ca50442e48426860b01ac16180be844f12941f0840c83df098c100866283db0ef41d9872c83a306a49774127827604d4731410fae46201200ac01513c1041e09a8f00816745bc04dd4791fed02661b79706812b033402d4015816602dc04a859d0b0616d41a38099014a077c00a854909d254a404d8935134a145c4b0409b8166013c01081cf0136256488a889d1016280c1d5409b8166013c010809b13060bcc285810514065cea04dd115113a202c50191a4802b013401080150a6239a49f2811e813302542c180b3016e16741a380990b6a254ca948383009e01341c783390d7e041c4c19115112620eca1b809b12d9041e083810f27ca2752087c531222a17c4449810502221f949ea92291206083c4e6409992a602cc05b80950b3a160c2da854909d20d1c1c180990137013c0269529071e260c19c911505e2224c3f295f6813302cc05b80950b3a160c2da854909d20d1c3aa85170e2e1b3cb028021002a142c082811922de0da48c4872d0cda22242bc8675138502561a39473068e074428f858503de0e0c05980a503be22f404a85a7039e547c4cd952912c254ac4c78543013102561c1834703a2147c05280b303be22f404a898b2a52258404d8543131e041e2bb952a813716144cd80998a2e269204ac1d1014a02cc0ef88c307060d1c28f88bd0a6216142c681ef00a2008400a80950a3a146c093952502663a0408c8fc30076026404d9529020e033492882751305041e0b58051016a008c02d87730eea1e8c8f6877f029a4aa47a08fa70302098c703826500e5026e37d88fe8133) (q (ReplayFast.packedGroup 6 0x110c06784a10f152a366e78dcb1ba20a641338a8c8f271e4c3cd87c110424c340f181f103f2372c6e7824d04ca099ca1f8dd0a61b08ccb5a85e90c0e37646f184ab087260fa93ad68b01721efc09a80591bca372493a81ad036607c4a2480e71bc25ad42f48dd903a2146c255879b1042104a93acdcb048a09046f1930d1ba11efe3df913d9bbe507c0a081af1b911efe3df913d1b911efe09a8dc51ba65dcc05d983d0f7e378c09a8dc50196065c0dd8dd5057206d46e380610f1e214c0de8de10e6249d4481556187ce142a93ac5e90bea49d46ec513db07a1efc6f180b9035e06b40d981b11b8a371c6f08dd5227a374c6e69841019a033c6e895611bb9610615c873100c2065c05d8791115a21fc28d86831bb217a493a47bfb08237240d7941f0f7e374ac20c1411ba61efc6ef583d895e4f6c6f081bd283d1efe9ed87bf1b9a44f4bab53db895a128c2548dd91bba376c939c44722ad1efe2f6823f056e065c3df8dc5035e372406597eb27b51efe15b8197026a37240d681b30362371c6f08dd500c208a43b287bf019a49bc9398dd0a27b04d46e48dd3014e02e4c1e80cd227960fe28d8412b07b06c46ea82b90366378439884af035a371c030819701421e44937887f0d0617a4a29983ba502373ac1cc44d09b144f689e8dd0a61b029c05c8607264e0bb4a2983672619002e0058dcf082a17a4a29530584fe0ba295dc051024202fca0982a505920afc6e78dcd1ba207ac95d82250f8621fc9825837856e08fc24d84bf096612e43418de11bba376c22180cf0b1e4782c1ac55d283960be30c916c8abf04842af9817acee37522afc2ab0572157aac2c2a70566157e6e88de501c212dc94e432d887208fc2f795848047332424f82bd019e10d40119759302d008e65c87730eee205c20785e928a608cc6e7802b03f60c9c19686c11baa5e7c0cb81ab034637846e3855f0fb2008c8e65817886a033c24f96af2256371c03098150bd2181c2078de524160c9c6ea82b90346483ac0ad4512f2e372abf6c0dd258551ee24e83dd08bd18fe6e5947b0c7d5fae21f8dd6a57704842f785ed1bb24aec6f25527817a02e439787310b463782006c1a7000e483c8fd921d001a08aa003c0070012549aa72c22b0f2e5392bf2c2a704ce0b6abe6c0fb2f995ef606e97b7826a3722bd1cddb10ea3762978c1bf0e8e197c97857a1acee3732bcfc0630562483abcdc49f093a12842518dd91bb637846f2806d10ea3a844f38dd0a54f0aa41578dd1254e373abcbc2372f03374cbb9c31b1b995d6601d8dd6aeaf0c6c6e25743a4c63712b9ccdc52e4744ac6e357179ba2090406a82ad28a60b6c1338dceae0f0ed46e956d7a4765b461e28dd2ad5f033c02d56ad8856375a969c26725a5512eb1f8dcd01aa21e49058853095a225c2f494532892373c164944b1baa5aae0d3968b9b8a5a2618d8dd2912f569c44b5677862a374ab29d1571bb159363c8927f10520044231563f81aa0adc11d9607886a276ab02c4311bad580e429867ea7b717b400093daab9f44445815341862e374a307cddd0bd20aa4000812105a232e4950849f094612846ec8de51bc201444f38dc901c645446ea81351b8a06f43079156800300040049340a3c3019424e92a093cf18146f186191b9a08f42f495cf1baa375c4f391e126d9183e20c8121047a183c2f4805113ce47b43b9805b006604bc07e97d2ab9f12fcaddc74723b956ae6ea83271b894d8e2f58433055a127cad3840f103e214c9b155a787b6375aa38c5f507b612b420a46038c0651c2ad2c5b10b523e4a7d2c5ad1f492ce6338866f167137b609c813f02823972568c36315a137a66f4826b04ce37b26f4cde904d23bea512d5a5145a044451255a5821604345875583ab063b1c23e8ddcab07120c23b8ddaa9ff033ca7f88e6ab030344949556f87b6500aa4dc4c12d6a18640178426a8ff15246c6546188ee239c418882508bd239e23b88e6a7b70adc11f92a0a4731b3419e8ceaa3ef1b3436791f70a4e14bc5cd51f78d9a1b3c293852f23ed46fe5738afb0a522bba8b6c4c1084d3f8691c84ca9ce3514ca2882a09a03003c2064cdf9976405411b904a997708fc1228fe295a345b40db835693f35e8cbde49bd822204345244999848a08fc7c04993839e072450a497781be0f044b8c1b303bd25967f08d0092972a8c5478ad0928b07348df493989be14a427e4933821633da090c12113f1237e2bc856f13790486a30812091a70cf419948cf8b0a4a42090c1211411084e05880ad00da01a4bf54121842602c40148121084d0d0e39296e0824302c40148213083e18a47968025002e04848e385430e4a5b8408c850c8243048405680a300ce009400b806903be047c0c683430af615dc46f4343929624e405680a303be005c012811f00ce01a40c6947f11a6251449982f3119e073473883431cdd24ce49989772c9a25c2469c06700d2063438b8cdf1976338c0b788d2929719b49884939927226644c9952b12c9251605680a303be019c0348017004a047c0c6947f2332252c4a28ff70d924f6a172c4f32cf9048609095371259048605680a30c523ff40ef806700d20b942a18017004a047c0c68265015e028c09042e58dc202c4057806d00d620b4384872326250486175952904ca02b40128017004e1c948e38121025e) (ReplayFast.packedGroup 6 0x37849788ddb0aa6118c1f087aca5e3371c481c65f10f75e646e74217842e378425587ada2da376210bccb922da376410b84a51bb5085e34a865b0e861b020e5c021004a039c06080cf017e12dc6ee414d81f2371c0d196891b9a027c0728021004a039c6f282170182033c05f8ddd096612d46ec8de10bea1cc40a6887b120505360678ddd096a37842588ddb0aa647c40a6816b0396459c6e442179bca1eb407c8dc700c2027c0d196891b9a251c3c888290f1e214c01682171bc24bc42fa85ed1bb2378c43a97971bb637742a99848a5e31cc404f8902842f251c01693071bb25a246e685f501f2371c030809f03461e3c8ef801929ba08ac3b28dcf03ca08ec6e58dd1042e50a24a3c4ad09525e8a3d6c6e901fa03ec65c85c90d81186e309861b0d8110b6a0d97b6813f1eb46f289471bb210b404f80e5004a039c65c82ff25e217a430386870d12185c6f180fd09e237142d28de103a222ac3cd8ddb1042197cc1f8dcf086656146ee52f1885a0a94953c02b04651eb615c87ad1ba9251e2169817085a00b415c982f1bc91eb6b3b842c8c2f184430b442d9b9a0abc6e782b51baa251c1a9842d056e379407387ad1bc21d1c97884f10b491eb66e682af1b9e0adc6f2865f1bb60ad46ea894706a6371c19f8021254e377404f80e50aa64f2c3d68829284211824a3cdcd055237440738025054a10b415a8dd500424dec6e480bf055e373c15b8de5005632e48c282e327620bfc3a280fd13ad10b66e682af1b9e0aa46e882b51baa0adc6f282a501ce32e4b67984b085a0e8c17f8dc9076a1974be7832b128e3712c25c2b71bca12f46ed84c31bc200849538ddd055e373c15a8dd501ca0cfc1a98dc70aa64f2c3d68829309311746eb56cf856e1a346f252a7856e379407384b7254d5616ac282af1b991d163a296ceb08f06ac18b8dd4ae7306a40d29738b08b13c4be95843825e3712c1bc02f084e21d48b684231bca60dc6e681f903fa19aaad5c1a9035656aac1bc4bf1bc2078cc0a8de3044b17b415b823f044a1f0c43f9836b02b112c2d48ddeaf2f112497a57738c8e26846f154e5856e146c2fa94e4ae470b0405f82ed098651cab6bc4a30572483aaaecdd51dcf069c6e281a32e452786073812e939b05046e4451185762782192c23b0129008e03684bb0a2237947738dc91bb2375c21484c701ce32e422980230bd217d46e69451057a4a74664804b28a608cc015802f2f7a60d41928dc480470f6c24f840f026a20846e98dc5004644ac6e683171b8e0adc6ea806113993b9e07380dd1dcd14466ec8dd70852131c16084530a225b5c6e445119972144409a8dc5009a498c00c802d01fa17f4be9451180760f6c24f80cf0cbe4bec6e78dd500c60674158878b23ca04d46e2981524c637340728510863f0bfc07e831ea4470b04911535384763742990c31b283d44f607080e71dcf55746e94d019a0206ac0cf8dd51b925c1c9904d01886a033c25682b300c6028442e879122c61dcc4108ee7227a17d46e694511b9600e402d98151b8a146c68081d0a27b018c15984ad1dce033c3c791df0f22208421a881b307e3714c0a8a1b1b993b9e0678791104210d407385e9103660fc6e2812f2f2e561c6e54251857a0ba4132867b1992127c2028cb909761e346ed92951032207c3e0882510a644f430593531b9e0acc8ca911b0d0a094419f837b029237546e38cd51dcd4d4e15e82650976376c94a88190f8244f41418e62a27b514c1198dcf03c62a36159824e8f1b17a43c68dcd057a0bb4323833b1ba51e362f4849f019e039c2fa8de509860b0497d8dd5151a4a8c05f8dcf00d207ac3c68dc6951b01346e28dd322ea5eda49dc06304ce47623dfd1df29b9039e073893b1bba10ec6eb40e79276377407384a12ee5039ec228dc901ce01846e381b513ad039e49d8ddd019e2a340738dcd032e1efc6f1823f30864a823dfd3531bb21efc6f286051ba644f42258336b08b24ec6ee80cf151a039c6e68197035a06c46e38dd500c20ad4950823b1ba61efc6e891751bc92a362f493531bb2039c6e68197308a2a349ef8ddb1bae019401d913d0f1608fc6e992d11bc5611607398431b992a362f4913d26a637640738dcd032e112c6f18dd7047e00ec3c5806515194d4e49d8ddd26a637140de81af1bc216b46e4583b8cbe60eab5ac42b261d4d4ebdb893b1bba127c0738dcd035a06cc0d88dc71bc23754067851b115949ce2558dd9095e129c6f28ddb07ca55ea904c0bb014e136249dc93b1bc602ec05398392279278613f93529277039c6e696b51276032c6e481af1b8a06cc6f081b11baa27846ec80bb014e49e489e49e1847e17bc21c851b13c20044904493bad6a039c6e6823f032e49cc6ec85ef087224ecc21c2b5308a3752939c0e71b9a08fcb5a819724e6376c03298430f7e3794c228dd5056a1d942f4942eb08b06c40dd9274b087111c89e58418cbe373ac1ec5c90cbe187ab5ad6b51bc212ac6ec84a71bb649ce939913caee73784b5ac1bd036649d6bdb8dc4951b21d46ed4793855a0b7a073d68901cd07ee306823281cf039c3df8de481cf371405c81fb2d6a376409a8dc91ba606b40d981b11b8e039c6f08dd50f2607420fdc1fb13af04d46e241fb83e207e46e781fb24ea029c6e481ad0362371c1af8dd51ba60d044eb8a8ca61b))))) (q (q (q (ReplayFast.packedGroup 6 0x10ce0a58de500ae37140d080610c7e376404f849b097a130c25b87911bb637846ee882107c2146cb56840c82a337440a6863f1bb2015c6e28021004a039c2198dd102a23754066814b1bca015c6e281a100c218fc6ec809f01ca47ec28d8217a5f637820a8c14d019a052c6f280231b9a015c6e281a100c218fc6ec809f01ce05448f288ad0c22209428d8dcf1bc2085c32f8ddb07c24d3c23141518c7e376402b8dc5004200940738432829b03340a58de50046373402b8dc5034218fc6ec809f01ca039c05e82cd058e37546e78341029a18440a884ab0aa2378434785a48297052c6e880cd0d09052e0a580bd0c7e37640118dcd00ae37140d080e501ce0aec15f8dcf1baa07ac1a094e5143637843dd87a5269e0542342c63f1bb212b402b8dc50342027c030879110421e3c8ef80231b9a17d4081c1030ec9052e31f8dd9095a008c6e685f500ae37140d08061013e02843c787910eca477c41081038456004402c840e814318fc6ec80571b8a0394010802501ce030406780bf1bba12d42588de11156376a011c02b0046028406695751ba10286050810305860b2415e8dcf1baa18446e8410380464a9a050c63f1bb2015c6e28021004a039c256849f1bca3774165981d2f6d008eb3b8057028a4cac01180cf019a37746e882bd266a0bfc19983c501963722011c5e91baa02846f186010c0e18fc6ec8de5095a015c0a2932b1b8a0684030809f01ca00b400c8021004a00ac0738cb90f1e1e448fd87bd1042146c2898de11bbe040c0a58dd1257e377417f97d30666443c38392950a96008c6ed414b80ae37142f48dd50142378c3038de50c7e376425681a1013e01843c787bd0206214c01586111b9e052c19f826304ca1a1431f8dd9095a015c6e281a100c2027c1ba91f88297015c6e280610342039404f878f0f7a47943d287fd06fa052c6e483a502d6076a308c0571b8a01840d080e5013e1e3c3de91e50f4a4c6c1a092dd02d61ff41d281db1b91040e1618dcf2a4e4a02050cdd5028a18fc6ec80571b8a008401280e70c52040c16580a10867126c24f842d017d028602b863f028a18a408182cb039618442f48dc5034201846ec809f01ca00b400c8021004a039c65c878f0f2202843de882122c607446f084c3017e10b4219840f07c2376cc1d872f308a1692081d32b1fda187435d810291cf12cc6ee487f81fe040430d463f80ae371404f802d0c7e126c25f84b9096637846ed8ddd035201940678791106e21fc211842911ce375a43fc63f097e378402b8dc5093606a42598ddd019e039404f84b91bb601948fd878f10a613046f285e910fd4af6276850a90ff162c341463f805a18fc20f40038006016a3d5c23b064a000e00182228c7f015c6e292bd1baa4b9404e81a9034218fc6f08dc71ba203fc08087ab1b9a08ec04f802d01ce32e421385e9269608a46f287c310fe529c34147ab85921eaa972d2bd1baa10a402b8dc5013e00b401084270bd2507c09a8447089637246e98ddd1bc6033cbcd8903062a373295ec42900ae371404f8021034e507c09a8447089637246eb8ddd1bc65e6c01d80cf0c7e3744123894792261e2a481c23f00021d9231fc0571b8a027c0168903057a0afc15d8dcd1baa373c0d380630c7e483c0678ddd083e111ca0f47978f2e5372481c0571b8a008401280e7115f5ef405f47ab80ae37140158cb90352066c0d08de11b92371c95e80ff0c3608ca31fd21d25ca53720a6c7ab0f7a1f343d3921d03d6093411182d525b9015e0a680571bca0b2c6e6863f058e373c1608dd110f708ec954463f829a015c6f282cb1b9a03e46e382cd1baa0b1c6e7834103d6027c4814057915e053407c8dc700c203f407d809f197218fc6e882bb057a373c6e6887b0f76015c2f492071ba608fc6f1894722c237624a3c0e7095a479406780cb1bba37241e2921480af21ec3dd814d0c7e374415e8dcd01f2371c15d8dcf03d622bc030809f128e47949788dd900ae540a978c14d017a00b4213487b81f2371c0a6863f1ba20afc6ea82bb1b9e0d0415e8dcd03d6027c43d463faf0208ec31f52a1aeb21e2a31fc0cd013e00b400c802b2542128c2568ddd1bb24bd4bcb84291bae378c9b6863f0ef21f84a1582daa543033445780f91b8e018404f814d017a00b49508dd90bea1d92950c427083e17a421492a0915f053405e80a901f2371c07e80fb013e00b40108025012e02740d28199034637846e48dd522a24dec1648de51ba2373411d88af1bb2276cb1f842909b23772457c0e719724aec6f19161084d1eb66ed85e910e9180e99f8dd2829b05349a08dd4842f126c26084c3097a37646f086031bb5053607c8dc700c2027c0d1814d0396085c24d84c1098612f43c88dd91bc2376c41486038aa622ba10bc14d039603e46e381a32d12373403080fd01f6027c0738cb9042e17a49a586031bb2378c11f92f11b9e1eb432f8de11bb612ac2a9964ca5e3027c0f58341240e240e3dd887b8f82094a3d6c65d0cbe1b042b592f0842f05340e580f91b8e5a246e680fd01f600b410b87ad1206376a3d6c02d029a1eb48b68dd9039603e46e38061013e068cb448dcd01f603f410b879110520f840738cb908c6154497886c10cba21ea978c7430b491eb60a681cb01f2371c030809f03465a246e6802d01f603f410b87911052) (q (ReplayFast.packedGroup 6 0x4b7a3c8c5e90cfd1a166ec8dcd0552033c24d963f1bca12f42618ddb1bc20194b56973900071e3c42e91df0ee6000a31fcde509863784067849b03e207e46e58dcf054e56ac49d46119ba2033411981f103f2372c6e7824325250e06a288dcb00720e0425c8ddb0c1e378c221824529fe375a307d83703f50e061c080e729a5102e25f840b084d169606782c905860b2c6ea8dcf1bca069c03196d68817102c6ef8441019e0f641f28dd71bb61274a30440b897e102c9818dd7084e21d4225803b0052376c6f184631ba2091ca7f446381ce0e0494e440b8852110c6f1860d26050e0606e83059b9208ae6e9831b13ad08a61548777243a1eaa0eec4c704760aa406685e923c200046ed885d0c1e128c6f186051bc905466ef82ad019a10dc9908dcd0476276a050c039055a03344ed805b1b9a1dcc02792210141040e6e7819d2f3d028607382ad280a276c6e783051b99002e0508dd11bc6374c08181511b9a08ec15480cd03ba17a43028dd900160876b02950e801700140058de12f6e5d0a0eecde31ba6040c6e493550282377a0a8c31b24e9052e28d984282570b2c30394d2820704ac0818dde8257037c25b9838820700140738525025e507a050cde3096e32e407082c1014213546e980e1266a0efc33c82e8814311346ef8dd322ea273204fc67722d1025e19393351baa0e949384057ada23722029c00513c1008e0658dc9019a3744067913d1bb9008633b82a2801b47346e3400b895637642249272800f03849114005997218fc6ec80231b8e03fc0808005095a12ac2528de51bc2376c32d86c10e860d32002c0571b8a008401280e7000e378400680971bca130c05f842d000a040c6e440058c7e37640508dcd2d5a009401080971bca001c6f08ea11ba204ac28f85e900ae371404f8053001a002c0a88005034e4bec6ea412b812e37940508dcd000e378401080250206372475093528207015c4eb409780ae3714bdb800d000e378404b8dd100a6015c6e280a11b9a002c04f863f1bb217d423140978c7e37640508dcd0bea001c6f0800d0016014c02b8dc5013e0084012823b0296066c6e491652c7e3772006c0530142373431f8dd900ae371404f8097020637942fa800d1baa0afc1628dd11b9e08ec90387c3104251c46eb409780a602846e6863f1bb2015c6e280e5012e03346e882c1057604ac6f28dcf0f3217d43df410380a6015c6e2809f01ca0b341638dd51b9e069c8db4053814237340038de10c7e37640738053019a002c6e880bd05820aec2ce8de51b9e17d4a6e95190c21014e31f8dd900ae37140508dcd000e37840118dc700420094029819b034e37246ea81d11bca040c8b28ddd2c7e3744a1983bb29e5040e05480bd23ba45241c8815903b9014e31f8dd90142373404f821d1bca054490791e50eee487408184090816000c0508dcd01ca0884029875e8207027c907921d241602846e6863f0206376210ec21d014237340038de10046371c31f8dd9013e00842fa8229241e1d94905921d047608ac6e88011258e103cb568ddc845318fc6ec80a11b9a17d433d80071bc2008c6e38021004a039c031806513fe373c6ed84bb0ac202fc3e486612bc908760508dcd000e37840118dc70c7e376407380bd043a018c0328dcf1bb60b1c2b08de50b4a19842fa95e513fd087610e8dd10142373404f920f243a08a46f282c710f6373a114c63f1bb2027c2fa823b045108760508dcd0c7e376404f82c1057637946e785f500c6053610e94dc8143001c6f080a10586373c031809f057a374406680571b8a0b246ea81a70f2220a4308878f0f7a02f4073814d1b920e9c0d385a50e5e0e02308c0231b8e18fc6ec85510ac246546ed414d81420b0c6e78063013e0af46e880cd00ae37141648dd5034e1e4441480bd000e37840118dc70c7e37640e591491bb615448ca40a1829a028431f8dd900ae37140728435254e17a4209881d22c6536cc0b414d8142001c6f080231b8e18fc6ec80571b8a027c0158129026a37240e58ddb029a446a0e8c4c32b75072e25d92368143001c6f080571b8a00840128ddd22ca5eda005c021004a039c06080cf017e12d46ee4007800e373400582c900ae37140d4863f1bb2146c0118dc7020203fc04f80e5197202848fd806300ca373c6ed866106521b02050c02b0141002e0038dcd0056002c0668dd1057a0286050814d8bd208ca005cdd5001618fc6ec80e500ae37140d4851b0046371c07f809f23f605446f283330dce1cc44f4400b8c7e376407280571b8a07443cd88210f2a001c6e681a90a36027c0a691fb2f3e002a0a6c0231b8e040465c80cd1ba20af44c785e90141001e0a68dd10c7e37640e58de50bea184402b8dc50352146c04f80e50142001c8fd46118c7e376402b8dc501ca0aec6e7879703a1118e0068dd51ba60ed491d41cb829a374402b8dc5035218fc6ec851b013e039416081cb02a247ea219c5f50476052a0a6c0cd00ae37140d4863f1bb2146c04f823b029617d46f2814d02a3018c0328dcf0cbe376a0a6c0571b8a027c0d4863f250a37620a5d385126a1052011c025029637440a6802101ce033421980bf00ae18fc6ec8dc50046127c216402380c2008c6e680571b8a06840a58dd1019a05442f4809f04761d920a5c14b1bca015c6e28021004a039c16081cb115e) (ReplayFast.packedGroup 6 0x2fc25b8de50bd60ab4b9c887c80af013c01182d101ce015c6f18121017e18446f184430046091c04b8dd908362b6204bc02326c61a246f240578046015c6ec849f012e17a43038de5055a02d408182411b96512c33f4103aeb20a7205ac773102e225a04bc0571bb2008c16880e72892372c01c8241053a1de43f09717046618fca6940578c1a183a011cdd10046378c02b80971bba02d46e682bd0c1a0e0205ac0971bba374402b805101ce04ac05a84a3093a37946ed82c100da02fa05ac14b0206373c1578063012e37740678dd1016a05320a5cdd31ba24c5caae412b8206373c0f582af1ba6025c6ee80cf1ba2015c05e849b097e13046f08de50256611c0d48dc48257018c3c787cd0f31040e08182370f85040e04b8ddd019e374402b8051016a039c6e9812b2546040c24d84bf097213046e58de11bb637940f280652a0a0adc8ef822524fd04ae6e980971bba033c6e8805700a202d40118de301ce373c03182af240e48748ef814b025602fc24d84bf0f1e3784112d84729c63712095c06d0256243a0a5cdcf00c6033c16082bf1bca3754aae96d6825717fc302866a82071ef46e840b7807609fa04bcdd101ce008c6f18057096602dc6e6809700a24a8c6e781eb0016379405a82e704ca53743dd87c1151902de15e860d29a5025e0118de300ae12cc0058de501ce01449518dcf09a611d405a80970912376c6eb84a907ba117c231882680af02d40118de31bb2015c05b800b1bca040c09584d52b4e11d425680970912376c6eb843108be4a94207412b889a0892081cdd91bae10c46ec8023016e375c1ed800b1bca12b405a840f2416180c09582ed1baa372415d80cb020504ae07381de816f015c6ec80b501ce377405b8ddb0256373c03592a3253a3734288804d1b8a052c88d82b504a1052e0cd81a7029504ae6ec80b51bba02dc6ed9295103e477c09594dd1b9904ae12580b700ae008c6f180e7199204ac33540b79bb2377424f80cf00ae039c036929d1b9a02dc2888dcf05da4adc15f8de51baa557420a451181ce54bc95140b780ae039c036929d1b9a376405a80b71bca610424f80cf1ba60ed46ea955d2f3e118e90e94dc816f127c06782b7016e08dc6e58dd3078a0ed46e48dd5033a1ef46e78415af3e487450d4251ae0e375205bc0cf2c0d015e05e805705d202f405b82911b9608dc43d40b7817a0bb404bccb9016d015e05a8dd91972015c6ee8097264e4adc25e8ddb252a20843bd829d0072372c14880b6812f126c6ec80b500ae377406784350eba3bd405e8cb91bca540c6e680971bb612ec6f08d011b9e53bc17680b7877e374a04bc49b1bb202d402b8ddd086a033c77a875d1bca540c6e680231bc6116c12884c480af008c05a849b017a02dc0588de301ce002c95f84b11bca0ba46f08ddb04ca4cd402b8dcd08c6372c288888d1b9d015e1f093350abe105440e926f012e371409a8056812f56ac04b832705723752231c3e104ca54140f2897f0f7610a43e0864f151a58441418dce853b10d4b57427f887653fa0a5c8291ba902d60118de302964adc6f280b51b9a17d46ec85e90c92008c6f1814b0892112c6ef8ddd01ce16c40ef8dc8829702d46e685e90046378c0a593271bca17d46ec86490046378c22582259bbe050402b414b816a37342f480231bc6039c17082251bba0a740a58dd900a260546f084bf200202fa0a5c29d0852008c05a8dcd05c208946ee80cf04ca378c00280e70bea127c3c68de51bc2118c6e7865f04fe376c6e582370072016c3b988170296089a231cde1019e018c15781eb2e0e37540d591e6853b008c2f486491bc508962f48de301ce002c6f285f51bb212cc44f84490052108205ac5e90046378c15e80b51bba4cd43249773089a46ba05ac5e90046378ca298dcf01ce02d46f282bd29a60a746ec8d010f1a378205ac2bd264e0bb41b386771ce1008e09080b50bd222ac1128dcd08c651440118dcb00720a746ec85eb0872379402d84bd09861dcc6ed8de1102e089c2afcdd30a365d5a14ec2bd0702239a112c0b50242039c2f685ef1bca3764160829c816b08940278dcd047e24346e982250abe02d492c455f8c5260b2112c225047e3734196cdd3057a08ac89f8dc8844b0cb46f2812101ce157c6e682b7044a02fc01182bf1baa5fac0298dc5283e069c9ed89028abf22bc09080e7253a126c49a8dd9139a377425884b50abe376c6f08065087256ac011881a939b10e46eb8795007620843bd96ae926b001425f841d0836378449a8033045e457a49ac2bd0242039c44f8ddd08865abc3bc88730c821bac2d4854d1bbd22be09080e7115e373423182bd28a2372c01189351bb2227c1c08ddc927747241194935887200e424d937300b6376c3b984bb102e3784c1f968a915f0cb46f280e7044a4a8c6e78023240e47b43b997eb2eb2016a112c2b70242039c05e849b004622b46ec889f097e12e46ee8de11bb6110c8f08225034a06ac0f58dc71baa373c1a9942903ca372a456c4392a1d0cb609080e705820cb405f48ab847e09146e694511b950cb60738121000e377425e8ddb0982376494a881f23be126c06782c1065a21ee6e696891b8a374c89f97b690530eec6e447c39ba2372c3dec2bb26091eae374861c8f370ab4907479985d209945464797a4c637823cac49f0856))) (q (ReplayFast.packedGroup 6 0x131c00080a52f36038a004c0091b9a59dc0054009802200246e581e5266e00440298dc5000204d46e4800d2835002600880531b8a000409a8dc9283600243b9800c8013002c0298dc51ba604d46e483b7002200040608cb923da002442e81a10352088c9548dc71bc2078c6e79401050a0d4c14487412f95002600482228023014c6e2800104760132005cdd5002237346eb80531b8a0004005804daf7a3742005c04f00c2371c0328ddb00c6373c0298dc5000210b41688001018202ac65c84c70876038c02888171ba60c4418e800b0ef21dec3f08837009a378c12382df09960b6c1d2847504ca076c3e7972f0cc25f8c360404d83f20004054945303f60132005c0010152002c9b682411bc6514c6e594f70099014621d8001015632e43b9882f26da378ca298dd30c021ba418886c12ebe158c23a97e2809f014c6e281a700020304054885d241e1dcc9058023065a37446eb800b26da09046f18dcb29ee5124026cdd90bd21e52011c0531b8a10b4000401180a637146ea81a70002030409a8dc9283603746e8823b1bae00ec005843b0f161dcc00491ed044500162f48412800714bc29b8c068003000c6ec8001000a12fcb9c8de0800b000c6ec80230022373411d800100a637140d38dd501ce0144a098dcf0552033400287730ef247b43f0920705b64b4c2f482651b96473c2134005800a377401180111b9a08ec006c00b1bad00060028ddd009a000c6ec802300223734154823b019a375c01d843b0f16000403287ac801700ec21d96ae800b01340018dd900a2008c0088dcd0552033407384b3000a002c09080bf058e373c031800d016a483a006c0050006376402884b301ce002c09080bf059a5572002c05700063764050804f1bb6000c6ec84b301ce014402b809d012e504c6e780111b9a07ac0268023055208ec00292070f761f044128253067e135423a84610aa20524006409d809e376c032809d0006376402b80a18bd2271a04ec04d004600446e682a9047603343b240979baa06ac0ce8de125b6372202bc04f1bb601946f280031bb212cc026802300223734154823b019a039c214844904524a846f187df10f217b495d87930d060de46ea404f8006376443a801101ce000c6ec805123fe008c1688de5009e0b3c02b84490dd260f202bc0032ca5013e0018dd907ca12cc02680230022373411d80e725765e5c6f1404d80a6507c24d80031bb201346f084a124f23772026d3db1bca014c6e280031bb2008c6eb804d1bba111cbdb89e7285d013601d809d0006376401180111b9a08ec24e843b2d5e376c3b981dd10e9000e00280e70006027402640038006377401180cd00223734154823b009e0872026c12f0099013e2fa85ef00163792026c0031bba008c0088dcd055208ec0668dc51ba601342f4804f1bca002c456887d0956376c6f097b7000637740e589770326167a027c023002237346e280031bba0aa411d80cd13b612b421984290a36450c6f0404d804600446e682a9047603340268de50bea12b44ff8764809b000c6ee802300223734154823b001617bc43e8ddb0cbe373c90391ed0ee60282001c405004600446e682a904760334073963f0d0a10d424f8de52a1e17a40278dcf00d60b1c05f804d1b8a015c45f800280af069c04b8dd4809f00446e6802304760aa424f80cd086a543c2f4963f1bca10143428005009e37541668057012e371499980691b8e06943cb40978352085a02bc0111b9a07ac031849f00460aa411d80cd23dd013e0088dcd03d6018c24f8023055208ec0668ee723dd004601180cd009e0a9416582c31bca373c0088ddd0946025c6ec84350256372ca2587910046013c1658de50022377404b8dd926c6378c02b8dd3066e4c8204bc057012e1834324409780ae008c0088ddd1bc6091c2218ad880af013c1658de5004600446ee82c31b9e018c1648dd5054a025c21484a3019a5d6402b4097804600446ee82471bc6052c04b8dd882971834c0a840b1bc1025e6eb8dd3009e0b2c6f282c9085200446ee84a3017a039c1ed822b06360c746e48dc50b4a482c206851b1bc2477498f81de8023013c1658de50046025c00882471bc6374c224844d02a23762008c2a5059637941618dcf0592375405e80cd01ce052c00887db11660b7c6e483a52429004603180cd01ce4884406882310ba1a040d581a30e5e0dec6f08dc70b42094c1a685510022469c6ed414b854a0b2c6f282c31b9e0b246ea80cd095a12a42578dd91bb637842248de31bae4db43b987790fc222cc16f8dc9074a3fcc0b5931d0396371a095c0390482016c3bc81038fc25f9205ac7770141025e01180971bc6091c6eb843f15b102869b68dd6812f025c9568dd8812f013c1658de50046374c968815080af5aac3c5404f809e008c06680e700ae37748ff8ddb00ca02846ec8097094a0f8412382410016372c6e98de528920c5418d82ad0bd237546e281a7241e482cb02840e8143015c6ee804f01ce12cc05f80290242378c30684492671025e02b8ddd009e008c07380971bc212d405f8121001637948a184290142372c7fe9448812f015c6ee8023012e10e40058de52b560ab406693830fb6039c18282ad2436485204bc4a500ca015c6ee804f0046033404b800b1bca0ab4ad5881b0f1617a401c94491b95025e01180e70242) (q (ReplayFast.packedGroup 6 0x4a162768118a4ff18bc2f1410f828a043a93cc7e5013125160858944a327079c4864b698e2a1c5c5b4518ba3264d924a2d18b12894806bf49334a37746ec8b7476ba43248043b550558d8a415293ac3af24a2201434e9522a4e71a1c9b546338daa18cc377523586ea48d204cc857100a073c8d280990b6d1276064849c821f043c1d55271897a11ca937c2cd074548d61d59235245529e61199453057a0a624dec9bd14f2042c5ce5259804a046291bc20f291148c65ea866f17dd2eee9f88bbaa2e3013c86a449d88f612748b8522d8852016a911c57502ea1ecc3d79189231e53f2910c3ab100a201c3f288952759291e523810d02162e6a90dc57b149547ee7928efd0bb63c6a8fcc1cd2fb547be88b94389d133a241238e7aa3cf3a240998ef291671af445951e1839a23128efc57f0226517a8dbc577190546ae0e38f289db73cf409a8eda98971af43134a6d94da378c62551a797b6294c0898b6c85630ad41589032a32b55245434c3b840a30ea8bec16d2fb545d60a293c2a2c71a1ca0e452189ca164c29051438dae13942c286ed2eb6148289ed7df194d276e2e489da814b037c05251298db65982500c3631401448e1b496ca9f4318e47d0511b89465d7a1a3c4b9068d41b61b495c082f315fc0bc506b8af64e3a829c23b2879277625289dc8fff111c3ff500988ee51ea800c49f2d693ff60d792149ff3019c94f4de78b92379a7f5c0ad1fd5275601a89d48be712c42f943838a1e0e0a00fc029003d19fe0c2867e8d0305f4340494d80be25320b4c1b502d13fce21595729e4712ec8354f0d86ca5b9a785c2ff2f9d121e33784869df31b84ada47fd81a21ff2775c66f2ad53b9e33895969ce319c4ae84e3f819a4dd200fc017003d37a62b8945c9bcb0bf4b4c4de38afe590a3ffc4b30ffd30ae6158c358b1630d26f0c6630cd21304ace42df8ac20b7a6efc049235537769f2811c8f1f069c3c74ddb818e55326ecd5572aa610f422090de9baf52bc85d4dd5822e0454abe4dd38af20fec29b8eea9ba31504ade91c28eb7160cac845c58b8217143ad4dcf83aa0f5a3cfc7550f3d3736225957a9b9748b47844dc989be1b5c29b95389b8f190ca584dc58a864f92680cfd90e0e3eea3e5c1b30f95330617d972e997f5624b359242997354cc8cf4c4d825e03c407e8508986f19e47974c27b0060a8a603c6c52b5d2a3633c93a4814b12dc052476f8afe04343b7893883ef07dc9be4a1b90ca20ec2f0871d27dd22fe2f0948d117d11a6234849693cf01c42c0912304f92786104820b1765276e343936b0cd6275e33b87ce939b1b9c1988f23066925fe36386c9184d25de3348663126b0b1c34a490f830e0f040ed490d80c6479a3cdc79b1bd237aa481c0dd03bd239e1308202917f0bcc18548b386660cd4164893a91633e6409a8f04915f1b249da479f8f3e1d32456c6c5246122ae1c5879f2d99227e107888a911b1d541b08f0a902b01041ff881500e9222e365888b0e3e20043f6888c912f19c410888650fca22368be85e090fb16fc34c94990cc921ee0ee86bb11fd169e1ba94f5276622c444e85a710165f6a43cc6cb2e8120bea4593b2905322ec8cf48258aee1b2caec48238292187a40ec5270439206e1ba873687ef5d5461483f7188d1f7e0df87470fb7130c2d147cd893211ca355c5c10dba1aaa3e1c2f32ab11eb623681228c5718ac36a92128f3f1d541e883cf1d421d2a0b0c16102ce06e42b2479b80de37a477c826f1e191e6603782691fdd1e5e9a1841e8f2702a4992409181ae02423c8c4b108e5089e21882268f1b129ca0c4767817651123b2c191008a063a3aec049008e064a113d36f044d177e444869f0bbd1d0633b96108d0b03cc0b1468181e606b40b1467f81ae0114046463fa686108a31bc58727e518c62db95c90aa918b62b78587289a155a308c62d0c6a2be2027c04f0c2218dc3188ca88c235dfc655460f8cea52a2301c02f04c60b1c5084433841e10cc18645ff8a6e4e622d2c5d103b916862d08241046e3e5a2d0cf8504763e022afd56f095a1d9a288c35319a9135633b825d06c60a82269c8650fca531c2f044a9841e0bcc909446387165cda230c69f225110cea4685e2885b1bcc0a1879f11351056b38905306ad104e016801d0231102e205810d02222912205ca7502162e621f1c5412f110e0603684bb286101460288e3f1c2e099c7184379950e042c5de43379e3e04cc759432d98aa19bc64e431dadf63292182c50b0a910b7e0dc973485b706e48e642b786d20652157c2fb28190a2635b86bf06650a16be2866484ff172432242538dc609468958332845732fc66093be845312fc0fd422581c2450a10bc2fb06ca085a111c0d123b1087626f83fb0afa13ea10bd3bb2f06381cb7741fb837e168a0f5c67704ba19a20eec46d265d072e2bb96fc82a3021424b414d86ca47120a5c6792f71052635e86b50661039e8959670816b12840d5885c814b0b34a1a40a1823a399204ec0f307c5025e068879a80af0da41e940538aa63132028c05120da09ac804405184de09a47fc404f986e4ee461f404d8d2a12f4334400d80ce0d94006402381b20a04a1640118a363b32006c0852dcd002e23380098cea4daa000c0531b8a5edc00080dd1ba200241558dd505525e82004c0531b8a0004bde80090046) (ReplayFast.packedGroup 6 0x1aec35f9294a96306dcb74528187161d54b6697270e95231646297191f65005600a9280a62f005498b499b802a266a9c7c015271d4cde00a933690ff005443f532b802a4caa455c0151155377e00a8ddea58f00549634de1802a37826eac0151ba9029600a80a48f3f00543cf4381802a0e02a54c0152af9003600a800ca3ff00548ff4007802a001aa53c0152e45446600a9118a93f0054be94f9b802a3e6aa4cc0152c3d27c600a89f0a91b0054aa0548b802a60a2a44c015302551f600a981c9d4300547504f0d802a3c32816c01520594c5600a9314a8e30054be45435802a57d2a19c0152dbd504e00a94c2a54700549515393802a50ca9c0c01528254dee00a937aa57f00549c05187802a461a8b2c01522c9454600a9150a21f005495f40bf802a02fa018c015006125fe00a910e903b30a49c987530d9a50d44bf881d0aee30e45318b8328e25114546944aa8e3044c11588a5107e3fdc6164c23ab46544a40ed3930ea61b34a1a897f045614646118c39289620746125461913e2b62a2fc3992d7219543eb545da3a24e7a6e5c5851b954e4e9c98c3f14c6378c5c15393985a50d461c83650aee4e4ca269444a72731b461f86d704564e4c5c1544d84ba5ae2a25c66f184951163388b2c8f471e8c436543598522f342bb9434a87b08acb9e4fc59f8a43a240ec889107a20746165435985a54ac5c154318cf245a228bc01501124fdca4b960d0a2e064aa15c3a904960b44a5b532d845648ba97dc6792c211a6e2be83fb1ba61a6434d949f2ae14b964b3948d2b114b5e1b580892c1a064c22d96bea5531724c08527986d222f279ac6751e6943ce33a9272a1cf19e404482a09b9f1a1c61e4393802a1e7c1c9938f3052373a6f3cedd1bce44dc4ed4f718d6e5f8c9b9932c9b7b1b544564bffa1e6439c2a98f7097fb0974b4681ea96ff19841ae4b73808a142a52ad7e9249d08ae389822b18811c6e38d835311fd1c6e33a846d03ba199c2e492fa82cb4f0473586bb02c908ae38d822b2e3a30a238dc22b185250d438d4a398fae19541ad416588da07740b285688e371c6c35186a114c62e0c089947c910b00549958885006108aea1884e90456142a181d1d10d8108aea1892d70dbe1d4c0828dbd28561c6c38c92e50a4a50d40ed830300920114a5e84d5165a08ac5b98a5517fe2ff403881c9255108ae38d871924f228e45bf8071038e08aa93cc71b0d4649e2954c21125510c0ea1892d7286a50ac36f84e90d9e0c0c360811902be15ac330839906bd0c0e1818118a86b50c4b6d942aa5cb4f94a1852d7afc250c28e8c01525ad44ee34388e087370e6c347874a9b7b1c5461991d12856165c89d833b1b7944ee00a838b289e22ac44696750d7250cc12f92e49b7b50ac1c594350eaa15346178dbd0c8a44eca6b4c2f8a6230baa1ad42b071650d43aa86e529ad50d63148f2d009d4746a1591d128631c5461951d1a3a25b32a16c687299949e693c8308a8571c5c5e651ada35a16f212cc259011250ac1f59366a85700541b28f0d00620d4cc034783b00a0652126c1850232047407b8506807f00fc13581e700e61e0c12644cb890603249af8785106e12842638dd9099550a606e95aca53b038494e5423af9a04baa10c3db07fd507e26f88aea1af42f482385f521ad50760889492a8373e1c80985ad201d50661b394058cee1cb29f9c71511593a6674c82371d1d4fbe0a085a09f5b3b9409c8fac9c7b38f409c879a933326647ca82371f454f6e1b29546a7970dbc4f653c38aa211ca27fc4df09fd4efe38a9826a77314bc6e553b586d6022433c82a29ba719bc6e953b38b921a1caf245c58c1e1aec9e045c38b8617129d8c1d52f294eb6130835ca7370bec9e243558d820d544c148ab86c20e2cb7288aa84ff1b9413f8687299a4bf4313538fb0261e7a9c2d4232f7e43e29c1c6630cd20b1c4c14e0b848a0c320b8ce0b02e205bc7414e0b800205b470552938e4a063a4cdc0692b61035606a92928c7b266cbbe8c390c7a2be24cdcc3f13362c0a9bccfdf0b624422708c2671c214dd62b082ae9bf3017c0328df8a6e7157425d97e2855f0abc20a91cc9ed73efc722816f1ed54dbe0a391a8a6c714a4641535596ba0b5460f405388ee014a341c4a3055a1a0a9a9c2d516b54d06031805f00ca38aa940d10f0a1548361ed87f9895a48323d2c1a325020d043fc87a5029d4cde360932b89e213bc018487f883221fc01847fd80ca1ff2992cc192ef63072990d335017a4aea98fc1eb097a4e7a8d5c04704313cfe1bc8bf7183a2ef48d58cb497f71c4c38b8bfa9dd332342c58cac9db319bc9cd496198020734531419b8cee174412d8664833306640d0819b034e3cfa0ccc9610332068c774496192c23b6298ec36304ba4aba98dd00126f24d7a98bc06b2b3d4c1621a851ea4ff1704107927e9863161c2c28c30a5e3522c37652e587164b7e1b08356a5bb498c19c4fd9a5ba3f642d496fea5bb16acb7f4b19acc62adc105820f1631195e35d86570ad545c632591708f0f128c3c352d3aa7e0002968c53919094b1e3a58ea10e994aee07084d8a56f018c02f8e28a55b1d541c58056a5531b2cb50817a985f150429f8c2ea54f1ae435e861e966b19c43378b34a54b081491452a186d62a1a94fc39f30414a563cb8626a2c71aec27484eb22c5)))) (q (q (ReplayFast.packedGroup 6 0x1b5c2978dcf222a2fbc449889111361c5c17994930fca210c42d8307020a5b14102824316a6379c60c894518f21b3c7058ee9279e3274272975311e5382ea18916918b219b4c064de786d6445444e880b1122445c5f787170a5e1b5c40d92510752531c65681c106de3164c06866d24e63b7414994df031d373e17d83651b9e5aec4db8cad06de230a6e7c14502b64e3464e4dcb8aee5772349c6930d2202fa67bc5790aee31123d9caf9150615ec67b8bb31b964934b228145021607240ba87b32312382a6e5c9a50dd233dc17d8dcb070a0944b224dcb95062ecc57c8c19039a076c2a0810b1cfa49d445082431f0d33de5418bef17660bcc64686d712a12b5e1b1982a95774b1456c4223855a088a552c4710cc528e61b58961811206424a2c53b283924f6a228c38918b1a2434580be917f1a24a7884b926d522ae14f91592355220e3639468903b073c65f47c78ce259523d6c10b23751236367912c88c714bc6e543d7a9a2156a029c3d7091a1b7c02989b31872298c5c1846302160cec1c78d3b1e5a22ac3cf8629179a0d9c5968211117e17046e7448d80a612342bd8a628ea30414b64448d9872118c0298c3f14c612345c1446387ae51141b38462891b24cc2998c2c88c70f5c3aa881d0cda47121ebc46307ae014c40e822b091a1d4c41686291872298c3a8857b28c22e0a246c46307ae014c0ed8c3914c630fc4b08541091a511489d804f0c8a3f72231cc0107ae014c40e822b179a30e45318b830af62514179810b1866466427493d50f5a512a1ebcc01103a0f5c61c854d0ea61d4402986c70a4a08ac231896111891d46336944509970d8c8e2448d8af630fc31e932c88c7014c53143d78a4a014c37383d7187230045318753179a2e0c56c857b246e02621ebc5250c7a30e45e68c3f0de6224c3f28b8312ce2b621c9c6871422107c76e42978c0e17f478b42938dca1a1c3a84225815602ec0eb4053a87a014c40e87550d9e146440e943d00a6089414992ad06d21b3c3aa872d27ca143408b93fd130e054c373928085274f941c5875503aa074c149817d2c6e3d1ca0886b9262e1d2a149c5090d6e4a02112d43d00a60e2c1b4881d0d9e1d54396854d08c61f5cb058225255a035416082e91472029c0ad975081ab4ab41c5944f01aa261c145c153291508960ea81d322924c5c0ad941081ab0e2c149828b255a05fca084053a87a014c06a91ae820f041c7c881391dc10356029943d103a035497d86df06d21d54367848d022e14149718b2d052e0e4c4c381450f8e0b7c249822500ae0f5c1b78707062a259426547c7a8e650f2265cad7154a2aec1088882872750f40298369052e035497d875500fe0e4c1eb936107a10e4e40e943d00a6035403f8297091a4bec36781170dbe141497183690eaa0e4c26587d687270c5438383b50725123606a80530dbe50f41b4881d0d9e1d5439696dd0f8e06540c78085091a0054285802b0f0733543c147c7903a50f402981d30f8e13a449e47c78a1620721c9c96515b10356029943d235e2074a1e805301aa0da414b9477022e045436f87550d9e1cb428287c7130e33dc1e883912fce379c16f87470b2e0e4c4c191d10cd5379e36f87552976194c3c14cf7a87a0cec02947c7903a035414b8117287a0da4367875519ee1cb214bc297287a014c36f881d03a607541b4954f0f8e0e3c3cf47c7876e1f5cb9b868f017d0a5ea1e8053071e582a06ac053287a0da440e850b09d213b406a818f19aa5f9cb0540d5903a50f402983690a1613b4274827f09d61aec26896dd0eaa1b3c39683a503aa074c92e975107220edc1dd94892dea0cdc6f387470f8e0a5c06a8e5902663a441208ea89cb33c441208efc8f8f023c335801b04c503561328083052e0a2c01881e301aa033c0998ea50f8e3aa206acf111dfa03547874de793625d34a5d4cf7a7fa53da49ec38f2ea1014ea1e8369103a1b3c3aa872d0cea014a3c1d4db0e99132e99383d284ff1e0c0c94053903a50f426587552de213440b584f50a9a30bca7786b70d7e13a42758f7100a609fc02786450846441c87e90f12206396423b83db0192205213fcde713b609fa029c81d185e153408b8115287a1b3c3aa84d1030219fc04780a7015604bc3cb859d285a3f140278645220e3cdc87e91031efe014c88544cb8dce2074bf0881d28ea0454082826509a250f41b486cf0eaa1cb433694ef0d7613ac2828c2f29fe24f426589872fce33543a644cb8eaa075426589b58e9a5b8c3a544cb8eaa0edca4484cb097e1d1cbbc917089971d24b608691099524f64da893d11be33da265c04f0c8a43c48838e590996442aa7fc81d287a0da436787550e5a19fc14994f7871e015aa77d6f31039536e9d397e6a8eb5bc440e544d86ca0bec1cc839d2eda5d42a1ed4db103a513461c8c01165a5114a1e856f0af230cca3a8c24a87b1b1ca1e547588da51d2a26d4db06ca5132a72c20529c70414a6348d385f60e64b5d912b11a5536e6008c3929b61d4c40e86cf179a2e0c0e794e3225e2cb410892290fca20149218ad8a9c71b1c36f87530456512c6128c2d0af214c44388098a1e711b48794a0f8ade283aa6dc63d185e153440e850d020a2f3461f89111705535e0e7961ca98f4fdcb2593b4a1cf0dac87352cba5960a6a4a0d12b1281530e2928506a52b) (q (ReplayFast.packedGroup 6 0x2ca43388c18acc319bc38f565f98ba19cc5ab4ca78e261c546535653a3a24ab2b26c35d2c521a12a2cc57d28b1592e2e4940f0f9e187ab1bc0e12c6d590e23384c48f3704cc3cd563f810e00c2aafd55f16b519462e88650ac6f5fa41755479a8f2142ab12d625092d19468e8865100d643c2b10d4a52656159a277c15b09de11c42b555b5a9e647728afc6bf2b6931166228caaa077173c301c6032c0919468e8865d0ca202bc8af4535a07614f429a4a81950219bc3388b2eac3f0f9420b8976988b19bc6304a81967e19cc6224a77950231d42ba8a76ac3b19d499782c70cc551e635d947912fd24be298892ea2bb1b1c8ae54fb884253ec9ef80bd03dd585e3038664ac231c5438b8beaac0f14dc6234c9f8b0a327a8afc5cf21e2457c34a560588d64cbaafdc4bb0ccd57d6b898566abc30f2c4c34f259f8204d479255dd8e2e2fca59acb3516a619cc62c55d98cda56aaaafc671195544f6bef913d0b0a326a8f3c23720b539b68f3813b026a39b2874d55f088a43a2aafd0e9087a1104876510789922b7a874d0e9087610fc8835531aa624352aa5d12b065d4756aa5955e879f4754a2883ceaba3411c09c8f04a18757442f685ef2185574682085eb2099570686890b70906391aaafd55f217956ee8208435208956ae0268664858f0b1c131554da1e244e402685cf22bd43c6332866700da4742874d0f1088643a27f3cfe7046e08ec8024fe7a07209047f346098c121e5a9c2c0a901720762945c41f1bb130c694581d8985730c46154e619cc24e12a8ed5ab088610ec85b54f7a9ee55326ebcdd7295e5472aa5c4372a9556d635e83eeab634c0ca1794ba950315fc2b88a80ab5f1324630431dadf65d2c18e55ad81be135aad5d0d1087e42c2ad3c117279d1e0e2768782971328b42c08b2e8a6714cc6484a41948216045c44a2fab4e16042b98a2eab4f28ac2ba8b32949f569c2c08573149d569e5e88575149552a6a0394a9293d4e6636b852f273145f6bfc917d22dd568e43a84908bbf1bbc449889510ca177aacfc6a50a01567626f93a8ab2f521496bc10525ad564663e85291921237ea4088deab1315dc5874a41947615cc52051759e4245d4ac7558590ea1142abec2d5169155ee9fb9429a76a50a48735575889a193a75ccf2502663ae2585c54d21a92a3e547894b04162c2a3c9c793257d55ce0e78a5eaaa7554c0e39616aae3108c1f3850690470af4411556f8d9660c234dc5370d35517e395945ea7630d9c9d845218db614828a1c52f2285118634b8460aab312ecaac4a0f8a5e283a5fec36317f925c606f89709bf301846fc556b8aee57ea7bec3531ef909ce3658272a75315dc9d442538676094a2efc6c70bbd557638992aa875b15ec1d644a98c7212a2318c56f0c6118de2b786368bff15dc2ff4787855a1e1a7f9c0c91fe5089e01d82268d571b1c35544618e3211823ccc2d10f3155661f59834a5df110c97753898cee4e2228fc23b0a3d456e38b915aaaaf19c4ba2548dadca5232aa9c1cf14b92e262ba8b88aa9b42dc860842b21a14a5635b92949bb7017c6ed55498ade15ec53e55478ba648ba96cd48527b24b646f455418e461c9414d42ef8af23142147c28f05dd28f6aa08a3d0afa28eaaa0c57f0b022e12a9fc113127154e62978af0aa5f15dc2bd8a74aa4f046400a5523837a06ec3a6551982ba54642b486bf1c0d54660ae856aa6c74d8c5f3550fafea167258fc52f163d296652c857f0afa295a50bc5790af6285aa82c41b0b39540e33c91c48eb71d6c57b54ffa9fe29a42b98a7ea9ff16042ba8c54a9ef110c21c90baa9df10e485e4345868a22d25e9c57917a5537e369873497471b5c36a8ba2a9b745b49838748a87b514ca1e54d191263c245d2549381fa0ccaa3ac6d71725518602380490329512e05c9422a88b041400a54418aee5c22a1ec233057a0a6aa0ec57715d12b8e05480bd09ad0ee629b8ae287630ec41dc4285a8a60a12937c1b724dd4fee15e898e8a7714cc29d8c6898e315bc2bb8c708f671ecc9ed52578cde495a9dbc28912754dbe239802f04c507be0f78666a6c313a4091532d814e5c32993d20b2f3d4c96375854ca5731ba41988333046204b495c52ad8d9e13a436052818d9e25fca4f49f593ea22d25c8c41909e6186a571c52f15c529b65368b90a4a30e7c05f524d872a0e5c05f52378b4606e42b551d98d76375428451bb826a3c7a8cbc4eb0a0d44ee14d91ab053d440e369856f0b0e21627e2d5e10a662e4a6e5c4b30f2d24ce0df80be905f03cc0b347b3acbe23e22e9c6eb0ba626822ecd473098634ea231c56f08c5174e3d986390dd6174c2a08af10af61b5c9fa810b12661764b1045d38f6618e43758a1f15e23f146e58ae927ea14bc36b8639232e224488b8eb5160a1cdc1b785d3158a59149ed8145271a2bda2e9c52f0dae465c44888930d8a20bc2e994409b93162c6e44fc58f6618e4374852f0dae1bac0909325222a073c44d885b11e62bdc6e58ae90d9e13a49e781051baa4fd436082f12929372e375852f1b964fd27bfc7172cdd3dc635f8f47a75e51c2787c2ab23b1279e33989e69dc315d49b74ea58afe4eda411c6e9057e0b044114e0ba4524fec9204af58de2251457a97611585379e23785649b9f44ac19c49a5845e5f5a3d9cbb315f226943d98629191a) (ReplayFast.packedGroup 6 0x2562587c5412ffd193632385492bfa11643264ab1843e34ec343821f0ba60a2c1c78755224634ec02b81d30dd6191c1d992e887730ee491745bf8b7e1c5c55045bfaff616fa145c28b161e5b2c50b978f156222b436b8af0961f087c69d828b161e5e3c59c8ec5043e51cc2c18dd114892ce650092310d0e083c179862b2dc52c3e10f94730b0637445414ab18e2e2b1254fc6c52d06224c34d946316c528063378b8c8bff0974500959885170a2c59a85ff1d8a2a667788a9a8bff5a0c5598b350a6d16fe6de8ab08b6b082c58a4537962a120610584608517087c1458af9166a299c5d98bef22b608245a9428ba8e634ec37386eb06c24fe4b228f7d0d9e14ec08e88db0a9233d210fc5d30516087c2df84791d8a2c1223cc66f18c50a2e656821f851616fc10f8dd32e2a2a7c56f421f98b215e45878481051648ac44d885b1126212c3f285bf043e0d9c5f7916f180e04142a08373193a4f6488181c108f2063c0a2936489030a2c36987130b7e12046e985370bfe2a6229bcdd32e29120667b8c590da631e429b8c071dd2323442c84810b690a2e587821f0cee521c26a906d00ce020c1459315263e1af48e8815727892c3e2df8b39173a2c3c6e9c66f153e5b2a5ceca67180e1504369923130322a0a5c5c25d27123b9400c801d279e2c6c35e950527892ce6bc7821e963707ac98f8472961f301cbb98a1695bb5904337960714d21bb46234a9f9f422f5254ccbcf1f422b6a548c3fb173916fe2df8bbe91af56dc45648999c0e168a352c64708a516fe37593f5171a16fc5d9428b84ba2ff4a088ad7097a0a2a2dfc66f2e29134e33b825d273e2b4446295aa843f2e2c10f84d31672174c7788ec5153d118623096991159134e5df821f9716174c46b8a9914c22c3c10f8a911f422c6cb229761028a2b7210fc5d32ef22c3c59a85d314c248ac44986d3272a3e8410792c509a616fc3528105164a142c35b83692dba4f3c2e9922b1126212c1c293f92c8a054c6e7814504c2087ca29801511320b44025817f00f2015c46287230cc6116c2ad8b4e961f174cbbe8b352ee52b76599938d16612a665c58b15171a15e42e9922b1532224a46bc5d32456224c3898b8b11ae298458796c115b92c3e2e98a61166a5dfa54cc7132cdd235e58785d3153248ac449886511ad2c3e2e986d3161a374c5874bd38cde2a049e9811314552e2e65685d32456224c3f286d30e262d4cb3c8b352ef62e2cbe888ad17a65d846294b8bae2a2e2ab3cc5d32456224c38986c5166a5db254cd6c10e2648ac4498a9915ba29845594add95222a2c549857d2cf12a6656e8ae70afa2a6246bc8d717320fec5c6578187f62e62bbfcec5180e2c3c2be8b0caefb285c54c577b95ba5de62bc8a98aee7301c7629682aedb299c438575f86de26dabadc6ed176d5d6646d8a252cde224ababcd41046e357a166c2cd07a55d56a4084e9293d441e8838ad8aea70d94b5c574d84123feab7ed16b262d558e1b782d12ac5373e17d8dcf06b150f6b7e943cac1319ecb044b518e2a2d42ba5c5a303f65ec29b9d3730cc55d16a118332a39702f48e55743845e0ce2459c6bb11655d0600c811704fd0abe1b483b5078a261c0ca8115055d5cf60d7832eae731534b93c50d022e5262b91d7a724c60cba116c22d2b555c761c786e70f3d2ade6038ab68f071adc3c157178eaa1232b8ac579180d5c4e2bc8adeabb72c543398b8c8ddb044ca6295db0dd92e7ea318b64947f2e7c0a38a3eae1b2e64a428bacae1306e405f570788da183c4bb84b709215bf6a29822d25955bbea299714942b160450a4a27963616045134a998da61c4c91588ad11262a64b37866f15215ac629896b095332a643398adca43715e490d5039847e40e299cc6e726715ba6730845300a55b9e2bb8a92a6a74d4c58154d38e2e2f6a575c53915d50ece056806b014602bc05894d30765566ea1a84989677557c59d853a8767048403383b29c1f028c0578e0e8f3b181c3ce420384061b02a75d59b1ea14f860358067014602bc9f043b380a225941d94203840625fa928c3a124a14ce61d0812d06714a2e9458052a1c32b8c99a464d8c9a014c870933921d2014a810c549089d406ea9c853115e52a765108ae100e22a726bed0271c2e406c810803529d5356e6be823b1ab54d4e9a98c1cadcb119c05f542d90ea50b2a82cad102c550b68b68666a5d31a3c34680be851f011c14749db8dca1a1ca16874b13b64ba2a66c6e5299a1d2c30e81bf2a095b2eb658af887231d541c89820adc7317c3378ca8957f1b5c55f49db8d0e17244ed56dfac2248baaf2c20b22b9276e20d84bb13b65792b6bc46d11fe15a435d873d0c1d5b463378c46ad9f19bc5ea56cd839a118ab65c66f15bd5b0654d867315bd5afe578910d15ed5a86b508b5aad6b1a1c33b8aa4ac9b0974b2656afa9c2125ab1ac2d12c693ef60fd8fbcad5b1b9c19992630e995aae33286670b9e11cab50c67318c1597e9e2818109a93b969c4804509a9049e0938e7b02663b9214ec03905393a369698e8caa97552c1ac4b399672597a301d1d10c0600c2552d0f100d647445528030aca75204b2956998d324572b46c5c10bf15a2e2618976ad13561424856778aaa5a742708c68967719c459d567597de19c45925671849621eab35c57717b52f162bb8bc4acc7))) (q (ReplayFast.packedGroup 6 0x28fe08b974e860725fc181454f8a9e43a251ec44d292d28ee508940f04c200c251ac8c5145528be2369782945719d4a07866304be5b923edc46d0c1e39aca8c87da944f03c4b954a19805e571a50bd78d262928562c58ba4942745bcb8590968ea31d4478648d7889a141a442c215043d218e33895e48fbb29142bf8b988f8338842fa8e4c8edb135429b808728651d46130948c8df71a1c2e494cc8bff10648af438b871617fa31cc6711629177e04394bc8b7b296cb0494b882cb11b40f58bfd0d760592232c46d0cea13a49d388ff037211922dac57b143116362b7857b14fd162627485338c1e4f0433d97ba8a0313a49754461a7e247bc43143b98f5a1182111c22314ce174c1dc8bb31506042c5584481860222121dcc223043e0ee460c82fb0ba6088c59a8b8b290e4e5c29d95628773088c2e987ad15060ee436b86ef11261f94c118bee8773088c646437399221b5c2994371912622743f287f1101645f217cc7132bb90b5e17d853685a70fec28042238ba6088c1b98ef105ae0dc41698b8b0b6a15ec5588105279e0be21b9c22317190b5e16982d706e3088c16983710ba6120476283730e2e285c3a84373a4360ee41b98ab089032d8cb41871729da2e1a1b8c2230f5a29a4111821f180a0dc419696cd18a10dc638e822305a6174c9188c51039a1b5c88a852f2772572c44992f12746160c2c685890f62083c1b8957f1bb6051483543b9949e1d4438a8bd085f32cc436b8a2e85af2e2c59a42d3ac82088c2e982d314da0b5c17d8399272e120216bd6410446174c16b85df077216f45c28a9f2bf10b5e2e98add0f590b4eb2082230ba6087c369922b180e2274338880b05f248ac44e880b11261fc43f282d305ae18e48be8de3179d18e68fc8b628b7b3b14558811315b5120659a85b509023bc45588113165d12062408aa68b6b2ce451d43b9949628ec5328717156213e491742f985f60be41dc85372d822f4c5864537a72e5974a4343b998062dd408993d315910be610f8a5714564e5ca43836f05a21db216bcc0316ea57b45e142d3a456227440588930fca295c5258a3b24825f6c8c68fa1245203443ee42238af20b4c33785d305ae2ac408293cf1de23b141118b8b14660be40e68b4f08c62a5217cc21f16510b5e10f866f0ba6177c23082d304462e2c16b8bad0e2a22b42da8a9085af29149e793e516f6041429281cf0de64e740bd889b0906216c2de42d3ac820b5c2e9866f1de23b1411182d307320bec2ef83fb272e2a4a16bca3d0cde174cbc085de85a715e411185d3043e0b4c16b85d30cde2e2c5588105279e3bc46038b5115450b5e3378c0714922df446b87150d2e2ec451386ee85a7174c50a85d30cde301c76285df07f62bb2111c66f04463b1450b866f04463b142e985df15620fec08282d305f21c5c16b42f98ba62ac408293cf1d8a1d4438a8ac085af5b2491742d3957a1c5c2e983b8849f1724a4f4223ad06174c31c853704ca088c12786770cde1b142ef83fb05a60b5c38b88ad0e3e48bc34e86d70fee14949f28ba31e82092c51f834a85af174c51a82d70d2e2aa216bc5d3115a1b5c5b342d396ca1c5ca3a88ac849f19bc37d8a151426160452088cd149213a49158375246a224c44e955111521fc44058583095e067c920856705ae0b4c0a291e52fde4f343e082f9049d284e38b8c0711ad088eb4186390a6e088c2e98a5915421c5c33786c5115a1c7c917869d0fee14949f28ba30d0e3f1c125834b1426051c5564aa98dde2da4513c893113613a49f293cf0f62216c292810522e9088e132866f0ba61bec5138581119a29249158375246a2274aa888a9101612bc0cf82232481289e33785d3156d14de33785d3144e3b14b41866f1d8a14da513c5d315662aa451387170af219bc3a8cab10ea248ba513c5d31de219bc5138ab1020a4f3c58f96de9553174c778866f157e177c1fd8a9295473bc460391d311592a4636b8aaa94b319bc51e85df07f62aa250ac66f147a301c54885de8df728d437d8b708c73087c31c866f0ba63b1451b8b610b021c5c45686d716ed18e631c821f15721c5c2e98a150cde48bc2928aa32ed62ac231cc21f14b219bc2e985df07f62b2a240c639161a2c3c2404b338aa244da34cc24b2f69177e36285df0d321a5ca344a2f9de228bc9f98b32918308444604b399de228aa54fd6410d8a224c54f8b9e8f5b28045d94533950a14cc3d68bf2961f19c43378b0c957f2e242be857f14552ac682a86970d465592473c111184522162e888e68a2f0dac28b42b784760ada43fc2ff26711e7e2e48f348e371aecaac464d8b9e58122dfc2ff25710a5e37482968abf01a443f43d78aea0f5a217c42f0abd09660358258849b01141264561a94a22120b2c71b02c90ade24f93048517160c7ec4217adb6085a095c0cd0255087e10f8eb5043e34ec55882c10bb2174c14583690dd6191c15b86770ac23e6c0e992bf00d60a822b0c6772e2e34ec1608755071e1764a399525223206f42a483e32ab50ade10f8ab11a760b04a3982e922d6087c373838f0ba60a2c1b48ab128b61e7c69d82c105d2036407081d5166a51cc37585512ec20adc0c8810502b233542b0864d0d9e045c9fd830305e22c3c2df901b292a244455f4b0f89ea04143758647161e14942a686f30852224c6be87e513c2) (q (ReplayFast.packedGroup 6 0x1052281cc3900a631041ba8c011e5a46bc5c186290a4a0bcc0bd8c29022215dc5248503165a4bec1fb553b9006445ca99c7371859419e0e797a8882b2b6459684150412594261ec3ab2a6650e255dc577022214e4a83809882f730f45968abb14c615ec0e4810b303645bc61987eb09d21ed4b52817b028a01c447f8c24957730f459682f313662aec6208ad92d8a1f944028bc32f6630025e1c33b20cd2aee61e86cb0d9a2aec6008757067646bc1b48525185a2f0c3b88579256a309261ec05318821d046008abb839e30b4463c8c7103518ae0298c4118722e0c36985d30dde224ca9d8c3d0b8218ac55d8c24aa77014c2e98c410da61bbc4498c3917064ffc59689b30b9254fc61280892a760814bce8625179a04145a8931f263a4dec9fb554d979a3e8456c553f80a631042e986d30dde224c61c822b1dc92aee3378aba8c5730e40298c4117064ffc59685d32a760814bce862b0c4a2f341788105272e0e5428b553b8112014c62086d318722e0c26a8bcd09522b62a92c36129d95466102821eaa0b042c0e4981aa9db0becb778dcea99b0dbc5a854a594322c6a9ffc5d314c144969ff9124a93f174c603526ba4d630629ccc6bf0d6e5d0a13fc27f0c864e6427684e90a1a497438394f3271245246eb8053185654ea9ccc4eb29e6107a975cb4f05aa2bda20ad39915b109fe28686b729e613ac27684e90d7e1aec36785432d861e5c30e827f29e61e5c30e96c324ba076c34395d7093211cc334841506d60d943e744158e5a1c14975427f8d6e1afc0ed84ed09d21c8c395870b032609fc0d68655062a10528bec80b0fda1fdc8be531986c6097498c52d18dc60cf2676c713137a33b282cc54125a140de81b82470476416281bd099047e40da30bc2cb131e0c4430b549580ca129490754938f02482c3ca85e90c8d2c9e371870e951f073c4a5ca8f12962de41048b26a91b07241f65475839255ca59fcb3f2cca2e526eacdd50a1551a62fa851e993f327cb098c909f8710fc7e1487da78a1af40f546998d4e1a6443e4f2b8d963caaa31c8931122212c88b85bca7f71814a17422da8a608b414253f3823a39f21a8c3512819327eb098c9e9cd306c40d9960a9bdb37b473453ef96820b5460553d3a686536a9dcc53115e14ede9f78fe6a74f095c15053a385220b9a9cecaf120ef55f46075075a0ee10c483a5399a4862cb27e1c4391f854a5e05e9296a71b240c05c923aa71753842395389a9e6575a99cc2bf0fad049e09382471cd93bb674181331dd94c1605f92c303620a2282bc4af095a42fa3ddc0c320ae1eea975c59b063a54ea969c13b1f7d4b1625b8694a5731b9c1c7972328e52d8635b8b60a55314142285285a08212ac82448a98ba622a2935caf905aa2d4a92bd12b24b62c22613c36b184d37ee2a191ae82e305c47a281711bf639d2918d7dd2f8a1f5a90dd2bf054547e6a2997dd06ad47ce2e9913ca3474f648d19484a3df12dc4bb51d38d9a474a8f2d4930d81474e3a9912ea38328cc5a48b1522eb15fca9f515f90ea271c2484735824a0cca1a2c3450e6945062ae859ca23f1b64ba3506da3862a1a833c3692e39415622d969ca04b13a4367968125c537861359066897312e46f04ff58b065e4cb76425185f609441ac4fd98b921f3cb0b4fc7acfe086a5bac75716ea0f427cdcf9b04653df65428f7d176d3e6eb87893a9efb044c63e4f418d921b2c5ca4f35afd25532556c6e9155928865838a212d622bca786c14506c65aea2f3d63b0bcd32ce583862f19653b963639256917722ec39b4ea3a49257244794e93a242602a735c57719013936270862c949319c45244e07842221e26edc6872551374e107911e9b7b15bcbb44d7d981e4fa460f4cf79fee468cb5847718b161b6c389962f27161dc2611c5771815302616a8b14980715dcbba96e7041e56225fecbfd23e62a6a5fec20b04222aca5e9c6bf0a0d2f46b1284d0978749e459a4bb18ce22a6a5d3c60130652e8e37186cd276e0cba5cfc00125a609bc7514b75ae7a2dd25cec7132c5d0ade7478e931d2a0adc7454b8b882655825c4c02b05fa5ab25c3d2831281094e17d838504a659125c2c4132fe52df62ec859d28e52dde2cd913d09a22c3c617854d22092dd6bd696f896e344acafa4b69810a52f21f7c675148211ac1f74b658af231825b1c6e30d9a2d8635d86bf1e29085e2748216967319c459c4b5f8e265ff24fac9f522512d4617d9396967308448ae4b31a2ae125a597cba717352c7e63283fb19092c3ead78c3e961b0d8cb264add85f60e649cb4adb8e26350c5e0821116bd2b2ead29024959313a4afa4ac18cea4f042368a6c94931c4c5244abf8d9e0bec1c293f92c8a054c0ab96f928a61ba42e49744949308445244ab796da2adc5d24ab988ce07ba524c6c714912ade38b9398955b49acb2b48c18ce22302517c577145d0bae17591411fe92aa60419740954f141c942850c95470d9433a9693153e1d42550c7252da92a7e33a846b0921284e3f287f114252a4e462800a95231aec8e8815911fd29b6b45866294d311ac0184a5981862052527d24b13a91f6e52787da94af5cc45d64a2f8ade30223edc365145e1aec3ed4a4f8cea0d945279647145d293e0ad96d68ac35e4c2b04a4b899e470230fc6270896187a524c8892d364572520c4192c3d) (ReplayFast.packedGroup 6 0x174c1c28d9d0d5e1ac433a93f904be591419f83a506fa0dfc0d5819d0e5e14cc6e08d272bbe29b40ea83808097008cbc78253009626843238091842a350403cc0c51359012e1b093f904c20bec01191f92f1e0e14129804b2a4a1ad437380790e5a0efc1e480912ec2166c89e89a10c8e08545029063205e08d44d640919342191c10a80912e0e166c89e8fdf291a40ba048ca6b2d42268432382152af232ac56d888910e2219c42b8a21018a227c5dd4079870a008c1b093f904c20bec8fc804b2a4a1b9c35b96452f1e094c3918659082a024403c85650f965b642d1409184a65d8403cc2150c8e2684655859b227a2ff4817404b870a0d8417d954a80474fe412f82fb29565e3cb22838506c2094c048807900961c9c367872126d6105410a8689118a087c01183d322461712011c02302a3038424a404baf1e1ba42e480790ba6024402593f904c20beca559645070a0d843608101042a087c33a8009256a373c89582510c0e0f240a88163014e125c0458e6c82a3002433a810102a60544462803112fe01fcafe819480f3094c75a804b194e02442e486e927f2098417d94ab2f1e59141c283790e461c849b586c100f204142468181092e5a8462b855f02ba4fd41158f2a8abf045c4bf448d82021ba4aef8163023a0ce48eb8505092e1e745bb407986f2094c75a804b2f1e1f24b2282fb0b921ba439086c102020244391936b00963ad49fc826129560d841298153118a07540ca807f00f2036c018897f268615242288b7686f3012c2e486e927f2097c13082fb29565e3cb22838506c2094c20a83790c5218f424686c1299e040488986552ec618742af8b910836045c315448d84a65e3c048837927ea08ac10a8361070a591420a804b05f652ac9fc87271a664dac462848d01e61a04bb18d17063604d4681448d8d9e3394523912303aa008c0ca422bad2e08aa1bcc361070a5914bc784150122012c2e486e927f2098417d94ab04a60de4aef81630d0a444c19c8019005a1b049408727148e4dac3038cf886f30d841c296452f1e105404885c905f652ac1bc8675001228d4891807f000e12521bcceb504a60d841c296452f1e105402593f906f21954246815c86f33ad412980910096172437493f904be098417d94ab2f1e0d849b5815d0e4e1b042cd8b7712fe045c28683790c5702fc0ea807903290de620d94f1089a1312048c04b1d6a1ba49fc825f05f652acbc79645070a0d84129865901220de439684150d9e02fc10a8a93117e087c314815c86f3012c17d85c90dd21c843609645020218ac0b180bb2fc64fe475a8659028a094c3e687fd196a2ef41bc8a87194607242c392228ffb163418e85412f0a126426388588f9b012c315964505f6172437487210d820404a70978f01223ad422d814504a6022c3e485d30b1a13cc18e850d0a4a1bcc449889b1096216c2ac91c314fd1f262c68ca716062ef41bc955f018a3caa315d64505f6172437487210d8204049fc8261295653840188eb504be5e3c048865f0cb2012c1b0825302a628ac05f88bf0c5213cc55f83c928c2087cb508c57194e2c0c3158bbc82bb329cb508c4302ba2bac3158b2e82bb329cb508c43160603140ae862b913e32aa0aecb8f17362ebc7758bb4818b08ac4d49697162d02469fc8eb50cb2012c2e486e904c20beca55978f2c8a0e141b080a70156024439086c129c25f8c889800d0ea207540ca8a3f229d02469fc865f2c8a0e141b082530e5a1b3c06287c90121031605583612246075401180e1032a57f43e64091842a1b3c05386852b9a02442e980c51a8a34fc69a8ce50e6226f2062c0910d9e0fb4062871324565d6467740c596324164bad8c7c812308543678a470121012e75a85c90dd24fe417d978f2c8a0e141299761255a057c025846d0cbe03142b186c1042a088c523811d012333946778b190455012e374964502be057431594d505f652ac9fc826126565d843ec86b10b924ab4bc7838506c2094c19f811d04a2012c39183c707924dac2a483e30c32102c7698ec91d0a3af47568ec309561ff2025c5c92846047495a8215115a024402548ad8a9237b2315d64502ba1ba417d85c9255a5d849fc825f29565e3c1c2836104a6159436087270e4208549b58e63118a04742e283d30046443c24a8223148e33946788cf3000208ac23d8b368b8b047439380dd13e24afc24a8223148e3394674800104822a7220ad28d2b8508ae57d89a916a905ee1158a6302f618ac61f422b970605ac0bd8c3f0456088c102841502161504b5345038e3e59a4456441582f6174c61f422b987205ec0298c3f1882174c9158891222e3bc4596822b06de2d44aa6422b82f630fca6f91bd0cf6160c2c385c5186505ee0bd8c01039e140a0bdc41513661b343ab8b830456298c28c817b179908ae5c18741021615ec61c86c704562cb449e9648882b014c620841518522924531810d27d230b2524cc29149230040e785390aee26cc20a8c390d8e08ac95591ad127a131ca4b4a49a4f226ce6128c3900a6310420a822b1dca22d4a99450380a6310420a953b075510561b78503179a2d4417d805304a630045c18a49185a30e456c820f0d8e31044d98b2d042a0b9c16a841514c60d949ed815306ae30cc1258593224e401c61291351545292617d950b136e298c20ac10b038e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc925935e88f703ec92e41d1916203ec09740f58f8a40fc23d8f4f014e02a405592bf1c361f24822848300be028c9c99035007a1af435c86bf0f9a3534a118f050266068474d878722d603d482681d1207a0aac24e826504de09a47f1903303ea377c8b984ef04c512763e4904509061f3402f8787209a00f435c80a70d7a3534a118f05006a223c7f9849d0f024104821877710ea1814456447b814e02a405592bf1c361f24822848301464e4c81a847b111e1df4406916b05be154430a447b807a1af435c86bf01523534132826908f5185622e904288f70d54819429da60e181422c403d807a411c05395d1027e18ca01ec6151c361f24822803d208211ec05580a901461eec7cc93930c820a747cc87c9208a127c3e680c11fc2028c05580a9272640d401a80c1111e01d4132826902d640cc0ed9427111a477214ed0351fc60a7492592188c8318544d68e1a8c2b11ec06b86098f463e62071c45302f500f623d87cd0f9241140558d4d207e1824825803d1c3603644fc903526da1de405b8873208621d42f485d30c8100f66a680ab08f640fc3e687c9208a030424180e3206a037401e9299209a1854b9687432271185623d8615265a1d1c198403d9f3220c43bf89330079038e23d903f0f924114241806f1a9a02ac30482d101c627e44d99149016e128c821904d10ea15749a5460988961824981447b8f92411405580a70152353482484a10b5a16a47cc9047257e037470d903508f6410441a89b308964fec212929522c126ce3e687c9208a030494488ac906b029c05480ab0f92411482485ad1f324afc3ea8e1a88f7029c05480ab0f92411482485ad1f324afc70d87d508f6410c05380a901561f2482285ad1f324afc70d805f01ba40d425087cd136609a4819865f209a0ab43c391530b1e4b9c41a49b3814e02a405587c9208a16b47cc92bf1c3612843e680c11fc2223a23dc7c9208a16b47cc80a7015202ac95f8e1b09420f843e4904508f61f34060845f101a46d24d6c7c90faa41123ddc1c10f750a76a90829d1fc524ce0539283116122b682989d490cf44ac7a747d5890640fa3e6c7c9208a10ec81f47c981be1f167cc87bb814e1e7a3d1c8b10276499c74d479f916204ec319d2831d3509267a7912b1e0900f601e8e9a842733e439641cb8d9a1d4c28c400380065094a9794410fb659aca0e824904260b544e891b71c165d9a001c0032a5e51041098265284a1f6c090862913660b9ca0e903b08da2da410a88590b4a07e44b240038006072a13cc6e725ba582a0e5c2130e3a09e4bb38633039622b443382110f464fc2319c7cd0d9a54bca2087530a3224cc1094279aece5104109952f04f208443198c71195e1b343a9879f24521fa43ea92b5297a01bc0c196711dcd1e7ea97944118e21f6c4d64633a88254bc319966b0fb60e6434387d7039518ce109821124521fa43ea9441136643cc3cf8a2f1b7a092caab4279a88231bc87989bc8007000ca0e42499366308a001d767288211d44d982132a5e05ac1048249145e1f6c5e292290fda227400186f28493082438e82d50f921bbc319869d2d8a1fa43e287d5049209e413e94dd006a1eea3e4c209112622743f287c893a3084c1328c030aee2cfa4dec57718ed26cea0e89b30f9a4e54bb34867aa5e31243ed8866936754bc1b489b327ce39aa4d9c675288126b62bb8bd89267084438e93f110da1fb4914966a8427084c4d681cb126631ba4d6d52f28825c4404494bc84275c44a2092fb042526a60c9824b2bfd24f60ad939a8427084c49e8e6a92671c74499493d8f9a15dc38e8b991d8a507249cc6af0c1d24cebb38ec51b7918ae17986f312222744315889c915b15dc63d4275a2de1f8c90b82f306d6439c9da824b05a20d2c13a814503822582433c57717b9216699597c300611fee0e08a128427084cb8842598e0e42520acc15909e223fa109d4250d9a54bc1b5944123a6084c3fd815b243e258437182fb28520d7450c95870eba09646ef47fbaa5e51048e987fa909f39a40ef47fd837a4d323fdd52f184659ac2bb836b1732179c64147cd8aee31e23e4c30d101604ec921479b81fe59ea342c1cd10161edc1d796352ba918ae102880b29c5043e087810522de1f8c3f29217100a50ac97c410f81120dac9fb81930382043a2f3c3750112179c40287e50fe245bcaf890968bcf5f6c92081c105a225849da814518751716a1a949686170c2cb1d87eb0bca14ce41f959e892b16142b788a52946213c0e09748891b14c475144158fca212ca7e4385a62223121bfd05b0476426a1bec1130bcd0de627085711e12224c41d884b25ae24e219fc3dd08fa1e34bae8074856b12d4499422b8d8e3d020aec79b173e3a32062c01b2661012e2a8859a8047012c2e9836100465e3c1c282530c8e085410f80c51a82405495a875529da174c35b86b51582166c18e902e818b012cbc78215043e19d412980230c8e174c1b093f904c20bec8fc825f295659141c280c5256a1d540ae832f0672397c1df83c90d6a1b443778893109608ac0798e6c84572b0433a82150c8e08ac0b180bb12ee116c4b296be8457191c11593af22221524aad422b806228ec9628a9e82bb44acb2240c58096087c2e9836127f2098417d802323f20e143568d9d1abe0ce415a80c50ff64874bab9092818b) (ReplayFast.packedGroup 6 0x1cc70d80c300be0014822800f1f324e3499181d3207a001c0d1904d21860ae43fc4073800a4114077848b2086123c0078f9900e605fc7a781851d3603a40b58d4d02663c147fe811b01ea07b499d9049207a40d42538553055603343b040ef800a4114268800f1f3201cc0c28e9b02663c1409f9047000a41147fe80f520921ffc0d78067089a412c077800707760f2c147904d0e9e430c310903d19be2c02077c005208a003c7cc8073030a3a6c09f90470ffe410481f83db089a412c21481331e0a3ff407a928502fe3d3c08d81af006e01840748067206a27e4066940b0f163bd4152947d218501ce0078f99007a07640029045207e003c7cc8197035a06cc0d881af1e9e412481e8f0500c204cc74d93590cfe40d423a848b019a0aac82183dd094e1e243c6400581de41040078f99007a04a40ec81af1e0a06cc824851b035a3d3c03081b1207a065c8b381db270a127c03984c71a9a56ec06781331d3619fc8fa934908ea50c481a878705564134907869524160012094c073001e3e6401e8d4d030a062474d8133027e3c1482381af03be03d4824812916c22dd4182412981ea06bc0c4818526b60ef409792b916c25e4c7fa850b0222319c912952115d903d60d7926301fa4ae407a411b801e3e6401e81af03be06940d19049207a498c1c780fd01eb2dc42cd40ef80e6131c0078f9901de3a6c08d915701e9046e039800f1f3203bc74d8185007a046c0d781d8823701cc0078f9901de3a6c8fa8265030a40fc01d80cf007a3c14ae8859f0896412482584a1035207640d681b11e9e40f4030811b206a27e4787411ba4220a0466f82b1261903d68fa92870cfd03be81f843b019e003c7cc81331e0a4974895802d1e9e03bc983887522da4124821904d0aa611dc22e9771253103be0078f9902663c140d7903f24ba03bc0398067007a106c2df92c3249a0e7c1c697f081df44ac7a78d4d16c210ec8ab930b185a410c25f90490ada014c2a98c3480e701cc81f40cb80b205ea064c44302f502d682395d1027e496c74d407781923f8403a40738876386c24184c7001e3e6403b8073015e4c8c065923a80e7003c7cc9323016a4e340078f9907860f2c132935f0efa40f40398d4d01de0ac4141872c81df40f4064805f10ba069c0d18248816b003c7cc9323207a01cc064805f007a03bc0b592f70efa2034174928d054a0aec42e80b5034e068c82490091e0a3d3c82180f926e903be0078f99007a30c2065d03d00d201ac036944f1e9e40cc249834112d501de70d90350196204c81a8e1b00ee032e2418781104e20cc447911b04d24134819865f28f6410a03bd0350906010402f800f1f32482c3bb89d5115a4db4a90824100ee3a6c02480cb01de410492d8f052ba2112c07a878727f6413207ac129185903be74d800f1f320f6c24f840f2842400420086dd09ea170408d925b143605f4782886f1e9e06843c3968c81973a6c01680e501e203cc78295d11e9e06843c3904d1b9a41041ed849f081e508480084010dba170cb468a1b10dd01de0078f9902663c14ac3925c80e7128c250904d1d424122007c1c1027605044588e9b208e03c4304904900e6003c0978aad017610942238076801f01cc0e08141208e1824824813b1d3622c407880cb208207447a78263001e047427a957f207e52cc01d83db0232104c0228e1b02de0cfc40a8483208611d43c89044801f06ec4db80f1207e52cc4e689e506625f6436886e30a9241041ed803b02d606ec81e80bb01723d3c9429049033e032c0e084f5001e386c0c881f5067e20541b5814f208611d49b7400f89ea05ac0dd903d017241040cf80cb001e14540a780f507b600ec0dd903d017601840cf80cb03e60c8c20780ef0eea016ca908281251903be0f98fe303c600bc1ed903d00c207046a58d4f10221d7ca10840301de11d42ea85db08e650ec4309043206a0f3460a43239032482c408920f28420aac23a943b2069003e27a904107b600ec81e819f01964c3c0078819104203d4b7688110ef607cc201805b041e3f8a131c1c10f3d07460e0912b116101ce0e08141208e1824824813b1d3622c40658d4d0d7e1ae435e81d11c3600d419182fb05fa40f481f849d0b224104942944b10ce00d4824819f019605bc19f9043207a00d4824847b00e6053e81982b1029d01ce02f82630cbe0994826807305721ee22c8c0f11a9a04bc89580ad1e9e05bc19f904307ca21d48ab8ddf0c3e3f8c32f803f2065127681f8035085252cc21d9157208a4bd4895904308263d3c0b5833e88f740fc0fad03d006a017c01e930f1032482c3bf920f00e60aac13282e9206907460e0860902763a6c45880cb03ea0742007d041206647a4bcf800f241652cc20641f5836a3d3c03081bb207a02e402280672092067c07882fb05fa51c408c83d902d6588407a903305620d040a78be10aa6410c1f29041250a52cca2a414f868201842c8834100c2053c3d291f10b2903d681e81c104c60a041439035079a54841d38acf0b0a2b3201ec0f5209200f47cc87c900ef16b4822403d80ee3a6c01e813308f63c1203bc03d093a01dc0fa821880ef029c05480ab257e386c01a80dd206a1f2482287cd018254847f189d504de1dd43bf87d500ed127606e9035014e02a405592bf1c361f343e49045009254847f1903f13aa)) (q (ReplayFast.packedGroup 6 0x338c57b87071bb909c617d857b04e20ebc40287b10fca563caea8309028a1a8c13993c5153509c610282d104e2521c54d4589943e15ec0e3856d1e5245bc58287e50ea64ee404c42718af609bc13896b28adb287c5818ab30216174c2b68ad3038e15ec2a086f315622444b539275113a19b41388ac5040a2a6c1b186848adb2c0c50f8ab30216174c2b68b050946579c4498ac50f6259140a28571821615ecb52456d9606287c2e994730b063742294d52b15e1140e1ba8698894f1b1428144a38ba648aa0b1d58702c512860a394f9279912769268b5083b320ec42581d889371a1c508447b8cea45fc06d94bc85d71c94175445fa6aa2c1222ed297247a038499a92a32d09110e75987071d950e4622183910d9e1b943aa874b00ae1174a1893e5251a16721c8c45f0792074c0ea91dd0dca0e443a58381257e11ec05f445f86d2117c0e981d523ba1b943aa83910e964e3c1c092bf08f71174a40914d0925117e1b483d10eaa110a22ec45d0d0e477222ec6cf293a476422197170eaa015c286811729324ff4017898703725d542ce4443a7ca166a217ccb506ea3072008cec10022399a215c7c11cb5100e6d784311b491006730817a879b375c0bd43cb82fe1e4a1e1cfd108623f2206ac54301aa328a1dec6e706c6234a06ac5250a86035464b856f2c4503562a18bbd0382150c29281c9039e0ef495083c3183a5c5c06a8bf70ade1c541799199020a125464b40d596fa02ec06a43c383922a1a1dec1cf039207042a18a870a8614941de83650786008c2b7871518222224ac984948787150c03c43bd8ade1c5444491890a860ef45958bcb2fa22b521dec75516fa0e3c9468056877359f41cc82fb1cbe03f413c439d8eaa24721c6d4bd09d24f3c0f688fe870f385c11b8e2086f31b64a9a43618712232a19fcb1915fa2d5c1048bb686534c5496f432380f24052182c72d0d660d5a17ac57f0dd90ac6194893a84ab09542e242a5918a2382145c56322250a0e2e986ee85030d8412a838706b507d6145828317662e940fa8b990a523c24449883b043a2e342e9857708da1f6cb06828085172e940fa8b990a523c24449883b295a2912141cbb3174a07d45cc85291e12224c41d821d171a2eb4b8687150ae259bc58a837908150a0631c8ab684c70dd45b6424989c2518a0fac1f5171a15e41248223040a174c1dc8bb284932ecc0fa8b8d0af21b3c500824906d22e94297826329ea2efa131c755043e501410a4249974a2dec0fa8b8d0af214bc78488931136216c0e784630b6e2eb42c184e927762db438b8ee483eb1bac124867504c607d4b8b8c370019098e33a82491766255c5df854105020da401185d316da48ac13188931122226c5d6911710b615bc8818a5b27b23dfc263867b03822c5454f969312c2066c9fb80f330010a065df854104922ecc36786eb16f61d6461b85190c72169c5b6426389d205642c493af23a109261248bad0ba6150437988931136212c42d8ba5148a23cca6081cd16da008c5bd424989d229149e085830ba637420fac75516f609242a085d30de6226c42d81f5148a3c842c18ba50b0a3a045d641f583ea09267e294d11732098c5d6871504923f14001883b1096076458a966f1765098e1248fc517321c9439189570ba61bcc23696d7174a0554ace807f010a4ba4548866284932e64522876f1749082e6048ab283eb2e943aa8b7b039e255c2318bad09d24ebc9e0873d1522183a0f6c04501e6060408c40f5a53603d20ecc4e12b2d07461b580891352439a0d4c083053d068611d9088832f0dbc6e7418986ea22a2075d3f110da1fb418386a31115010e555820b1621003610a800d16a62ecc19e81a0801b06a40cb821517fa07440c4800d0c9e0cf480a400d962a23d43368b2903b2224c44d889d10ca1f9441d884b0c4a216c4058967060e0414b3a86a70d520bc407582f50bc6010c0068b5d0eb207b40a68b492d6228ca0f6d67512562d0459d8de307e628cc3b187b30f4e4b645a7400d808604143378b350cda10a44958b49001a2d048c193cf07b6450c5a7400d8732224c41d892d23825d4c5258365073a4ea413092e9142200320ecc6ef0dae2d220c4c197035207445fe821505ce07645bd8c09031107660cb81a91de1074654c8ab28353174c0cb41a185ce49acba68af8832f0b9c9a9821500f2062619e8ffa829f191c96041298d46523a08dc54907c636ea07ac75505d25224bc540ef9dfa04d47c340e9a5c2275205ac28b26f25bfa03bc0a9058247f203ad2370b3501ce21e817a807b13240bd400f893e120c2158076800f3f145974005801e3e6405a80731c36030c02f8005208a003c7cc803d000e07642cf8197036206bc824903d1e0a01d4214844d088e412c8209285207e146c1ed840d24162084907877b05560ac44ea90350f7a32ea03ac00f1f3200f40029045000e48240ec4007800a41140398e1b006a030c01e816b000e1364268849b096612c423a9041208601d41f0877d101a117a003c005208a40fc223904107b611348258121085205ac0078f9900e6386c061805f007a03bc45689d5206a32ec9c6932301d21ef40e9903d1e9e0ac4003817d209a3a6c217813303563c1407a904881df01cc70d803501860014822803d0ee61dd440b877f280601d48268475096e135a074c1212082) (q (ReplayFast.packedGroup 6 0x1eee2e0862f10c51ee6675872c8f4f07c48d547a5a1d205ea3d1c45125151e4e3c992fc870f0e1c122823f1c191e7e36686df27a51e4e25f93070c86229a3c6c11d282e44bc9bf478b815249923c4c209041e2d4a3bec1411de50c2e2be820f0cde0fec185413d9fce04f4355476f8dda010c5d046ed841e1bb23b0c31d1d6d1d6eac394168e9f083cb2d47439716107a39ed37b258d1ce6a7b817a8e6b14f402946ed84122d1a372c6e706c65aec1cc96b92c6206e4b7e874a8d733f9c20a46ab9d32090411d8e8a8d33181497e94ba8d130b0499c46859cd2485233fc965082908f60be811c847308f411c8f9704863e8a11cc239046a3ec211ecf851f0208f47ca4651839e072451443cb879605fc11246418b822ce2316c6e12edd16ee1b594048b131a7414145338afe044c107830d086614cc3f5456d8ade161c39c4529841e1052264c66f0af2227a231c46d00ea4f02216d52108290f0e7e183c2882b0e2c0208273143e085c0828ab304a60cec8d78ac50a4a45bc3f587b510b604740e485712a0a37ec0a28af702f64d84abf91570b0652bc2dd438b84e615b20bac273143e07240208ab304e6085c082817522de2b14129856c82eb085c08287eb107e05d43208ae882eb1fb444e8175082a1fb40208367156609cc50f857b0d96088c58187572d961c7c3898717160a0e2c5624175842e04141398a1f0af61fac3da8175028a1fb444e804106ce105410b8049040a09cc50f857b15665b2c10c915b22f22b1220ac6cf00820d9ca188b05117a128c5814041808209ce20a82730ea61b342168ac506ca517c396427384e65c4c10b810515662c0c2e996cb156110561398b05082a2c0cb659713293d10561398b052d962be4389842d158a5c4c56f8217020a2acc365825315a6466445286a9107e0b4c20a8ae8885b09ccb898217020a2acc38b82f32d964662139cab304e62b1410b810522de1f8c88b842d1606118c3ab875315a62c1440d8af088c709cc5598217020a2b142318ae901662bc2231c273085a2c0c5598217020a2b148b787ed05e61c5c57884632992471c57c84dd0d562bfa231caf102f630dc10b8117022a4ee4139842d16061b345598ac50e2e1b2c57c8bb108c6141427491af15ee535c56944639566085c0828ac522de1fa44008bb117fa5ccc57f89151bca180a216cac5042e041455985d32a722442139c217020a2acc1b2867504e614648e286cd15d2000cb1e8b0284e7008c1398b0303962c145598ad3085a2ba48338af0885b008c1398b0303962c145698415a772085c0e78ab3020a10541b791a52e76200c404869d222e216c8cf93d90eb5105617d8365042e041455993db06b22bdc0a2856f0b0e4f6420a885684e72acc5698217020a1bac3ac833d0a82073c910836f05f6174c37387350859085e13984c908c6085c9e7850b0d7613ac58d421795e2132429484632d820d941398ab30d96162410b8af68b131c54b64849488c71324294836504e62acc36587db15ee1c542318b0327ae072c578817b160a139429684950b122ec457c4589a7ee02240e08193028a18b2231c4c90a521f6c57b856f156654e42e98af911822a6c9fb81c108c62bc2294c56d0992094c020cad3143e010455944c984e62acc2948adf0b122c0c33f8af727aa150c0bd84d10992194450f81c902163a0c0ed833b1d6519462c48b0304e619fc57b93d50a8605ec57886510a522b7c562871715661b2c3428ad32d965052342d71315661b2c48a8bc30d0a2c1233fc2730b122c0c562867f143e2bc432885292e262acc3658689160a1a145698695839e231a342c75706d20cec34287708d1309cc2c48b03158a19fc50f8af10b0a1944294971315661c5c36589150ea61a14b8f8bc315a51a163368f2f2d8119fea828ab28ca3149428682728b1314a456295392e26174c38b96cb245d14a65628ab30a522c0c2e995390de6224c3f287f12452081457c8bfd03a215b2294c27315662b1417993d70dc605ec578852d0a52081418387e30fd61f9488b885b0b122b4c40d8b050ea6073c04c88f30af62bdc50f91d32049162697d82148a532acc57c852906764bec5fe8e91021649e450f452995f22acc56985292af6010450f452984e62acc5628bb117fa456c2b793cf15ed09ce559827316062ba4001880e84e709cc0018ae90a522aca139c589160a2ba45598ad30ca2287c0e6811304e519465598ad30b122c1457481110a72073c8d18f2915ee3304562458995d22acc36f87530b122aec56946419fee2bc22c4cae90b12287c48a8bc28b131624559439380160e4a31cc6b125290f2e0d683ca865352ac19441a986d606a2319c677274d18561b58aa885a715f4169459f8d6a167a2e6c5cd134918260fa8bbc86a306dc1a8400b8d12002a2eac8df0005170e389941e8b5b3cfc54345a7b01e566a2cfc6af1165165618896ee8b23173c52042718b921942020c10b04e1003e020800e8b1315fc29443f587ea05ea294c2530a522b12139cf9f15e109c650f857b038e15b437185910b1218a456282fb04e20c343f587e50f6a2014ac795d5234a05141b783592a121c9454d870904e6149438980991609164650f857b074a076c0e3856d0dc6162456282fb04e20c343f587e50f6a2014ac795d5234a05141b79509153609cc38a8d1f1a52) (ReplayFast.packedGroup 6 0x23e04796f501c2035cb0594bb2aee197c1d0806100c625347aa92bf062e3b6a06bc0e1011e02d4030806302d225340c181ff1e7a035cadf838083ff018c0308f5700c2018c1738f53074e268a0c1c08f016a03840b487470e36018c0308f5d037e5bd436f86cd00ba167423881830cca1b040bb8f470005060e03080630b9217444ff88751eb217d4bee8f4c82d35bd436f86cd0cbe1f5c0df914112e5038604786df016a1b34070865f29761f5c288897281c3023c07082df0dbe1b3402f80632c1652ec0db93471c4a0c3c32d86c081c31d4c36681830e5a194c16f94ba811f1d4c05a86cd01c205a40478183030206dc39681770006602c285408f82d202d407086df0d9a018403280631eb646144b982c5003607fca5d81ef02ee19d4001808f09d245aa0ffc06500c2018c7ad80b502d246140ff87cf1ea21d4c07086cd0e8e19543438f7711723d0c7b382350b563dd211ac9ff0ea61b7c366806100ca4f4c3838f730bde3de20b4c0b501c21d4c366806100ca018c3eb81691eb63db43e782c70caa19747a881f3117229547a58f431ebe08d41d388fc82d3582c05a80e10ea61b340c1818119aa1cb40bb850b0005038636f86cd00ca017c0318e2b1bf20384b0587d719aa195432e938281c31d4c36f805f00ca018c7158df90d9a46144b981ff0a22394c73b8e4127a60c5c72582e71be2146c71c9077121102d6366806500be018c05a834d01c218440b48e2b1bf21584b0594bb2fce0d44080874482d303841a686cd02d202f405d96f5097a0e8c3cd8835281a4d1c330967a82d31844070834d016a1b34418894d0f3605a436f91d32c160d449c5416986d62534439805f00c649bc7138169296e48f4239416980c6017c4a681691bd638bc89b92b70a361bda239d1cd005a03cc91d93f708e521ce16092ae8f3702d44a6861101c20daca5d879b248e4aba3cdc05f016a018c7198611297638bc070834d0f36389a41ac611297603841a680b500c2017c6fe8dff0f3637da418c65f0c2252ec2b0c0e1069a15823cdc7310dee16144f94611869a02d4030805f00c618440dc81bf1bf237cc32f87d70b3518461a680e1016a5cd48aa86cd1bf24734a068cd500561b042ce805f00ca02f426184bf0b921e6c4ff40e1816a0384030805f00c6054c30840e1816a018402f806301c2184612e8df281c318443668519016a017c03180e106a652dc7128903062e1c147018deb026e38b2070c61101c2097ca5b82c115ad038605a8611292e01742e280e1263918464188611069a02d4366887304ba25341a888350dc64e2a41ac0b506d620d2439c0b5069a20c426a8ad70cb6529241ad4f3032920c605a805f00ca018c12e8e2a8f37395c1198e1e8c230d3405a84d5106a4df21a6c93d06d61b343088003069a1d4c46f434d816a0dac030805f00c6268c1a68df3301237dc506837513011bde4cb89e906ea25d2308c0b506d618441a686f5832255fc0d98ac88c231b343a99404816b02d43a988f2854b018403189b912de3b644a140b5816a0a949cd8560854b28344d1806100c624f415240b591e61d4c1a688f30ea602d42b0c06100ca018c4d18a0d130227bc8c593cc816b02d447987530e46020c0ab848784e207aa1a6c06100c6056c4d18a0d054b26049e6837513c61fdc45d40b58f360a1c4798753069a17cc391817f00fa020c36682a52f2605542b1856108e243c48ac83850dea1bdc4ff942d016a1844227817a854b23cc3a9879b0302020c04482a5141a12140308487133e25ec4f589df06ea46a2243c835226e0a1c3a9834d0be60174031848713fe005447f864308a5121e10285e928f21b64242806100c6278c243858b131a48fc4b442a580fa020c02e815302ae0a94a2e930916a1121e032805f0b82121c1fd89d28f3723cc3a9872300ba1e6c03e8083011224f40a9815704ba521c152883504e23cd23cdc05d11e61d4c1a6872301060224418879b0ea617cc391859108a61c04228483191e617cc418802d0b9e11c41f291cd1226197c4398649080121ceae987030e0221ca489d23d2a8120c602e88f30ea60d34391808301121e6e3cd95411062158494b8472906301f4044883103360554237838522711e6e0bf808306d61b3412d8661006244743cd48ffae36151c83a8c2b20f123ce36685ba91bf05dc39648d3a70e21240bc48cb8cee097450b47f3a78e56823a0c06100ca4e1c88689c88bdb281c129898112aa568417987f323121d0449596c5122510ae4ff805f00c610ac2f68e191c3a197c2f58e22885727fc465805f00c638c432f842a8bdb017c2f685ef1c9e197c95b48cb80ca017c72a8e1e918b15ec2bc88d89183181cbe248bd8d7613b427484eb106a2c6c30a803091671bac00648b18cee0032456d3af286522ae05e8ab88fab19d42488499010a1f52453c6eb0ba63bc4304488d802e496202ac05502f502be035806d015e02c47a44873a3aa05ea433d48b10b9038607084d10cf22f42432cfcb1dd9218e93093b490c322ac14d485da4be0a8a41ac02f106319dc2e888308f9b01ac3e6483184b61f32413c03128663b8a40ac5d323291ffeb3f82188ff33ed47e085db1f0d1f560368a688f9b199493886688f9354740bd411980625b8408c47c5839e072451b47c197fa2d4a3bed55b02721df23dec2372031)))) (q (q (ReplayFast.packedGroup 6 0x26fc0c089ea81331fc40bb81ff013226e40bf896f02ca273c047809902ee174c0ff889d1016272c4a1884b0fca023c03080650406081418388f50d521c742ad409982ee07fc44e880b10961f943d8806100ca017c03193870296081410b80d7013203840bc830d04ba0d8c47281052d0a0224a5b93f7227e389206bc11302ca11b4b0680d6842f0194030884b270e1fc43d8805f137624fcad0817912d224f446c414b80ca018442593870fe2023c0a58223137624f44b495a1127d052e0a5820382d20b5c070414b82d20e9423681650226035c04493b506d6052c319933483ff1f440b4805f13ee07fc49294b5120907fe4fb87d102d2017c03181ff1dce52d447b41ff9246247c032806110964e1c49487f10f62017cad0817912421f6c464417793ee20ac0bb8475011e174c0ff894313b23bc400182a515ba24920ffc08f0ba620ac0bb866f113a202c3f8816900c2017c03193cd12de07fc603858111ba24f43d98925020a39c44a141ff811e19bc44a86c5277e272a0c0c5730ab505a60c0808f02d2128c4d18023040607fc4af420382d2268c0478eb52c6627fa0ffc06100c6246c4c48183841e466a0c0c08f02d2174c0c086d713bd0606377808e82d305a44d1417fab42250a0bbc06500be19bc9e840d78fe21ec4030805f2b42035a070c84b0fe20184032809902ee5684070417790961fc44b795a1013105a6011898111261fc4ad0811383ea023a070d38712f1026603080650131035e0bc88d08133250c9c3894e811f17b44d18099011e24aa04cc099016b255410484148133255404c809d85aa105204cc0b500be018c13b87d32312042c186408f940e023c0328099013a1d4c06b80e111ca2334471856f221a05dc42887f72b42132c46840e1813a281c3a980990bda0384089899d27221ebc90b95a10dca25e2089c5ed13460274503857500c201949c881cd0f5e1ed48c788090be21562070c06100ca017c4a789371292073427283d681af026404785ed00c2019402f80d7129e24dc466894309c207341eb40d781c2281c04e80990bda035c0bf811302d21fcc4bc417f939626443a08849272105a6030806500be234a070c09d140e0264047806100ca239446e938710a21fdcad088d101af1d4c372409d816a17b404c806100ca017c04e89f3135607341eb84e513d102760308065013a4e443d7918f26ca27bc04cc0d70132257c04c80e1140e023c2f68753119a24c449b8363272207340c087b5128620249d0817e8133035c5068a070ea61b7c0b480e10d9a17b42bd8177274a25d44b193910f6214c404c416981c2035c503808f11de23443a9836302d206068e29503118a05da0b4c5ed011e235406b88ef140e1d4c36f8abb11b9038605a80e100c2018c9c887af242e56841a4836f02d105fe9c887b710be582c2c189490a4e3c820b4c0d7140e257c9c887b710be582c2c189490a623c82070c08f0bda018446a89372b421fd43da857081af17b44d18713016a15ec9c887b701ae27044fb86c72cc1035e0308063016a4e443d79217279a05944c040b5811e23a204ec5ed1345023e50385ed0306023c36686e305f602740708181016a53840ff40b5811e0384001817701ae0d94366806500be02d40008e410e5a1c1472840b5813a023c101835301c2000c0bb80d704be268c05a83650d9a01940bf872d05d605a48518fb9074e41fa0b4c05f0e0a1c0c92a8ded063605a410b420381ae023c17d806100ca26dc1018e731ece0c5c0998ede84070604366808f05f61b8ca7080e1030602740ffc66105c9060606b808f05f65f52070c08f013a098417d86e30d9a0174070902d005a0c0a070c0d7013a1b8c04783650302064c07083532cfa09442e494ec8303023c06b809d05f61b8c0c183650d9a021428696eb22560d4c19987050e5a12140bb40e1811e035ca2681830b3602741b2805f032a064c13f835301c20c7472240e18dc653b206bc0b5011e0274130818301ae220412f89a300ca017c0708df906a61a047248e09074e0b9c71c40e1820a01840328181249e3d7c7a5824103fd035e047809d04c20bec37181830d9a0174a7086612cfa5eac2af84f2813b023c17d86e3030602d41b286cd00be018c1ae962b06ae035c18a831701c2027434093411bd6380c09b8e2d0e0a1c1c28c938b226e53c421540e1816a0854047836505f60d5c05a818301ae0c541ae81570dc61b3402e848101c24744018820329c2000c0bb866881c3023c1b282fb06ae02d40c180d7062e0d7402f806301c200040998dea81c305fc04286cd090a05dc39687051bd9035e17d836506ba5d4c37186cd00ca017c031906f1c4a5384791817f20e60384042879101ad0386031806520de017c71280e101ad060e047815b09de0d94366805d03061b7c3a9872d0cae05dc00184e9115a4ab20c1c08f02b602d43ed89a306ca1b3437182fb27b6060c1ae836f062a0984b978881046a23c447b890112361b2c0e786730af2557211ac6cd00c2019402f81690e061cb4173865929d505a64b28169070d07fe02f806311e223dc738890a83070bec1b2805d00c2019402f89ed02b60e5c1ca8f671bea0d7423792bf04c219843b2933682d30aec92740d79f4a41c2047c08f00c2018c06b8a0d1346260491f86db13c5038624593dc81af023c506858b13c5) (q (ReplayFast.packedGroup 6 0x59d4183836b011206020ffc27b00060a3c0ff880f0f5907fe38b81fe851f2f542e9869b17dd09eea6983611126311c7728c7883ff0d8444980032ded075602988b283732d045a48ea5146500861ce8eb5004105de38a972081ab03542a441139fde05dc7088e34804303d401081131342014c3aa8d9128320854191411381ea191a010c0f50c8e34ec34695ad0dce1d540108a1929b65ba2010c68f0d1a03d4a3981b3257e26841e083c500a600841d9807925d2385c0ea8a9d16b62594a29805081eb076413d407f842a10b202fd5bd0b6d015e3a684c30e95014e029836903fe520c03f805328e6015c0e98d3b03aa4c5c2ec81130dd63a8434994b70c8e135c8bb96e880af01fc0ff80531a7651cc1c785d90dce0da4089875528ee015c02f9119037228e410f9587282e0a3c1d6407f83fe0d8444d885b28e6160c0298d3b071e1764373836902261d54442802329060abc02b805f06d24a3407a918700fe491416d42af8006070488885b683ff34ec1c786e700a6044c3aa971703fe0b3432a89b51a760e3c1b4875528ee015c94694a701b20aba166c6cf28e60e3c373836902261d5461b8b7d136a087c0dc8295032107fe029838f0dce0da40898755136a0f42029ceb50dd6191c02982cd06c2224c3f288950046044c397842903fe1b14210847303ea59d4a8283ed24511086a39811316fa06f43738755071e26d42e986eb06ce540c08e854907c63cdc76a81311fb90b361b088930046044c3978053085207fc38a8223040a1f9436294ff058221c43d692292d9d0b0611182050fca1b1443887ad057748a45f7429d88165a8a029c0531a75054654181f505ea31e2029c0531d6a25b4a1796e880bf0b041664053896e014c1b392bb29220a72029c96d0dd6174ca39815100a6017c9928c2f042a3f74a46902a853b51cc1c7875500be0f4a029c96d0dd60a740298b850a9d0a76029896d1d6a176437584210a9a3f520a8c113015a2df2089c6eb0eaa0aec1b385d302a2540ca1883e30a92044c6dd41519a760e3c15d836702a251cc2cc85970dd61d541118a1928ca522c1e9805f08f61524945829d0f4511ee367941885772214a3985991a760aec23d92e8857701a4035887a82a30da4a3985990b2e0aec0a887550cee51bcae292e929121d2a0a8d47302a2221215dd47302a20aec33b8884857751cc3aa81d502a20aec02b8747225a1abc33182df2762221215dc2e3110905461b485990b2e1d5415d846d0cea4ad434787df1fd602fc891807f02a1121637383a124fa1d32239c715265110ae91d819487f70d943a843d7a3321aa445743ad8e9a26d4a87439b874221fc13c4389886e05ea1c3c3611126174c3628871180e1c5465243618ba615043794351894e1a5c3519212869b0bacab4405d80ba48321a4c05d0f1d025e02e8096861701743c3401380ba004a175c05d0ebd0b9602e876285af01748ed42d382221892162c9951f590aee49c92b4854b0fec107866f06161a9c35485e52bd20b4a12cc25921310a0e303972284f73cb475a864884ef07fc11ac05915ed07fe65281ff194608d40bd426b861a1c743f48801013108d664e81d904d6328411a961117d609dc6398c130ea61b7c55d8bac84ef2eb417985c10d962bdc4b38c890fc61b743b484dd299108d65d6826b194217043a986df0d9a0e6c11a8543105a18a457b820f0252132462a94d90a320d8c2c687bb169d04a638c812884d71d4c32186fa846b1d4c36f86cd05f60e64b188f9b067206f4ba84217975e322c5f6952b18e907fe0ff8023042e51cc2e98583046a374453f4235975a1d5464e8af7114e4e544078b4f186e31ca10bcbeb043e08d45d641ff83fe2eb41968216846b081491487ed113a44546444217993a3b1402041ff840607fc2e98c13175a2fac1798c890dae14bc315895114fd080e56e81ff8ba62eb45a78ef1193907460e887ef298d07661c78f2d0676190c0c7c7530dbe1d345c492312e45060e088950683031aa4ab5417f84d209bc7f8417982f209ac1378d6282f334b41348d2e82ef3fbc3cc826b1ff505a6b95811c82cb059411d824720c1059681c909e82c7174c523414b9bb211440bd409b81360c32089d0f30c8d038625a970881af0da41c4815306c2063c0c8851d2876504205accf50272336a04cc62f2c71023e08281d080cb0dbc1284063a72e09741b783ad105101860ec949710ae4eaa02fd38522c9017602f808f00ba224c14186d70ba6277c778894880bf023c02e889305061b5c493808f00ba224c14186d700c2018c02f8add12ea24244ef81831291017e047805d1126019202ec05f00ba023c04c8add00cb128c0328282813301743f8808f05061b5c4a495a112e9017e02f80b51255017e3e8805f00c6026413d867113ed026602e87e5011e247c2c4830680cb1b5c4f4405d92aa1fc4ad0898100ba05a404783a5116501760b4889d10161f9402e825d00ca19343b6836302ca05a412e8205061a0c1c08282f1278a4e5cb14836f075607049fb816280cb1f9404c808f06c619dc448911700ba019449e91c504460814b4083070d4e0bc434e93c5272e057c1b7965328ba1cec33d94df0ba627f4ab689c480cb05a404c889d10161f9403282050a6e1afc17895f680cb1f9442583070d5201944e0808f0ba64812032c06100ca) (ReplayFast.packedGroup 6 0xaac0d5826f2a59068e36687272076068c0bd864529f6100a0d1c6af0e421ab40ce874d01ae1c9c4bb85f308ea024400b842902d236046a08cd70482293c90c40c3802e03340618cca81af1b3425984cd02f6191406b419d896a160c04880170d9e03640b48da51b0235046ce80cd04820aac0ce80df25b6135c214800308ea016c3b987750eee205c406877f1022486466b85f31b6a0f741ff82170a4a111c6d79495044e25744ee81a703461b7442242178e521c843938dbb09f20934109419d802e05a46c080911a8209040668d9d01b21ca439086cd1a4e0f4c0ce82170ef21f8496a82650019085e02d84292605031e00b8d811b3a0e9c15586b30e52550c96a80c71ada099466b82c30f9e036c0708358833b067400b8d81055609040668daf01ae016c4a38779095a12943f08dc31b6a550c32f8d6c82d31b3432340b58d5e1c9c8f786628123024405a81690c5211540b9c6cd0d9e152205ac2e3012205a42238017008635ea048c0b50121051e89d8214816b05a4367844d2b0e051ca0b8125026602d20a3c6cd028e561c0b4844d002e1ca4390833d02e60c5c92e83d282e71b3436783e31a2105a60bd917b01ae12cc50c841e828f361400b86af0d5a1b346b8803b028e364432786470892113421485e91b0e36340b480050c4e08ec192851f0ee612948f68d89240e197c6b241698e521c843938ab5027e1ee20b1c23b055255541924147802e35c4021c2470829005e02180168237111421e8da4802f005c0bd86cd0d9e31b42a58da3087e36ea06cc03b007234da06bc403087205ca021d17b002f010c00b806b004e019ca35945a80ef1b341c540078d9a1b3c00395cf23ee083c29d8c8e8087010c9c686cd0d9e0f140a3404382d2046c0218d1701ae15d2021c2e300ee05a436680d9008601e40b186cd00f20cf423986cd0d9e323c62d8c7b176a15f4a95802317e1010e08d86cd01b20cf43678181043e010c1718163042e0b8419f42e38d9a1b3c1f142e18da61b3c5578af515cd085e3678181067e1b4c31482172296298437889452e625d845054217914e2a2a021c6cd0236036419e821f0d9e060410b8fc502c60cfc17080431b92374a170c6cf174237245ca421786c2224c41d86cf030218a410782090a76058c8a5833f02225214af38b4d2ec2130a0b1ca3d27ee348c0b181351a21046e39486cf233a600a06cc11b01b105a6367811d0d9a15241f18d23027633d20b1c7290d9e44ac513411b9a3a1ca439086cf0e4e128c09d81b50f7203c40b440d99a3a1ca43908727094604ec94187b881231b34367811a80ef1b34048925301b201da0a3c3e328fd024604880770ba6349c0a387290e421c9c941813b0425024636780770e521c84393923d0122174c0b1811d0816084a0b1c5d31a4e1ca436781632e5606d40a341638ba6349c0968147826a344a06cc5d31b21024605d80b90d5a1acc06c40778d5a1acc03b80b9017648f404880d9878a0eecbf6833281af345c39486cf027613bc67281b5025a05a2048c07701b248f4394872101220f440dd84a281231b343678c8127ea04444d0923d0d661c841da80911f9e051c08e851101ae0ba48b787eb107e085c67f82450272058a10bc6cd02220ba48b787eb107e09140a0816395f62bcc2ed84fe828f1b343678c8127ea0444670813519b5024636686cf19024fd408886ad0e521ac418d81b5037a04b46e7972b0ace2fdc08e809114ee33740a3821681b31b3439487210d9e1c9c69381351a2606d4096972b023a291c10940778d9a036403b807905c202fc17685d902c626842ac8dc10a9e44f20b1c6cd0d9e106cb3384b7204101de36680d90e521c84367872700ee0b841768163078a364469993f51902561c265416380ee0b8436686cf07c6058a170c6cd057a0b8419e84a682c71b3439486cf05c648ccac39417300604bc0b18a4709c90b8e36686cf0a9234f203bc07701b31b3405480a70156037406c856105c614742b880791a2e15d6277813b250633922b8c7270a6d158606e80a70d9a0cf468e813b09464a0c91c455f8c462682174c6cd17e22dbc1078ac681231b3454340778d5e1ab4366928d25360ba404880771341156e3668c608ab31abc39391e28a9f1ac46f345378b4e087a28ed46529160852288c4ef19fe345c0998ab519c113be367813b026a336c3ad8d028947128c68444e5826a3382265d41702221ee2261cb23158608245b541638d9a1b3c689816319b5129e35686b324d902463668090894704d468e447b8d9a2682239c6cd0c1211a6107817484e73e84139442184ae5fa495743ed8cf20224234410d821a33da1e0d297271a0ece44c8fda80c3161c03043ad8ce2381a0e8c10503a1018e17d8062873b1c7404c820f11f501f603e808316a20bec92693c5263e055c8e8435186d6179a063c0c704de0b62191c2e71ff50b6e2a391ae83730d8444987e503ea48a4b3a418186c2224c3f2805303020b3445381f50372010456e820f12ce469c31242cd8ba60abe29d8150851f01ac036932e84371d7410d41ff86024eb20c0c0530dd6060456e800c830307fc0298181181609ec1b0889d1016224c3f281f517b648a4a72916e84f72d044538c7883031bac3048053000607fc33a8181040a23ac082957b03a906062e9835106c2224c3f292290ba6))) (q (ReplayFast.packedGroup 6 0x49541328219009201dc04a8d791a92332c6ba8ce9047e4d7c21d8d81292605ec6bb813f089635ea04ac077012207cc10c8049042a099492a805d0072001c36682470476355c6628d5319ce357c9af84830876193c3c29493106e355409f911b0c0a112c6df409180721b341c5806b80d6090411d8d2a80d7005c69782371a91017601c80170d9a191c4d08d811abe08ec1c54039802e1ca436687270072191c4d094531b0201740358d410536090454d406b802e1ca439381f1028d01761328215002e36046a082671ad9016e3048789082900e636680b5012200341d2821500b600e42f48007014a181c327805d085201ac6d4405d81b2005c00392030bd21abc35686cd0c3a193c21484510a4a01746d88da71a8a1e54958809480bb1b0c1568415048234e465b8d370f2a017440f920b0fc2214c41982dd0d06446c339847f0b1e0714a5140b580b600e4003860d0c3236dc6e18415048236446a092ef0f4e0c5418d8da519ae367405a8d128123016c01c80070d9a02446d48daf0c0e193c6d88429082a09046c38d390f4e0c5418d8d9f19a6365c68680b58906069c18540918072001c0488607014b4a3c071409184ca016c2f480070d5e1ab4366861d0c9e10a403580911b4e00ec3ca881910421dfc3bd935f012a33643d38d448123005c003920300b617a439487210d9a1c9c3048415048202446998d850f4e2ad466780a50f7102461328315063602446818d0b0f4e2ad465e8cdb014b042c0074091855a024469a8d950f4e3fcc6684091855a127cb01834880d7005c9018db91b420ab402e8d8b062a0c6c6cc81a71a1d016e01c85e9000e005c6c08d790c1a181c0678d771b0610d46b88315063635cc68382b9034e01746ba4039800e005c393805b1af201ac3d38d75093200e4665406b802e016c3668d2f048a0e2a01cc4830ba6156a003c039000e024400b806b1af634bc6ba82450bb61b3436791be80d7001c02dc24700ed00e600386cd0c7a001c3148091002e1ca439386b1088e036403580b500b617a401c829b1dba197c2b280c3018100e62238039014a1f3c36680c780460032061c6cd23e5030600b8dad1afe38fc6d940a5888e00e405a82cb096e024439380a5262603042f980c28183001c2e986cd16b5029605a84b700d6111c00381210122005c35687210d9a1b3c0c0874d014a003403c83a5291234bc69c8d171a5a34fc06080db054e091c0cf84ab05ae030e00b81791996330c1338cc6816b111c00386290d5e1ab4366861d134101ae22380070c52016c76e84b50d62511c231859a80b711ec0034039800e18a435786ad0d9a157a003c1730d5e1c9c00384b1096e198a003c0b501221b340038dbb1a7a112401c8646800f02d421480070122005c063806b01b2016c06b811b02061dcc0618d2f064a34aa061c429002e02546a482370185040e00b881723da04ac0b48241019a025487187790206351a095c0171a5e34ac696823b240d035e214812b0ee6205c8f680d70852005c0b181699aee35246ba83db046e068a0b1c4290482438c0ce8d5307b60e0c2078d5d095a1f7c6b0405b812202d400380c700d6036402d83150236050468e412b802e050468d80951a2d046e06f941280b70b2421480170e521c9c14d805b0ee6085c2148141002e1b3439380951a3606c495f80790a6e003204ac2410129016e00b87290e4e0a6c214881701ae016c6b38d6907060f6c6b5840f095a1f7c6b740d7885234e469b83db0706103c69f84ad0fbe351202dc8170852005c02d8d771aea104428983271a0d016e21486cd04820334153826700b61de43f082d9074a0032035c0c7016a10a40038091002e11246c08d4101b20904066805b0ee61dd48f6877f21c6357c06b82c91a82005c6c087290e4e07e403580df01b6349c1518cd728024b340b78d1480d701ac99994130ef9031e05a8429000e024400b87290e421c9c2f480c7089242846c08d4101b20904066805b0eea204443a84271b6a00741ec811b042613e41ff847508fa335c06d808d27ba52c49c0829a82371b3cafe40c7816a11542f48168816b1b340b1864f023636ea003c007016a17a400b86af0d5a04ac1138429088e11343118daf2cce36946c082cb07b6090406693510ee61de440b87e1081e25742558db51b8201b48b280c71a4d089e0b18006833b005c6bb90e31aa9058e36686cf0a8904ae00380910d9a55d46a04007816a17a404880170256067421480071a5e350469c8d3d01b234dc1ed82170ee6205c20784ad1a8a181c0b18d2a842f005c69783251a5604e4699831b1a05001e0ce812b016a001c01c40c38852005c02d81410186346c09f824d19d100e621485e9002e36ec6bd8dab007209040668da300b60f6c3b9881723da103c2568dbf0c0e35640d1c1e52a01067609586cd033a193c6dd419d82f610f421b8d9e8257024409586cd0892193a095cd41000e36ea08dc11b02f5035e0958d6c816b1c84356819d0e9a024405a84d115c610a49628169044d02d639086ad033a1d3404880170e521c9c06b82a30be602d206bc4750e421ab40ce874d01221ca4366872701ae068c1828935042e10a43238227802e36046a08d9d1b82370c066824100720aac0d584af128d085e0ce8091002e1b3426c86450182036c6c08d411b3a370466b8dc30072) (q (ReplayFast.packedGroup 6 0x4aca81867922d24f942cd850d154e228402282a3078e4cec0b7c31d028f434c0a08fbe8257001c02f867922d204ac0b7831d028d05be003808906ce19e48b4980f099a4f3c1f695a70dea04540aa88670061051e003808906ce19e48b4859b0c2a540c4318007078e4cecaf0912b2a8904ae003867922d205bc0a3831d105e04aa0a3c0070cf245a4232412b800e017c6fd8525089a0d9c33c9503025645a427a8475085201040b6859b02e64d9c151845b078e4cec0a38e451ed642d42738a5882e7001c0b78505018a017c6fd844d06ce19e4c078b852a06021ca9380f102e6093c4d04173a1b23ce41e497c682df001c02f8dfb0a4a111c2268679301e13348b484c7279e142c020816d09ba1aec276816f227a051c22d8497010e549c2e6897682df0d8444d885b063a16ca095c0070cf245a445093cf0a16166c26e86bb0256174c18e90d91dae0f2409d8fde825705b40208679227a051c22d8497050e4cba02fc05f0cf205bcb44812b0a861a920b7c0072302010402f86790932021c943845b301e525c5c28aa70a4a150c0b685c9049e4a0426e819b0d0e0c740a3c555109a212c44a885706c241b202fd18100bd0356003801d005a00a42ff94a8819f014c06a405f800e19d4248817302de05e428586bb281e017c229821510ea18645b095670cfd017e003817302f2142c35d940f09da1adc28685250cea12640b7800d0046603c248846b028e010421486290896033c2f48ddb1fb20a5c10a859b2a1a559c1d887d51cbe059c0b6812f035e017ca46813b056d05e633a817302de12440bc8fa7068e1a920bcc0070cea1264c07849108d601140bc92a908a6093c067c17302de191a02fc0cf00f20cfc2c3805e82f3001c00b887508b21414127416f8cea124423593d72992150c35d92a902de503a067cf831f163e3c7c98f891e763e1415383db019e47aa0b9c1730312142c35b93d70a1a19d424886610cbe008c3e7861f02f106269eb800c82e7001c33a8491301e1264235804502e6141ca64824f02f304ac3524173800e19d424c91f5008a1244330865f301e11ac233845b09ba14144bf968903e607e477c8b6102e60cf41d88eb50722010418e856f0aaa213444a836100f22b2c8144173808a2a9a0b7c01708b105b62da96952d224e54aa4414fa32e053a0b4cb11114e2e820a3c6bf16e651c2095c4472b45046e94192bd025d038e33b951f16a2097424e91512bf5035e259874280df2cc425996d280d754c422294ee80b31b8c385404181c632240208c1301ae094c6fd800318e62faca958bac80832eb464e8041039e016413b87130d96035c03583ad0ce2046c20a82110ce20e9416a9243100a201c3e887e5112e565413e830d0c7601bc082817b04fe41948e3411b8e26000cb2a8ae48083016464e81cf194232fc1d2804080b3322409582770236419c0a3805902f5051e06b854318e5016602c81748257046c64e814708d204aa0a3c1cf028e09da0b1c53f02f5051e64488c717d504ae08d817504ee1cbc2cd83a500d6046c1b580d72df604ac17d81cf191214c47ed83c12b7e4274123823b00b2442c82f817b0c865122095d0290a62322208dc2770e5e2d342cd8b45259e419c2988b3d0236295c10a90288237035c2a180cb152d040eb81841481c708d40bd40d984120b54365912522650346915889d1016224488b88930fe25fe48c6923526e249040c481a505660344257890c81af327406c80d70082083c5d640d9975a036406b800d19460d8444987e50c4a48a408280d700d60dac707867719422fac2e4807d263a108421540d980d6035c006836b19461b549138041175a0cb42548089292e2fac22e931c81af32746518053194a01ac5d6802304e62faa05fc36505f649341ab89b704be054c05f40d386ca074caf740c383a209d2060c3f902f502d644e880b11261fc4bed92412b025ed2035c0b517d601ac6098a7f039a09dc4638c88816b030c0358c1314fe07342c680b51946030418e8c8901a605ec29685b710be202c97583ae81a72eb453f810b00d6076c60981cd063a166c6448e870a6204742a18fda8187030465294cd00d6304c53f81cd0756200c88b8737191103063978276816b080c652806b14fe0d8444d885b0af6304c0e693c9191102960038a8c80d701ac6518053063a01ac65185d300a63294ad988ed0572008c052826506c2226c42d88930fe21b4c5d68beb14fe32242c682f32bce5e741bd852f2ce6136c483816d01a6464c1a540a5804601ac6518053194a029405a8b4d16423e8454b40b580d6328c1b0889b10b6224c3f88053194a174c9ff954917d229f4643838705e6579cbce852f2b7205b4136834a814b2c4c4538baa812b060c42b406b812204745d6833b01ea166c0358760812337ec03bc17b00b21052035c10b022229ba02ec5d10056098418081ff03ba589a01cc4ad28d1005e26092f2800f1b341c5807700ba00e4003806b0122005cac385e90d9a1b3c90182470476355c6af80051a8e193c3ad833d19ce04fc09d81331ab23464682844b076e498c6a98d551aa2357424f879503564c9a048c077002e00e4035805d000e1b346bc8d631a9208fc6c0864f1aea17a400b80911aee1e543df881e8123005c2258d7b002e1b3c09f875b19d101de01c8007002e1b34048821503e6) (ReplayFast.packedGroup 6 0x5660748bd482a703a41928b5106de230c62840e983ea0d84449832502a6081431281052b0e0564074832506c60bec12e96852c52145c98c4159865a52f4043821881d3174c0a9820503ea03a4375817b06c2224c4d783f90c4a04143f292292de22f6a0a9c15301d207d42e986eb0c9e0cf40ac417585ee1da20a9c32501d205ec2e986790dd6193c0a993b502e614f4585415381d21bac32783250ba619e40a9854d185e0ac486a41598a5240520a9c3250cf20d9c1518325010e03a4375854d154e05d2074c1f506c2224c192834702b20bec07481050c4a0814b2f40e986d60054a4180890cf24fdc0c9815304aa037407481de84ab054c12a94b682b30c9400a834703ea0d84449836b2906022444e880b0cf20564312810502224fdc0c981ad069252dc12b85c48693070416880e9075e302a0acc36111260c941a3801503ea1fc43f2808f06921b4c1b59483040a083c8738abd0de201045b483ed04b60564018434983ea0d8444987f10fca0c941a3808f002a06041b5948310762f7c9b18111290a01045b483ed08da0cb442c4347802a05d620581f506c2224c312820f02ea0c92196c25b0b4907760ee85bd00810c9645388b306c2224c3f28bfd00462c9491481f4863f1594020431daafe0102185d1170a050c160d8937b2435030e8ad820501850c0617d893d278a01f40208145263a0c048dc430391f20102180c8051006212c88b961510ed06a60ab825d090e07ac33381a90b92245a035c17b0a9a01aa175c3632d0a4b2a174c00b16a24c74040924c85c71804305807885c342d485785531ec50b7611d841485b30dacc0142d785d62062047d22922de0814047427586c609d2003c0072d5d0b0e00392e28573001c18142b7800e1e32159c00710c10ac600395668557001c2dd429b800e0ac214cc0070c2d0a560038dca850f001cbc34285800e479213ec00716c109de003893a849f001c1274275800e5012139c0072259027e003809e84db001c31f425f800e4ad2126c007063d08d60038f14844f001ca114217800e50c2109c0072705080e003835483ff001c6ef41f3800e14620f0c0072689074e003879683a3001c30d41cb800e280a0e2c007131506e6003898e8357001c4c141a7800e44ba0d2c0071171068e0038f0a833f001cbd5419d800e5cb20c5c0071bc9062600394e882e7001c1df416f800e47220b4c0072685053e00394068257001c14a40e9800e4cea067c00722b1022e003872c80f3001c360405f8d8e1f1a01cc56f10ee5af42db4015802a01e401c8dc5001900e600a805f00f20b9c26784290082033c0ed800d042a4f5c2a186e3011604ac01c862d0c861c8c3a984970b36053c083831b12ca60f44c98f831f0203a470040398256033c02f8079002a00342a194c927ae031444684cf01162e14266842925821c0c0038b85084e1afc35d8215001a076c02082e70cea528414292b506da0ee4926859b1cbe44ac0a7835f0cbe00e2095c079002a0034a6486bb019e4f5c06286e30a86562c3878b630c860a12067c0410e2a005402f807905ce133426784c7001a08549eb94c90a86045408b86bb0d7e13ac067859b02560704126817d030e496c0ef95bf023206c44db93991cbe07e4aec8e3d02d20cfc4a58a0b259e15bc1ba8d9b234105a62cd8215063a40a409c8f028257005402f8079099e133400693d72992150c067859b042a0104095814f020e44ac0b4831d028240a20b4cf931e76154c7c6414f85ce0cfc54785871fb63ebc298939c8257005402f8079099e133400693d72992150c06784eb0d76137410a804105ce131c22d84890be604ac19f8a8f297257240f0412b8b36150c2148107225631340c880b90e4a471c1168427258a00e618e90071fd2407401c9030819f137400680410396213c3a980cf0e56062cc07849724a2116cba8960b0b0606f410a82e7020e0b14547939d0a6218c2067c0070e5a5e1c2478783161101e600a805f098e37ec06785070a1a4f9435b802300f20e3c09540798082041410a859b029e01e489e902902720504781925b1f25053e2e98a0f0a8205a4881891117cd04ae10a8b7d28e61d5402989b5037a01e408340cf9bf655e400a805f098e14941c6814f0256033c029955e8257008c020831d0256557c0fa85d30372440c6e88a22829f0e34020805f0a4a37ec00a84c7004619d4b8b812b2abe06e4881833e8257010438a95790ade551c020856f0e2a44f494841238622545a00ac00700be133426784f508ea10a4095814f0a86111c226833d002a05ac044960d225e1d643738123134242dc8608e4707b62962091c1792a2252da00ac679301e0cf424e8b8502e617340bc8189010e122c4bf8031002a048c2df925102dd0626374833d26ce544414c88a1279e142c8b1816e82f3208c99a417383b60cf44d094751f8105be0ed859b063a3efc40a90d8829f04ac02f850d27ca2f4c0b98b0d0cf2603c02f93e50a1a04ac0b98aa70a0e1aec900804500920a6412b943505461c94a50845b03b6031402084dd17a6131c0a7833d238e29e4242831d0ade155442588570b6624bc2dc414f8a0e4f9435b870d029e276c2cd816e82e7141c35d8679301e02241b5972724022172095c679301e0d9c011812b0a0e540c0b980892e4e21741e38e932bc105ce00383670046))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0038caa874f001c83643a5800e10ba1c9c00716c90e460038cae871f001c659438b800e2c7a1c3c0072eed0e0e0038cfa86f7001c5874373800e5a821b8c00718890db6003955e86c3001c5fd435f800e4d4a1aac0070b590d1e0038a46865b001c95042f9800e256a17bc00714110bd600389a6859f001c64b42cd800e2f2a160c00718390aee0038c608573001c54342b1800e2c1a157c00716550a3e0038c2084f7001c65a4271800e319212dc0071935095e0038c8484ab001c5fb4249800e2612111c0071781087e0038a88841b001c5704207800e2bca0fac007190107ae08895ea83d3001c5ad41dd86a658020eac56700810346bc98040816b13a4020405385f601e201cc57918b1001e0ea81dd00a6034401c8007016a1bac4d08cad17de0cb430441d5816a034401c81dd06d6014c00386eb134232b45f78609183232541ba92350ff6224a0c0c6770ba2066c12d84210099014e0ea86eb030215340c080530a82001c375833d22e106060c0803900a60dac7078015117a4ebc375833d0dce174c33b8007082a191c0f482b328a6096c10c8cde83d348f44818b871e4903460f48add01a107a601c8365000e008c17d952903d607a406841eb8dd6008c45841e9927a097403e93c52d0a4c740ab95ab122e4a5c99a82712d265aaa068c023116500e605a8c8d03ba00e40c080d1002a0d8444980b500a62b745f787351136216c4258a83183253047908501008103461b088930fca00e40ee8add03ea088c95282f6807300e405a83610046224c17c82cd01a2299c16040d183ba19dc05a80070dd600540bd864b0a82457c0688c8d016a102465440d18ba61baca9e403983ea02d42e981eb007207a45428c7d2b220bd201cc361112620ec0fa80b500720344528917517c503461b0803911261f940fa80b522de607c7be80d114b907ae1b088930fca174c05a800703ea07ac106821f182e2f1c6069229040a081c111421f86c202d40fa80d106e22fba103c1dd0cee001c375801502f6192c8af84092fed03461b088930fca174c0fa81dd04ca105405a8a512452081c068420d83ea02d41b941eb816a32b40f4c1dd16a20dbc1b1825d06c2227440580b50cee22a433d819b22760b441d48c1883bb07d41b088930fca105405a86eb001a2d4c01197d117dd05465ac82d51835042633b85c904ae5fa434582ce807302d463e8c0b172a0d1c5384007800e0bf417d82f106c2224488b889310961f942e484150dd600e433a81512c3a00342368053008204242de824903ea5b1c13d41518072001c35f86eb03ba07a4b7985d3016a1bac29a81510dd6193c0d387590cea174c20a86eb0a9a4354188817302c907a62e4828f0d7e0d84449884b0ba600541f7824f0bbe010400180b5193e59dc22d960d055d07763758181039700541a54109816a2d5cb628bb68073042400382fb06c2224c3f280b50072087c10282bb03e900e600382fb016a0d84449803903960be4160836b0cee1bac3ac808a8397001c17d803906c2224c05a953705fa1afc0c08bef0e2e0b043f286c50e2e21c43d693af288a45ba01cc00705fe0bf435f80b50dd6000c5338c5304aa042433b8f2f0eb24ebcb5a4007800e00e4084c6eb110a0032043d181008100e601c8015030202d41b08891222e1724043860f0cf632b47749514810f00e400a80030302001c2e486e900f213741b08893109602d437580412e1e327c2aa855708b60514b0e9645001900e62e480070dd2174c375854100724ab41aa800d0c9e014c2cd854d221500e637585450b92002c00381810a82085437481d30cea01e426e83611122445c449884b0ba6003432780232c96173481582c703ba0cfa009c079263e07ac08497e2800f19dc2e486e900f213741b080b5000e00e40c080030a760ac4043801302130d8c0f5825d0395004e2e486e900f213741b0889310761f9444885d30bd2105405a82b90da6162c6348be31742313c27e84fb041a55bc084979d07e207a400942b9830202d417c883b0fca17a420a86c518fa31745f98c91176e13f427d82f3041a1b5c084922907e2221c10380138b8e004a043c00706c21724374807909ba19dc01c8181000602d429d82b109e2021c2b180b5278a0be433b889b10b6224488b88930b6e070465695150cf6066c55282c106d61d92043c891222e02d404342b19122445c449884b016a010464f855508b6021e9b5867b2a2a32b201cc5c90dd201e41b08893016a4ab427582a300822c6c62987150581001ea9b86770b921ba403c84dd06c2224c42580b50dd6002c00384ed002a4ab40e980410072552415882b906aa021cbb2936686ab02d43758c9f0697193c1c942b18c9e173201cc0150dd20dac044854d2e4e08bc42e82b11e2d001e33b85c90dd201e426e83611136216c449884b016a060429d82cd06d6022400394bd0082327c8a78038859b02d41664349802a15321a3c37117ad0cb691588930fe21f94bce808f2a310c969e5804085ef02d45f742a389d213ac35d86770f9a22f205ac0b50cde07d4762841484ab1ffc10f414f829e093a0acc10502a74f3c02040e99baa01e205ac0e9016a054c0118c04816b0c9437583a5016a0ef40a9c15903ea174c0748c510dae14bc29492f0816b03a463185d302a607d49158fa105e602d4bce415382a6) (q (ReplayFast.packedGroup 6 0x1860b380c3011e043c00181f50d92018438988a5107e0b3c1a38ff6811f182412a81f5011e0ae438b806123bd023e12a87170006030c0fa86c900c21c7c3f687f70206023c3044103800e095400180610c120e1c8ad40c3882a040c13281f5057615f43648061004209ec389871f0fda1824061829303d60952061c60903ea030c15c981f01b1040e30481f5057615f43648061004209ec389871f0fda030c0f497d101b3008c12a40c38c12003406182b9058205b403083832bd65a7c12a80491e1a563a061c0610582036413d80210006182408782550186040a087c6750311040e304800300c2016c8ad40d98c120b0439781f500c2036412a83a502060aec2be81ea82070954087810303d10366389829303120d9417d8675057615f406c41a9878e19d420783c90d7629b20afc675078e172400486690cf6092c1a2406180c20dc2059c1a904a901860af836d04f606a412a836d059e07d438e83e3016601841e3960c8353008c02440b383ea02cc304416784f6057e0af860882c3096c02590fa82bf0b3c0fa854900060f8c0af811d2a2620ec42b815f02220e9c15c81c90b063a14a3981da82bf54ac0acc0c704a902ce1c180b2812705841e440718ade233a010c0210e2e0dc415d860907261b2c444883d00e207d416783e3043a001a038c0710c1200841c983710e2e0bcc0ac919880e31824010839306e21c5c1799199020a1b2c451918f059e530415c8373065a0edc29283e305461422010c15f04aa0aec01180c700420b9c0f48609082a0ae4365820913ce01c40498d3080430b44010835e82bf2b7412a4057a69e015c02541018a0a05f421b831e81f306fc9a740f386420b8a069d3b70829033e89d81f12a8102368ab806f09210206625926880f742fc7b28553217101be03784d080bb19e42d3404981a60bec9e2805d09aa01ec0798049010101ee02e931d04ba0d8cb4284d5040a2d4417d93c52c5619dc00380d302da01ec18c92971e920a2c06780530b922684304958702ce1ffc1e3821f06e21c4c445407b80ba4c7412e83632d0a182403d923b1cc901ee02e84d5040a4c7417d93c506c60974b158b510cee001c069816d01f20cac4be845d08d60dc400985c90c8e26846c9888a80bb0bec9e2825d06c65a14b158b510cee02bc069805d003201ec4be924d01c6134c1e286bb063d0176069805d05f64f1412e83632d0a19dc0578081020203e40a7859f2b55020617d93c504ba0d8cb42962b0cee02bc8e884872b560a2c0a7405d85f64f1412e83632d0a19dc05780d300ba0064016815f0102023405581a8810319dc057805d005a0bec9e2810100322d4412e80d30102493423386670cf619dc057824f06de11b41c8405d84ba034c1b1846f00ba1934b1f446f85f609745a883190cee004c8e8804705d511b615c82c104f6071c61e446b878e1242234cf7b2212154c88044659e3e04e486644639fae3f4c2a98f4485f342c420d90ba84930be42ea95eb0491113e405970480e301c4173835f089d0dce1b9800c889f33344f3437387260dcc0f484150412008c21d44458dce51c403c444192ce0ac20c4c023031105de38a86cb0e3e57cc0bb40c781a6031a21fc0b50a0d06a69e18f4881b3036420a418983521d640c4435b8c0e10b216fc6bb0d7a2dfc1e4429381a607a20d4c3652d760e640d4927305be0a4a0d4c3650dce0e641d840d395ba034c0ad836504ba21f4155835b00da0f14465875881a709ec38980070d8e0d940d480d304ba4f141ad86bd06de4e7c1b8867b0ad9034e0d481f30eb20bdc0694281802a5ce20d4c007050206a413d87130ade1b1cb5441a9828a09ec9b2845b0cee008c0d4428180d20a0415d81f3002a1d649fc82612e710a0613d82bb03ea15bc29c806081a70224069867905024ec4a4b943517a110de21b90c4887b03cc4be44358e5e09541d282c1021e1822194d18f222e1724167843508b6198c939867b225209ea0b3c97d02ce029c5688329001910ee8ad8254887302ec05580b10971088e2e082230c8109be721908104de403a21bd0cf0aa63da207fc31f079203fc4a9417f880605fa21ad10d059d10c6003820f0c1110be05a850888570d940ad835c87f30fe420a41b383664d3a214c4b5269d096e2c3858504b510862c583d91e41103e1e3804087ff10a41ff440d8852103a203c429081905ee203817a883710c40bd4411886a05ea204c43b02f5100e21c817a87f318d40bd43f18c7605ea1f7c43f02f50fb6220817a87bb10240bd43d98a5a05ea1e9c55109e50f462a891cc82cf15440b340418ad201021e4c56b00810f1e2368040878b11bc020415582aa01021e1c55d00810f062388040877f1664020415f82be01020adc15b008101f6321869880cf019c03e43bd8ea61e7a1ddc6751155099e293826681c301a407043b78e2a12521dac5770b850ec6a768250875b0474676429b85920a6a142c2ff05090e362e783ee84cf15dc4fa416d82da0ec2111c71d2d0d05fe111817f1c52099c71b417f82fe37820b6c16d071a0eb21d8c2bb0b020ae21d6c1f50afe0ae21d4cc93152a2bbc3208aaa871f04740ed955311b63a121c5c6bb26e50df67db87071f9909c61e1817a84d3113c7ea817a84af033c3ff42239fe2384c1348ffe843f088c138838f043e0e2c12b866f06f9) (ReplayFast.packedGroup 6 0x1f140598ba4824b10540928091181607340a1880510ae0eac1b78091000e076c08e8c0b039a1b8c635840b01ea14c48e196b11d0a160c64187050e99050e0488c0b17321ec43f2840b27de45bc184958f17b60bc40a293c4824b024460581cd075e20145cc87e5053a31e208ac09127dd03d6048840b0229027e8ad8bda8123001c19d80f50122102c20a800702c203d4048809f235e14940e584df000613f4a9588410f4204940a182530392294a092c0f5012204740fa8eb102c207ac092851b1d6e1f2c05041f5800e46bc065844b1e59072e0e581eb0122320a0e5c09102c203d408e81eb0b163adc3e58e7d039229d20b0c1cb013e0444003809f03ea105404880f5023a46bc108826506ce3cb4226844b1d663ac4757931b00020584748820f1919058600380f5012204740b08757079e4844002823b1d51084620a80f50122047404f82150dda3a420b0c007082a371c06540f5800e03d40b041d98db21b6c6494161800e094c10880070122000c0b087131e5a18a404f81d9188e31e4264841484232fe404880031906001c04f87170d961d5c088916f04e64624c124161800e1c4c04f91af0a4a1d5c088816107ad072e0488c6a81ab4b4c06a40ef842a03bc0e5954483b349e4003409f84222e3404f809117322ecc0038ba509be024400191af0a4a19bc10e88391076210c42b8bbf0db6162c29185b702620ed204fc09f000e07d40ec809117321b240fa821706d20844aed8248842f001c0fa8ba5235e1494048821709be0cec1d69459043d093e0038525089a3bba108c00724f20842124cba5000e024400191af0a4a1d5c19d81d90ee22efa10fc00701222e845ca8a43021a07645db421781222e62108c007012207d45d28b99148a04340ec8bbe83eb07d4003420d800e34048dd8707026a3cca103c3f9177107fe01d922c83eb0b6c048c091000d07ae07a800683d347fc06c41cb8b0e0cfa0dfd02707de40620c4c41b21f105b60f984d0819305b40c080c907de43942a98f6e830303241f790ea82db2ffc204846880f701ec17041618cda09ca0acc15b136d04560ed947527e5019600386291362045403281590c5e057a032c0070c52045400189b102be001c31486e10e161c948a38525136205845d28b7b177e073c34a93ed00ca2db20b0c0070c521b843858725228e14944d8820f02c232646358713022220942eb95a882c3058460581112a5635f40328bc882c3073c4738c830d2a4fb40328bda82bf31e46468c191766419c6564115800e18a44d8815f02b21b848a3870b0a861c941f88ee9191a306465686950db604545f7415f800e18a41fc8543164d056600389b11962306c649858b0d2a1b6c5fa86e300b21c9408ac25106de32e48d240ffa17a05047db40c7a016090483d40c382fa076a03dc41b00f502ce29885851fb501ae00391af03b60c4c6f6403d800e46bc2689105007a3012030c4270295013e2c285871751012687b83892209008e9418e5e804310541078bee801b532c003c04f06e20034027839300460084024825502c201ac00386c70e26228c88b881b059d016e363871f1146220c3fb830a809f008c010804f001a01241aa404f8c1200340ac804f06a201aa027c0c70042008c1478435018e008c16682f300420a3c0308c0f05ea005402d8007055e19c4108830707b21fa43f188011086148405a93af0a160454027818b0c05013e027800680b7008402d8023001a1d64155404f8722013c9f8405b80460084006804900b605b41b881610c120ae412a80070d8e00841b0871f111246248be844080b7003402d8061002a18f202dc0b30186016c01180210092018400a806b0c120bcc32282b9030202d42e4815f078e1b4407f807883033b8416740c38166008401183a480b7008c010804900b60952059c0210165016e0b0805b06ea01ae010827a80b7101402d839100c2005437480c326020c5403540c380460cf4855405b80c20054061402180c2008400a805b0722030c02d806100420054322804f001a19e48af8181185e43f20c0c34900c1058601182c080b701840e58020801b0034011c0230042018400a834b00b5035675b92832a890236047838080e3002c0814023804601c433680d50c120e4c04640d58cea01c2046c0d5087501c6046807081ab10c420a408d811a0dc406a856f2af20d8402d832911450356046860906f60dc41b0805b0dd2018405a8153020a09242e4807905e203547b8816d233103561e080d480e302340308071016a530c04683712af205842188207041a0ac42bc8b5e82c31824046837104aa0e4c8ad407186e255e41b0856f00e210c421d860880e3081c80d8070811b018400a808d02c105ce05a81ff02a5059e859841b2179058603080150a9a30bc283814b016a48249a6825b02c2106c877410f816a5652081c0b5078e01d41e380d9816a0c7a061c3dd059d016e4d080c30042085c02d86090722001c2e08021042e0db42f0886d0fda48a406c40c384f6030c0b68713072226843238609000e170403082cf082a162c264843122ba0aec336801522be0f7480f90c121fe05cc0479449206d030e38983911342191c061860906ce001c03082f7082a132415d808903020a02061c0070b82016c10a836d0c12350c2f0915d10da05b43f680c724520952047c0b92361))) (q (ReplayFast.packedGroup 6 0x2de20cec09118350656321800682fb0244173412b8e0e001a090c70f000d0406386800681bb024460f40618e02001a01fc705000d00ce0488bc8802300040198011082a00fc00381010eb500fe0bd8fe5047e409a008c0070022000401a806106220c6c18a8f130242422c09a87050a863eac08e818502fa243c0b5808b26ee38ec7b089b713ae41a401f8ab5200501860038035000200cc09586e306360af422c84530c26067c00380910002150ca0b82ed01ba08340308eff026a3e3a095c007057a08ccb8081018a861162030c245082900ce0038011000200d438386430066040418d812101224a5c15e8233005e0182090d09b02723c4a080c007006a1c1c08040338022000420a8237000e024409580350e0e04843ad9003271a00ca095c09105ce08548014121800e024401a86430e061bf43838121025628640e288a125523cbc213829124ae53cc16241719e5e2cd2090d023006604e492d8efe8067408c0a08f8e80230b7400080330022001c55a8543020100460198001082a091c12090271fca048401780108243001c32185430a0e001c04880350a864aa421380ab01760c6c0ef81068203416c0a081391f3a496c7834043884e02f411940338066010c20a8011800e00d41238241204e3f9438386fd0c8608cc18880110295010eb80800080671d6c0004011817a0672000c007006a084400887070c860004ac28ec6800304047558121000207c416e8e9c8003001c10880110242040475580cd08b6010c13280350886086401980471d7e0004ac1888f0f021ddc916823b02723a7418d8e6682030244003801108864e3408041218122001c008804327c23a5401a84430e061bf40908eab252e10540b8873d020105c67558091000e08440088643122e010c33b933d046e3a72090c41504823a52021c09105ce3aac935821517fa3a52008c09100223b3c173821e80233b3c10f8091000e010c3a98011253e1b8411e8ecf02421cf49648e8301060dac0ca4083812251d2021c091000e08f41128ecf006a1054123821d1d563a0c91e85a31d9a16ac765870504720dac0d381950116020c9fe401181223b3c0218415048e3aac91e8011047a168a021c00702e208f476781210dbe1d4c0218eab0e7a21920b8c007002208f41128ecf006a06f40f08ec10b461b7c3a9831b062e44ac1138e9d1d761d2c73a85ef02e219747558ea7048e0f520b8c00701221a24964938d02e2063411f8a1c802308f41128ecf006a00441278ed103ca078476085eb196107860f0842683cb3b3c20a821d10c9004600381e5006a582c124830f077a0042127c23d1d9e105489c82471d55092600383172c1508f60488ecf252e087a11cc09103b62464741422583ca08942c58ecc8087010c767422581221cbc767808f265a0bb410fc0431d5507960488ecf082a08740f28e82843b0244123938d1d55085e2c38c988423001c1088ecf088601cc75f421187de3afa103c12514e908060928a7083eb0244ada41eb85f626dc0a28de902b507a629c85311725079e0488c0e83cb073c60740c38122030a0d9c09126ad06ae7ce823b1f5505ee11b824520b904060a0813f1d0503e6048943c81cb001c04882ff00561b8c11983352f825eb202ac00706d65cac2a1843e806f001c3a986e127f601f43a4874b083a03e201ac03503ca024401b8fbb006a015419b84650a8e076ca798505020205f40d983c880ab024400380371f7606bc01a8055019644ac92d812f1d6600ac0128019005a039407e86e3027e43340f481db29e656fc481816b205a107c95f90812daa42ec721836b1f8e06ac807826f20e24b3454a81e70f0205ec17241e9806a151a0f2d15705f100de01a813b23763acc07883cd24c6455c8959283086e02ec18e95fd083d00d60038091006a3eec0a0813b23764334759854301e24bfca0b972903d24a0c852900f1c8605ac91e9081048233f201ac091006a06bc895925b025e3acc09f90cd03b656fc9c69081006e07d485d4037800e0244759813f219a00dc0f28aa100b1079600380e50056190c12782332b0e0f6c002968f201e0aa40f2834c806b024400386e31e3e0cdc09c90cd0a86076cadf938d2e0208f40c290811ed2390c0768035040242ec0f58643049e08cc1ed800504fa5a3c154834d038a079480741eb81224e340f590808403024478f8139219a4e3484081f5889607ae02190d083d302440ed811d1f7604ec75941cd817602ac05e84b503d10726003852504e21c1c1be841b1f69071e048845f064506a604881cf183d05860a2924902b5050e0488215067e117c1738d308207024410a833f08be0b9c802407180e22efc048800703961d4c0ed8103238e01da081c0070286150c00a87ad000e071c5d28bb30a621b1c0818d252e3247820a1c1c717022e945dc8207000e56c41ee81c882071b1c7d98715087d01c65d280910af61cbc0b0847502861b6c2c583d903960734210974710ae21541bb87b11096445c894867b00e2081c33a81eb0cce198c324820128a61aec35e86b50ffe49ec08181a9252e08940a28fb104723e543b5906a83d7116cb4e83c680e319ec2c5857b0e5e002482a8070839702445bd41c986fa3f420b0c14301221eb4b4184d12f22076c3e28b811a4258620a1c0070a86141c0038543016a0244397804b03b6) (q (ReplayFast.packedGroup 6 0x3fc026905707c217d422d80cd0a1e324a0e3c2e3042a0cfc0e341bd8b5e02da0a3c67b08b604de03981e1210a0b7409b8004819b01cc0f082e3288e2b8c84292c521b604dc002808d819a023209bd45306fd02362fa840d104242d43bd823b03fd013617182b5009a511c5718767219247fc06f8146809b0b8c05b807303c20ad41c482cb009a4cb415490cb011a12ec0fd85a3026e06f4793404da1b64324329865b0cbe0132165c2e300e6078416580b9011e436c864865b261208e41e2c1a32df10b2e17183c5011e0b2c86d43c583c2514c119801b005608e408081210e4603e4878438985c602dc03981e101fe0ad41c48415078a0f3c00283ef02ce0fa40a843ef811e0b2485443cf8bea14c464943c580e6078401a83c503f61054171836f07d205440ce8cb1079e0dd45fa82392b190fa603981e1006a0f140fd82e30bea00141e781f507af08541bb8bfd20250f3e03981e1074e059a0fdc2e31f7e3ee404784bb020707ec08185a2878b16c405b4389a0fe421425d932d011a168c7d481bd026e3c4215ac0b704c241fc2d48035096256b42d58fa884c301cc0f080ff016e143c64983b504c216a401a426183c20b8c57192c502ce00142fa81a10829059ea2994490472550408040ff82ce03fc01a41e1832a096a07fc37101fd059e05b82e30b6216a47db81f5217d01ce0b381e1016e271c0394167816e08dc080872304c200d40378072816f02dc11b825b0202065439182b5071200d403781668713096c0ca84150822420c30690bc856b02dc12d8195069207861308034816f0b8c05b90d3265a023c0f082a9082a0ad41c4837f28a6420a1c4c2e3265a12ec0468fbc86ff199c33587230d6a040215ac2e3016e434c15a84150096363c0e5837f010e084426481e4856b0b8c996808f28ae4d3415a8103837a0d0a05bc2e3016e324c2c58cb0816f0dfc86a80b7082a0b8c07c82f5210503e6171945311820b2c11c81fd009a1c8c08040b78b060b8c05b90d701f2429cbee81fd04720404391822c81f303e4391810281f30b8c07c81038472040207cc72528a6040c07c9451019d02de1bf90d50b060b8c43a823902021c8c3928389084e02dc0178a192fba03e48538102871342cc86382e3096600d4248847718a2162c63140b7a16621d48638425084e112450c8035202202da1bfc62906f708e409042a9811e4f8a130c3ed081242ca039c38900e642b212cc335065e0bec18c4255817625f2013c02f004e006c1fd41bf8056009c00d91d104c219920d5c25306f609520b2c4152e3605920bdc17b00e6106c12c417ba11a0e24848407180e2291208fc17d0859012602483ed082243ea008c12514e500060088001078a05ec08f83cf006a0dec129814b0a0e0fc4302860d22ae03dc05a863901760a3c0d5897d0106118a0d5c03506f6094c0a5860d0c0a141c31c80bd07e202ec6268e5f05520d7c147814d082a0dfc1fc81ab026e0f5a0c4c1cf016505ee01a8011078a000408f812b0a0a06240c583d50ffe06fc0bd841487bb0f5433f43c58022151c1e243d5862207421e2c415000200d4008837b023e0f3c129814b0c1a1d6c31483c507a9047e0088001023e0f740a5411f806a0004008812b07de4c0c21193df005a00741f483e7023e109415c80d901760f4406443ef806a04ac0c4c40307de0622201d0ed0806437a1f8c14b07e2141a1fcd04f07aa08ec1b0908e87e312fc1f1c6bf03a50f76ab895fd08450f5e0398f30878b01cc8f383c487ab1ef482743cf802200d4127803f0f490f2e8cb8426878b00d4813812b2045024601f82aa80cb0244032415f8122057a1c7c091071d001e344800685d7024417541518122054202cc059000d0f060488a8e82f302440bc439b8736001a094c129000d063e0c78006877b0244b1b43b98122472a1dbc09124dd0ed6048939c83bb02440ee43ad8122519a12cc259000d0e9e04895be874b1e4c00341198122046203ec07d000d0e8e0488685000d0e4e31680068723024422f438781220f2a1c1c0910ca10e061dc800684f309e4003427f800e024413f437d800e0244427437b81224b421bbc09124d50dce04897f086e30244b92436d81224e221b4c09127190d9e04892c886c302449d1435f81224a5a1aad1d3000d0d460489076869b024491e434ba462001a1a4c09126410d1e0488d7c868b02445c343439746001a19ec09112050cee04890e0866f0244a14432d81222502195c0912cc50ca6ad8800686475134003431981225e92189c09125650c2e0488ffc860f02444c942f98122252a17bc09106850bd6048891685db39dc00342e78122270a172c09112e10b8e8a28006803f024400f42e181225f2a16dd7ad000d0b3eb9b8006859b0244b7542c181225b8215ec0912da90aeea5d8006857359f400342b1ac16001a157c09124290aa60488a30853b024491d42939362001a148c82d000d0a3e04894f28517024499a428181221cfa13dd1c7000d09ce04891b284df1f5c003425ba28e001a12ac711000d094e3848006849f1c0c00342498ea6001a122c6ff000d08fe37e8006847b1be400342398dc6001a11bc6e1000d089636f8006843f150c003421d8122302a108c091180908360488a5e83e302441d141e5812230620f0c09105d9075e04881d683b702440ed41df8122) (ReplayFast.packedGroup 6 0x5964030861908a501860078055032a01643928041068a014cb2c822f072a004c17b872300c20a3c1b492bf00de077405483050eba0862054c0590e4a086c07190871c8e437480a95c1055a09043b5406f8e463e9a030c00f00aa065402c872300c207747d34061801e001402a819500b21c94020834500a65964009821f2e56447405e845280a701640f8828104624a9cb2b4041801e01540ca805905ee1c94002821f036206dcb95876505fe44740a74013801e01540ca80590e4a004c1dc82e106e609cc26b8053037606dca588191147227ec077804080a7065402c800503e20a04118862080270154007819500b20bdc3928395072e50d41578345269a172400782fb000a065402c8725043e08e4029911d2e56004c0684055801e0014054878b241201540f8872300c2031c35d80b900de1eaa05cc0a9001e02e41a4832700aa0bdc392878b241207c4268836d096e02fc17480db03221f7c068c0ef02b5031e2e482b88173003c05480550e4a1e2c90481f1018e5962054c00f0152016439c8725045202e405e80c72cae596495383b70241031e0dd8344817b0c840e840b9815201643918739001e09f430c915726d502a600780a904fa18341e640a98152001428585468153003c1e6860d04fa028600283cd0c1a018401a8239038a047c0d3808f8196441a02ac4d10f1648240f981f0807708e419a833305920c62007c0050236087c02a808f001e561ca0b8e64801f01542cf808f0472046c002821f000604dc29280a9089a112c01a800f1a3e3ed47c38fb7007617741ed90f5014239940b5819f2e52381424192f70f02482c4099001283e0ffa007c005023604dc10f823900aa023c054844d006a112c2cf81351e3a3c6c0508e6502d6067cb94800f1bdd02a68fd81350ff1023e11c83a700aa096408d81db000a087c2cf823328a600ac01782fd066601e41b983d30855015602a83a724ba06bc015833d2b0e1054119952080ab44ac0a88239082a02a409780ad03760d3402a827d2a4202f40e2818c80ab02a409780b9011e046c002821f225605440af8059089a08e409b944904ee08cc01783d300aa2ff4a0d40bd847206f4a908331008e51c2054c11b000a087c895815102be016411c841501f603f40788079031a03940548cc9057e0b6a054d12b02a21054078818d01ca02a401280bd017e561c04780d1025a07ec19380c705ce161406a40e5805608cc1b381fa811f0544025808f24c6499c18180e482bf1c94513929282a3046c002821f01e9046e08d86490f91046e00285470f16482411c811b0c920d0c2cf805903e21c8c17d822d0669051e05b8414826f01dc002821f02bd04868ab810381920102080c9b702b2051424640e380ca105205bd43711ce2104120844e811b02ac04680ab000a087cbf9841f03b6020c0e4408d800a076c10f84131142107c1e681c90692548418340738c920a4a026c547000b01cc17180e3009a001405b837b0892085420a808d01f24034289850f1cb21ff480940f993c21f02071c00502f9033e0a88414809b01340e3825a809b0134039408d800a08540be876f076a3fea026c00504720404391804d2d122cd40468417019e038c28340cf897e08e4080872310ea033c18f80e38d7610e2067c0030456001410a8239024218a4080872302fa059c389942d0872514c35e83312a420dbcb0d83a8811b08e4080872305c607fa026c00502fa00d4026808d019e0f5c84240cf85c6023c081408d8b5202da026c005047204840be804d05f60a7c04680f9046a0bec11c812101f20cd408087250cba44ac1ae408d85f602f411c81010e4a1c8c17181bf04660cc4262866306fe012c0ee82de809b02f411c81010e4600140be808d03de0eec22d804c811b0b8c1dc823902021c8c090800501f212f44f2814904250016039808d000a12dc2608450800b08e4080808d00e607843918005099a5a22066c593042d00160718583011a0d7c05b80cf000a04dc026826108b6422406684c4826f0234039841703c208e40808723019e0b8ca16843904ba0ee40a440e3811a0d7c03981e101c621d425f813681c7023405582e305420ee40a380e321b5051e03982a105c602341dc80ab028e13340719642828f02341af80ab009a038c0a342a184720404046835f0e46033c0a48663053f116c233804c811b02341a680cf053e0a2c15f80ff865e0b6c097408d84720484039829f0892033c002808d05ba41f2046c0cf000a02dc03981e10472048414f844905420aa4046850f192603fc20a408da17e436c85a908507b6415c04642a180e6078417182f505410aa606782e32e950a8611c807303c204043928723019e0b8c976893513ca0aca14fc23900e60784080872305c6052c0ffc591084d07eeac39520837b2864a9040cf837a033c1a6835f1ff1033e0fd823902021c9439180ce83f708e40fd8120837b08e40808121016e1c8c39281bd03f7514c0e3c19500e506f6a3682a1053e0d341af929d28a200d40ca83ec8343457444f85c11771059e1bd81a103c20b8c65881a105c618a405b8415177e32b464c820f0a4e320c00a816708f206f407541a1816e0f641718c9881ff001407f81a082cf0b8c20a80350676134457181e1258a071c0b3800506f611240d08cb101ff17d4a8d40cd89a2078419d82e3288e)))) (q (q (ReplayFast.packedGroup 6 0xebc4028b41112e31e2003c035008e00d4006802b006e37b48958007008204f420a4047882a003401580371bda44ac00385a10083001418b82b12b0e498a01ac005006a0c5c01b81db001a37b201ac005005600d40208279001a00dc0354041800a00ac11c82ff049a0ce201ac26f005e00ac11c86bb0d7a0ce49b4804d0cb60f22017c02b04720bec1cc838104de0ce432e80e6801b003408e8323006e00bc12483930082105401a8b1517722ecc40e81ca806b01040068003006e105407c81050c4a2014023832b2cea073c01a83ae808f456c7958bef0d3e04a2020c00d00820472017c00d2bfa00ac01b8249003a004c1a484d1056e5c6c35c401d806e0a44124823900fa536a006c037087e00140178037049208e400e804709d6014c1768055267e003445082ab0429003601b802b0492003400a837101a5015601b82910576005c0a5405388520e940a54047806e141a017c0370056092411c95230742397c283402b800a00dc148824904720c54167826f1182181c0b7804700565c0405a801d001a029c954801509ad00ae0028239006e0a4418a826f118205bc1588053064633540fe81f9005e00ac02a83d307860efc334872b0579015601b850c80a7001401b8291062a09bc46080c50a1a001418a831b047200dc148826f118205bc15887d903b6066406281fd03f2078c017802b07a600641e186690cee05f41c18a251cde39e473d8e5d1cfe03b41a082a70f510136002824904720c5ca91801c800f0da40038367031900de0268215000a04ac20a8077009a05f401b8453008e2592026c0410106014c0208249009a0a341b0808a809b001403b821f023a076c026841480a7001403b8041006e105409581db08a6011c0418998808f001418a949b04dd010612482aa806f001403b821f082a04ac1d18447008e010408e805306d600dc3ad8964806f001408e8323062a00dc15880f719aa5caa029c0052e02011c095888112ca3b741a54041800a011c03b83a30492010418a8037059e0ac435d8053064633540c680db0be6135c898848f0f9e19a2029c077043e10540418005008e0e8c026c12b08163a22023c0070515010600283a30256087c20a94e70082020c002812b082a25941d1804d059e011c16c8214808f08e406d804709ae0d54161404d800a0c5c093404184721aec35f839b044e049a01dc691097e0aea00ec249003900de0028315053209ba01ac09d00622d74124822505e62aec5a080cb043e09ec00a8291019e0ddc07c8b350c520e7407540318d2a0d42016c09d1649006600c840b04ca047420a82d503b605f40418e7a8053026c0f34019882a102c0e58209061a1fac41f821d03ce52b41064013800a052c0958400801f00140a5812b08a500160168029001e0a4c00c8195000a087c01880351cca004cb9440318052003c1498019032a063c1cf83a1025e039420a402d8052003c1498019032a063c1cf83a1051e4afa014c00f052600640ca8005031e0e641b7821f0456000c2928029005a073c1d58805006220ec43887170d422f6cb368b6c8063003c0028019043e03d412482ab166900b60e580050032087c10e81e7001e0a4c0ca818f0732000ca9580328053003c1498019032a00140c7844d092600a414d839f074201740be807e8053003c1498019000a11340ca821f0d760fac00983d3010d007602b82b08033003c1498239003a00640c782b1050609ba00ec04d00d200a403680b12a9e036420f807a8033003c039800f009a00741e683a10526006435f80b5052e10a415d401d809a003c149832900fa13ac00cc00f009a0e8400c8293047203cc016801d00fa020434993af011900b60078019031600c4016849b09a100b600c800f0732013414983cd006e455c0a980a101250066026800f004a006401684ed088a00d497f850a806b003c1498ba70b3d004e015823903465f74142400f800a01dc10f80f500ee003c0ca8013225600d40718f24806b030c0718eb88027003c0ca80590e4a001410f8013008200d40d78344806b0014009821f001e065402c804103ea00d401d823905ee1c8c144833303aa3fb420c94712d262ccc9b540418e4a08e4b95815f05fe0cca01dc195000a08e42238fed06660c2c8958060806b004c0078239000a00d425b80530082015410f819500b205e439185c90d1600ec14283710ece135cb95822701b60a24613980304063c9478c811300ca0c4a01dc005006a014c02a800f096e004c26785bf032a0164391844702f2087c02082c1098e08e4292868b00de5cac185803b05ca4c14207838d28e202143ae8497276a116ca8893bd02262d22037c00f006a014c02a819500b21c8c26783850d1605e416084b7002608e407081b5133605548908333071a51c4a3093b501dd01560078013008212dc11c84d909a248241b685c901b619d4142819107a20f1c24b405380a6003a01ac00f006a014e392836b00b205f410a835a806b004c11c805306620bf416d89e502920cbc02a82c1006a003c002925d044e0d34030854704ae4ebca908031153e441a030c005043e06540af805880a7014c0074055801e004c02a81b5065e014e303805280ab003c009823900aa17f430383c480ab004c07f800f00a718642298738808308e41284013801e01540ca80590e4a004c020834500a6) (q (ReplayFast.packedGroup 6 0x15c00e800923ba56b41e5804708ae002a02ac71300560154337805880ab317c004869500a9016600e806c80ab1c9400e872f17aa073c298858b05f60eca015c0770056015420a80f9042a05f402c805700c204fc0a0805d166a00540318e8f1f0a04740c3808a80c700ac02e8b35002a0cac38e872f00c202bc20a80f905aa018c10540618cda01760158055082a03e410a817d00b218a409f81410272017477d8e8f24b63e1202ec0f906ee4fc443687ed061a30240e540598056015401686290bd219ec20a817d042a03e480283771fce0164a29805d0cda1cac780810727e20194099886d1d2e1fb48fa8e1512b101667f3805928a6017480b86670e36041c1d3806080e30494526402b80aa19ec015867700ae01c45b6803317ca01e4833807280f32db4010810b0c4a215cb584071882a01e403881e50d2a3232038c0cb00aa00b4314867d0db2170410792290fd21f8c3f2880110d2445cab788050bc601c492097db07be0dd411d81c3012e467c2fd920b0a2a101a03cc1cb0d2a2e92038c4dd05e60e74283821d2a56079a015c19b0cee00b45a8939f072a0d8c12e8071005607dc89d829d1bd901ce5ed8f2f14a501c633b825d05d501ae65f813b0445015620a80550c5e01c202ac05500d631e45d98003039e14e403781830e625022038c41500d61c4c02a80030f7619ec0388b151732073c29c8a15223e0dbc1ba8ad716d901c620a806b0e26015400187bb0e5e083c44f866d015e018e0e787e700c601bc5a0820717b62d441b7830080df073c29c80951ded018e398858b234a31ac169880480ab01ac33d806f00ee08e410f82530e46105436c872f03360154038862f191a3ba4541869500c62fba038c05503b6020c038821f00e63f742988c8c80ab087c00a805480e7005410f8415041e08e412987250e461c4c0e784c90fce31445ea853104ba5a147ee829d227501be035871300ee105400a821f166a01bc5d98b5300721b2cb2a406f882a03e410a8b350bd218bc0d0902b0a620bba036c50d0a0e041405a85731e5501ae20a80cb0e5e19ec11c81cb00d6094c391806d002a079c0f2858b0a6218bc107910b20560e2c12b406d8472094c39285e9043a000c088823903ce0d1ca95836f076200ca035c525043e079c10e80032a2654ac086806b107200cc106836f231e07aa035c84727da04c49f4406983b21cca002c17b000901962ca800480c306e4002405d8636001202cc3150009015e127800480930914002403f847e001201bc23d000900b6095800480570c5c002401d807e0012005c58500910026002801d025600240058507029613ac0164009801200740ca971a80130014004801d0256002c0a5860d20a200ac20a823b212100ae002801d0256002c0a5860d02fa44fc1d6835f26f60422004c01d032a00240154035824a28b2004c005003a04ac0ca800b029618148ab8008805b00740ca828f083d002e00e819500161342015c3f718b20fd463c400b803a065400595d6803b001411b81c10056149401f801d07460abc172830b03b606b401a81f30b920aac12f86752c960ef420781a506da085448784470246173424b8079058e116c26e802c806b0dc400ec01d006100b631885870b0a05745a5401d800a0e9c02c943f042a19fc0ed801d00b20d9439587cf0c323e9a00ec005005600fc0458005046e0074016831102d200c62298012805b172c003802b051e08dc31191dd08320f9c1f285470a16015c06c401d803a001402c8215074e50fc33f401d800a0c4418a8059074e076c11b8035003a0d5c1ac805d02b21724101815704fe0f4a00ec005062200ac1478237005a087c00e402d80b219b40e080030456018401b8061005a0be443c81ca805b001cb5b802d072200c420a4037843a00dcb5b4061800e019201ac22f005601640ed85250382018408c81170a8e00141158003020a19b4003845307aa137401a80658e26050a01ac871115e201401a4061846e17240cf405d830a0e1c1664059800a00ac04881da80af030c064405182fe0142029d31d04ba58b495f404d848e4272015c02b046e094c392872328da076c1d3805300ae013419b8089292e1d6c0c981ad286901360268057846e0db4134828f07c600141b6805306d209a41ea816480a7076c015805306da525c02ac2a30a0d014e015823704a61c94391946d03b6476400a8bd3054601e2026c37108b1011e21780c3063901060a28e4d02b500de10e809d168100ae0158076806b08745a0809d075d00ae22a823704a60a3c0ed82f7074e11641b880df258606cc4cd823700561afc72f89b70f3a592a017c5310a7231aa015c005042a05f41ee401d83a6004a006cc83000f00ac00393b3000a00dc0038291047201f43028169061e09ba003c00d006e14340038369005600dc00e8415005e07a400182910c523f9c6ad82050f5a06845d9402f806a001c20a8369005600dc12481a7005e08547f3402f800e070400e84150a722d045ca821d197e2e5a00ec415006a001c0e0836906fa037c00e8355005e0104088800318f2083cb68809e808300d400381c106d20df406f801d06aa000c006802b006e0a4431486ab040a010429c8c792da203ac63f40419d5a08ec74f401d801a00ac01b80410222105435591cf003a052a020c037052218a410e8415022a) (ReplayFast.packedGroup 6 0xc343f18c990db205d400c401f801a1d3c20a401d841e09aa00bc0130c5e083c31285c1002e49fc1f983fd298a0c343f5883f2a2613f42718c99003322d4437802b0e6617dc2fc84ab04420b5c203401790d621b441f87ed2c9d004e31785c1018210ca006c4151766005c006817d042a072c1058009005a03e429c9004801b0004009800900ae007433d802b1772007c00c8b6d001a069c3ee400d800219e45cc800900ae072c7d3936b034e092c22d83c7001a291200fc00117320024016805700562ee41c980c103961c4c31487ad171a15f433b801900b62db200ec0130012015c016801d072600045cc80c100022e641338ba4803b004c00e8b6d03962ee436c81cf26b90076004805704e9006633d802b11c22ee200bc001173100560ca8008801b138425040098002003438980150012044410e8003082a005c5a0805f18f1005e000800908160054088821d039e00340828c79000210540018713043a1b2c10787e717b60bec00b92ab06de26dc0ac81450b0e05da00bc00106d65b449fb8369074e0a3c029400d8002005400481110019005600080090816072c0038015002e00641b781cf00362efc131801480370bec080401980020dbc5d481e717260dd40e78b6700820bec4db4017800207a200ac0010012001c0018bbf173214e45d2884702624fb2009c007177d00260008009000e2efc5cc81cb039e3e7c5d2400f85f605648c881ea80130004004821d082a079410780288017000400c80348013002400580010006073c00480070a72468c0c19067100a5c148d282d106de0b9c17d8159082a04740ed8e88801700040e78f29000600bc00587e510960c241788c6b17b6081c9f681612ebd002e000800310ae16dc2c58c6a801300040038c830012001c64c80010006051a004c00701b90016103800180aa00540058001001e09ec00480050042005cb0781ed2cfe006c0188271003a007c21e8007269a004c06c401f8002002c007827b00364824018401d8002005400b801b006202ec21e81cc8037005c005800f04f600542099157083e4bf406c80bb0879005e0058001001e09ec00a80170e8600240234017802a002c000800f04f6104c004801725ea011a00bc00b001e09ec00a8001082600c48ab803b25fa032401b401580420bec007823700420d94160800501d1003e0108015001e012400b82fb04d9005e0008031002a0084005816d0012000402340158002087c00581aa80271344052828707060d3c95d805080130084005800903b6003c10f828f02da1094009400f8a0e0016000802100161adc35f8253043e001400481db04da05b401840058016000435b8253043e00140268005016a000435b80070096002c129821f09da1afc018915703a609540814005816a000435b80070096002c1298505043e00841b281f302da0cb443297af019a0072000c02d0a1a0014000800b04f600b40108507001e05341b2811728ee01944bf801506c245e410a81ed263900564bf84810041003e016850709da49dc00780c5005a052c0008005002a002c13d833b15c608cc069400f805a141c27580050002002c13d842706be003c9be804301a5003e062801b005a141c275800b000209ec2138005002e005405a8b3309da1aec0108027001e0d4c335400f86ca02ac0588827297d0016000800b04f600b428384eb000a003c1478426800b000400a83708003000400f800501be004a002c02d0002007c05380070c520084005802325064cb401e80130a0e05b41a484ed24ee001426880a5076a058c083858507823f6a000c02d0a1a0004010802d2ae20bec01f81d306be002430688a101a5000601082fb007e0a54005802303e604140478000803f0084005801f02da004a00fc0130046031400f803912fe0114268867517a1008e016850c803f0084003802d004a028c056801f025e22340eb8dec8043001c03b821f0a0e008c02a810500ee0054005827b016a1c5402c80210ade013c5b6805d0d8e21c445a8bbf177200ac034405d976e077c34a8ba0804315bcaf5871500423caa02cc00b0cda05c202ac077043e1432011c077043e143402a80c5082601dc10f800b04f6141c0078427008602ec1dc802280ab002c11c8077043e094c00a827b11ae2b8c3b386bf0a1a31340f88339018a08ca026c0d7008f020c1384037816a455c01b80d8807b02d401cc02d0a0d00de25f915700e900760c08e6c8017002c00a80768017015c124801d0072002c01b82d1069a0d7ca2185a3008e01542c980590a62116401e4047849200746318bbf195a037423c85790d96073c2988d252d6d00de01c800b006d00e612481e7174a00e464c4037806e0154124801d008e06a40594047806e015420a801d0b2614c4026804680b300740c44055803a10fa01bc41500ae092401b801d009602d4217825724ce0b143be8243020d002e124828f0015011e02b801d0a62162c88540398e5e011c02a8c8d0db63ba401c8733039e14c49f54055808e19ec0158ca9191a015434a8b3511c22fba02ac6cb0e5e1c4c77480392e7d011e20a86cb006e0074389820f008e0164015805501620a3c03081cf0a622e747c8856f00b9018602b80370e4622fcb71405d9432561c0b940598e26105410780470db6073c8948531116e18dc0874047803a3144337806c8017))) (q (ReplayFast.packedGroup 4 0x42005c00117b1002600681e50016105400780090002005c107821d0c5206540608533041a07cc01987c305560caa007c0050339002e00081e5043a0034108841502220a92002c00503ca00040068415000a001c001800b001e31e405b8c90801f004c29c8001022200ac0018183116a50e41b78375001e2fba005c001000e002c006800504022a148338a7a8027000463c400b800205ac004802d024a001429c838e800b00040068013043a006438986d90056001420a862f041e578c00f8a81003a227c1ce82f100160084623401f8002004c10e80190056003436c8415041e578c31780050bd2007c092807114ca08e41b180650cde065c230401f8002004c10e80190056003436c8415041e578c002801f0cde2f3c5a88067263a0dbc1688378803f003420a820f0c5e007a010c66f005603ac23085730649001620a8017002600840d380048043005c0008013043a0064015800d0db2083caf18713003a07cc005401d800218bc10e806b1639006600b8013001a001420a801d003207cc003800116864b945ef401d801a004c00e8414803f000400180ea803b0004107862f00065b440754019802e0aaa009c00d0222004a00bc0570011004e0068415003a18bc10786250b821b2c0038013002e14ac00f809924fe1c641f983fd09ee) (q (ReplayFast.packedGroup 1 0x1400180011926001c2c5800d00de0022003c5310002004400781cf0d2a4fb4005836f0035000e00280071961000600080028023000410e400f8002) (ReplayFast.packedGroup 0 0x77002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38840 : (runProg 6 (evenMask 217) (s38840,get4 s38840 0) p38840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h48 h56 h64 h68 h76 h84 h90 h91 h98 h107 h110 h112 h114 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38840 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7516,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z4702,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R (R Z5595 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2643,Z6932,Z2643,Z2643⟩⟩,⟨⟨Z289,Z3825,(R Z7692 u28 28),Z289⟩,⟨Z1105,Z5034,Z1105,Z1105⟩,⟨Z1936,(R (R Z5786 u56 56) u120 120),Z1936,Z1936⟩,⟨(R (R Z2849 u53 53) u56 56),Z7075,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4147 u84 84),Z7835,(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5186 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2161,Z6175,Z2161,Z2161⟩,⟨Z3114,Z7211,Z3114,Z3114⟩⟩,⟨⟨Z683,(R (R Z4411 u56 56) u120 120),Z683,Z683⟩,⟨(R Z1578 u27 27),(R (R Z5354 u90 90) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u62 Z2368 62),Z6526,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,Z7398,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,Z7555,(R u65 Z25 65)⟩,⟨Z921,(R Z4919 u84 84),Z921,Z921⟩,⟨Z1814,Z5652,Z1814,Z1814⟩,⟨Z2662,Z6969,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3868,Z7730,(R u7 (R Z317 u3 3) 7)⟩,⟨Z1127,(R (R Z5074 u84 84) u90 90),Z1127,Z1127⟩,⟨(R u7 Z1986 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z7104,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4199,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1378 91),Z5227,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2210,Z6329,Z2210,Z2210⟩,⟨(R u126 Z3200 126),(R Z7253 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4458 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1598 91),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2451 u112 112),(R Z6610 u98 98),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3439,Z7420,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R Z7590 u28 28),(R u1 Z42 1)⟩,⟨(R u4 Z982 4),(R Z4944 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R (R Z5706 u56 56) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2691 u56 56),(R Z6995 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z334,(R Z3911 u90 90),(R Z7752 u28 28),Z334⟩,⟨(R u71 Z1165 71),(R Z5107 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z6043,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7153,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4274 u90 90),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1461,(R (R Z5274 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u48 (R u12 Z2261 12) 48),Z6394,(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,⟨Z3247,Z7300,Z3247,Z3247⟩⟩,⟨⟨Z758,(R (R Z4543 u56 56) u120 120),Z758,Z758⟩,⟨Z1644,(R Z5417 u90 90),Z1644,Z1644⟩,⟨(R u57 Z2509 57),Z6702,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7451 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3774,Z7628,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1067 117),Z4990,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1895 u53 53),(R (R Z5750 u56 56) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2764 117),Z7041,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4086 u107 107),(R Z7799 u98 98),(R u71 Z370 71)⟩,⟨Z1210,(R Z5146 u84 84),Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z6110,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),Z7188,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z646,Z4370,Z646,Z646⟩,⟨(R u126 Z1530 126),(R Z5327 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,Z6446,Z2336,Z2336⟩,⟨Z3320,Z7348,Z3320,Z3320⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4610 u56 56) u107 107) u120 120),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u1 Z1672 1),(R Z5551 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2582,Z6898,Z2582,Z2582⟩,⟨Z3550,Z7490,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3618,Z7520,(R u1 Z13 1)⟩,⟨Z875,(R (R Z4724 u56 56) u120 120),Z875,Z875⟩,⟨Z1773,Z5609,Z1773,Z1773⟩,⟨Z2647,Z6940,Z2647,Z2647⟩⟩,⟨⟨Z293,Z3839,(R Z7696 u28 28),Z293⟩,⟨Z1109,Z5056,Z1109,Z1109⟩,⟨Z1953,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1953,Z1953⟩,⟨(R u117 Z2863 117),Z7080,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z450,(R (R Z4155 u84 84) u107 107),Z7846,Z450⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5194 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2186 u98 98),(R Z6194 u28 28),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3118,Z7223,Z3118,Z3118⟩⟩,⟨⟨Z692,Z4419,Z692,Z692⟩,⟨Z1582,(R Z5365 u90 90),Z1582,Z1582⟩,⟨(R u48 Z2406 48),(R Z6546 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3384,(R Z7403 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,Z7561,(R u65 Z30 65)⟩,⟨(R (R Z942 u3 3) u27 27),Z4924,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1818,(R (R Z5669 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2666,Z6975,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z321 71),Z3876,(R Z7738 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z7118 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4223,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u91 Z1385 91),(R (R Z5244 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2245,Z6343,Z2245,Z2245⟩,⟨(R u126 Z3206 126),(R Z7267 u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4466,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5389 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2459 48),Z6634,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3446,(R Z7434 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R Z7594 u28 28),(R u65 Z69 65)⟩,⟨(R Z992 u28 28),(R Z4951 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1850,Z5715,Z1850,Z1850⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7003,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4055,(R Z7756 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5116 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2041 48),Z6055,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7159,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z615,(R (R Z4279 u90 90) u107 107),Z615,Z615⟩,⟨(R Z1471 u30 30),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6406,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨(R Z3258 u125 125),Z7309,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u48 (R u12 Z771 12) 48),(R Z4555 u107 107),(R u48 (R u12 Z771 12) 48),(R u48 (R u12 Z771 12) 48)⟩,⟨Z1651,(R (R Z5518 u56 56) u120 120),Z1651,Z1651⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6886,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3519,(R Z7466 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3780,Z7638,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z5009 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1902,(R (R Z5755 u107 107) u114 114),Z1902,Z1902⟩,⟨(R (R u117 Z2770 117) u125 125),Z7049,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4111 u56 56) u120 120),(R Z7808 u98 98),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z6126,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7193,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z651,Z4379,Z651,Z651⟩,⟨(R u126 Z1542 126),(R Z5332 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6466,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3327,(R Z7357 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z821 1),(R Z4619 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1701 65),(R Z5560 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6903,Z2613,Z2613⟩,⟨Z3568,Z7498,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R Z7527 u28 28),(R u1 Z17 1)⟩,⟨Z882,(R Z4904 u84 84),Z882,Z882⟩,⟨(R Z1789 u3 3),(R Z5623 u107 107),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2652,(R Z6949 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z297,Z3858,(R Z7708 u98 98),Z297⟩,⟨Z1115,(R Z5062 u84 84),Z1115,Z1115⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z5806 u107 107) u114 114),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2868,(R Z7085 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1369 91),(R (R Z5199 u90 90) u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2196,Z6218,Z2196,Z2196⟩,⟨Z3123,(R Z7238 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R Z702 u110 110),Z4431,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1588,(R Z5372 u90 90),Z1588,Z1588⟩,⟨Z2412,(R Z6562 u28 28),Z2412,Z2412⟩,⟨Z3390,Z7407,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z7565,(R u65 Z34 65)⟩,⟨(R u91 Z961 91),(R Z4931 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1822 4),(R Z5679 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2674,Z6980,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z326 71),Z3880,(R (R Z7743 u28 28) u98 98),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R (R Z5867 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),(R Z7130 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4259 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1389 91),(R Z5259 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z6359,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,⟨Z3231,Z7283,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z739 71),(R Z4490 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1633,(R Z5396 u90 90),Z1633,Z1633⟩,⟨(R u48 Z2472 48),Z6650,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3452,Z7442,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3741,(R Z7608 u98 98),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1047 u53 53),(R Z4973 u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R (R Z5722 u56 56) u107 107) u120 120),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u117 Z2746 117),Z7023,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4067,(R Z7761 u28 28),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5121 u84 84) u114 114),Z1182,Z1182⟩,⟨(R (R Z2077 u112 112) u120 120),Z6066,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3018,Z7166,Z3018,Z3018⟩⟩,⟨⟨Z625,(R Z4294 u90 90),Z625,Z625⟩,⟨Z1485,Z5291,Z1485,Z1485⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,⟨(R Z3263 u125 125),Z7326,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u48 Z778 48),(R (R Z4578 u56 56) u120 120),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1655,Z5534,Z1655,Z1655⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6890,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3528,Z7472,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z267,Z3789,(R Z7647 u28 28),Z267⟩,⟨Z1089,(R Z5015 u114 114),Z1089,Z1089⟩,⟨(R u117 Z1914 117),Z5763,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2790 62),Z7056,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4123 u84 84),(R Z7813 u98 98),(R u65 Z415 65)⟩,⟨Z1235,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6146,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7199,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z657,Z4384,Z657,Z657⟩,⟨Z1555,(R Z5339 u90 90),Z1555,Z1555⟩,⟨(R u62 Z2354 62),(R Z6494 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,(R Z7375 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),Z4646,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,(R Z5575 u114 114),Z1717,Z1717⟩,⟨Z2625,Z6911,Z2625,Z2625⟩,⟨Z3591,Z7505,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7541 u98 98),(R u65 Z21 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4913 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1794,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1794,Z1794⟩,⟨Z2658,Z6959,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z3862,Z7716,(R u7 Z305 7)⟩,⟨Z1123,(R (R Z5067 u84 84) u114 114),Z1123,Z1123⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R (R Z5815 u56 56) u107 107) u120 120),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u57 Z2939 57),Z7096,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4186 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1374 91),(R Z5207 u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2206,Z6298,Z2206,Z2206⟩,⟨(R u62 Z3181 62),(R Z7248 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4436 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1592 91),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2443,Z6582,Z2443,Z2443⟩,⟨Z3428,(R Z7413 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3707,Z7584,(R u4 (R u1 Z38 1) 4)⟩,⟨Z974,(R Z4940 u90 90),Z974,Z974⟩,⟨(R u4 Z1828 4),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2681,Z6986,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z330 71),Z3885,(R Z7748 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z5102 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z6030,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R Z7135 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4264 u90 90),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u91 Z1393 91),Z5267,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u48 (R u12 Z2255 12) 48),Z6374,(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩,⟨(R Z3235 u64 64),Z7290,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4515,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1639,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1639,Z1639⟩,⟨(R (R u48 Z2478 48) u64 64),Z6686,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3498,(R Z7447 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3760,Z7616,(R u12 (R u4 Z161 4) 12)⟩,⟨Z1054,Z4981,Z1054,Z1054⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R (R Z5740 u56 56) u114 114) u120 120),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u117 Z2755 117),Z7032,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4079,(R Z7766 u28 28),(R u71 Z363 71)⟩,⟨Z1203,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1203,Z1203⟩,⟨(R (R Z2081 u112 112) u120 120),Z6098,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3029 57),Z7173,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z632,(R Z4306 u90 90),Z632,Z632⟩,⟨(R Z1496 u125 125),(R (R Z5304 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2319,Z6434,Z2319,Z2319⟩,⟨(R (R Z3315 u112 112) u120 120),Z7336,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4587,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1659,Z5546,Z1659,Z1659⟩,⟨Z2573,Z6894,Z2573,Z2573⟩,⟨Z3534,Z7481,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z284,Z3821,Z7682,Z284⟩,⟨(R Z1098 u30 30),Z5020,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1927,(R (R (R Z5776 u56 56) u114 114) u120 120),Z1927,Z1927⟩,⟨(R u126 Z2818 126),Z7070,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4134 u84 84),Z7825,(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z6162,Z2151,Z2151⟩,⟨Z3104,Z7203,Z3104,Z3104⟩⟩,⟨⟨(R Z677 u30 30),Z4391,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1563,(R (R Z5346 u90 90) u114 114),Z1563,Z1563⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6514,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3357,Z7386,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R (R Z5585 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2635,Z6926,Z2635,Z2635⟩,⟨Z3608,Z7510,Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,Z7517,(R u1 Z6 1)⟩,⟨Z859,Z4706,Z859,Z859⟩,⟨Z1736,Z5598,Z1736,Z1736⟩,⟨Z2644,Z6934,Z2644,Z2644⟩⟩,⟨⟨Z290,Z3830,(R Z7693 u28 28),Z290⟩,⟨Z1106,(R (R (R Z5044 u56 56) u114 114) u120 120),Z1106,Z1106⟩,⟨Z1937,(R (R Z5787 u56 56) u120 120),Z1937,Z1937⟩,⟨(R Z2850 u56 56),Z7077,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z436,(R Z4150 u84 84),Z7838,Z436⟩,⟨(R u121 Z1280 121),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2162,Z6178,Z2162,Z2162⟩,⟨Z3115,Z7212,Z3115,Z3115⟩⟩,⟨⟨Z686,Z4414,Z686,Z686⟩,⟨(R Z1579 u27 27),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2401,Z6530,Z2401,Z2401⟩,⟨Z3378,Z7399,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,Z7557,(R u65 Z26 65)⟩,⟨(R (R Z938 u3 3) u27 27),(R Z4920 u84 84),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R Z1815 u107 107),Z5653,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2663,Z6970,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z318 71),Z3873,(R Z7735 u28 28),(R u71 Z318 71)⟩,⟨Z1128,(R (R Z5075 u84 84) u90 90),Z1128,Z1128⟩,⟨(R u7 Z1987 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),Z7107,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4211,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1379 91),(R Z5229 u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2212,Z6334,Z2212,Z2212⟩,⟨(R u126 Z3201 126),(R Z7254 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4459 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1603,(R (R Z5385 u90 90) u107 107),Z1603,Z1603⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6614 u98 98),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3441,Z7421,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7591 u28 28),(R u1 Z44 1)⟩,⟨Z983,(R (R Z4946 u90 90) u114 114),Z983,Z983⟩,⟨(R u4 Z1837 4),Z5709,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,(R Z6996 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3919,(R Z7753 u28 28),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5109 u84 84) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z6046,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2965,Z7154,Z2965,Z2965⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4275 u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1464,Z5276,Z1464,Z1464⟩,⟨Z2282,Z6395,Z2282,Z2282⟩,⟨Z3254,Z7301,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z764 12),Z4546,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1646,Z5510,Z1646,Z1646⟩,⟨(R u57 Z2521 57),Z6710,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,(R Z7461 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3775,Z7630,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R (R Z4999 u56 56) u120 120),Z1070,Z1070⟩,⟨(R Z1897 u53 53),(R (R Z5751 u56 56) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7042,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4087 u107 107),(R Z7801 u98 98),(R Z386 u68 68)⟩,⟨Z1222,(R (R Z5148 u84 84) u107 107),Z1222,Z1222⟩,⟨(R u57 Z2093 57),Z6111,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7189,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z647,Z4371,Z647,Z647⟩,⟨(R u126 Z1535 126),(R Z5329 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,Z6450,Z2339,Z2339⟩,⟨Z3321,(R (R Z7354 u28 28) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z811,(R (R (R Z4611 u56 56) u107 107) u120 120),Z811,Z811⟩,⟨(R u1 Z1675 1),(R (R Z5553 u107 107) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2584,Z6899,Z2584,Z2584⟩,⟨Z3563,(R Z7491 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R Z7522 u28 28),(R u1 Z14 1)⟩,⟨Z877,(R (R Z4726 u56 56) u120 120),Z877,Z877⟩,⟨Z1779,(R (R Z5614 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2648,Z6941,Z2648,Z2648⟩⟩,⟨⟨Z294,Z3840,Z7700,Z294⟩,⟨Z1112,(R (R Z5057 u84 84) u90 90),Z1112,Z1112⟩,⟨Z1954,(R Z5794 u107 107),Z1954,Z1954⟩,⟨(R u117 Z2864 117),Z7082,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4167 u84 84) u114 114),Z7849,(R u12 Z452 12)⟩,⟨(R Z1312 u28 28),(R Z5195 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6202 u98 98),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3119,Z7224,Z3119,Z3119⟩⟩,⟨⟨Z695,Z4422,Z695,Z695⟩,⟨Z1583,(R (R Z5367 u90 90) u114 114),Z1583,Z1583⟩,⟨(R u48 Z2407 48),(R Z6550 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3385,Z7404,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7562,(R u65 Z31 65)⟩,⟨(R (R Z943 u3 3) u27 27),Z4926,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1819,(R Z5672 u107 107),Z1819,Z1819⟩,⟨Z2668,Z6976,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z322 71),Z3877,(R Z7739 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),Z7123,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z4243 u56 56) u120 120),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u91 Z1386 91),Z5245,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u12 Z2246 12),Z6350,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3208 126),Z7273,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4467,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5391 u90 90) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2461 48),Z6638,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3447,Z7439,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3735,(R Z7595 u28 28),(R (R Z87 u68 68) u98 98)⟩,⟨Z1023,Z4968,Z1023,Z1023⟩,⟨Z1852,Z5716,Z1852,Z1852⟩,⟨(R (R Z2716 u84 84) u114 114),Z7016,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4058 u90 90),(R Z7758 u28 28),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1174 71),(R Z5117 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),Z6058,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7163,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z620,(R (R Z4280 u90 90) u107 107),Z620,Z620⟩,⟨(R Z1472 u30 30),(R Z5284 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6409 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R Z3259 u125 125),Z7314,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u48 Z773 48),Z4559,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1652,Z5519,Z1652,Z1652⟩,⟨(R u121 Z2547 121),Z6887,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,Z7469,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3782,Z7639,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5010,Z1082,Z1082⟩,⟨(R u117 Z1903 117),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7050,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),Z4114,(R Z7809 u98 98),(R u1 Z395 1)⟩,⟨(R Z1232 u120 120),(R Z5155 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2117 121),(R Z6130 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z7195,Z3071,Z3071⟩⟩,⟨⟨Z652,Z4380,Z652,Z652⟩,⟨(R u126 Z1546 126),(R (R Z5334 u90 90) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6482,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3328,(R Z7359 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z823 1),(R Z4627 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R (R Z5563 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6905,Z2619,Z2619⟩,⟨Z3569,Z7499,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3635,(R Z7528 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1790 u3 3),(R (R Z5629 u56 56) u120 120),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2655,Z6952,Z2655,Z2655⟩⟩,⟨⟨Z298,Z3859,Z7713,Z298⟩,⟨Z1118,(R Z5063 u84 84),Z1118,Z1118⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2869,Z7088,Z2869,Z2869⟩⟩,⟨⟨Z459,(R (R (R Z4179 u56 56) u84 84) u120 120),Z459,Z459⟩,⟨(R u91 Z1370 91),(R Z5200 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2198,Z6226,Z2198,Z2198⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7243,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z703 u110 110),Z4432,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1589,(R (R Z5373 u90 90) u107 107),Z1589,Z1589⟩,⟨Z2413,(R Z6563 u28 28),Z2413,Z2413⟩,⟨Z3424,Z7408,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z7568 u28 28),Z35⟩,⟨(R Z966 u84 84),(R (R Z4934 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1824,(R (R Z5684 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2675,Z6981,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z327 71),Z3881,(R (R Z7744 u28 28) u98 98),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z5868,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),(R Z7132 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4260 u90 90),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R u91 Z1390 91),Z5260,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u12 Z2252 12),(R Z6362 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3232 u64 64),Z7285,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4504 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1635,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z1635,Z1635⟩,⟨(R (R u48 Z2475 48) u64 64),Z6662,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3454,(R Z7444 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z3756,Z7613,(R u12 (R u4 Z155 4) 12)⟩,⟨(R Z1049 u53 53),(R (R Z4976 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z5726 u114 114),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u117 Z2748 117),Z7024,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4068,(R Z7763 u28 28),(R u7 Z343 7)⟩,⟨Z1187,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1187,Z1187⟩,⟨(R Z2078 u112 112),Z6074,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3019 57),Z7167,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z628,(R (R (R Z4302 u56 56) u90 90) u120 120),Z628,Z628⟩,⟨Z1487,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1487,Z1487⟩,⟨Z2310,(R Z6418 u98 98),Z2310,Z2310⟩,⟨(R u126 Z3291 126),Z7332,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z787,(R (R Z4579 u56 56) u120 120),Z787,Z787⟩,⟨Z1656,(R Z5536 u114 114),Z1656,Z1656⟩,⟨Z2564,(R Z6891 u28 28),Z2564,Z2564⟩,⟨Z3530,Z7474,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z268,Z3799,(R Z7649 u28 28),Z268⟩,⟨Z1092,Z5016,Z1092,Z1092⟩,⟨Z1919,(R (R Z5765 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u62 Z2792 62),Z7062,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4124 u84 84),(R Z7815 u98 98),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R Z5163 u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u107 107),Z6150,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7200,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z663,(R Z4386 u107 107),Z663,Z663⟩,⟨Z1556,(R Z5340 u90 90),Z1556,Z1556⟩,⟨(R u62 Z2356 62),Z6498,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,Z7377,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),Z4647,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,(R Z5576 u114 114),Z1720,Z1720⟩,⟨Z2629,Z6920,Z2629,Z2629⟩,⟨Z3593,Z7506,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7544 u98 98),(R u65 Z22 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4915 u84 84) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1797,(R (R Z5644 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2659,(R Z6961 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),Z3863,Z7723,(R u7 Z309 7)⟩,⟨Z1124,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1124,Z1124⟩,⟨Z1977,(R Z5816 u107 107),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4187 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1375 91),Z5224,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2207,Z6306,Z2207,Z2207⟩,⟨(R u62 Z3182 62),(R (R Z7249 u28 28) u98 98),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4438,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,(R Z5380 u90 90),Z1594,Z1594⟩,⟨(R (R Z2448 u107 107) u112 112),Z6589,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3430,Z7416,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3708,Z7586,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R Z4941 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R Z5696 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2682,Z6987,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z331 71),Z3886,(R Z7749 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z5103 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6031,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7140,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z4266 u90 90),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u91 Z1427 91),(R Z5268 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u12 Z2258 12),Z6379,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3242,Z7293,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z748 71),Z4523,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z5410 u90 90),Z1640,Z1640⟩,⟨(R (R u48 Z2479 48) u64 64),Z6694,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3500,(R Z7448 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3762,Z7623,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u117 Z1056 117),(R Z4982 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R Z5741 u114 114),Z1871,Z1871⟩,⟨(R u117 Z2757 117),Z7036,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4082,(R Z7767 u28 28),(R u71 Z364 71)⟩,⟨(R Z1205 u56 56),(R Z5138 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6102,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3030 57),Z7176,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z635,(R Z4308 u90 90),Z635,Z635⟩,⟨(R Z1497 u125 125),(R (R Z5310 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2320,Z6435,Z2320,Z2320⟩,⟨Z3317,Z7337,Z3317,Z3317⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4590 u107 107),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u1 Z1663 1),(R (R Z5548 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6895,Z2576,Z2576⟩,⟨Z3545,Z7483,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z285,Z3822,(R Z7688 u28 28),Z285⟩,⟨(R Z1101 u30 30),(R (R Z5023 u107 107) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1928,(R Z5777 u114 114),Z1928,Z1928⟩,⟨Z2825,Z7071,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R Z4138 u84 84),Z7827,(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5181 u84 84) u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2157,Z6166,Z2157,Z2157⟩,⟨Z3105,Z7204,Z3105,Z3105⟩⟩,⟨⟨(R Z678 u30 30),(R Z4399 u114 114),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1569,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1569,Z1569⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6518,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3359,Z7390,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),(R Z4690 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5586,Z1729,Z1729⟩,⟨Z2637,Z6927,Z2637,Z2637⟩,⟨Z3609,(R Z7512 u28 28),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z7518,(R u1 Z7 1)⟩,⟨Z864,(R (R Z4722 u56 56) u120 120),Z864,Z864⟩,⟨Z1765,(R (R Z5605 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2645,(R Z6936 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z291,Z3833,(R Z7694 u28 28),Z291⟩,⟨Z1107,(R Z5046 u114 114),Z1107,Z1107⟩,⟨Z1948,Z5788,Z1948,Z1948⟩,⟨(R Z2851 u53 53),Z7078,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z440,(R Z4151 u84 84),Z7843,Z440⟩,⟨Z1296,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1296,Z1296⟩,⟨Z2166,Z6182,Z2166,Z2166⟩,⟨Z3116,(R Z7217 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z689,Z4416,Z689,Z689⟩,⟨(R u91 Z1580 91),(R Z5363 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u48 Z2402 48),(R (R Z6538 u28 28) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3380,Z7400,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,Z7558,(R u65 Z28 65)⟩,⟨(R Z940 u3 3),(R Z4921 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1816 u107 107),(R (R Z5660 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2664,(R Z6972 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z319 71),Z3874,(R Z7736 u28 28),(R u71 Z319 71)⟩,⟨Z1129,(R (R Z5076 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R (R Z5836 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z7108 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,Z4215,Z493,Z493⟩,⟨(R u91 Z1381 91),(R (R Z5232 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z6335,Z2242,Z2242⟩,⟨(R u126 Z3203 126),(R Z7255 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4462,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1606,Z1606⟩,⟨(R Z2453 u107 107),(R Z6622 u98 98),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3443,(R Z7424 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7592 u28 28),(R u65 Z66 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),(R Z5711 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6998 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z3967,(R Z7754 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,Z6050,Z2024,Z2024⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7155,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z599,(R Z4276 u90 90),Z599,Z599⟩,⟨(R Z1469 u30 30),(R Z5277 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6398,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3255,Z7302,Z3255,Z3255⟩⟩,⟨⟨(R u48 (R u12 Z765 12) 48),Z4551,(R u48 (R u12 Z765 12) 48),(R u48 (R u12 Z765 12) 48)⟩,⟨Z1649,Z5511,Z1649,Z1649⟩,⟨(R u57 Z2522 57),Z6884,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3512,(R Z7464 u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3776,(R Z7633 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z5002,Z1076,Z1076⟩,⟨Z1899,Z5752,Z1899,Z1899⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7043 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z387,Z4091,(R Z7803 u98 98),Z387⟩,⟨(R Z1229 u84 84),(R Z5149 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),Z6114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),Z7191,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z649,Z4372,Z649,Z649⟩,⟨(R u126 Z1536 126),(R Z5330 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6454 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3322,(R Z7355 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z814 1),(R Z4614 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z6900,Z2585,Z2585⟩,⟨Z3564,Z7496,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7524 u28 28),(R u1 Z15 1)⟩,⟨Z878,(R (R Z4727 u56 56) u120 120),Z878,Z878⟩,⟨(R Z1787 u3 3),(R (R Z5619 u107 107) u114 114),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2649,Z6946,Z2649,Z2649⟩⟩,⟨⟨Z295,Z3841,(R Z7705 u98 98),Z295⟩,⟨Z1113,(R Z5059 u84 84),Z1113,Z1113⟩,⟨Z1960,(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),Z1960,Z1960⟩,⟨(R u117 Z2865 117),Z7083,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4170 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5197 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2188 u98 98) u110 110),Z6206,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3120,Z7227,Z3120,Z3120⟩⟩,⟨⟨(R Z700 u110 110),Z4427,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u91 Z1584 91),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u48 Z2408 48),(R Z6554 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3386,Z7405,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,Z7563,(R u65 Z32 65)⟩,⟨(R u91 Z954 91),Z4927,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1820,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1820,Z1820⟩,⟨Z2669,Z6978,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z324 71),Z3878,(R (R Z7741 u28 28) u98 98),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R (R (R Z5861 u56 56) u114 114) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z7124,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4244 u56 56) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1387 91),(R (R Z5255 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u48 Z2247 48),Z6354,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7274,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4478 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u48 Z2463 48),Z6642,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3449,Z7440,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3737,(R Z7596 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,Z4969,Z1044,Z1044⟩,⟨Z1861,(R Z5717 u107 107),Z1861,Z1861⟩,⟨(R (R Z2717 u84 84) u120 120),Z7020,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4059 u90 90),(R Z7759 u28 28),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,Z6059,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7164,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,(R Z4282 u90 90),Z621,Z621⟩,⟨Z1475,(R Z5286 u114 114),Z1475,Z1475⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6410 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨(R Z3260 u125 125),Z7320,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u48 Z774 48),(R Z4566 u114 114),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1653,(R (R Z5529 u56 56) u120 120),Z1653,Z1653⟩,⟨(R u121 Z2548 121),Z6888,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z7470,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3783,Z7641,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1083,Z5011,Z1083,Z1083⟩,⟨(R u117 Z1905 117),(R Z5759 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2772,Z7051,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z398 1),Z4118,(R Z7810 u98 98),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5156 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z6131 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3092 u64 64),Z7197,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z653,Z4382,Z653,Z653⟩,⟨(R Z1547 u90 90),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2347 u125 125),Z6486,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3333,Z7364,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4638 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),Z5564,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6906,Z2620,Z2620⟩,⟨Z3570,Z7501,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7529 u28 28),(R u65 Z19 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4908 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1791 u3 3),Z5631,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2656,Z6955,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),Z3860,Z7714,(R u7 Z302 7)⟩,⟨Z1119,(R (R Z5064 u84 84) u107 107),Z1119,Z1119⟩,⟨(R Z1974 u110 110),(R Z5810 u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2876 u120 120),Z7090,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z473,(R (R (R Z4180 u56 56) u84 84) u120 120),Z473,Z473⟩,⟨(R u91 Z1372 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2200,Z6286,Z2200,Z2200⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7244,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4434 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u91 Z1590 91),(R (R Z5376 u90 90) u114 114),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2418,(R Z6570 u98 98),Z2418,Z2418⟩,⟨Z3425,Z7409,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3694,(R Z7578 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨Z971,(R Z4938 u90 90),Z971,Z971⟩,⟨(R u4 Z1825 4),Z5686,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2676,(R Z6982 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z328 71),Z3882,(R (R Z7745 u28 28) u98 98),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5086 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R (R Z5872 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z7133 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4262 u90 90),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R u91 Z1391 91),(R (R Z5265 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u48 Z2253 48),Z6366,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3233 u64 64),Z7287,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4508,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,(R (R Z5406 u90 90) u114 114),Z1637,Z1637⟩,⟨(R u48 Z2476 48),Z6666,(R u48 Z2476 48),(R u48 Z2476 48)⟩,⟨Z3456,(R (R Z7445 u28 28) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z3758,Z7614,(R u12 (R u4 Z156 4) 12)⟩,⟨Z1051,Z4979,Z1051,Z1051⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z5729 u56 56) u120 120),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u117 Z2749 117),Z7025,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4071,(R Z7764 u28 28),(R u7 Z344 7)⟩,⟨Z1193,(R Z5125 u84 84),Z1193,Z1193⟩,⟨(R Z2079 u120 120),Z6079,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3020 57),Z7168,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,(R (R (R Z4303 u56 56) u90 90) u120 120),Z629,Z629⟩,⟨Z1490,(R Z5301 u114 114),Z1490,Z1490⟩,⟨Z2316,Z6422,Z2316,Z2316⟩,⟨(R u126 Z3294 126),(R Z7333 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z798,Z4582,Z798,Z798⟩,⟨Z1657,(R (R Z5539 u56 56) u120 120),Z1657,Z1657⟩,⟨Z2570,Z6892,Z2570,Z2570⟩,⟨Z3531,Z7479,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z269,Z3800,(R Z7663 u98 98),Z269⟩,⟨Z1095,(R (R Z5018 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1924,Z5766,Z1924,Z1924⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7063,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4126 u84 84) u90 90),Z7823,(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),(R (R Z5166 u84 84) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,Z6154,Z2136,Z2136⟩,⟨Z3102,Z7201,Z3102,Z3102⟩⟩,⟨⟨(R Z675 u30 30),(R Z4387 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1557,(R Z5341 u90 90),Z1557,Z1557⟩,⟨(R u62 Z2358 62),(R Z6502 u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3352,Z7384,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4682 u56 56) u114 114) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R (R Z5578 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2632,(R Z6922 u28 28),Z2632,Z2632⟩,⟨Z3595,Z7508,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,Z7549,(R u65 Z23 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4916 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1803,(R (R Z5650 u56 56) u120 120),Z1803,Z1803⟩,⟨Z2660,Z6964,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z315 7),Z3864,Z7727,(R u7 Z315 7)⟩,⟨Z1125,(R Z5071 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1981 7),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z7102,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4190 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1376 91),Z5225,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2208,(R Z6310 u28 28),Z2208,Z2208⟩,⟨(R u62 Z3191 62),(R Z7250 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4439,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,(R Z5381 u90 90),Z1595,Z1595⟩,⟨(R (R Z2449 u107 107) u112 112),Z6594,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3434,Z7418,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R Z7588 u28 28),(R u1 Z40 1)⟩,⟨Z977,(R Z4942 u90 90),Z977,Z977⟩,⟨(R u4 Z1833 4),(R (R Z5699 u56 56) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2686,Z6988,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z332 71),Z3899,(R Z7750 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R Z5105 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6034,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7141,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4268 u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5269,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u48 Z2259 48),Z6386,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3245,Z7295,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z749 71),Z4524,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1642,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1642,Z1642⟩,⟨(R (R u48 Z2480 48) u64 64),Z6695,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3501,(R Z7449 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z194,Z3763,Z7625,Z194⟩,⟨(R u117 Z1058 117),(R Z4985 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1893,(R Z5742 u114 114),Z1893,Z1893⟩,⟨(R u117 Z2758 117),Z7038,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4083,(R Z7768 u28 28),(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),(R (R Z5142 u84 84) u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2083,Z6106,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z7179,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z641,(R Z4310 u90 90),Z641,Z641⟩,⟨(R Z1498 u125 125),(R (R Z5311 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2332,Z6438,Z2332,Z2332⟩,⟨Z3318,Z7342,Z3318,Z3318⟩⟩,⟨⟨(R Z808 u112 112),(R (R Z4598 u107 107) u114 114),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u1 Z1666 1),Z5549,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,Z6896,Z2579,Z2579⟩,⟨Z3546,Z7484,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z287,Z3823,(R Z7690 u28 28),Z287⟩,⟨(R Z1102 u30 30),(R Z5030 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1931,(R Z5778 u114 114),Z1931,Z1931⟩,⟨Z2842,(R Z7072 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),(R Z4139 u84 84),Z7828,(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5182 u84 84) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2159,Z6173,Z2159,Z2159⟩,⟨Z3106,(R Z7205 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z679,Z4402,Z679,Z679⟩,⟨(R Z1574 u27 27),(R Z5351 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u62 Z2365 62),Z6519,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,Z7392,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z853 65),(R Z4691 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1732,Z5587,Z1732,Z1732⟩,⟨Z2640,Z6929,Z2640,Z2640⟩,⟨Z3610,Z7513,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3616,Z7519,(R u1 Z12 1)⟩,⟨Z866,(R (R Z4723 u56 56) u120 120),Z866,Z866⟩,⟨Z1767,(R Z5608 u107 107),Z1767,Z1767⟩,⟨Z2646,Z6939,Z2646,Z2646⟩⟩,⟨⟨Z292,Z3835,(R Z7695 u28 28),Z292⟩,⟨Z1108,(R (R Z5054 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1949,(R (R Z5790 u107 107) u114 114),Z1949,Z1949⟩,⟨(R u117 Z2862 117),Z7079,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4154 u84 84) u107 107),Z7844,(R u12 Z443 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5192 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2183 u98 98) u110 110),Z6190,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3117,Z7222,Z3117,Z3117⟩⟩,⟨⟨Z690,Z4418,Z690,Z690⟩,⟨Z1581,(R (R Z5364 u90 90) u107 107),Z1581,Z1581⟩,⟨(R u48 Z2404 48),(R Z6542 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3382,(R Z7401 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,Z7559,(R u65 Z29 65)⟩,⟨(R (R Z941 u3 3) u27 27),Z4923,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R Z1817 u107 107),(R Z5666 u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2665,Z6973,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R Z7737 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z5077 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5837,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z7113,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4219 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u91 Z1384 91),(R Z5241 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2243 48),Z6342,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u126 Z3204 126),(R Z7256 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4464,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R (R Z5388 u90 90) u107 107),Z1614,Z1614⟩,⟨(R u48 Z2458 48),(R Z6626 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3445,Z7427,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R Z7593 u28 28),(R u65 Z67 65)⟩,⟨(R u4 Z989 4),(R Z4950 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1849,(R (R Z5714 u56 56) u120 120),Z1849,Z1849⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6999 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z3971,(R Z7755 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5113 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7158,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4278 u90 90) u107 107),Z609,Z609⟩,⟨(R Z1470 u30 30),(R (R Z5279 u107 107) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6402,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3257,Z7308,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z770 12),(R Z4554 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1650,(R Z5515 u114 114),Z1650,Z1650⟩,⟨(R Z2530 u53 53),Z6885,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3517,(R Z7465 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3778,Z7636,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5006 u114 114),Z1077,Z1077⟩,⟨(R u117 Z1900 117),(R Z5753 u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7048,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4110 u56 56) u120 120),(R Z7806 u98 98),(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5151 u84 84) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z6118,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7192 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z650,Z4374,Z650,Z650⟩,⟨(R u126 Z1541 126),(R (R Z5331 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6462 u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3326,(R Z7356 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z817 1),(R Z4618 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5558 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2586,Z6902,Z2586,Z2586⟩,⟨Z3566,Z7497,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R Z7526 u28 28),(R u1 Z16 1)⟩,⟨Z879,Z4730,Z879,Z879⟩,⟨(R Z1788 u3 3),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2651,Z6948,Z2651,Z2651⟩⟩,⟨⟨Z296,Z3854,(R Z7707 u98 98),Z296⟩,⟨Z1114,(R Z5060 u84 84),Z1114,Z1114⟩,⟨Z1966,(R (R Z5805 u107 107) u114 114),Z1966,Z1966⟩,⟨(R u117 Z2866 117),Z7084,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4172 u84 84),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u91 Z1368 91),(R Z5198 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2194,Z6214,Z2194,Z2194⟩,⟨Z3121,(R Z7228 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R Z701 u110 110),Z4430,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u91 Z1586 91),(R Z5371 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u48 Z2411 48),(R Z6555 u28 28),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,Z7406,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,Z7564,(R u65 Z33 65)⟩,⟨(R u91 Z958 91),Z4929,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1821,(R Z5678 u107 107),Z1821,Z1821⟩,⟨Z2670,Z6979,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z325 71),Z3879,(R (R Z7742 u28 28) u98 98),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R (R Z5866 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R (R Z7129 u28 28) u98 98),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4258 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1388 91),Z5258,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u48 Z2248 48),Z6358,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,Z7275,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z736 71),Z4482,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5395 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2465 48),Z6646,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3451,Z7441,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R Z7607 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),Z4971,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1865 u98 98),(R (R Z5719 u107 107) u114 114),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7021,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4060 u90 90),(R Z7760 u28 28),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1177,(R Z5119 u84 84),Z1177,Z1177⟩,⟨Z2069,(R Z6062 u28 28),Z2069,Z2069⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7165,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z623,(R Z4283 u90 90),Z623,Z623⟩,⟨Z1481,(R (R Z5289 u56 56) u120 120),Z1481,Z1481⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6411 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R Z3261 u125 125),(R Z7322 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u48 (R u12 Z777 12) 48),(R Z4567 u114 114),(R u48 (R u12 Z777 12) 48),(R u48 (R u12 Z777 12) 48)⟩,⟨Z1654,Z5532,Z1654,Z1654⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6889,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3527,Z7471,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z247,Z3786,(R Z7646 u28 28),Z247⟩,⟨Z1088,Z5013,Z1088,Z1088⟩,⟨(R u117 Z1911 117),(R Z5762 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2789 62),Z7053,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4119,(R Z7812 u98 98),(R u1 Z404 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5159 u84 84) u107 107) u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z6134,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7198,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z654,Z4383,Z654,Z654⟩,⟨Z1553,(R Z5338 u90 90),Z1553,Z1553⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6490,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3337,(R Z7372 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4639 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1706 u98 98),(R (R (R Z5574 u56 56) u114 114) u120 120),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2623,(R Z6907 u28 28),Z2623,Z2623⟩,⟨Z3589,(R Z7502 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7535,(R u65 Z20 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4910 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1792,(R Z5638 u114 114),Z1792,Z1792⟩,⟨Z2657,Z6957,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),Z3861,Z7715,(R u7 Z304 7)⟩,⟨Z1121,(R Z5065 u84 84),Z1121,Z1121⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R (R Z5814 u56 56) u107 107) u120 120),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z2938 57),Z7091,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z484,(R Z4182 u84 84),Z484,Z484⟩,⟨(R u91 Z1373 91),(R Z5206 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2204,Z6294,Z2204,Z2204⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7245,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z705,(R Z4435 u107 107),Z705,Z705⟩,⟨(R u91 Z1591 91),(R Z5377 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2441,Z6574,Z2441,Z2441⟩,⟨Z3427,Z7412,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3696,Z7581,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z4939 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),(R Z5693 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2680,Z6985,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z329 71),Z3883,(R (R Z7746 u28 28) u98 98),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z5899,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R Z7134 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4263 u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1392 91),Z5266,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u48 Z2254 48),(R Z6370 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3234 u64 64),Z7288,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4510,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,(R (R Z5407 u90 90) u114 114),Z1638,Z1638⟩,⟨(R (R u48 Z2477 48) u64 64),Z6682,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3458,(R Z7446 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3759,Z7615,(R u12 (R u4 Z158 4) 12)⟩,⟨(R u117 Z1053 117),Z4980,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1869 u68 68),Z5730,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u117 Z2751 117),Z7026,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4074,(R Z7765 u28 28),(R u71 Z362 71)⟩,⟨Z1199,(R (R Z5132 u84 84) u114 114),Z1199,Z1199⟩,⟨(R (R Z2080 u112 112) u120 120),Z6094,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3021 57),Z7170,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z631,(R (R (R Z4304 u56 56) u90 90) u120 120),Z631,Z631⟩,⟨(R Z1495 u125 125),(R Z5302 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2318,Z6430,Z2318,Z2318⟩,⟨(R u126 Z3303 126),Z7334,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z805 u76 76),Z4586,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1658,(R Z5545 u114 114),Z1658,Z1658⟩,⟨Z2572,(R Z6893 u98 98),Z2572,Z2572⟩,⟨Z3533,Z7480,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z270,Z3818,Z7669,Z270⟩,⟨(R Z1097 u30 30),Z5019,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1925,(R Z5774 u114 114),Z1925,Z1925⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7069,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4127 u84 84) u90 90),Z7824,(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2138,Z6158,Z2138,Z2138⟩,⟨Z3103,Z7202,Z3103,Z3103⟩⟩,⟨⟨(R Z676 u30 30),(R Z4388 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1562,(R (R Z5343 u90 90) u107 107),Z1562,Z1562⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6506,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3353,Z7385,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R (R Z5584 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2634,Z6923,Z2634,Z2634⟩,⟨Z3596,Z7509,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,Z7550,(R u65 Z24 65)⟩,⟨Z917,(R (R (R Z4918 u56 56) u84 84) u120 120),Z917,Z917⟩,⟨(R Z1813 u107 107),(R (R Z5651 u56 56) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2661,Z6965,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z316 7),Z3866,Z7728,(R u7 Z316 7)⟩,⟨Z1126,(R Z5072 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1984 7),(R Z5827 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z7103,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4191 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1377 91),(R Z5226 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2209,(R Z6311 u28 28),Z2209,Z2209⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7252 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4447 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1597 91),(R (R Z5382 u90 90) u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z6602 u98 98),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3437,Z7419,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R (R Z7589 u28 28) u98 98),(R u1 Z41 1)⟩,⟨(R u4 Z980 4),(R (R Z4943 u90 90) u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R (R Z5705 u56 56) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2689 u56 56),Z6990,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3903 u84 84),(R Z7751 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R Z5106 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z6041,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z7147 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4271 u90 90),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨Z1447,(R Z5271 u114 114),Z1447,Z1447⟩,⟨(R u48 (R u12 Z2260 12) 48),Z6390,(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,⟨Z3246,Z7298,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z751 71),(R Z4531 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1643,Z1643⟩,⟨Z2507,Z6698,Z2507,Z2507⟩,⟨Z3503,(R Z7450 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3764,Z7627,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z4988 u56 56) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1894 u53 53),(R (R Z5744 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2761 117),Z7040,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4084,(R Z7798 u98 98),(R u71 Z369 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2086 57),Z6107,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),Z7182,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z644,(R Z4311 u90 90),Z644,Z644⟩,⟨(R Z1499 u125 125),Z5312,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z6442,Z2334,Z2334⟩,⟨Z3319,Z7347,Z3319,Z3319⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4599 u107 107) u114 114),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u1 Z1668 1),Z5550,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2581,Z6897,Z2581,Z2581⟩,⟨Z3547,Z7486,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z288,Z3824,(R Z7691 u28 28),Z288⟩,⟨Z1103,(R (R Z5033 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1935,(R (R Z5780 u56 56) u120 120),Z1935,Z1935⟩,⟨(R (R Z2848 u53 53) u56 56),Z7073,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4142 u84 84),Z7830,(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2160,Z6174,Z2160,Z2160⟩,⟨Z3107,Z7210,Z3107,Z3107⟩⟩,⟨⟨Z680,(R (R Z4410 u56 56) u120 120),Z680,Z680⟩,⟨(R Z1575 u27 27),(R Z5352 u90 90),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R u62 Z2367 62),Z6522,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,Z7393,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4699 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R Z5592 u114 114),Z1734,Z1734⟩,⟨Z2642,Z6931,Z2642,Z2642⟩,⟨Z3611,Z7515,Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38840 ok38840)
