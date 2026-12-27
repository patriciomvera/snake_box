import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s29867 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125353654517846) (lf 286739) (lf 286739)) (node (lf 8707655931444491223180) (lf 7379562420672666271798) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530437) (lf 138001058578458) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056413) (lf 909831583300042784) (lf 2056413) (lf 2056413))) (node (node (lf 1695919) (lf 7379562406379015110684) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 9150539929242110165056) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287405265141786) (lf 1130517868430622782) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457321) (lf 909828291610361904) (lf 3457321) (lf 3457321))) (node (node (lf 6107127827) (lf 1116987273641295912) (lf 6107127827) (lf 6107127827)) (node (lf 1613893) (lf 1008922871206690900) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 828753600296828940) (lf 15369789637) (lf 15369789637)) (lf 3391835)) (node (node (lf 1351717) (lf 1144040757645852712) (lf 1351717) (lf 1351717)) (node (lf 5033730061) (lf 9150612004428334268512) (lf 5033730061) (lf 5033730061)) (node (lf 17114718415) (lf 8781559987581718446100) (lf 17114718415) (lf 17114718415)) (lf 864776894657298443))) (node (node (node (lf 4630618117) (lf 1026943867054456843) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 9371846809433940754486) (lf 11879702695) (lf 11879702695)) (node (lf 65427317907527) (lf 134703730999328) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310388959) (lf 7969786163542802956324) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5570207763) (lf 9150485866255372320796) (lf 5570207763) (lf 5570207763)) (node (lf 1564735) (lf 1008911876761583680) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1103503968992739416) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 909834889216999492) (lf 3473717) (lf 3473717))) (node (node (lf 10478164980977407000588) (lf 105559156588584) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276696404100) (lf 9371954912317672259668) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911047) (lf 972878683977744396) (lf 16040911047) (lf 16040911047)) (lf 3424613)) (node (node (lf 56628540153895) (lf 864785692227010604) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 1144050653250650218) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7674638250666331865110) (lf 811091) (lf 811091)) (lf 116553870016523))) (node (node (node (lf 13422952580) (lf 1144050653250650123) (lf 13422952580) (lf 13422952580)) (node (lf 106114751783085) (lf 1026920777310224438) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120901719) (lf 1130512369261789222) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 7969930278730879074340) (lf 3514795) (lf 3514795))) (node (node (lf 172037) (lf 1144000075715493916) (lf 172037) (lf 172037)) (node (lf 864796144030826654) (lf 954873079279550536) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 139652943691934) (lf 7969660049559096819724) (lf 139652943691934) (lf 139652943691934)) (node (lf 3408193) (lf 1071978769453793374) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 116554004594728) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 139646433181782) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711983305) (lf 7674539170375017906196) (lf 16711983305) (lf 16711983305)) (lf 3359091)) (node (node (lf 3020251171) (lf 954857684774584364) (lf 3020251171) (lf 3020251171)) (node (lf 1712209) (lf 1130488178797658132) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 891797393312579610) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94565113888779))) (node (node (node (lf 95118293082253) (lf 7379472334386467536924) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 1116992771199942710) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866671304) (lf 1130512369932877872) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195163) (lf 7969930279830390702118) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 1035913683316555804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115624272048) (lf 8412724213885960978504) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958062288) (lf 7969687071156861091852) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178833) (lf 7969930297422576746566) (lf 3178833) (lf 3178833))) (node (node (lf 6510092321) (lf 125351037190184) (lf 6510092321) (lf 6510092321)) (node (lf 1712329) (lf 1026943867054456922) (lf 1712329) (lf 1712329)) (node (lf 893035) (lf 7453232284685629177876) (lf 893035) (lf 893035)) (lf 3375485)) (node (node (lf 26941055082509) (lf 1116987273641672748) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1130493676490096662) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 972867685371379744) (lf 16712130791) (lf 16712130791)) (lf 109957203165195)))) (node (node (node (node (lf 1335429) (lf 136347495612427) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 8486367065097252634678) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 1130514567479771162) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007229) (lf 1071965570347876384) (lf 2007229) (lf 2007229))) (node (node (lf 3288473613) (lf 8412580074508629049372) (lf 3288473613) (lf 3288473613)) (node (lf 16644513974) (lf 1026926274868330560) (lf 16644513974) (lf 16644513974)) (node (lf 761947) (lf 1103500669115629636) (lf 761947) (lf 761947)) (node (lf 3309867) (lf 7453340386469849055280) (lf 3309867) (lf 3309867))) (node (node (lf 711654513434574986) (lf 954863182198259752) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 1117009263874195540) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 7305676342096147333132) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539291)) (node (node (lf 55528357437477) (lf 7084369473998944649260) (lf 55528357437477) (lf 55528357437477)) (node (lf 7315431437) (lf 9371981940512506298464) (lf 7315431437) (lf 7315431437)) (node (lf 1144045712428351662) (lf 738672804677025814) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 85767946993675))) (node (node (node (lf 1351813) (lf 1144037459110920203) (lf 1351813) (lf 1351813)) (node (lf 12819226795) (lf 8412670160794827784246) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 134705073340448) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1148555360443678910) (lf 936849888569327652) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013707411) (lf 8265096193911231774748) (lf 12013707411) (lf 12013707411)) (node (lf 8523358271) (lf 9150611986836148224064) (lf 8523358271) (lf 8523358271)) (node (lf 69825364451415) (lf 5682263784414951669772) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 1071964475802632260) (lf 3408183) (lf 3408183))) (node (node (lf 121506572230797) (lf 105560230330408) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 9371972926716181774420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 7674755338759085572108) (lf 131407143526599) (lf 131407143526599)) (lf 3359079)) (node (node (lf 88859811120685952352403462) (lf 8486367059599694495788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 1130488178260787212) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 936849887629803542) (lf 2007267) (lf 2007267)) (lf 125351036780555))) (node (node (node (lf 106507) (lf 900805692213231644) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 1144014369366687798) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 1130534359494672422) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 7453277330577507614758) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670533) (lf 85769021243420) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019320927797406) (lf 1008916274136924232) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332689952801) (lf 6272568601973985820684) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 7969876249829001691198) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 1035944469373550632) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061658452038) (lf 1117015860944044118) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 59930565173291) (lf 882786895388737556) (lf 59930565173291) (lf 59930565173291)) (lf 3506547)) (node (node (lf 90068884478223274941366282) (lf 9150539918246993887276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223377) (lf 1130494775867523092) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 7453223280784909303834) (lf 2023543) (lf 2023543)) (lf 1035927976698888203))) (node (node (node (lf 774698310208405636) (lf 8264916049926136627228) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396180759362191382) (lf 900825484630753344) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1117015867454554312) (lf 1130534360165761072) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3490077) (lf 7969786166841337839658) (lf 3490077) (lf 3490077))) (node (node (lf 12215107735) (lf 1144000075715657756) (lf 12215107735) (lf 12215107735)) (node (lf 5570601027) (lf 9371954905720602493000) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 792710503452639244) (lf 7181475939) (lf 7181475939)) (lf 3391829)) (node (node (lf 2885984291) (lf 139646433181736) (lf 2885984291) (lf 2885984291)) (node (lf 6107521091) (lf 1035953265466703962) (lf 6107521091) (lf 6107521091)) (node (lf 892973) (lf 7453277320681902964756) (lf 892973) (lf 892973)) (lf 3473789)) (node (node (lf 97318390292645) (lf 1008900881645305900) (lf 97318390292645) (lf 97318390292645)) (node (lf 102157552558725185994768402) (lf 138001058545686) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 101166478606368) (lf 2039929) (lf 2039929)) (lf 1117002668079775816)))) (node (node (node (node (lf 1597579) (lf 125351037190155) (lf 1597579) (lf 1597579)) (node (lf 7449485359) (lf 7822320307239519846454) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 134701180551200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1126034063100707004) (lf 7453232293481722200100) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 5436219409) (lf 9371810766343270563868) (lf 5436219409) (lf 5436219409)) (node (lf 21072691242) (lf 1144019866924793920) (lf 21072691242) (lf 21072691242)) (node (lf 6510321693) (lf 1130517869235929162) (lf 6510321693) (lf 6510321693)) (node (lf 3506477) (lf 7674755358550294872112) (lf 3506477) (lf 3506477))) (node (node (lf 1286173) (lf 1026920777309929512) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 1035944469373599828) (lf 125908377215173) (lf 125908377215173)) (node (lf 65427854647335) (lf 8781415867995595816972) (lf 65427854647335) (lf 65427854647335)) (lf 3342687)) (node (node (lf 125905692565667) (lf 819749696221659180) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124504285399777292) (lf 9150621013826612281444) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1958065) (lf 7969732112650693017622) (lf 1958065) (lf 1958065)) (lf 85771235967004))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 100061598629942) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603593) (lf 1130507971080994852) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 7453340379872779288612) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 9150539909450900865052) (lf 14161207443) (lf 14161207443)) (node (lf 8523341879) (lf 1116998268758081600) (lf 8523341879) (lf 8523341879)) (node (lf 105785658223678075989245982) (lf 6272559594774731063308) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359035) (lf 999907981276201030) (lf 3359035) (lf 3359035))) (node (node (lf 990895282651873420) (lf 109956934729768) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 113263121064130) (lf 1117009263874359380) (lf 113263121064130) (lf 113263121064130)) (node (lf 1892581) (lf 6051207677487115059220) (lf 1892581) (lf 1892581)) (lf 3359083)) (node (node (lf 126456052433063) (lf 900814489246040108) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040730831) (lf 1130496974353940492) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 7969876227838769135638) (lf 2023635) (lf 2023635)) (lf 954857684640038923))) (node (node (node (lf 1155211) (lf 1008892084880736284) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 9150593966940080570422) (lf 12282388643) (lf 12282388643)) (node (lf 6510288969) (lf 1130512369530224682) (lf 6510288969) (lf 6510288969)) (node (lf 3244303) (lf 936849888703545382) (lf 3244303) (lf 3244303))) (node (node (lf 954848892909928580) (lf 8486511165991677591580) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028256) (lf 1117002666804428872) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600452128) (lf 6051225687487578062860) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408201) (lf 8781541996272953114686) (lf 3408201) (lf 3408201))) (node (node (lf 12819095703) (lf 6040502312) (lf 12819095703) (lf 12819095703)) (node (lf 14027399367) (lf 1117018059967332438) (lf 14027399367) (lf 14027399367)) (node (lf 58830516477995) (lf 972858889278324756) (lf 58830516477995) (lf 58830516477995)) (lf 3408249)) (node (node (lf 94569476931722) (lf 1035922479141011500) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206735) (lf 1130507970007253012) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 909828290133966874) (lf 8121147447) (lf 8121147447)) (lf 105559156588555))) (node (node (node (lf 1302673) (lf 7379517370382741323804) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 900825485704495168) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 134703463465030) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162407) (lf 7453340383171314171946) (lf 3162407) (lf 3162407))) (node (node (lf 5972959255) (lf 900814488306286632) (lf 5972959255) (lf 5972959255)) (node (lf 13624713411) (lf 9371972920119112007752) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 909804095509102604) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 11476967587) (lf 1117015860944044072) (lf 11476967587) (lf 11476967587)) (node (lf 13826089098) (lf 126450951569498) (lf 13826089098) (lf 13826089098)) (node (lf 1957999) (lf 936849887495585812) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 103915460059277) (lf 1026915280154820652) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 1130522263792844822) (lf 1744981) (lf 1744981)) (node (lf 25233924184) (lf 909823886718533664) (lf 25233924184) (lf 25233924184)) (lf 1026937272601968724)))) (node (node (node (node (lf 873787397950750852) (lf 7114276871) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 4228243495) (lf 8412616117599299239990) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 138000520839200) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640414) (lf 828759099465662500) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1450129) (lf 8265042150715703230492) (lf 1450129) (lf 1450129)) (node (lf 12953559213) (lf 105560230543424) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1103500669920936016) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 882809992917844030) (lf 3309873) (lf 3309873))) (node (node (lf 51129237069837) (lf 1144014369366392872) (lf 51129237069837) (lf 51129237069837)) (node (lf 954873085387358340) (lf 8412724220483030745172) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911075) (lf 882806691430170636) (lf 16040911075) (lf 16040911075)) (lf 3490145)) (node (node (lf 125355399856260) (lf 9150404810258172526636) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 9372063007504822370404) (lf 5436465223) (lf 5436465223)) (node (lf 1712305) (lf 7969741119849947774998) (lf 1712305) (lf 1712305)) (lf 94560953106443))) (node (node (node (lf 188423) (lf 1144040757645852683) (lf 188423) (lf 188423)) (node (lf 91880723694654925561987088) (lf 100062672371766) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769431) (lf 1130496976098770982) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 8191237164420267802660) (lf 3318163) (lf 3318163))) (node (node (lf 172051) (lf 1026906483659030556) (lf 172051) (lf 172051)) (node (lf 140200686117039) (lf 954873078205808712) (lf 140200686117039) (lf 140200686117039)) (node (lf 123160269275294) (lf 7231790286609372577804) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506491) (lf 999910180299456586) (lf 3506491) (lf 3506491))) (node (node (lf 2214846491) (lf 1035937872303685672) (lf 2214846491) (lf 2214846491)) (node (lf 126457663250626) (lf 125351037190230) (lf 126457663250626) (lf 126457663250626)) (node (lf 1892553) (lf 828747003763834900) (lf 1892553) (lf 1892553)) (lf 3539307)) (node (node (lf 162730472685604) (lf 8486403088396713525292) (lf 162730472685604) (lf 162730472685604)) (node (lf 14966972615) (lf 1130514566540247052) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 8191327228716233981974) (lf 2056371) (lf 2056371)) (lf 94567328858156))) (node (node (node (lf 1155085) (lf 1116978477548240924) (lf 1155085) (lf 1155085)) (node (lf 2523156) (lf 9371972910223507357750) (lf 2523156) (lf 2523156)) (node (lf 136904298930389) (lf 1130525563669954602) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227927) (lf 7969876236634862157862) (lf 3227927) (lf 3227927))) (node (node (lf 5838659603) (lf 8486529180390187106332) (lf 5838659603) (lf 5838659603)) (node (lf 106115691389105) (lf 1035937872303833160) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 7231817308207136849932) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342667) (lf 7969903274725300846660) (lf 3342667) (lf 3342667))) (node (node (lf 6509830173) (lf 7114244136) (lf 6509830173) (lf 6509830173)) (node (lf 14564270277) (lf 1144040757645852758) (lf 14564270277) (lf 14564270277)) (node (lf 13355929156955920744490) (lf 7674584206371291693076) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506553)) (node (node (lf 26941055131661) (lf 1008900880974168108) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 1130534358286712852) (lf 15101206673) (lf 15101206673)) (node (lf 7986798679) (lf 7453376403172240179226) (lf 7986798679) (lf 7986798679)) (lf 1116998268757737483))) (node (node (node (lf 1433739) (lf 8264961085922410414108) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 8265096213702441074752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955625001034) (lf 138004682702958) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326247) (lf 8191264189316566958122) (lf 3326247) (lf 3326247))) (node (node (lf 153937533730836) (lf 1008900880973791272) (lf 153937533730836) (lf 153937533730836)) (node (lf 14161600707) (lf 1117002666804592712) (lf 14161600707) (lf 14161600707)) (node (lf 1603340847750594596) (lf 828752500785184780) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3473751)) (node (node (lf 12013854883) (lf 1117018059967332392) (lf 12013854883) (lf 12013854883)) (node (lf 6241787979) (lf 139646433312858) (lf 6241787979) (lf 6241787979)) (node (lf 69826438324303) (lf 7969885233938512265236) (lf 69826438324303) (lf 69826438324303)) (lf 3506559)) (node (node (lf 103915460010125) (lf 9371981911925203976236) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200349672429731860) (lf 1130493676758532122) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2089211) (lf 108863999754272) (lf 2089211) (lf 2089211)) (lf 1144030862041055243))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126450683002891) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 864791189785149494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330785989) (lf 1130507970409906202) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056381) (lf 972881979022753824) (lf 2056381) (lf 2056381))) (node (node (lf 927837191354318986) (lf 7822284264148849655836) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12886417590) (lf 9371900858127027437632) (lf 12886417590) (lf 12886417590)) (node (lf 1810525) (lf 1130522266477199422) (lf 1810525) (lf 1810525)) (node (lf 3162411) (lf 936849889374634032) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 1144008871808172072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6778560579) (lf 1026937269984608340) (lf 6778560579) (lf 6778560579)) (node (lf 15369789605) (lf 7453232280287582666764) (lf 15369789605) (lf 15369789605)) (lf 3440987)) (node (node (lf 3020202019) (lf 136347495776296) (lf 3020202019) (lf 3020202019)) (node (lf 7315480589) (lf 9371972933313251541088) (lf 7315480589) (lf 7315480589)) (node (lf 17114718383) (lf 8191327227616722354196) (lf 17114718383) (lf 17114718383)) (lf 954848888546885639))) (node (node (node (lf 4630814725) (lf 1035951066443415563) (lf 4630814725) (lf 4630814725)) (node (lf 12819243183) (lf 954863182332723254) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 138002265882656) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310257855) (lf 882806693040783396) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1812127763) (lf 9371846795140289593372) (lf 1812127763) (lf 1812127763)) (node (lf 4362592311) (lf 9150593972437638709312) (lf 4362592311) (lf 4362592311)) (node (lf 53332690034775) (lf 1130534362850115672) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 936856486981271620) (lf 3506485) (lf 3506485))) (node (node (lf 10478164982626875768844) (lf 1008911876090232872) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630279) (lf 8486529211176512684116) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 7453340366678639755276) (lf 16040911015) (lf 16040911015)) (lf 3457381)) (node (node (lf 88858040197222780681601030) (lf 864785692495446060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 1103463281961631756) (lf 7449731147) (lf 7449731147)) (node (lf 203417570787410) (lf 7969786155846221561878) (lf 203417570787410) (lf 203417570787410)) (lf 5771689995))) (node (node (node (lf 13422952580) (lf 774704900767809564) (lf 13422952580) (lf 13422952580)) (node (lf 11879702701) (lf 1035927976699183158) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 1130514568285077542) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 8191291207615796346916) (lf 3547567) (lf 3547567))) (node (node (lf 696341) (lf 1008892084881145884) (lf 696341) (lf 696341)) (node (lf 1144019871287656622) (lf 9150539933640156676168) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843297) (lf 8191020978444014092300) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 7305793463174249873470) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 116554273030184) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 1026943867054456918) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040009) (lf 7969687075554907602964) (lf 2040009) (lf 2040009)) (lf 3391859)) (node (node (lf 7181017131) (lf 954857685043019820) (lf 7181017131) (lf 7181017131)) (node (lf 6510223439) (lf 137998641659924) (lf 6510223439) (lf 6510223439)) (node (lf 2040053) (lf 909811792090497050) (lf 2040053) (lf 2040053)) (lf 94567328989228))) (node (node (node (lf 95118293049477) (lf 7822194192156302082076) (lf 95118293049477) (lf 95118293049477)) (node (lf 65425170161687) (lf 1144014369366818870) (lf 65425170161687) (lf 65425170161687)) (node (lf 136354476007636) (lf 1130514568956166192) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277083) (lf 8191327237512327004198) (lf 3277083) (lf 3277083))) (node (node (lf 100066162565266) (lf 9150620974244193681436) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115490054320) (lf 8486511190180933402696) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709823844560) (lf 8191048000041778364428) (lf 123709823844560) (lf 123709823844560)) (node (lf 3244369) (lf 8781623065464292442182) (lf 3244369) (lf 3244369))) (node (node (lf 87046201075363972919820304) (lf 126450683035688) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1777865) (lf 123152416637018) (lf 1777865) (lf 1777865)) (node (lf 7315742765) (lf 7674593213570546450452) (lf 7315742765) (lf 7315742765)) (lf 3391869)) (node (node (lf 11068532859376786292772) (lf 1144008871808548908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 1130494776001740822) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 999889283538255904) (lf 16712130743) (lf 16712130743)) (lf 1035937872303685643)))) (node (node (node (node (lf 1597573) (lf 139646433148939) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 864791191127326774) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 1130517866014703642) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 936859778536783904) (lf 1941725) (lf 1941725))) (node (node (lf 5435957261) (lf 8486367050803601473564) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 1035933474257289280) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 1130514570432561222) (lf 6241869853) (lf 6241869853)) (node (lf 3375405) (lf 7453367408067613327408) (lf 3375405) (lf 3375405))) (node (node (lf 86871888846986) (lf 100061329932328) (lf 86871888846986) (lf 86871888846986)) (node (lf 6778691653) (lf 1144030862041071700) (lf 6778691653) (lf 6778691653)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (lf 3211615)) (node (node (lf 6778331173) (lf 7379517379178834346028) (lf 6778331173) (lf 6778331173)) (node (lf 12249124504285802479684) (lf 1117015860944126048) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1958125) (lf 747680004065984534) (lf 1958125) (lf 1958125)) (lf 1008892084880637963))) (node (node (node (lf 1613957) (lf 1035953265466703883) (lf 1613957) (lf 1613957)) (node (lf 16040452267) (lf 8486457137089800208438) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 138003608223776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1148555360443547838) (lf 972878685588357156) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14161191059) (lf 8412670146501176623132) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 9371972915721065496640) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418639) (lf 666609712812425228) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424567) (lf 909835988728627270) (lf 3424567) (lf 3424567))) (node (node (lf 846763051944411276) (lf 1116998268757737512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 1035944469642133588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 7969903243938975268876) (lf 135805726941383) (lf 135805726941383)) (lf 3408231)) (node (node (lf 100067236438178) (lf 864785693569187884) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027448523) (lf 137998104789004) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 972878684648833046) (lf 2007219) (lf 2007219)) (lf 126450682626059))) (node (node (node (lf 221195) (lf 954848888546983964) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 8412724203990356328502) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 1130500274902138922) (lf 5973385289) (lf 5973385289)) (node (lf 3293453) (lf 882806693175001126) (lf 3293453) (lf 3293453))) (node (node (lf 85771907383428) (lf 1116978477548650524) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 1026930672914841672) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 6493929530858903093260) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 7453376422963449479230) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 116555346772008) (lf 10671579287) (lf 10671579287)) (node (lf 13490512069) (lf 1144037459110920278) (lf 13490512069) (lf 13490512069)) (node (lf 59930564976683) (lf 891794094777696276) (lf 59930564976683) (lf 59930564976683)) (lf 3539315)) (node (node (lf 783720904639398026) (lf 94564040491052) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396644407632502259728) (lf 1130496974890811412) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 7453232287984164061210) (lf 8523817079) (lf 8523817079)) (lf 100064887128118))) (node (node (node (lf 774704907278172292) (lf 8412490002516081475612) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091751) (lf 8265042170506912530496) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189259) (lf 134702926594110) (lf 52233044189259) (lf 52233044189259)) (node (lf 3522845) (lf 855785095679164458) (lf 3522845) (lf 3522845))) (node (node (lf 100066162565266) (lf 9372062967922403770396) (lf 100066162565266) (lf 100066162565266)) (node (lf 5033746499) (lf 8486529204579442917448) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 101164465258508) (lf 7181492323) (lf 7181492323)) (lf 3424597)) (node (node (lf 2886000675) (lf 1026943867054456872) (lf 2886000675) (lf 2886000675)) (node (lf 7181393995) (lf 125351439925338) (lf 7181393995) (lf 7181393995)) (node (lf 1941733) (lf 7969786154746709934100) (lf 1941733) (lf 1941733)) (lf 3506557)) (node (node (lf 103915728511147) (lf 9150593961442522431532) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916739) (lf 1130507970141470742) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 909820588183601184) (lf 206716307161176) (lf 206716307161176)) (lf 116554004594699)))) (node (node (node (node (lf 1335443) (lf 125353654517850) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 900819986804178998) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 137999715434528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 828755800930730020) (lf 2089087) (lf 2089087))) (node (node (lf 1187981) (lf 7822320292945868685340) (lf 1187981) (lf 1187981)) (node (lf 21072691226) (lf 1008911876090445888) (lf 21072691226) (lf 21072691226)) (node (lf 761941) (lf 1130522267282505802) (lf 761941) (lf 761941)) (node (lf 3522861) (lf 7969903263730184568880) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236565) (lf 1035927976698888232) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 116555346821204) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219142) (lf 828759097855049740) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375457)) (node (node (lf 125905692565637) (lf 8412535047308448284716) (lf 125905692565637) (lf 125905692565637)) (node (lf 12249124504285802430476) (lf 9371981942711529554020) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16040730801) (lf 7231871356900223533078) (lf 16040730801) (lf 16040730801)) (lf 1116978477548142603))) (node (node (node (lf 11074183301) (lf 126450951569419) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 1008906378532274230) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882133) (lf 1130517866685792292) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 7305793448880598712356) (lf 3252619) (lf 3252619))) (node (node (lf 12013756563) (lf 9371900838335818137628) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372719) (lf 1144019866924957760) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862863) (lf 6493920523659648335884) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391803) (lf 1071965575314260038) (lf 3391803) (lf 3391803))) (node (node (lf 8117414155484147122316) (lf 109957203165224) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177416278210) (lf 1144030862041235540) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16711999717) (lf 7969669061156398088212) (lf 16711999717) (lf 16711999717)) (lf 3391851)) (node (node (lf 1035927981531652258) (lf 900814489514475564) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893198023) (lf 134702523580428) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 7969885235038023893014) (lf 2023603) (lf 2023603)) (lf 94563771711499))) (node (node (node (lf 1269899) (lf 1026906483658653724) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 8486529194683838267446) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 1130514568553513002) (lf 8120967257) (lf 8120967257)) (node (lf 3260687) (lf 972878685722574886) (lf 3260687) (lf 3260687))) (node (node (lf 116558702747780) (lf 1008892085552283676) (lf 116558702747780) (lf 116558702747780)) (node (lf 175926222913568) (lf 1144024264971305032) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944727638820388896) (lf 6272586616372495335436) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457353) (lf 7674755366246876266558) (lf 3457353) (lf 3457353))) (node (node (lf 14966579351) (lf 123151745466408) (lf 14966579351) (lf 14966579351)) (node (lf 14564270279) (lf 1144039658134208598) (lf 14564270279) (lf 14564270279)) (node (lf 13355938164705535475786) (lf 828752501322055700) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424633)) (node (node (lf 95668988559498) (lf 94565114232876) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101206729) (lf 1103489670777962516) (lf 15101206729) (lf 15101206729)) (node (lf 8523800679) (lf 936849887898239002) (lf 8523800679) (lf 8523800679)) (lf 1008911876090232843))) (node (node (node (lf 1433745) (lf 7822239228152575868956) (lf 1433745) (lf 1433745)) (node (lf 135802102669479) (lf 9150485886046581620800) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905947) (lf 134704134553680) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211559) (lf 7453367404769078444074) (lf 3211559) (lf 3211559))) (node (node (lf 5972959253) (lf 954857684640038952) (lf 5972959253) (lf 5972959253)) (node (lf 14161584323) (lf 1035937872572366920) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 936825693675978764) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 12013838499) (lf 1144037459110920232) (lf 12013838499) (lf 12013838499)) (node (lf 13624688778) (lf 1117019159478976602) (lf 13624688778) (lf 13624688778)) (node (lf 69826438324327) (lf 972878684514615316) (lf 69826438324327) (lf 69826438324327)) (lf 3408255)) (node (node (lf 130303739125901) (lf 9150611975841031946284) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995625029) (lf 1130525562327777302) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130745) (lf 936845484885409824) (lf 16712130745) (lf 16712130745)) (lf 1035944469373550603)))) (node (node (node (node (lf 1089541) (lf 7114276875) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 8486403093894271664182) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 16443179040) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640382) (lf 7305703376888051138596) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1712273) (lf 8412616103305648078876) (lf 1712273) (lf 1712273)) (node (lf 12953559197) (lf 1116998268757950528) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 1103503968455868496) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 891817192172601406) (lf 3375413) (lf 3375413))) (node (node (lf 18143888187405) (lf 900825483422728232) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 8486511196778003169364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007367) (lf 891813890684928012) (lf 15504007367) (lf 15504007367)) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 9371765739143089799212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1117019159479009382) (lf 6376005711) (lf 6376005711)) (node (lf 130857723101360) (lf 7453250300183650320406) (lf 130857723101360) (lf 130857723101360)) (lf 94567328481320))) (node (node (node (lf 319495) (lf 136347495776263) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 1116992771199778870) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288983) (lf 1130500274633703462) (lf 6510288983) (lf 6510288983)) (node (lf 3326211) (lf 7674737337554715590692) (lf 3326211) (lf 3326211))) (node (node (lf 1946329107) (lf 1035913683047989276) (lf 1946329107) (lf 1946329107)) (node (lf 140200686117023) (lf 8265096218100487585864) (lf 140200686117023) (lf 140200686117023)) (node (lf 139653010940062) (lf 7305577262904345001996) (lf 139653010940062) (lf 139653010940062)) (node (lf 3522875) (lf 1071967774337515594) (lf 3522875) (lf 3522875))) (node (node (lf 2214846487) (lf 109958276907048) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 126450683035734) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 7231817312605183361044) (lf 16711999689) (lf 16711999689)) (lf 3285391)) (node (node (lf 162730942472228) (lf 900814490588217388) (lf 162730942472228) (lf 162730942472228)) (node (lf 16040714439) (lf 1130525561656688652) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 738675003700281370) (lf 1859795) (lf 1859795)) (lf 1008900880973791243))) (node (node (node (lf 3020005381) (lf 1144000075715117084) (lf 3020005381) (lf 3020005381)) (node (lf 20669825044) (lf 1035927976967716918) (lf 20669825044) (lf 20669825044)) (node (lf 136903762026697) (lf 1130534359763107882) (lf 136903762026697) (lf 136903762026697)) (node (lf 3408153) (lf 7969885243834116915238) (lf 3408153) (lf 3408153))) (node (node (lf 3691241495) (lf 1026906484061798428) (lf 3691241495) (lf 3691241495)) (node (lf 869299194305118384) (lf 109958277054536) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1013431976714764496) (lf 7305604284502109274124) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440973) (lf 7969930296323065118788) (lf 3440973) (lf 3440973))) (node (node (lf 53330676293661) (lf 136347495612456) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564270277) (lf 136347495776342) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164155175485482) (lf 7969732111551181389844) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539321)) (node (node (lf 59926672416811) (lf 1026915279752085548) (lf 59926672416811) (lf 59926672416811)) (node (lf 1008921229322158224) (lf 1130488178931875862) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 7674755346455666966554) (lf 7986798647) (lf 7986798647)) (lf 1144019866924613639))) (node (node (node (lf 1695883) (lf 8486322014807327686684) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 8412670166292385923136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625000986) (lf 1130511271360757822) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3375401) (lf 8191327239711350259754) (lf 3375401) (lf 3375401))) (node (node (lf 1269787) (lf 1026915279751708712) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 1144024264971468872) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 7453223273088327909388) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490135)) (node (node (lf 15235080355) (lf 1144039658134208552) (lf 15235080355) (lf 15235080355)) (node (lf 7315529803) (lf 1144050653250650202) (lf 7315529803) (lf 7315529803)) (node (lf 13503584176538449985582) (lf 8191246162823429537812) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539327)) (node (node (lf 130303739076749) (lf 1116987273641803820) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544182333624451366932) (lf 1130494776270176282) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 893021) (lf 111063023042592) (lf 893021) (lf 893021)) (lf 6040502283))))) (node (node (node (node (node (lf 1138821) (lf 7114244107) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 864791190053584950) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 1130511268944838682) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 909834881834975264) (lf 2007277) (lf 2007277))) (node (node (lf 1187857) (lf 864776896133988380) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 105559156768832) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 1130525565012131902) (lf 6510321755) (lf 6510321755)) (node (lf 3195179) (lf 972878686393663536) (lf 3195179) (lf 3195179))) (node (node (lf 87421711769747) (lf 864791188308672552) (lf 87421711769747) (lf 87421711769747)) (node (lf 5704851525) (lf 1035944469373567060) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 828755799320117260) (lf 15906676901) (lf 15906676901)) (lf 3473755)) (node (node (lf 6778298403) (lf 139646433312808) (lf 6778298403) (lf 6778298403)) (node (lf 7315529797) (lf 1035951066711900256) (lf 7315529797) (lf 7315529797)) (node (lf 140203773452495) (lf 828747003898052630) (lf 140203773452495) (lf 140203773452495)) (lf 954848888546885643))) (node (node (node (lf 1155205) (lf 123152416636939) (lf 1155205) (lf 1155205)) (node (lf 16040468655) (lf 954863182601158710) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 134704133701664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773386943) (lf 891813892295540772) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10134659219) (lf 954848888681562140) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 8486529200181396406336) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701915) (lf 1130534363252768862) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 972885284000301124) (lf 3522869) (lf 3522869))) (node (node (lf 86322065875085) (lf 1026926274868150312) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 1026937270387376212) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 7453376395475658784780) (lf 16577781959) (lf 16577781959)) (lf 3506533)) (node (node (lf 88859811084653856798556166) (lf 8265006130714777223212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 1130484879725854732) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 8781442895090918227990) (lf 2023669) (lf 2023669)) (lf 6040125451))) (node (node (node (lf 1638532) (lf 819740897712603164) (lf 1638532) (lf 1638532)) (node (lf 12953460911) (lf 100062672404534) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 1130517866820010022) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 8191327236412815376420) (lf 3383707) (lf 3383707))) (node (node (lf 5704491029) (lf 1026906483659063324) (lf 5704491029) (lf 5704491029)) (node (lf 1144019871287656606) (lf 9371900862525073948744) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332690018385) (lf 8781316788803793485836) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506497) (lf 7453367415764194721854) (lf 3506497) (lf 3506497))) (node (node (lf 6375596059) (lf 1008922871206674472) (lf 6375596059) (lf 6375596059)) (node (lf 12101460473106039095364) (lf 1035951066443415638) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136354878750920) (lf 738671705165398036) (lf 136354878750920) (lf 136354878750920)) (lf 3424627)) (node (node (lf 7181033515) (lf 8412670155297269645356) (lf 7181033515) (lf 7181033515)) (node (lf 53331750412361) (lf 1103472078591655956) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 936833390257373210) (lf 2007269) (lf 2007269)) (lf 1144008871808172043))) (node (node (node (lf 6346382602072256233604) (lf 774704903586414620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1396180759832092710) (lf 7822320312737077985344) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 136354006204616) (lf 1130517867491098672) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375389) (lf 828759099868315690) (lf 3375389) (lf 3375389))) (node (node (lf 10604437650) (lf 9371981903129110954012) (lf 10604437650) (lf 10604437650)) (node (lf 1597507) (lf 1008916274808094792) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 8781343810401557757964) (lf 1859683) (lf 1859683)) (lf 3277139)) (node (node (lf 1335331) (lf 7114276904) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1117015860944044122) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 7969741118750436147220) (lf 893029) (lf 893029)) (lf 3416479)) (node (node (lf 11068532857727317475340) (lf 8412724198492798189612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151171) (lf 1130496975025029142) (lf 5839151171) (lf 5839151171)) (node (lf 17114783975) (lf 101166210138144) (lf 17114783975) (lf 17114783975)) (lf 109958276907019)))) (node (node (node (node (lf 1204363) (lf 123151745499147) (lf 1204363) (lf 1204363)) (node (lf 3288719399) (lf 9150449851752004452406) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 1130525562596212762) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941693) (lf 999917870841004064) (lf 1941693) (lf 1941693))) (node (node (lf 3288604689) (lf 864776897476165660) (lf 3288604689) (lf 3288604689)) (node (lf 16644571321) (lf 105560230510656) (lf 16644571321) (lf 16644571321)) (node (lf 6510321749) (lf 1130517868967493702) (lf 6510321749) (lf 6510321749)) (node (lf 3391789) (lf 7969885249331675054128) (lf 3391789) (lf 3391789))) (node (node (lf 85772310036618) (lf 100061598367784) (lf 85772310036618) (lf 85772310036618)) (node (lf 6778560517) (lf 1008922871206723668) (lf 6778560517) (lf 6778560517)) (node (lf 56631493189671) (lf 7969759128750899150860) (lf 56631493189671) (lf 56631493189671)) (lf 3277151)) (node (node (lf 3020201989) (lf 7822239236948668891180) (lf 3020201989) (lf 3020201989)) (node (lf 12249052440094292082700) (lf 1144037459111002208) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040960177) (lf 909809593067241494) (lf 16040960177) (lf 16040960177)) (lf 1035913683047514123))) (node (node (node (lf 10000375941) (lf 125351439925259) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 954863183674900534) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 138004682096672) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 999900283352629284) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10403111059) (lf 8486457122796149047324) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956079) (lf 1035933474525855808) (lf 69823350956079) (lf 69823350956079)) (node (lf 105784551419033653416149022) (lf 6051198665889813790732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506487) (lf 936857586492899398) (lf 3506487) (lf 3506487))) (node (node (lf 990878240020267148) (lf 1144019866924613672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848774) (lf 9150621005030519259220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 8191264172823892541452) (lf 131407143297191) (lf 131407143297191)) (lf 3424615)) (node (node (lf 126455515504802) (lf 9150449846254446313516) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448519) (lf 1130493675819008012) (lf 14027448519) (lf 14027448519)) (node (lf 2056439) (lf 999900282413105174) (lf 2056439) (lf 2056439)) (lf 139646432772107))) (node (node (node (lf 352267) (lf 85767678656540) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 8486511180285328752694) (lf 12953460881) (lf 12953460881)) (node (lf 8120901717) (lf 1130507971483648042) (lf 8120901717) (lf 8120901717)) (node (lf 3162383) (lf 891813892429758502) (lf 3162383) (lf 3162383))) (node (node (lf 116558702747794) (lf 1144000075715526684) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356162593) (lf 1035937872303800392) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600517712) (lf 828744804203675660) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227975) (lf 7674737351848366751806) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 1117009263874179112) (lf 12819095707) (lf 12819095707)) (node (lf 119311039013063) (lf 1035953265466703958) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076801099) (lf 909808493555613716) (lf 61030076801099) (lf 61030076801099)) (lf 3252619)) (node (node (lf 783720904639398026) (lf 1008900880974135340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573321) (lf 134702523645972) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495)) (lf 954868679756480523))) (node (node (node (lf 81605370723245044590002182) (lf 774704904928591900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 8412616123096857378880) (lf 105015777091735) (lf 105015777091735)) (node (lf 52233044189211) (lf 138001461477438) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178785) (lf 891813892698193962) (lf 3178785) (lf 3178785))) (node (node (lf 2214780949) (lf 819749693805658152) (lf 2214780949) (lf 2214780949)) (node (lf 6644392003) (lf 1026930673317609544) (lf 6644392003) (lf 6644392003)) (node (lf 15369789635) (lf 882782497342226444) (lf 15369789635) (lf 15369789635)) (lf 3473749)) (node (node (lf 6644097059) (lf 1035951066443415592) (lf 6644097059) (lf 6644097059)) (node (lf 58829979639883) (lf 1117018059967332442) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941677) (lf 882806691967041556) (lf 1941677) (lf 1941677)) (lf 3539325)) (node (node (lf 97318390292621) (lf 9371954890327439704108) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 1130514567211335702) (lf 14295916691) (lf 14295916691)) (node (lf 25233924214) (lf 101166881308704) (lf 25233924214) (lf 25233924214)) (lf 116554273030155)))) (node (node (node (node (lf 1597587) (lf 126450683035659) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 900819987072614454) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 137999849668640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975227967) (lf 7453250307880231714852) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879456909) (lf 900805693153017884) (lf 11879456909) (lf 11879456909)) (node (lf 172627486654490) (lf 1026926274868363328) (lf 172627486654490) (lf 172627486654490)) (node (lf 6241820701) (lf 1130525565817438282) (lf 6241820701) (lf 6241820701)) (node (lf 3178801) (lf 8191327243009885143088) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 100062672109608) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 1117009263874228308) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 7453277316283856453644) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408225)) (node (node (lf 94569074278532) (lf 8486322023603420708908) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 1117018059967381604) (lf 1695823) (lf 1695823)) (node (lf 1941713) (lf 7453232285785140805654) (lf 1941713) (lf 1941713)) (lf 1144000075715018763))) (node (node (node (lf 13221666949) (lf 1117019159478976523) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 1026920777310191670) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 1103500666968145956) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 7674728330355460833316) (lf 3260675) (lf 3260675))) (node (node (lf 14161240211) (lf 85767947468828) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372703) (lf 9372062987713613070400) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202833862815) (lf 828743704692031500) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440955) (lf 936859785516154954) (lf 3440955) (lf 3440955))) (node (node (lf 990895282651824268) (lf 1008916274136809512) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 126457260597442) (lf 9372062998708729348180) (lf 126457260597442) (lf 126457260597442)) (node (lf 15504023753) (lf 8191029990041315360788) (lf 15504023753) (lf 15504023753)) (lf 3441003)) (node (node (lf 26940786663461) (lf 8265042159511796252716) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 1130507969470382092) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 7969903249436533407766) (lf 2056419) (lf 2056419)) (lf 94564040146951))) (node (node (node (lf 1400971) (lf 1035913683047612444) (lf 1400971) (lf 1400971)) (node (lf 100067571941522) (lf 1026920777712959542) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901705) (lf 1130517867088445482) (lf 8120901705) (lf 8120901705)) (node (lf 3293455) (lf 7453340380972290916390) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 9150593952646429409308) (lf 1237015) (lf 1237015)) (node (lf 106115691421881) (lf 1008916274136957000) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212121) (lf 828747003226963980) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490121) (lf 7969930293024530235454) (lf 3490121) (lf 3490121))) (node (node (lf 14966841503) (lf 125351037157416) (lf 14966841503) (lf 14966841503)) (node (lf 1646791) (lf 126450951569494) (lf 1646791) (lf 1646791)) (node (lf 13355938164705535475754) (lf 7231862348601457147924) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3449251)) (node (node (lf 1417261) (lf 1116987273641639980) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 1103500665894404116) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800663) (lf 999900282681540634) (lf 8523800663) (lf 8523800663)) (lf 1026926274868150283))) (node (node (node (lf 1695889) (lf 819740899860201500) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 9371846814931498893376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 134704671424600) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 7674755355251759988778) (lf 3227943) (lf 3227943))) (node (node (lf 1261056276323024916) (lf 94563771711528) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 15235326147) (lf 9150620998433449492552) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 972854491231813644) (lf 55531981545509) (lf 55531981545509)) (lf 3408215)) (node (node (lf 15235063971) (lf 1035953265466703912) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 1144040757645852762) (lf 113263322349706) (lf 113263322349706)) (node (lf 61030076833871) (lf 7453367392674450538516) (lf 61030076833871) (lf 61030076833871)) (lf 3441023)) (node (node (lf 97318390243469) (lf 9371972904725949218860) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1130534358420930582) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 972874282441244704) (lf 16711884985) (lf 16711884985)) (lf 116555346771979)))) (node (node (node (node (lf 1409392645) (lf 136347495645195) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 900819988146356278) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 16845832224) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563509310) (lf 7453277329477995986980) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14027202705) (lf 8486403079600620503068) (lf 14027202705) (lf 14027202705)) (node (lf 12684992669) (lf 1144019866924826688) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1130525566220091472) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 972881985465417790) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875818004) (lf 954868679756480552) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8412670170696942895236) (lf 1008922871877861460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007335) (lf 909828289194442764) (lf 15504007335) (lf 15504007335)) (lf 3375461)) (node (node (lf 125355869642884) (lf 7379562415175108132908) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 1144040757645885542) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7231916392896497319958) (lf 974947) (lf 974947)) (lf 105557411561479))) (node (node (node (lf 581639) (lf 136347495776267) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 1144014369366655030) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882121) (lf 138001058676774) (lf 66526426882121) (lf 66526426882121)) (node (lf 3416479) (lf 7969885242734605287460) (lf 3416479) (lf 3416479))) (node (node (lf 237589) (lf 85769021210652) (lf 237589) (lf 237589)) (node (lf 140200551833775) (lf 8412670170690432434248) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621381278) (lf 7453151215494289850380) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 972891881070067792) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 1117002666804314152) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 7114276950) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040037) (lf 7305604288900155785236) (lf 2040037) (lf 2040037)) (lf 3342703)) (node (node (lf 1400875) (lf 9150485875051465343020) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1130534357749841932) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 101165404782618) (lf 1859763) (lf 1859763)) (lf 1026915279751708683))) (node (node (node (lf 3020136461) (lf 6715389547731715719196) (lf 3020136461) (lf 3020136461)) (node (lf 20669825044) (lf 9150620988537844842550) (lf 20669825044) (lf 20669825044)) (node (lf 136904298930377) (lf 138001058758704) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490073) (lf 7674755353052736733222) (lf 3490073) (lf 3490073))) (node (node (lf 5838725143) (lf 9150611967044938924060) (lf 5838725143) (lf 5838725143)) (node (lf 106115624304824) (lf 1117002666804461640) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095064) (lf 7453178237092054122508) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457357) (lf 7969903275824812474438) (lf 3457357) (lf 3457357))) (node (node (lf 4362346513) (lf 139646433148968) (lf 4362346513) (lf 4362346513)) (node (lf 1646789) (lf 139646433312854) (lf 1646789) (lf 1646789)) (node (lf 1941613) (lf 828753600833699860) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 24741897609229) (lf 1035922479141044268) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 134700240994326) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 101166075904032) (lf 7986667575) (lf 7986667575)) (lf 1144019866924613643))) (node (node (node (lf 1433759) (lf 819740901202378780) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651826838) (lf 8486457142587358347328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955624935450) (lf 1130512370872401982) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3408169) (lf 8781623050071129653290) (lf 3408169) (lf 3408169))) (node (node (lf 6107144219) (lf 1035922479140667432) (lf 6107144219) (lf 6107144219)) (node (lf 14161633475) (lf 9372062992111659581512) (lf 14161633475) (lf 14161633475)) (node (lf 13134568224772871192612) (lf 7969732107153134878732) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3539287)) (node (node (lf 12013887651) (lf 126450951569448) (lf 12013887651) (lf 12013887651)) (node (lf 5436432397) (lf 8486529217773582450784) (lf 5436432397) (lf 5436432397)) (node (lf 17114718439) (lf 7674755343157132083220) (lf 17114718439) (lf 17114718439)) (lf 85764591550471)) (node (node (lf 6936768500368374268044) (lf 1144008871808679980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544200348022960848916) (lf 1130496975293464602) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 25502253148) (lf 114361557975072) (lf 25502253148) (lf 25502253148)) (lf 123151745466379))))) (node (node (node (node (node (lf 1204357) (lf 9329000534) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 8412580088802280210486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510599237829) (lf 1130512368456482842) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007261) (lf 972886377069330464) (lf 2007261) (lf 2007261))) (node (node (lf 2214731789) (lf 864776896402423836) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 1008911876090413120) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 1130534361105285182) (lf 6241869909) (lf 6241869909)) (node (lf 3244331) (lf 999900284157935664) (lf 3244331) (lf 3244331))) (node (node (lf 711654513434574986) (lf 900819985864507432) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6778593349) (lf 116555346788436) (lf 6778593349) (lf 6778593349)) (node (lf 15369543845) (lf 7010528436916257636364) (lf 15369543845) (lf 15369543845)) (lf 3490139)) (node (node (lf 3020234789) (lf 1144050653250650152) (lf 3020234789) (lf 3020234789)) (node (lf 5436383245) (lf 9150621011627589025888) (lf 5436383245) (lf 5436383245)) (node (lf 140203773452463) (lf 7453178242589612261398) (lf 140203773452463) (lf 140203773452463)) (lf 85767678558219))) (node (node (node (lf 1220741) (lf 1117015860944044043) (lf 1220741) (lf 1220741)) (node (lf 11745452199) (lf 8265096208204882935862) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 134704670638112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1148555360443678942) (lf 909828290805055524) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10403094675) (lf 954848888949997596) (lf 10403094675) (lf 10403094675)) (node (lf 4362592287) (lf 1026926275271098432) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701911) (lf 5534689831825006821388) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359031) (lf 999906881764573252) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186381) (lf 1035933474257109032) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687948871) (lf 9150611997831264501844) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 7969885229540465754124) (lf 15503777959) (lf 15503777959)) (lf 3539301)) (node (node (lf 88859811120685952419553286) (lf 8412580083304722071596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 1130485979237498892) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 882806692101259286) (lf 2056437) (lf 2056437)) (lf 123151745089547))) (node (node (node (lf 1638544) (lf 864776894657396764) (lf 1638544) (lf 1638544)) (node (lf 106114751766673) (lf 1116992771199811638) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288981) (lf 1130525563401519142) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 7453250308979743342630) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 1035913683048022044) (lf 117108525670547) (lf 117108525670547)) (node (lf 1144019871287591070) (lf 109957203279944) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332690018337) (lf 6124994649384040972300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522881) (lf 7674728344649111994430) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 1026937269984591912) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188665412) (lf 123152416637014) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 61030211084363) (lf 101165002129428) (lf 61030211084363) (lf 61030211084363)) (lf 3473779)) (node (node (lf 7181000739) (lf 954857686116761644) (lf 7181000739) (lf 7181000739)) (node (lf 6510223433) (lf 1130493676355878932) (lf 6510223433) (lf 6510223433)) (node (lf 2007253) (lf 972862187813208090) (lf 2007253) (lf 2007253)) (lf 1008906378532012043))) (node (node (node (lf 702640716170477700) (lf 774704903854850076) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1396180759832092694) (lf 900825484362317888) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 136354476007624) (lf 1130525564072607792) (lf 136354476007624) (lf 136354476007624)) (node (lf 3440925) (lf 7453277332776530870314) (lf 3440925) (lf 3440925))) (node (node (lf 12215050386) (lf 1116978477548781596) (lf 12215050386) (lf 12215050386)) (node (lf 5033730115) (lf 9150593976835685220424) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 738667307118886924) (lf 6913040483) (lf 6913040483)) (lf 3375445)) (node (node (lf 2617548835) (lf 136347495645224) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 1144037459110920282) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 7453250299084138692628) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 11068532859376786243596) (lf 8486511174787770613804) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839151123) (lf 1130500273559961622) (lf 5839151123) (lf 5839151123)) (node (lf 17114783927) (lf 909818389160312864) (lf 17114783927) (lf 17114783927)) (lf 109960491778120)))) (node (node (node (node (lf 1335435) (lf 123154631229530) (lf 1335435) (lf 1335435)) (node (lf 4228259887) (lf 9371810780636921724982) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 1130534358689366042) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1810621) (lf 828753601907441700) (lf 1810621) (lf 1810621))) (node (node (lf 5436088337) (lf 9150449837458353291292) (lf 5436088337) (lf 5436088337)) (node (lf 4228210715) (lf 1116998268757917760) (lf 4228210715) (lf 4228210715)) (node (lf 794717) (lf 1130534361642156102) (lf 794717) (lf 794717)) (node (lf 3457325) (lf 8781541988576371720240) (lf 3457325) (lf 3457325))) (node (node (lf 86871821664394) (lf 1008906378532012072) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377182403) (lf 1026937269984641108) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 8191120057635816423436) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)) (node (node (lf 6778363941) (lf 819749695953223724) (lf 6778363941) (lf 6778363941)) (node (lf 12249124504285802479628) (lf 9372063005305799114848) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1958097) (lf 7453223278585886048278) (lf 1958097) (lf 1958097)) (lf 85769020735495))) (node (node (node (lf 11074117765) (lf 1117018059967332363) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 9150539923744552026166) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 1130496975964553252) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 1071957877390688292) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 954848890023739420) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956063) (lf 9150620994035402981440) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424664121374) (lf 6124985642184786214924) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522871) (lf 972886383511928902) (lf 3522871) (lf 3522871))) (node (node (lf 990895282651873428) (lf 954873077803057192) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821735768159698950) (lf 9371981933915436531796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 8781559983183671934988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383)) (node (node (lf 126456052375714) (lf 7822320301741961707564) (lf 126456052375714) (lf 126456052375714)) (node (lf 14966989007) (lf 1130494775330652172) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 7453367393773962166294) (lf 2023651) (lf 2023651)) (lf 864785690750451723))) (node (node (node (lf 614411) (lf 85767947091996) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 1008906379203444790) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 1130511270018580522) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 909828290939273254) (lf 3211535) (lf 3211535))) (node (node (lf 116558232961156) (lf 8412724189696705167388) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028272) (lf 109958277021768) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517664) (lf 7453160222693544607756) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3342663) (lf 7969885257028256448574) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 1144030862041055272) (lf 14966579355) (lf 14966579355)) (node (lf 14027399367) (lf 125351439925334) (lf 14027399367) (lf 14027399367)) (node (lf 61030076604459) (lf 936830091722489876) (lf 61030076604459) (lf 61030076604459)) (lf 3375481)) (node (node (lf 95669055742090) (lf 1026915279752052780) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027448521) (lf 138001058529300) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 7453277323980437848090) (lf 8121147479) (lf 8121147479)) (lf 105558888153099))) (node (node (node (lf 1187979) (lf 9150359765465805717532) (lf 1187979) (lf 1187979)) (node (lf 135802505339063) (lf 8486403099391829803072) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398278171) (lf 134703329247300) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277089) (lf 909828291207708714) (lf 3277089) (lf 3277089))) (node (node (lf 5972877333) (lf 864785690750451752) (lf 5972877333) (lf 5972877333)) (node (lf 13356277955) (lf 9150611991234194735176) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 891789696731185164) (lf 15369789603) (lf 15369789603)) (lf 3490133)) (node (node (lf 11208532131) (lf 123152416636968) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1144039658134208602) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 891813891221798932) (lf 15906676909) (lf 15906676909)) (lf 3359103)) (node (node (lf 95119232770189) (lf 8486529189186280128556) (lf 95119232770189) (lf 95119232770189)) (node (lf 116562394103954) (lf 1130517865746268182) (lf 116562394103954) (lf 116562394103954)) (node (lf 206716307161176) (lf 882802288551657504) (lf 206716307161176) (lf 206716307161176)) (lf 1026937269984591883)))) (node (node (node (node (lf 1597603) (lf 126453166162010) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 8265042165009354391606) (lf 7449468971) (lf 7449468971)) (node (lf 48934106587207) (lf 138000118136864) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826438225983) (lf 7969759141945038684196) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14026940557) (lf 900805693421453340) (lf 14026940557) (lf 14026940557)) (node (lf 21072527386) (lf 1035933474257322048) (lf 21072527386) (lf 21072527386)) (node (lf 761885) (lf 1130534361910591562) (lf 761885) (lf 761885)) (node (lf 3211569) (lf 8781623053369664536624) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 1116992771199516712) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276696404162) (lf 1144030862041104468) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13208400238163494748198) (lf 7969786150348663422988) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440993)) (node (node (lf 125355869642914) (lf 819749697295401004) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 1144039658134257764) (lf 5436465227) (lf 5436465227)) (node (lf 1941681) (lf 7674593214670058078230) (lf 1941681) (lf 1941681)) (lf 94560953106439))) (node (node (node (lf 13221798021) (lf 1117019160754192486) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 1035927976699150390) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348809) (lf 1130534359360454692) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 7969876235535350530084) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 1008892084881113116) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 954873077937373256) (lf 140200686117047) (lf 140200686117047)) (node (lf 139653010940110) (lf 7010429357724455305228) (lf 139653010940110) (lf 139653010940110)) (node (lf 3473723) (lf 972888582535184458) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 1026930672914726952) (lf 1302559) (lf 1302559)) (node (lf 126457663258823) (lf 123151745499222) (lf 126457663258823) (lf 126457663258823)) (node (lf 2040039) (lf 6051225691885624573972) (lf 2040039) (lf 2040039)) (lf 3457387)) (node (node (lf 1333091880732508196) (lf 8412616112101741101100) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714443) (lf 1130512367516958732) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 7969930271034297679894) (lf 2056403) (lf 2056403)) (lf 94564040146955))) (node (node (node (lf 1663115) (lf 85769020833820) (lf 1663115) (lf 1663115)) (node (lf 2523172) (lf 9150611981338590085174) (lf 2523172) (lf 2523172)) (node (lf 123709622493385) (lf 1130522265135022122) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326223) (lf 7453367402570055188518) (lf 3326223) (lf 3326223))) (node (node (lf 3691175955) (lf 9371954881531346681884) (lf 3691175955) (lf 3691175955)) (node (lf 106115691421873) (lf 1026930672914874440) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212113) (lf 7010456379322219577356) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195211) (lf 8191327250706466537534) (lf 3195211) (lf 3195211))) (node (node (lf 4362346525) (lf 126450683002920) (lf 4362346525) (lf 4362346525)) (node (lf 14027399365) (lf 1117019159478976598) (lf 14027399365) (lf 14027399365)) (node (lf 13355938164705535279146) (lf 7305649324896429572116) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3473785)) (node (node (lf 26941055131685) (lf 1144008871808516140) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399313) (lf 1130525562193559572) (lf 14027399313) (lf 14027399313)) (node (lf 8523800631) (lf 7453340374375221149722) (lf 8523800631) (lf 8523800631)) (lf 1035933474257109003))) (node (node (node (lf 1302667) (lf 819740900128636956) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 954868679890862144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 138003206307928) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 7969903260431649685546) (lf 3309863) (lf 3309863))) (node (node (lf 153937533648916) (lf 94564040146984) (lf 153937533648916) (lf 153937533648916)) (node (lf 13624729795) (lf 9371981927318366765128) (lf 13624729795) (lf 13624729795)) (node (lf 1603340847750594628) (lf 6272631652368769122316) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3424599)) (node (node (lf 11476983971) (lf 125351439925288) (lf 11476983971) (lf 11476983971)) (node (lf 5436432453) (lf 136347495776346) (lf 5436432453) (lf 5436432453)) (node (lf 61030076833839) (lf 7674728321559367811092) (lf 61030076833839) (lf 61030076833839)) (lf 3473791)) (node (node (lf 130304007577741) (lf 9150620983040286703660) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544200349672429731908) (lf 137999044313114) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1121531563521802424) (lf 107764488110112) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1117009263874179083)))) (node (node (node (node (lf 2483134469) (lf 139646433181707) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 9150485880549023481910) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 138001460477984) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884026638398) (lf 7674638258362913259556) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1204243) (lf 900805694495195164) (lf 1204243) (lf 1204243)) (node (lf 105565801250972) (lf 8412724209487914467392) (lf 105565801250972) (lf 105565801250972)) (node (lf 123160135106716) (lf 1130534362313244752) (lf 123160135106716) (lf 123160135106716)) (node (lf 3424565) (lf 891820490707484740) (lf 3424565) (lf 3424565))) (node (node (lf 10478164982626875817996) (lf 105558888153128) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1026937276495052932) (lf 9150593983432754987092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 936849886958714892) (lf 16577847527) (lf 16577847527)) (lf 3391845)) (node (node (lf 1368103) (lf 7822284272944942678060) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 9372063008604333998182) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7453277321781414592534) (lf 974931) (lf 974931)) (lf 105557411561483))) (node (node (node (lf 1179780) (lf 1144050653250650119) (lf 1179780) (lf 1179780)) (node (lf 11215908654132681310224) (lf 1008906378532306998) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5973401673) (lf 1130507971215212582) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 7969903257133114802212) (lf 3449251) (lf 3449251))) (node (node (lf 5704491029) (lf 1116978477548617756) (lf 5704491029) (lf 5704491029)) (node (lf 140200551833759) (lf 8486457146985404858440) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144037465621381278) (lf 7674512144379207122956) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375425) (lf 999917876880851032) (lf 3375425) (lf 3375425))) (node (node (lf 6375612447) (lf 1144024264971190312) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 136347495645270) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876169) (lf 7453178241490100633620) (lf 1876169) (lf 1876169)) (lf 3482023)) (node (node (lf 3154485291) (lf 9371846803936382615596) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297862) (lf 1130485979774369812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 882790193923620890) (lf 1728691) (lf 1728691)) (lf 1035922479140667403))) (node (node (node (lf 80999653353768227677749252) (lf 7084324429206577840156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 9371981917422762115126) (lf 1499191) (lf 1499191)) (node (lf 1117015867454554312) (lf 1130507971886301232) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162395) (lf 7969903258232626429990) (lf 3162395) (lf 3162395))) (node (node (lf 5838921751) (lf 9371972895929856196636) (lf 5838921751) (lf 5838921751)) (node (lf 106115624304816) (lf 1144024264971337800) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709958095056) (lf 7674539165976971395084) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490125) (lf 8781560015069509140550) (lf 3490125) (lf 3490125))) (node (node (lf 6509830161) (lf 123151745499176) (lf 6509830161) (lf 6509830161)) (node (lf 14564335817) (lf 1144050653250650198) (lf 14564335817) (lf 14564335817)) (node (lf 7315742821) (lf 7231871355800711905300) (lf 7315742821) (lf 7315742821)) (lf 3219847)) (node (node (lf 59926403964941) (lf 94565114265644) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 137998775877654) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 909817289648668704) (lf 17114800375) (lf 17114800375)) (lf 109960491614280))) (node (node (node (lf 1695903) (lf 9150404801462079504412) (lf 1695903) (lf 1695903)) (node (lf 9076653868811560468630) (lf 954868681233039424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765561280206010400794) (lf 1130514569895690302) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3424553) (lf 891813893100847152) (lf 3424553) (lf 3424553))) (node (node (lf 6107160603) (lf 94565113888808) (lf 6107160603) (lf 6107160603)) (node (lf 15235375299) (lf 116554273046612) (lf 15235375299) (lf 15235375299)) (node (lf 1603340847750348836) (lf 8191093036038052151308) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3359067)) (node (node (lf 15235113123) (lf 1117019159478976552) (lf 15235113123) (lf 15235113123)) (node (lf 7315480645) (lf 1026943867457142880) (lf 7315480645) (lf 7315480645)) (node (lf 16040911055) (lf 8191264177221939052564) (lf 16040911055) (lf 16040911055)) (lf 85764591550475)) (node (node (lf 8707709976289488486564) (lf 9372062976718496792620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544200349672429617172) (lf 1130500273828397082) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2056429) (lf 118759604551712) (lf 2056429) (lf 2056429)) (lf 125351037157387))))))
set_option maxRecDepth 524288 in
private def p29867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc43a0479785b231e233bc0551f8518ce02b8f20858b18e433b41c780ee01fc0aa814d194a303c23a8fc6833b17e448188f7033a05547d78ca4833b23fc3cd8fc318b607140e38fa7058a157c27487970f3223dc2fc8903033a0a847e482c3058e097c039822d0446312463481a30cea18cc3288fcd00da02245de8fcf804a00fa7e6cfb106da187c2a98fcb8ee61cce3b287329f9331e416588ff0f363f0c62d81c50f2e1e6447b819d05b230b4634808d1f720e541b68fc786e2325a071c26d01c53f1633b806d0c7219527e1c229039d06767df8c2c832f065c004819c9f830d6c0224fbf826e04e409d8c0f17ea3eee0298fba9f7b05ac0d14fbb815a043a7dcc2391f6f01b434a8fb58eba19327d9cc0f185a3ecc301860108ea219c098812f005a01a27d9c111022604545ec8bbd005a01927d8c3a50742323c7998c969f5f12a447a4fad8bf23eae038807305913ea60b781aa9f4f14fc0228fa58bfe16d42d38029005614227d1c0991f4300ac0214f758b96186c7b9cefb0bd50bbe17783349edb002c00b81949ed300ac1ab4f678ba63bf630d86458ede19146ccc7610bf9328e029810e93af0ee4260463f887a275a31ec5cb1df90b162fc82a113ea18f44f985cb0c361dbc322874f0c7e328c162826d18f1328e4ed89f119463ccc1b58c9699472fd46518c8f083a273a31fc5f913ea172c21685ee8c7b18f44ed85f913ea0a846cc861f0ede1dd4322863f0dce1bdc7b3842d08b2273c4e28c2d0baa0f8c21380ed090e0fe27b3c5f913ea0a841628d990c3e1dbc32286bf0b5a169c7c485f71946269c13682d101e22fd26ccc9db0bf23d9c4fa42c59b320b144f9463d93b617e44fa89e5094a32940aa8f750c790b162fc89db13ea0b141648155194a3d9e25489ce858b264c039822d18923da429d804685870b1403e82c29b33264c2fc89f50542175c77e46af8bf208c42c4807f058d19062be86288c7b18f432046438c861aba356c2930d6219143a785ec8d4f3db4358417982f205ec2e0463d939e279421d81550c7a0a844f28f6713e61a9c7b981b08c8318f44c982a1094227144e783df0bba27947a580df0df6190435682668d4f273c4c98f7313de1a9c22d80e911f6037c0d08d988d4f273c35389929ee7273c4c9853b0d4f26dc25086a70c8a1c4c7b24f678c7a264c15085d11ee63d9a7c3c3f90dde17bc32087589ecf264c2e88f8c9ecb123c7b2463d854227942508f8713e618f415b89f50b963e643b786450e9e3d9a7cfc49102b2133a7cec5cd0bd53e6e07e811c9f33172c30e4f559eaa1ac27cbc2591f171d4434ec7650d3918f64f2848f1f0e27cc4e785cf13ca10e47c587630c7a3e563a885ee9f17273c2e789e508723e2c38b8f938c7e1d4c2f54f8b934e17f42ae8f8b0c4a273c2e789e508720a8425084cd0782166c11a85eb1f231d4c31f86c3059d3e363a785ee9f0f3e3421689cf054227942508f87056e27d42ea861d0ede1dd4322863f0dce1bdc3968f91136e116c4e280c307be12341fc4f91856e27d47c8853713dd3e462ea83251f1e1684289857313e13e1e7c689e51f0e269a7c7c5d9064a10927c3c42d054212840b08f87091e133a7c3c1611f0d3e364e782a113ca12847c489a70876058416886c50c821c64267848513b53e2e0aa82c71eeb020425f44d18bfa13447ba87629f13178c2e182810bed3e1e38c86410d8a0b427c2c17300313e0e32286be9f03175c30e4f7f82c20b42353c5dd0d4e3d8a7bec2d104ce3dee35f8f798ee21a9a7bbc4cd0dd23dd63b287149ee719143538f63139d3dc60ad82d08d3f1a7c168863f0d853dbe3b78f6d8ee21a6a7b5c25902eb17f40ba869e9ed327bc0d088fa9ecf273c21c85ee9ecb0f1c2664f6381be099a7b0c1a104c91d163a285a28dd71d5437546ff8dfe1dc43324f5f8bf2177c3144f5d8d4603e432ec6410cb93d6e16c859b0c1617d42714f598e0e1c6c35c4f578ee21bfa7aac7710e9d3d4e31f86ab04cd1bce3b886f28ccf199c7a8c7550d3d3d3e126824501053d362c586109e97177421d8f4981be109a7a3c29b0c21072e11481ca9e8b089c0e64f438bd613347a0c7530eaa1c5a79fc5d70556099279ec4311e770f7c1fb4f39813200fa79bc36300893cd605480ca9e67015c1d982f706e93cc6065801303313cbe3388f2d8eba1a52795c07100ea12e2794c5f90a4b0a64308451b8666146c29285c09e4f13fc792c5fd0e4205d63aa876682e705cc0ba85c09e470ecc1984f21876a0dd278fc5df096d3c761af80409af70ef40414d359b0634d420e8d7a9e370d840214f198b86177c2fb4f178132010a78ac75d0dc112ee26b8610896f12ec03f84b686af026c1ab80409e2717f416787630eca1b02788c5d108a617ba787c48906d6158423c85fd0dfe3c363b887609e1708ac0e74f098ac20dac2ab4f078bda13e4782c7510e3f1d9438f4f03891215a40f18f018bfa1a3c39f87689dff12241b5847e879b0f341ea80829dfb17b430d8efb8e9e3be63b8876e9def173c22085ee821302d40844ef58ba217ba1f5c3eb07da0062779c2a3052106ce0bb822703653bc624284a31ddf0f8c23c4eed886e0f1c7724eeb9dd610e421e8a6a9dd7299c2278a869dd33ba4509844f14653ba621c843d142d3b9e5478aa3086e29ca772c3250689) (ReplayFast.packedGroup 6 0xbc0fa806880cb01c47dd8bbf00a617e400381050a6a23a408d8ba703ea0192823cfbb17920ac4029860320560a8416f86010bf2042c65181350026001c04a904517c606845ce810f0a6b17e45f0818b172e14d40215045844206aa816c5ed202f17f43a887650ec52f267dd82611792180c81582a105be2f3c822902d030e405a822c2492055410e35086818e7e1a0281fc6ad20560a8481a86030bf240fc15882df17ee3eec5ef8261182a2f3c6099041830e09244fe4bc78c02169c2db803f005200ac7d2841314aa28b40c580c3178d40fe3e58f830d5a40ac15086030c020b7c5fb8099007e40ee0038025026a0432809c0a71906328a5f4cbe9149d3ece2fc8a3905622d727d6cfb302c53ea639d86529f071ab481582a10c06009c7a0c03f01320b7a641c0711f91307605280e697d3180c30082df0b26137a5e8c3e1089a121c7c34bcf84423ea2358cf41099d1ab6356818120011ab635885f917a21ab45e78be9029a0b241148a0b05b240d430185ff03fe265c0c3900097d3282c16c8be90462404a5f4ca450bf2298c1648155207e30325e7c6b117d22f3c60e46b198da40ec35685f914c60a4c35887710d361d3c12c8c5d14c217d40778c8298bb172c2f6410f80a6043c08586030c02004c00380a7032a07d409a4c3d8ee61c063b287008d5b30f42eb90350d5a0a4c35886b50d761dc43aa86c90d361aac3bd825704ca062c0d08c5d2086187262ecf8118ba14cc5b884a916a931765b584a9169d1ab62eb86ac987b17e461e8ba10ba21ab25edcbc117ee03b45ed80291f5930f62fc903505261ac43b8869b1f0631b4600814d059208b41118c3d208e31727c1c6010b4e17e42db8259016e030c59985f5081d2f4681a85f917a20a4c35886bb0ee21b2434d874f0ef641048228f8304ae062c29e8b969f070a4c35a87550d561ac43b8869b206a3e0c79f9047836a095a822c5f917423e04821c5f917422ddc2548b5aa08317442f64bd18bf20b2c1618c0300a640ec8208c85029e043c0538bd101da307a820ca450bf2298c81fc4a914711d4e3aa87528cab1954036503b98063eec5f550358bf226143018601206a0a8415482b11252245416f82dd0502260c2e5903b04b21a94364875b0bde10b4229845512de24ec81ec3d309c540ee30186010b4e16dc05b80c3017a252c42b8413026a00c404a803ea0633e2c818503980563c8281bc4c1075e138a5f4cbe91f76300281ac9650bf226144ac85d509521874819c7730eca1acc14946e98eca1ba25e7c0ed18022f0c5e7503181da0962817c1d318993cb6165902a8d071a0c7968238a05b17e44fe82b1132d40ae2fc902b05460ac4559502b8bf2298c1548a0a9f0740941678f830d6140a62ea84a70c39409e63f83a3190d3eee0a58fbaa04b0ac414950238ee21dbc7cc502197fa153c60450158052405280fc3b1010540760139014a03712a45f94bc981da2f2280cc0931fd92f0e05387b897572eac5e18ba502262ea25e1c11b022a2f025d5cbc317ee045c5d55017978e03b45f050158bf200fc02280750a721622071c15101c53f562fc8fd50b113eb61368fad007d30be0e4806d18f21a125d6cc2f175a2ec2809c5ff202340342cd500f80523cda806c09b20170d84023500982aa1302803cc531e66314233ac74d0ce930be0f081d9185d40160a8900384da03a232cc0271e6d038601c806d0cb20382800c2570d4e0a4a7ffc7710d613ff603f82c89ff7015c1b84ff984ae3fde7c585ec9feb01440344fd38d0a3f4c11d4bad83ae2eb2645cc430a1e322a7dbcfb704753c362d185fd1e1a1d02322c6450c393fce27c879b8b461e6c38e46738ce63fc63af86848d331a6433a4fef87723f7a7f6c051004a0192020c0411fd7180c3008fe9804a009c0994fe187563f827f3c3a3074e322a7f2c65100d93f8e3a686cc988300ec01e8c409fc301441b8432f85d6108c1974fdf8bf213027eec3a3074e318c7998c609fb7301c7998c089fb300a478d4fd781220e7411e4fd5872a08f2324c05f047219247e9c75f0d2d3f26013803e9f7f002401f46598cb21a663a68650847b01b432a823d0c7318e434c4bd9809601345fe46638e76198a3cbc18b168506760ce8fc91f9d197e02880668c5f14d40cc419d833a01dc32f419d833a3f4461686030bfe18bc102865f02a22fd407687968cbf06747e882230bf2197a3cbcbd900663ce232fc797058d191e3af86608c5f2ef40ce8fd1185a021c7df8223009207542fc81e903a630dc0098017003e1ee4607811500be191c317865f1fa60b1c03f815502a20dd46528bf5192e028c23a81029fa706743cb8fd18c0617fc7e6c203040e01541148fc29f93067430185ff0bf201bc0388073058e091c04982031f8f081c7e1c17103a53ed61da84c098f31d7c327419d833a31e27d9c06d1f6a19b20e3c053021506762fc81c7033a31a416c82c71f5f01c4127419d8cee316c0ce81d7186e07645de8fa7805e3c86049803e8f73053465141c780e619dc62d819d044631a40eb8c3703b22ef4017803e833b1ee463c82d918d2071c0ce8fa70bf2065c61b81b518923c8413582c88f73071c2fc8f21058d071e0e387b89e4306747d3822d0446312463481b5032e30da3dcc7b900e205540a8814d194a2fd47d98c971e66323c21189ca8f37)) (q (ReplayFast.packedGroup 6 0x290c52f8a5b069b11dc23886150a9a151c7864041869a16448109039102e3fbc1918099211231fc60f9069033a153c84683510082313c4648115176942366428c1f0c02137c64084c916c542261479020902f16b42da852f01320a3c63f8c3f18fa067440b850f0a9e415607e88e11fd600fa810d021006d40e61a690890b5a16442da8bd9069a0efc7f7852f18820ebc1ca807521320a3c61f8c7d20720674175850f00da153c32890490e9a03f436688e106560cec02043bf877e0c8c1d6905521130a3c63f50558c02137c846847521260a3c60f819d0992153c5b150399902023c60f466198b616d42d68c510a5e426c82a434d98a640e462d83a3187200ec04c8bfd21322f6460b8661069a01b464ec0871f9e2ec2627c0251e2d0d362fc84c10ca61cec3868c1718b60e8c04c8c39189a316430b8475095e132464e834c8cc3305c6298c5b074630e401d90990b6a16b4330806d011e315484883af075a426c62c852f20a9198662d83a3187200ec04c86510e9a1b343308c5921120ebc175909b18aa0cac5e5c33b067a3e8462746618c9e1d7c3308bcb18994286041800d01c940e62c98c5518a60ddc1be8c4f20722ec284cd099042a084c61f5099a13231325e5c475179542761ca839f0a5a31f25fad09d17e9427e1b58932a0b7148c0d65047a08e416c62543bf8b320efa84ec54f17c9426e62d850f18711086210841f1e19426610c8c38a09330fc0ce85b50b5a14bc63e850f16e132762da85ad0bf20c8c287852f16ea185c64e501da03a412284bc2cd20913f767ee8c68990f015c6435095839e3132033c11100cd424e848828f19020eb463e509198aa0eb4628508f851e3152846d04b190941368268bb4a1170bac8324b7996f22d8c2538b3ca11331641dc8c50a10f050c0a28c848d331a640364fbd84263ef2842c4971e19205e0ce8c3f0b6a16b4191850f0a5e205c5b88083043e313412181c313b9420e12481ce993b327462c809d00aa087c04150818496020a83fc37d176941f661c8c01175d41ee5da8c0118992f2e0728143010201ec0258013013e02940e98bcb02050dd602b83748a5b08bc29650358bf240d2070c1430096038283cc6151e1940d6117903486e3015c1da8370a0ef02042605075875e1302839c20f043230ea838c3bd09810386051826101c1300610f8c00a0df15347864c8787560dc20cec19d190d41b602b808106e141ae2ff859aa0cf0a3c6294c5780aa08ac0e98017076e0dd21a6c6530e761c346268c51182e316462d8617095e130c26484c718aa315c1a683da8caf195c0365041a082419a834cc7d190a3ccc23a8c7ea00f401c23a8c58a0cf313410b8c8697970a3c60b8113179540868108c0ea0cb153c1b7506380e201dc03350618bf2185c23a88cca08308548204bdb89922f6a827d04f18553f9e08283ca8a5b17e4296426384c63c32647cfe7191e0e7c64b505f990a054c5f5505d8c9a01b282dd047041e31327edc3a1074a3f6a82cc59117fd415e82b821b043a30fa82bcc490432321a82ac5f9189a314c30b847516e93f167e281a4a0a70a3c5f25051851e305a797c1d5039d069e03f807d0bf2162428581a71e5e08fa827c155183d1d0e3b287430b4541361be8c7e923317e41548918a0970a3c62c501d85464072824c5f9140a0ac454e502f84920b7a0b2c07d00ee05940b5902e9fc318040268049009e305c5d88c53200e3f8421184df18aa13243fe5047842a082c62f452d8a5a1622820c21d18b540fe166823ea06b148c2c44fb187523ec234cc699034d40762fc82a914912f9e62f826117cd31e6001806d18f218c27e1c70f0d113ece02a8fc283d305c40f44fa582a603927c1c28f18b53d060b882029e2b029407146cf8d7a1b3a600c05103da073a1acc35908c92fce62e8be99f16095a5f0c64f00d92f6e03683cb1e2a19325ebcc4b051e317a086c055021907a602a81e903a12f3e24283e3094611ea5e4c4a317052f1e7d4806c978308dc1694bbf85520b3a356c7650d65169e2988198806f169c01b8bc10bfe009c01f8073013640742cd45a7806e2f0429ac0271e7107d612c86a50d921d6c62e40698d121c3c32540658ea61b0a01bc03718020a3405b86010b4e16dc0328069081e104c099c45b021f00ac02240658c0618040998feb1e4100de60080b700ca40d430180bd006e2fe40c5810f17fe06d45fd826b05bd043e3018601013204bc01f8fa511b500de60080b717b600da086c177044e074a01bc603006e3d02085c75118b900de05b86030c02169c2db8037005e104c0998069817a030c45740658c0618042fc86ad1f0601945e0812f00d20ac405e88e880d3180c356902b05420b7c0328f830c0204bc43e8bab012a2f1c81a40658c061ab481582a1207e0b7c7c190350c02014c0328069029e042c09a8095178d041626184b680d340d43568f83207e01a4032810501da2f5a082ca450bf2298c2548fb280d317e40328a63148a3eec81582a100d204140a78bf30c2e12945f48bf4820b180c81582a1021e0b7a034cfbb0c0640ac15082df17c2061c124899680cb3eec301902b05420b7c2fc82b1179201945f18bcf20822f82032cfbb1792411c03882b100a6180c81582a105be18042fc81a1173a0194086813500d2009429a406980a6180c81582a105be) (ReplayFast.packedGroup 6 0xb7c5fd907317fe2fdc0468c09009e04f401d8c0d1fb601b4326875d0d2a0b340708163a07e057604d81b51fb22fe2070cc0d17ee302401b86011816137c264836b152501de070804118fe012c60f813900ee409c62f8c1f011a30fc01d820d00da193c3af8685033a41ac04d836102c6010c626800502b9058e106816b0a9e07240eb81d918623e9c5da415d8136180c2ff83611fb2010c0048025040e074203bcc5f183e023461f820d007617e40ae83bd02c6026c0f7816503d230c40b38fdf00ee01f42c4850b034a19c43ae8695047607540eb909483df17e41e984b683d300a40214165836a010c0148c3082c70ef42fc8c811fbe01f40388589175241fa0aec58f183e04e40258c5f011a00ec1068c85074201b4329873b0e1a11d42b886010bf2320426f908d09922d9c25685d50c361dbc3b987710eca1d8435982910a960de42fe40e182ca010483981430096180c2dc85ad0bf20b7c0f4807700fa03846218c63192e308c01d82cd011a058c64a815304fe2fb48158261141e0a3c2bc8c531e5e08f2070c1e900fa01dc301804105be05942dc85ad02ba12840a9827f01c2073c40b81ef04c6305460c8c2d17be304c13081b5123212f2131c1d50b7216b413f901d08e211dc839814300961944166808d20560db4365854d0a8e1d345f1826309791d3601d823c8d97312461b803b036a3ee2328c5b90b5a09fc80e8477187631a45f384bd1e1e3cb225ed01d08e211dc2fc8baf205503862dc85ad04fe180c16f907317ae414480e847108ee17e4166808d20560db45fa8f830a9e15342a38c3904c2038450785d51e190576301804105be059450486cb187630647ee8c6918ce00ec0ae41e98c06010416f816520e6050c02585f903d2310c6318c97184600ec166808d20ce058c64a84bd09820e543a644bd98c6308c046804b0c0618042fc8bb90262205c08a80811122223425e857909863eb20b1cc23192e050c02586030c0217e47d8861700da2a7432680fd0eba22443368feb0262058c04984c9098e324478e8c9283d301040b281e90ca21f6c3654baf8a9a151c83c8a0e8fb717e426085ff0c291d3601d805501020ebc0e781d503de3f5c7dc81b51865019e2618093004a019c0b146cb808205944eb86ca8d9b185c54e46cb8c060b7c30085f90262205c039874d059a1b34365803b0fb6185c623474d8c0618040988c2d185641847e48baa8d9b17e416686cb074605745dd834d822a221c448834d11191b2e6528bbd08ea045444346518c060b7c8398143009617e461d8c191fba31a401d815d18ce2ebc0128093098200ec1d783b918ca318436582eb0a1e19443a686cd00860cec1954baf8bf241dc40bc0550c0617fc7e381ce82bb41cc0a1804b0bf211d430b8a9d02c20574257806d1f521c320f4c04102ca17fc1198a0903d2014404980830c2b0ebc2cd41e98082059430182df17ae1804098828f0c0617fc10190730bf2316c61c8c17176200ec16681150cde221c42f8891111a121423b85630c2a41ba0b2c04102ca17fc30180550456073c0e98171040e00247904165a0ce205c0f481649753009452f41658b1e059252fc5390085205e8338817076217e42608a088cdf050c0258c4b1762305c08a8089059a058c44688870cde0db45e34a438ca601b2504c60300820b7c4eb86030c0204c41478c4b1762305c62c8115059a11d444349d7804a3c8240bc0410c0617e416f907101470a3c05146cb872e01b4048808f1831028e30084df1896305c62c8c55059a11d42648a928083010403b807d0146302436590211802074c5d4800907020df4602835718151b2e11a90588cc34134640463180523ce2197c0251e71028e02080a300e20cba1dfc61709922d9a197c355008d07a60388fce82cb0a3c62a837d1761028e0258041026e31042c88c8f20ae0efc63f8c3f033a31f40b282eb0a1e19845f580a3102e153c626907b03d230c400f80030c621d7c32786cb00da0cbc043904e902f16b461f8591033a31f428785b50a5e180c300904901fa2384641812e8cc330fc2c8819d18fa143c2d685b50a5e180c30080d520be307c23a90490a9e313483d8c01022a04c446343bf8b3216b402085910b6a14bc03e80770b7217e41df8c43192e322c330827f17da098452f828f0552314c8418a088cc3324430085f902a6308c26f8c950992185c5c443bf8b2216b42dc866104fe0efc02c8c01102e275c147907c93af09848294817851e205a1dfc5ad0b6a14bc4eb83bf188a0df45d743bf877e2edc52149d7993e0df45de46618082164403e807702a60a3c4eb866118b1323604c800917df0d540214ba787c63c3a1dfc261077d290e5d38a42976f143c646837d176d2e9e1b58a5a8083010402a821f13af275c0e94a49813a0ebc04149d781323efa1dfcbef06fa2e9a020c0410b2240840a1908718fe31340ce8fef0a9e03fc82440418bf21644810804113ae0a3c63f819d0132153c1df84c106470c8c834908d06a2010c01380251fd62eac46443bf87720efa4ebc0410b2240842d685b50a5e275c63f8c3f18fa067404c850f0a9e415482449d78b224224020c591204216e42d6804104fe17e46268c5318722f9462d8261102e0c8c4eb8a48989f00940214a498bf2316480386171491205e62d85b50b5a17e4628852f2136))) (q (q (ReplayFast.packedGroup 6 0x65a394c5c30c211c861ca8d7d07360e746bf8d8102aa1c82137c6250585058e388816b041601b40b181b513ae308c6108cf11bbe37ec0ec8089005207247e1864b040209bc022811106ba017c0108e048e47125c3874687805e197a33ac54d0d35058e388816b041601344eb8cf103b202240b141a3805200fa0b2c0250cbd058e0e481650d0e0b2c33a81a304be058a100ccf10476353400e805e83fb080430681fc8e4308c4041471180da1c446f346838d0617da38dcf5708f11c660a880e886e7025c32f426f8da60dcc06585030156170413785f305111c46727808d0416275c68181d9022a007c7088029008a00fc038809b1cba1c446b08f151b2a03c472f835b070e395a388c0ed0e2105a604b8ff4803f007c0b4806980be01a40e44711a0063652387c5fd05eb1a9416842f385ea0bcc2e0470d9ef21a6a383c20b03ae05a47e981c88df7122431546f78c5a1a2426646ef814a320c07246e5871619bc31646df814a039213ec6271ea2095a13ac2750b6609f20b2c20b02c91b7601d8fc48d3300ec34c46d989423f8236bc20f207d1b5602790648da700cc79846cd9dd63b9a365c0330329068e01d81a2839301340e441038096040a195c03d0655017e024805e865300f4194432d807a0cb20d4c03b0351069601d81a486df013c1b746c98eaa1d12363c7550e591af63aa86f68d571d54355467f8eaa19fa35dc7550e4118ae3b2862a8d1b1d9434646b38eba4172352c6c90d8d1a5e36486ba8d271b24352468f8d921a4a335c6c90cd51a2638d87188d0b1c6c38346838e361bea338c71b0ddd19be38d86de8cdb1c6c36a46698e3619a2330c73f0e6d194e39f872e8ca31cfc36e464f8e7e1b4a326c73f0e4515363b8854c8c931dc439846418ee21ca231dc6bd0e7918de35e871087d31cec1f446358e761c322fec76d0bf918b63b585fc8c571d8c2fe46298ed217f2313c7670bf9168e3a585a28bef1d242d145798e8e168a2a6c7410b450fa637283e8800718ec00145478c6e000a296c6350005149e11481d28a1300ec7de44bd8bf2190220ac0551e89072e02a81ca86e700cc79a406b80a201aa02bc05706e5074e02a81d2839b01540e641cf80aa073a0e8c05503a1104e2fc862c882317e4314440f8bf2189a206c5f90c550efe2e3840e86f31714284436d8b8e10521abc5c708210d462e3840c869b171c20943238b8617da084c0530211041e029810685ef0bdc791426380523c5a11cc09b1fb10856118901e80db01b472a8e891bae39c401d820d009605ac70081390429059634181c882871a84096c73f0d1d041614c81fe80db0414107814300da37340258deb011a0b344eb8d0b022a08e40b2412b825a183c0954239803600a470a81b503c219220b2cd0b007e011404d835d02c901b601d820f009a05ac4eb828f19ba370c04481d9027a0724342875f0c9e1a5c0368239036a3724014823d807e011404d83551bb60e646ec423b847604540898cbc847733c408b8d4c8473083c04682cd0471085604689d71a46076408a81c90d0a1a243af870f0c9e192c036805f00360084762804506ae0d2c76983991d9504160828dce834f39dc0cec03f008a026c1ad81659cea0e1c7394163850637ea0a1ce47051e372a082c28f1ccd01de25389ca80cf1af436c4037806e404c03b86030c0200fc790807100cd028e038803e80ef009c02986030c0240ea033c135038d01060c58f06806f00dc0868067204201dc0868c0317ee04f45fe821517fe0234166822f202a2ffc0208c07007a08bc0868bfd17b22fe40eb85231fa901de0338037021a16448104067806e04345ec86030bfe01dc0338c7f18be3134051819d0a9e041404d83610086009c01480251fd607fc5d68bab10d904160338c7f006e04345ec807720d6028e2c7909d183e04e462f808d021a411c0208c7d007a01b4329873b0e1a31346409035077a321423a84c9211a12b42a5855106f21082033c037021a419c01b80770146058c147809b0c060b7c08690471896316c60b82cd00ce0d446278c170c0618042fc8131069a2ec2033c10d1896305c166816518b202341d1814317b217e4628803d00da19343ae866d020a014403384b6820b312c60b803d059a059462c86030c0217e409881050cdd05962fc84750d99058e03b80a320d5057603880750981028e2c7803700ee180c16f810d206a0ef405140778b3201dc63f809919021984012804306ba0ddc63d407780ee00dc086906680ef00dc03b828f0132043464e8c1680ef166401b810d17b201dc2c88143051e0434820822118b631541d1815d18a2323429381ac82bb02642fc803d00da19343ae86e11fce04345e54077806e04345ec908700ee31fc6268c1f190a02641d0847502ba0674820854f10320c8c63e908b0dae1d7c327806d010e3f3c5da415d8132164c640837718f60386015803e80ef00dc0869067006e16440868599211e412c30084df0bf211d41478c5b077e305a020c3bb0a5900de03b8bfb007630240278041180641cc5ff860305be2fdc09e808d01c200dc60783a300da19343ae869502c641aa01bc08d18060b345fd803b006e05941cf839706da301c605909702ba097c0d38fee82cb013c046813d00760b3411e81d502ca2ff40f7c0551e1505960e1803681c3010403b8c030c06) (ReplayFast.packedGroup 6 0x3fca3e4c6890ef11e36217902907f21bac3ba453589321842069c49906a1033606980070199067e40186850f1a067c29a88230fb640f23c6c7d70f1914d602587d70d0a14d441c804f177a20523c6c66900921f243c6804b023e04843f9815910451fce3e4878d17f220d422c80c50fe5200e40b862d0faf2fb43e4c7c9033e2fe42a188348f9320545fc88350a6a20e4025804f10561f5c14d8be7104612142528bbd0e061a1435e877910060f8c8148f4b05421f2414082dc97cf2fe441a8815085a2f9a415c42d17f220d4415882317cf11643f9848701862eea415c535107210b4025804f090a12945de87010e2a0584267419f97ce067a3f1c6bb0e691eae2b586108ed7170c190c29d0ada184218bc31700160c820cfc7e3033e1fcc025804f17521daa33fc6710c59067e5fc88350a6a20e4025804f009220540cf84830932208c1e38bbd0e0a19441c785651055067e40a853510720efc1ee8beb10061c0c34285d5095219fc35e8779087e109c30e80d50b7e16c45fc88350542037c3e4827f0f56067c0dc818b105714f44154c0b8abe1d82602c6e90e3e13dc2d083f697d714d441c804b009e0f745f58814980712a4240429585520a525fccbf917961d42600c18104ad155e2b18d990c92155a5ffc31106d92fe629a8c5d10712fde155826697eb18a4330855897db125c3c64beb890212a44014be7816e2f8e3df8bdf8d6a3d4412c4bd98ea617b25ebc4331f0d2f2e35687be978f0c041a84bbd894a11f25ddc04b009e14a41f087030dd60fe25dbc5cb0bdd2ed611482c6975f05842694bad89de13b400c471189221c425d5c243210114d629a8ba98e122a7634b87bf8096013414b45358096013c29a87f30ed72054294c4870a511d9e2c1858101060f6426f475f8b06020a36dc06505a114d63b38823153a14d420682a10fb6137422c8803106a2ea43b545358bbe20d42f387c910061d9c4118a9d0fb617e429a878d102e137c1e9875f0fc61b6c21e87531de91d7e02780490782125c1c745358b8e01240268ba9175618442ae856b0ada14d4415875f0f7d2eae14d876b05461f5a5d4c6b50ea63bda29ac55d0a692a76025804f094220544018a0987c6120248cc0c5024120ce34781e4903310cc39047db8096013c24184990fb51d9e3b388178ac220ca3edc8150a521fca3b8c2a105a11dbe7ff86648ecf1d9c2fc804b009201343b78483092212343c687f30b8e184414e87bf052e1adc09681e5030e1eaa3b7c04b009a1db66cc8fff052d1dae025804d05291da6124859a8ecf157424785350ecb19246cc4761809e0134295475f8e721a3c0f281890f551c8680b85ee8e23012c024815b023d192e1d783d9010514d6027804d0ad620ac419852b89d21562294c3e108fd0cbe003819485f700c432f423b8b8a0662100c49b0269021e697850f1a49007604c80e08037007400d8deb013214d41978d67007e011c68580f3005639dc739835f070e39d200dc01b010e021480540878036021c00e40e386be011a043c32f010d017e294852b0b81007e24e861080371d7c109801d0036007c29a805e803f02647e482130c6202641978047047604ac1af801f07a6234c21d88bc803f34ac00f8e3e803700743af85350426006c02fc6311b8634fc6e4832f19ba046c00f401b8c62084c0b5803b0036275c11d8760803718c404c804d065e00fc11d800500360a3c17d822305b2038c127871103aa07247f88fc317c2192c390820100be03b466747638bce103a3b0cd1d003e389a17dcd23003e38c217cc2fb05f217023afc01d0a6a007404c8dcb1ac2379c0768e4f1b2a0a3c0718e548ebb0bcc18c4755819e127409840878eaa021c0478d288eab33c40458e0a8e9b1b2438184788e971604207474987c211e23a3c14303c505d60ba825a8e8b14f4146473b805a3fd2071c0e3000e00fa39bc15104460b6413682c08e2304e40a08d8c8cb3139c27e423d81020f6a10ac02d0cbd067614e856d040901b61118155149100860aa806c803b00740108e8082c7054410a4021803a0084737406d846235ea034c3b9066d008600e8dd10e2205ac106806903b207247e18089009a00ec00e816302721cec32a801b00423a847b48eb507323aac1a5804480d300744eb8d1c803b01b44eb801d1cce345472482131b9e37c408a8087003e3874014819d1e2a367c01f804501363a440788e9306b601a20cecd151c92084c6e78df1022a021c00f8e1d005235a4079803f008a3a4c04d835b1d2201a61c38e8a803f077400f401d93ae01b4388803b041a1cdc046819d1b9a3374026816b03b207247f8801d1a7e3c546c3813b17c208346e68cdd02d6007469f802704790076046811b003a01a20d3c5fd0d2e0a420cec6591a1606746cd8f1501c6359c00380f3034d067607680f11ace39dc013819c8e83095c39fc6a70521196632c801b0e821cfc00e8021008a1d1478a835d1b5d1d161ae8d748e7f1cfc66780f31e2a32f23a0c65901e2006c046820d0e7e076408a801f004201143a0900f06ba3b623a0c3631c7d1cfe79b8d2a8cb305ac106873b0cb240146674659841a05ac39d80ed01e232f432c8d2a8e7b026c78d473b811a0454034c1d900d11cde6e181631bd51c466e587111c8d1cc61d683308e5f165430841fb83f607e4308472d8a7a)) (q (ReplayFast.packedGroup 6 0x315c60785b50b5a409a05ac14f01690e3e28e85a883371a440cd8049009e15b42b5838f032e33ea1c7c56b0ada1a2a0cdc56d0d220124026856b071e01d481f8375002e002c0cd438f871e1a44024804d0ada15ac0cb87608337066c3b0c68b19ed0e3e2b6838f0012002c0e6841581020dd21c7c415071e1574027804d14be40d40cf4691882a1a443cc80970c16137c1c7856d0aba013c024804d0ad6345473c8e751bd613243dd876110411ef62d0847e8f3315b481c46918d2201d47fd46918ada41047fa468b8f32062c0c387bc87233ffc3df438f8aba013c024804d0f8215ac416818f03ca1a2c3488f570cde0e441c7830b060e0f043fa87e51066201441250418016015a419c60b106540fe0398075039a3f1e00b8374882b0dc420a804d009e0124685856d01260124026804f2072342a20ac56d082a345603981ce882b15b420a83710ad640e42cb81970092013c67d8fc70ad634540da8798a0770ef41158082a07300947fa47998f52063c3cc503589d62fd2813c50f0a5e067a40dc66704b11f062b687c0900b013c4028ef11035408e0c781e4a04302dc12e483388ae136a3b0c761031e20cc39c501d818631fa80ac4590645404e15b8e88a01706242b387f2a00f08840d850038026001c0cc4dc782de06ba670c0971fd906a60b581a89877338461d8dc69fe712641df4ff18bb2173c2ea8b9e8f1b03143c64fef86162cb205ac0b51945059604981649f37122c7cd4f738b963dca20ac17708293fae163876305813f9e7f38187031621aa7f3c843031e214a190c49b06413f8614d82dc8b5316bc2d485b50b7605e411081ac9fbf10d421d8441163d3f7604c8efa9fb7011c022807500160cc27ecc56509ed395e2e684e71cae17b21c6c48f07193b4e2878ed29faf121c1f083f69ee73dcc30c4ee782ce3b9a7eacf910be120e641c84d29fa706541bc4fcf8b8e170c22f4fc78092013c6814ce18236044c6704fc585523e9a7e1c5bb069937062f58dc1068d3f063ab85f09f7f070c7794fbd8b9e17ba7dcc15b09a53ec625084dc9f5b05ac36e4fa9994a13fa7d3cc1718b93e660f08fb69dcf06d47734f979fee09627c3c48719153e0e2f5854d0e9d3df6350868103713dee274855f09f13706336875899df1a7412e4cdb99b6370408b8cee99b7046c0898cda8f5717143d54f678b9618627a9c2a91f313d160c582569e733e5c2f84f358d3e09626e5c5671b953cc614c824905c53cbe24286449e5b15bc3084f2381860ffa790c2d90b223d7a78ec67504ad205665282568e2720543894f1b85563e041678f178d4a1dea78ac4b908193c2e2ec86831f1d3c1629e81989df70d8c0234ee7841a1b7276ccf7b05a13b4e10d81a49d9712741a84e77804a39da762c02b1f813a4e0058011002e0fac1ab4e9180ea01cc31285889d170bc41ba4e898bce1042740c2ff0b8106a610981a89cef024c0214e73862a00cc1bc4e718db617c2737c29d026208040538ca29ccf18a433085529cbf3c24382c6610e093976324869a9aaf02f406188aa9a63355c6ad841d1a61395e3a8871f09ed395623d86ff8dfe047a724c58b1ebd391e2be85e5081d38062b28e009c7f009c0224e31861238741fd85a109fa389e65282589c3b1bc470ac69304b5384627484f698cf167c6334e0b8936137a702c5e7056e1032700c30709ed37ee2a98fcb0c311e36246878c9be3183430581310e771cec09743938c5219441c94de785560b426edc03100d5376624a80bf18fd37462758f0c9b9f0a8425ec5e5097934160f08d049b97062427f4c7b8ac231ea6e4c3050cfd370e41c84ce9b5f150c23048198b9e20626cfc5fd0d26327a6c6c5671b0f17f43498d7a9b0315c420945f78bee35fe33883f69af7063c12b4d698ad218aa6b0c4b9082535362b882a1082134e66a38d39022a32d269fc69d04b134a612c86930eb617ba3e1c5610f8533d6028800500aa003c0cc820499e3115c1a84cdf89f2329632686a098c30a6402880550492318264fc0bd04b1324e14d805100a6324a64ecd45022a32b264bc5690e41325634e82569927126c0984c9186d6154a647c36b08f132362238c8b87c20fe2642c00500de00fa640c5dd1ec531fe1ef843507f131f61b58e1498f713a40e18c6986d61562633c3f918cb0964631c6930de11d56028800d000a014c3aa812a8a3314642e04c618ada080a62fc6290c9a13da3b2c7650aa931361338c4d0bd9313e2e88c4e98b71ab43544c559ea61dd2628cc4d04cd313e13385ef189b190c3ad4c4b894a11ea624c5d104b2311e3868266988b17441518f7c9887046c0898cde98831b243ba467f8cfe0fda61fc60f05c530f624585fc9877045c67a4c398442308a61bc947060e24ba619c59d0b421092618c5630ae63d9a0d3c5630386069a616c17d02fe1702615c7010e2a133a611c16f0359308602783a10d65307e2e9861a98330eec19b4c17a0461d3a60acf050bd9304e27484fc981b0df41bb8cb897f3405c77a4bed987a11ea5f5c28306452f9e01980ce90731a24316457b8a9e15ea41ac0550452020a059c0b3194503ae0a580ad01d507de0fb80951fe920ae7a886c290470ac477a8efb0c39205e11182c89007200c17148159df21862401c06d09c51fce27384f88fb70f7c21783f88f1b0f7c3c647d789ce) (ReplayFast.packedGroup 6 0x2f628c9cf5708f546460b08dc29eef0c141e384431eee3f5a70fc187046e387a7a5c3e309463d2a3edc0c318ca1f6a8c7c3c7218d463625085530ae242ea8c5c5d315994626009801707dd42f606190bc897f01d425f51878c561dcc30c5185860a3cf28c1c187208142de25090b6a30303ec097517fa2862eea8bec44d21b545ee250840ca2f305841694b0d89262c328bbc3e106d6110c18283c707ee0e2c32886eca2eb128472351738ba240b28b8c5690ac2265a8b7c5690ac2271a586c48f09122c328a1c5612285312e1f08c4a93d315842b489e8a2db158458e516b894a268a8b4c5d10b9a28aa8b3c18704f9113e590844f158945962298b20a18717441324a79a18629e28b1c237059d45865b283e1163d430e2278a64977b430c5de84531fbe2c22861d163218645828b1cb01163e10f455d516195ce10c45a4515f81ca09d28aecffb22b70ed41db90baa2b3119c1a84ed7888211545644e039c063b542648ed6a2af17bc8aac5d10b9e280a8a9c2a1081945462e785d11465453e04084b8a29b36647ab8efea29712245fc51498d26123c2fe49fd8ac215a44fe51478872113c56950c788a2431a8a2c5610ad227ea8a1c56913bd44e61ee9138a283129c542513f8b9e10f4390513d8ad61ca289dc3dd06a111ae62e810b0e9e3be423590e2a27341641a6513783023fe289ac18704ad44ce246848516253e7e2538f9e8deb1a7437a51318e061af47a5512f884a44b635e8702a257409c2f8512982b20472893c5cb0aca123c3905125994a1fca891c18f13b941a62529068a2430174880511f831e062c47c5099817a055c84c511d8912123c5b2511b8a7e119a88ccf0f07c62d4288bc53908cd44565b684851701444e127859aa22302542cd510f831e062c480510d895212945a4510b816e3daa884c48f09122a4a883c48916c144160c788f6a20717342e78b58a1f33d4435d825b21f213f2880c0bd1036048287fc03506352f665ec90b0a1fb27b40c38972a19713ac86549cd936a10f44e650fb830e25aa86bc55f21ad43e618080b7069943de66f825ca1eb125c24788d4a1e3123c87850f3892e2142878c497119d43be247849711ad3f2e2478b829c8710e458342ff8ad60bfa71cc57321623f2c60f4cff9c8638e41c38cfe8ed315b43b44f919f2217b260ac55f182a3842876c3e3161143ae2b3862a9aff35fc39250e987be2cfa873c18f031623ba361c6bb0d8543962e68720a1c715cc2e986188cff0f8433f50e18616301286fc4a916853c1e0c48f0687570eac7fd4b67890e12345b350dd88662d2a86dc0c318cd43662b2862aa1af158c4d350d5830e251a869c751017a33ba868cc6507fd433e0c58902a08b002482250cd892618a2865c325087a17bc3ab86530a2543262ed854c99f713ac2b98cfaa18f058441c50c598ca16b2861c43308922b22860c18f217f2fa477a50bd98ca407285dc5df081d42e685c86a104ad42e6274864d09f1399e2b88e66a15f124c85750b7881e15c42a9406b805e01aa740c3df07f10bf617e8e80a16b18a433090b0a167158408550af8abe42ba17fc01700160bfa858c4eb0ae6154a857c30b215b13a462f50ab80ba07927e9c5650ad227c217fc2ff05e23f4a18cc3790a7e0c62854c0c518cd429e24b8882a14b056c3874e159c2a1c9a851c4e920730c2c7ec4c6798ce34a2445d039111542760da82cea137172c2e788c0a1330aac79a5097818a3daa84ac56114bd424e2e78a909af317342f643ab875635e2848c18b0fe5423e0628f96a11b179c206508b818a096281ac5612069415682a8b80a113158439050878aca1c82841c5610c550bd617a877aa103062c83fc4e90abe3c9427c507d8462166a83dc4e90abe399a83cc58f081d1dbe3b787bea0ef03f444d5073a04e17ba837c5d509521912835c159111141a62538b38a0cf1ad42e58f92978f10b45e35065854630a2830c2ab18513d667ac8296a0bf03f414b48238b9e208a20ac013002a10540e94fc780fa01fc7e3505d8ae62da282cc0b704b1415e06182588a57157c2955055885e2d42829c5d70556186a828cbab0b35156e27585d30ab5413e1548c5d1eaa0a42826cf590a51412e338872497eb1c1423f47bd9b322fd47ab87bc8a5f17942974fc79f8e074a613cc270ee941262198449159d411e2198b46a0832fa42f84bd98b962f6439a503f8ea217c2743c69b04ad37b67418ded09923a1a81cc1a104d1409e67787509cf3177c3a54e75971612945bb4bd787be2f5a737cf510e05395600581989af30edc2cd4d15848e081a609c2970d4e095a2adcc130ab5305e60b85ee99f70c94289455b89d615cc2ad4cf789d617642a64cf18d921cd42ac4bd7818a2f5a646c3251af12f5e2e78bd698531b6c77a4c278ea63172609c6c90e69042e315810a981f1a5c14b4c09888611145774c078886111457c4c03818a2ff670e83fe97f7177c2064bbd888611142178ad0905b20b426284cb18512eee2e5872094bf405c2f848338b9e1c82416cc2709923282412c28518e9208e21c8720900b122c72a47f5893639ba3f2c5d710451f6e2438c8c8f830f8c6014799890a2ef236bc08d0dad1b561d186d48ec3126467846918abe304a345c2ab1f0116b624687da8b53121c5dd451d8096013c6048f33180e01345fe810d17f6)))) (q (q (q (ReplayFast.packedGroup 6 0xcba178cb3f06d62d6a122c29b1cee15ac2e282450c2216d41bc8019826204d4029925f014e2f0c01a803705e200623bcc05709da0bc41bc4245890615ac73b829b24e614c412282dd05422fdc22791611c061de49368c3116292fde625855b97ee27a45dd8b8b0ab627aa5fbcbf724ea47ca122cbbd048945864f4810b0ef22e2c2add161170e2d940e1855a9c0711148b7810a848b39dc122856b053649cc2418c4b93fa297c59a9177171d09162988245249a011a122c56b1cee0a6c939848324ce11a4122914523e6459c932424597ee0a8416f84b704892fde7d384a522fd091612282d90b32073c7018c4b17ed49a600480170631499e934926b24cd49d693681a716ed49ce1248206a2ef2e8457e917716f5156e1b5855aa4e30a24798526f8b1e138a936d14523e6129432285d3034e2e6a7b7cf6f0c35492e12481ff2287149c16f4c4ba4d231743a887010b961c848b79143051e312a8f9c9e11392492c8f95265929a49944c1526b93d6061c4b8526993d22eea933cb1f15ce2d941828c6304ad497e00b801319461ee403f8375006d456624e9158a4b316dc308522da21a2cfc2538b64a3e73ddc4de516b89361372239c6ad0e8611cc14941c1838231e27b9cff123e53c0e16781d7209d39f623284e29cf708b40d64c97846216225fbce7d0c2e39ea590cf7313fd29e62eb8bf68c3329e4586922d24be172c5908c970c312c8692c818722d626924f6c44f164227b44fe8a5f1e05498615482d0a1db49848b14bd98ac62f62874d0ed21d22c52386c2570e1a2fda932c96722ee24f2931c2a90d3d498664a86c0a4bf2fcc916525d9422285c2228a1e98a3172c6288bb6a4b724f41e38970a4b3248c2528920a4af070c91752558ac22cca8c7c48f231d494e0c38c129e073dcc55a89871e062dea76bc4531dad494689a891ca49f061c0db4c318886301c6188af4a38b0aa45404b21a38a2c828ddc07300e20b1a872d24d0b353dce0e18ba084a709441294779937a27ac22189c88c7f18fc4ff461993da18643bc8fc513f615cc4fb4779a37626aa30ccf7313f627dc30c89eb228a13ac2e987791bf527b64f689ff13f227f424790e4a49b01cc03a8588a49727ac25289e084a7094c00c5249875e0f6a923c22f0359491635780368c3f158413e46198c32187c2e982a9155d1de63bc86891df2123c266837b1b31490e0b09241891e0f1c269523f87b6166a8bbc56122ed483e909920ea47b0f8c2548f8ea45b2c349168aa2a46b2fa45db444fa47a48d42274a7994f229cc5408443154529e653c8449088a29aa91ecafd166a110c5c7523588921114574522da46a48b291dce9d1d0a0b346ff523985520a428cfc447233d48de25384a512a10bce12a82f2a46b2a6c2528aa2a4671aac3ba40a9815202ac2e0523184a609da917c25705521cfa34fc69f04ad48b654d8a811eee29ca76dc3c71db5440e12b86930eb6440a915c97103422e1a914c48920dd489e04180610fe948962e7895ca2bf0a348af51038bda317488152238b9a2d62910c2a90c793b6e18284431db5487e24d8610984f309c7b3521d80c2080a90dc2ab1ee9486614e8061048e080a90bc9cb087e26ca907d20f1501484e2269212a4231134908521594ea10f45485209889a4822909c44114ed48462208afea40b4814225843515a1483e21a8a8e8c7f18fc4df4b5d95f610f45ae520d888211544d84bc78ba22f1a905c44d08822702904c441160d41268248ac1087a2c1a903c3e1090e464a902cb09087e2b0a901c9c9086a2752900cfa904ad47fe53380df140147f62448adaa3f7122431351f9a18228528fbc4e91c0147d60c78bf2a3e7174c5ab51f1831e27da8f7c4e90aa53d262548f48a3db037c6d551eb89121c827a4c3e31e91318e6318fd6a327464c6cc4bed8baa12a41f18bed0c3147a624484931629372e1838dca9b4f17d46d351e78966104a3b3c49b0ece103a876c3e121d9479624e83bea3c711045a151e18e0a3bfa8edd1db17f1477e05b83bea3bb3d3c17151db885a442c1df51d9887228c28ebc5530e0a11f28eac18f2173157c85c514d8912453289dc3012275474e8c08bce9e0f13a42af8f06982f172c60b4f839f0613e28e8c4a71f4d2f1e0c785671e3a0f740c785d104ae1a84349864d0eb613f45e385ee8d1b1a3436051cf8ace157c4fd4fc182c21c3a40cc49310313e0e3268fc096cf17447c1471ba3261a6a37ac71b0e39109e12c86f5084d2c865b38b20a39b17541f184a917da18728e5c48912bd47265fd91af0971433e0c790cea1f30f7487c5105831644128e3c5dd0d9147162468485162d470e2cb82e2a38319b43924f03830e08dc7814c2b890a10ec6158ef08e271c4c26742f585ea40a203bc4a500ed46fe3458f6f9ede095a8dec059026145062529140a37715cc4d451b9831642e28dbd1390e8546d64158258a36709748d8c69d0cb546be7af83bd17f546b61da84b899bf1c142a9477199be095a31bc4a10ee22fea1c5c36b0715000e31b8002a357061c49b51a981863daa8d3c0df139d3f4e2b08fd2a34b28a406f8b02a2630f8c2519131179d468e17c833889ff0c2c7eb904b09fd468606190d0a33f114421d8ab6a33b112c21a8ac8a33715c48ccc4a12175465e040822b1ac1465605880e6a25b44b4778446b88d6) (ReplayFast.packedGroup 6 0x2af28ebc5c30b8e02f44584f09818622c25fad1d706d63c242d08bf4a3af15841b5848923ad4a9e0e18296a54b062c5f9524fa086493a951c061040d4a8624a8f6a803f171c14e801ea53f0a841484f95831e49f2602cc051f294a760c5927ca53742ec0368f5e9ecf12947b352998936041a94ac60b0c1e080a71cc0251c711bd624383e109d20c2c7ec836b0de936f61588290991f0f8c6474cd5a52a36f466a5297893a0d3294ac11b19a94a4e09e808f0cad3fde11581d29bcf176c0d08ff69b7f0eb419b4d4b9ede1032676cf171bcd336666c8117022633b266cccd9023636fa69ecd3d1975352600580429a8733046a181151aa134ee69d81151a9134f66a581151a793356675811319a936f608b8dbca523062c0c3899284e706c40d6827302f102a605480caa51f0a6c0984f8b9f1644d20bbc17720b54a36390928b8ba2173c5095289829e071a943c15301d14a16026804b19a50c6e00a831a85e7005c00a82f2a5073da427140e38136038a468c8a31132129444b487990f221440d088d0844f05dc11381aa9873009c067438f871e30e41bc5281807200ec13441058ada0412117c22f036149fe0618d3ea4fb3fe42ce8770a417031424a8c668df3126437c5203816e3fca620cc410c391c2e9059202895b12b408186470e151dde3298776a4f7063412b502f853240ba93cc49714bd1c362eb870ca4ef15945ca4329873e0bac19446d18dd21b4293ac2b7051149b62b68f28a2f70a848bd526b891e49a60c5856504f9499e24690bc98ab175462a9028a4cb03ec14952239e2e498290fc2a3052548561e08768a3df123c3154bcf81fa2f3a8f5c49d1e8d46d614d810687ff12541ff518581da0b4289fc69d0a9a18ac24191389fef0a8c132404189ce17342b280409f873f0c1bc4f938abe47ba708c5f90f55296e2af8e10948b00a47c247c9899a1f2430e4247848e090404143499f2647ea05fc349148a02fc5308ff7145a126426f84e3147212842168457143a3e4c244870307c611ec07e887d14b60a748b8913e94b7171c2fc8a5b0c213e4e2e78f92817f02fc22c8a2d1fef28e452284872179296e2ae8626817f0d2427184e10906126424d84a1148a28b443e8a3907c610d405f83f90dce3d5c7fb47cb8bbe103c1188bfa86930f4c2c783488df7009c02146f988ae13721a4ca1d0f960f4451c843f230a29842e783c10df6104c25e84a114b6291419283e3084a1be432783488df70f641e885f90f960a847b78a0b1dee1d443ad86e90d4a45241688a2d02ae171c37d887d0aba45c414e921ea30b0f642ef8f5f21763dbc26c8bea8b0f17942c384108df71bec5225149892646128a3cf4f23ba18342cd50fd896a137a83ec81b1f353fde07e847a8db71b6c2f64ff1817a34a23afc5810ebd3f16111907c9ee712cc3a54f6f85760ae40414f03a36a4982735c15b0922133a732c4a51f0134560308d149c73024c7fa467f890e19fa3efc44108aa1f7a6f4c5cb1ee52f6614d82009303123c411419387da328a00cc019053a39dc4c081930c7d2d76151869e9303006414e8e770ad6141c3a3c01d040d1bde2778e168c7f15ac102820706f2090c27781d28ab73fc49114557840a081c12181d28a2b129c37b446b83861db200cc531003107d61548f6e803300640fa91450a2a1d1a0fac01903ea11ac90a855b085a155c5ae863f09c613741e8828d0386130403e8e0302aa073c7328e6b059a37a2235c0190ab607d42168557130211aa4fcc1c303c5278e7d88fa688d711ac5ec818717e526067d88fc48aaf07d42ab863f2292451c5c490fd0b9a3fda2abc0190aae3b5c0fac53103ea27f400c89810e8f2ad44ff8987164208dc0c38747226926064f189810912460c4b449e393f2278c2e691ea83eb00640fa8557a28a14562ab85149a2f070c89a8e5d0aa9155e2ab82a921da25fc4c1896706d638e22abcab1155e2a6c0e1857306d612242ab41f5803239dc0fa8bb70eb61a943a8869d1e062edc3a8869d226a2f665ec892106d624a20facbb70ea21ab40fa846b9352268c4d5856108d507d60fa8d17228548fe1928b5ea1db061c8764f0385523c0c12b51f383ae0b3a4c0c7210b9a459c4c05149971e261c0c39148a2ff123c13e5177859e095c8b0c1d70521387e1e38e1ea293095c2b49148a13b06f482746c7837a0a4228ac9ad120227dc4fd82a90ba613ac2b9861b0ee61dd43bd869d0d8e1a9412b909d0a293aa615491629cd3060413e4e178ad649a2709c2450b35345e07d80b7025534167328d051c25343674c8ea70c2e3aa267eccfd1cd2345c0ee8e2099fb33f40eb81e11a1933f667e81d91c2d450e154829297b324a45ec8926a1fb43f412b4faf80520112127c033026901e60378079049d27b610f81ce848b0204122455b893a126c5de855a8c33070c148455b8936006424e84830a6227b430c82a90ab5380e03e8fae989715a45dd424580ea093a00cce770ad60a6c122849b026204d400c8bc3205d091614d8e770ad6091462592730327064c0224c4b8ad6127400c46cb85fe0dd200cc5c5053618442da80190d960de25f3c17103a11b2e14d8131026a497c3654245848a0a6c73b856b17ce09240c89143040530c60398081247d2f9e122832f17ce09141978e770256328c03881e897ef070c609432f8026)) (q (ReplayFast.packedGroup 6 0x34039800700be0b945f78cba80bf005402f839d074e32fc1a78cba80bf00ec1e58067001a02b4654804b016202bc10480150caa18e4162805f196e1b5c655405f810208a4658816b1da6017c65d4067815a04e4654405f974a2e8c04f400d816202bc00a8ba51746052c0b1805f198a019c00681370296020c042828f196e06ac65780ad1952082428783a7047d017e107814b051e32dc05880af002a2e945d18c970a16017c65d826d00ce003409b814b010602141478cb7035632bc0568ca904120e7c11fc23f027304e4655423f80961a6412f8718841f019c00681370296020c042828f196e06ac657803b015a32a40258209002a004c3128cc3028a0dd465e83a11842195434a82c503a632c4284825f05820b2c7a7823f1965019e0a580b1015e00545d28ba300ce058e65d809f86aa146a033c28f196e06ac6578067065a3312033ccad002a02b405780b10296003409b8083174a2e8c0d58caf0a320e94042828f196e00ec654804b0412027c10786251986051452186570cc618d4033816304db0dd465e420f826e0b241368cb482c70514175847506de040c2a8854b092e325c30984210961052e1478cb7035632bc01d80ad1952012c104809f000e003403a839502961cc4658820f05ce32ec1968cc502c60ef41db8cbf198632f40a284750dc60bac5218fe50cae198c7f1806702060cac194836f0a1a14441d6432d85ca0cb2173c1ab195e052c3988cb1072a01d401d80ad1952012c10483b907660eec6618cbd198a051423a865700ce0b9c36a432d996a1cdc659420f8e6232c40568ca9041e32ec1dc83b30776330c65e8cc508ea153c4b2420f841e32fc0d58caf02961cc4658816b072a00ec0568ca90096082404f832d198a0ef41db8cc3197a051423a86e305d6290c7f286570dba198c7f180670a1a1444081832906de0eb620f854b21090cb60b58395015a32a410480071da6143c33c832d0d9e05141958cc305d60ed465e420f82961cc4658839500ea0a3c65b81ab195e02b46548209001a0eb40b183af19763314661850f028a0cb20a5c14b197e083c655432b872a01d4195833b00850e9620c8cc3074a0ce465d4419867232ec319839f19790a3e0568ca90026074c135c28f196106ae20c81aa843b04dc07441ab802606aa104cbdf0412004c0d58bdf1972331410e826a99732f7c104801320b532b63988cb097bf32bc1098cb104121cc600981d282ef04fc0bb434f869e1cc25edc13701c90e6e112901e841b026c023414b811e32aa09bc6e117b632fc1cd8ca7029632a40258137041a32bc01d8cab011e054465b821902a6330c19d817697b70d84370c071008d1ace61681d287970234655420d879601f41068cb487970e6c653426b84d632da1cdccab00e203c402383631981083e04685991965083613881ab0026039a105c0f1198105de1cd8bda827b04f410786b2827705dc09d8cb282ef0074606413b82ee04ec09c8ca71f7632a20bbc177007a013c1cb808f0d661b84105808f07963302105cec5181905de104820b041a08446588caf02ee3312371c33d197200ac19d8044883309c465a434ba08a010a135c26b19690b9e17582e7197632e41a58fa0865b01347d642e5836a32b41728239197d0b9628783a70122403c6608cab07960d043718fe306560cb417282eb08322f7a967c2f719792f7e65e86331985147e5ef82928a33147c28c461581061d7c30a874a9a7311342298b1899ab335469c52b38552253a70bca5905462aaa6bec2a90562281a6bbc4e70a2d2f3605e80c310c52ece1f18cde8e0f30346bb44cb899635f41c08cbe89970e1c1bb8cbc863f0234383417b802e05ec70b831e81a3132c12480d089974b3c12485c71872170c1468bcd17ba31d2068c4cb01c6275c76280d125662eca265c5c305190f2e1cc84cb06820f2a068c5c3051a31ba01ac03501a120962e18824979b170c1468bcca59f001c125803e86730eec19c52cd88662b2a965c5c50b8e0c5a2bdc2170af522b606188aca5934b240b08159108d4b26491815710a11bee04d86faa58f4b1c452844b11294b1e21f843511254b168738924a5870f8c2124bed81fa2fb28c5c5d523154a8604c8046a29b15848a64f1d89d2174478e4dd781fa375a7aac0c52541350e77a8f551de530ee61d8d42a07b115c81e52c189364ac2852c49908ae2ffa407c489091e203a0cec05100aa06726a2c4571fe533b6676868a88d7158c2354cdf86d6158466f84789a6f12448524c478bba037c6234c9d993a34da673cce71b76045c6a252bf82ae02f46a252bd87c611ea69ed04304ad336e66d8d3c9efb3df412d50278316409c62e4255802e005412a52bb8ada1ca295cc56107c60dac8e387350aa54ade2b084970c5546e62af91b8a56b17ec94e52af853a4aba958c5f90c21475e102911f812a197a05dc0bb04b143ee2b2927c82cf059c12b4c1b8ba23fe2608d11f21f627923cbc79712a52f7621686070c12170c07780f323ae11342298c1b17ba0a34144826d05be18c404c8c11008e40f495852b3870e31ca958c5c50b8e2c640c58944a3af02dc8eb86070c12275c09a51d78186475a957c24705bd4ab680b8d789937159c7ca479b8f3613da612c42d105a309426384cb19354aae2738c5ea15b157c85652a98ba21b6a604cae11812) (ReplayFast.packedGroup 6 0x4b8e05b836ca07b126481e52e1894618ba710caed034e26da2d5c2290b55353e70c85f51c4133ce943871917f5339e06f870c97fb17ec5fe4cd1893a0db23f1ca5b0fc63e4a64ec1c316fd045e6688c9c822b339c08b81151a9d339e006811319e5235e46188b70952235a668cce70236044c6684e8389320fba044c0891a3e024468940898112022c74152df80de010a347c68f13f14b760eb8cf8a5b7103c16452d9910203f4534462f87c62f6a2d3c0290c5e010c0398c2302de169a66ec049009e337268ac5cf1a294b5e22b92d589320db2317c029007e01cc611816f0c5d4b4e07680ef1c0d3b7e20884c0873b10cc2228952872f0e641ce83971dbd4b460148198a1e7123c8794feb88823ce23b6c3d90b35084e7f58412839315943b6416b82d6084c0e4503b80aa40ea27dc4e7031613ea86fd0df17054b3e5f485eaa52b3e9413f5285892e124c4495273a4e610d42268a3aa4e7288c2208a2ea4971ee409552059dae10ec57351ed831e0cc2684c04d00923422821d0430375478676b8ad108a22d221dac14f076a328c00a8374a39f473c4f9856317291b460c591251e89148e1f180fd0a450d162188f3d0da20d128e0c493217933de14e88cb091222fc473856119ee36628d8c5650316480267bc3e31eae323c25084a911d6391c67b88e29c03139c700519f89423c3a8cec2bd0b0d465e21b83e309463c2a8c9c56111cd4606447816111a944be2e984a50c39438634e8fdea10b0964353921ea0cf056405e82592362417622880f8a0b7030c6325045881a1a242508e6aa05302f444050238552019280fc561115d3f7e38a86c102c23f7c7bf4fe59c563a140da8e529fc702342c24fdfa2f6133a7e2c05103f93eb67e282c6846308c4163406585a2019462e4f99818602f44594f87847e3e5a119cdc704651c6e07e871b04b1206e245811d903604727c2cf5d04b131966328f869e1302f47844f7785461c3a7a4c0bd1da53cb66cc8fff22853c960ad92609e2f3be460f4f018b7a09ea769c1571e05385e83391428dab1b545db4df183a607f264acc951542055c4694de99102058444c4d7d822649822dccd7d1c2d16ae2d985ab0b7216fc359442587c612a42124dc9856240a268ac5d10b9628f2662c3e3225e323a521d22d16f515ee2b28a428963058425843a3874615ea4fcc56313f1323e2448c8e99870a6c68a4cb380fa32ca48cc49512312f7e24c8bde869702641a5410584920412660c6131bd1156e2f4855a995f15b46574cbf80924a1265ec09705f532ee2b6924a997315b42ab43198ad60c6265bc5d51e9113fe2b284fe996b159c8114cb38572465a658c48d1eed156e2e5855a995f0a649394cad8c724812655c197033205c494a4ca980663e12653c0891f31325e0a6883485af0b5c30844db8932116426d422d845a06c264ac15902c22232602c48f0616111460244b1a4c201942584c8ba3823bb23e4c4a70f9131462b6801e986f0a8c6404c2f85423202615c5db1ec130862be90128d631ac47de4c0d8ada09241d9927298070ac462a46c3a0161b0c5e04bef8baa0aa45df8f170c392f7e22c83be9007126c14d88031fc12f6e24580fd23252f0e24d84e2974b0f84645847b174702dc8c04a438926438206ec4931b91036606e80d918f122b62e28f2c91070a84846473785460a4c0898c288e4711048f647138826164c16f46e38bea3cc2292c56d0a491b7627385651e4a380229ac5c70a691b56032926084170a6410543ff818a0ffa367ce57060235e43a8913f0e9d1a662af8567135519e602e84971e02079a278c4f103a5198e7fb81fc8cab118c1e984648c731154220844d156d18d68cf919d157610fc5804585809a30ba2a8c1a101be09a207ac0df01e9152e12e8ca51ef509ee13c827b045a0272291c36b23c2154a28dc4e72071146633e81b88a23062c13e4509831e3252258c453176d108607d92a6883f0aa4814441995fa2ba421c8ad287973d3c05643b3832e06642b68f4086b70d6c18b43ad978604d2067c457019d0e9e31283bd192d0e9605e80c311050e8627385d90b450e6e291822e872b17942598585081d0cc62e68ff883b301640ec8d0485f30be41984373986e0dcc182893686e70c2c61b436f817a22b21a7c49518050cb615182b114e90cae2b28561172d0ca6016837281eb02f407a91b104b10bae252871285cf15a42b289da85cb15a44f0428fa45a2e3a13bc56d1be109c65b7905d16d508fe2e785cd167608fc2988b38847f173c11f929d0abe2cf2136c1570e4509ae0c58968847f173c4a8422b802a002c065421f818602f4453420f9fbe083c2268453160108762518c2a841f3f7c5a48fdf088e2c22105c24905b5082624a80c521a106ae0468fb682f3099c20d8f8082c70ac406f844118a1052e219813882773fd4095413987be0c2c24983f6826f49fc3a88ef6815f16f42d78276815b0a6c16f409f8a42306204ec17903590036655800d194e027c1058cbb201a027465f409f86aa4b3c8068cbf021e303204ec363195604ec65e8047008a01d40058374801b00345ed4067813a0e6a006c00d194e001c65580f11e6e330202fc3af09b212e2006c00d00be33140568ca9046232dc115826a80bf02b4654800d00be32cc1118cb7043e09aa02fc05f195e32d4138821c80bf))) (q (q (ReplayFast.packedGroup 6 0x63c1f18e670fae286a3cdd28b10c226c44c583e31cce26e4273879b219210b47c645a389d2070c2d14d7b856e4bfa607c14b0b8e047424c926d0402303c6bd4e21959e2bcc6e78c809af735ec4d9930d23f135ee6bd8de98912361a6bdc9b1131611048a54c0f8536324c15b93031c090806100856115d92fa62e391ea840304741008ae117d226dc57681c3091e388415084bd15d640d41b58ad697d3052c2e385f905320924628926d15ae226c24180fd178f36647ff829305420b7a100c20111362b2c2e793111fe108060a58acb0b9e04742fc8c5105362b5c4db931107c62bb40e1836b19e213ac575857d1c8e404c2508201143202dc21347e986d60f8c07e8f5908fd0be61dc82f88f37173c273879a8d9f0f74901452b89ce17343674349a1c2096208ec349092e0d242958a7302ae02f4995811c8a5714ac1a487e91102299a3f4c5650fd1220605e8fea8dff1bfc23f47e982ae18ac387875105423bdc6bc84bd1599168e60785a28a570d2408893111d410d263f483491b6a0d243f4814b0a5622042478ae6939b285c2428a14910317e462891e11102142436087511dee3e747de8acd097a0a847bf8a66910326d424289b28a570d243f4848f15c10d263f4834911424cb444d447189d22f1a1a4c3490296171c2fc8321110226f418d8af915ba095c0e186a118261984238852a9103052c2e385f9064222042fd8f94910326c44dd85cf1dee13a43a7854d07c626ca419c98b2652063c5f44349a62217ec1a447e98fd220cc44d8881264e37a444c89cd0bce0a1c2338dfe939b4c242af889e9067052c2fc8c511af620cc88893250ace27344de5111a51a159c4ce89bd222226d2946ca6d15de2b84888c16120c920ce6bd91e10bf2052c628883317f22bba6bdc5f9029631446bd8dd19ba226dc2b18aec9af747840a58d7b0bf2314431587512666179c8888a7326122b9a888cef7222135ee5368a1915c2179c98447e98fd2097c6bd88a11136225494593369af7052c2e393311af615949464d7b8b8e17e4190933b088229cc4de8d7b0d363de461b533b9b1a26c2946c5f9064220ce12f8833251a2b423f4c7e91142226c44a93398b9e4cde22090868fd34cc42b287e8a66b287c2208a128fd31fa450f8a1308824cca3f4d3310296171c2fc83210bce4cd42068411096a160c3f45335857a0afc3f4d335085a4cdc3ef87e8a66f3f643258bc2a66b4444419cd87106626f2998c14b0b8e17e41909311136e15a49985333a51a287a998caef10662b2a07ac159087603d2997c0bd21ed4cb695a8848a65703f456e5329943e3bdc50943eb87d60efa993c8a108a62262992caef08a62b8277fc0fd1dfd3a8e50984a314293a86577889b1596173c7f84db5892e123c44c4d1f926e475449d43779b6e36c41bb8db49a3b347c68ccd1d06fa0ddc68c4d1d9d420e1c68e4d1f9a3e3ad41c08ea2a64732147b753218f72328c98fc4b508194c76056927505c54c6e651928ea63305a42714201896a080298bc4b3096a4c5615c9226a6270c04668531195de1104565530f89122b621a4caef15960d2456b5139860244e45b3530d95ba1104563530b88764c263158fde8f370e843cd869325c70c049718258a60f063c47844278bba109a76cc2a302c23b6464049cd939a10e44d8530581d604ba100c49d0402064c097431b831e26f2100c49d069a080409780310636328a981c4b505be479e12691e6a603164c20952ff897a15128f3cf4f0ebe479a97ec8a108662252524d16b178612d452452fb8e5e2f0a97cc5cf2059329604a8fec89f7329427d52ad8ac21c3a932c7330e5545f6249917ca337387480e518d82ae0b4a84fd09f127544466c389b09f7b3ef45644ce199c244447f64fd98bce103415f87669e6b055c05e8f349aff1ab4932812e980b124c1858c050b3a167c6bf8fd8a07f113481f51758316139c743d0c91d0d41ee7a28693074141467a28ca52015399e8ba8bda8453074c7fb8229082137462b3855f13751a3e3478f7a8d9313ac3644ab9a016062411b868f8d1e1c9a2bccf730c9641420a5c14b1ba22ae455e8ac10af2467c1b5848920f642ea364c5db0d921d3439a918c9ba3052c6e88e67215e2b6a733c30b0aca124c8cd92ab0a6e2bca6e8cad707c2374472384a11e1e2bb26e8cad707c2124c5758aed09d637448cf90ba9ba30dac2b08e668af30f8c55b414b8af22b5c55c8add0aca124c31386eb02962b1a2bcc4891ba215942bc8ac115860dac3168685255a2afc72384a108f2167c81645798af2391c250830b0aca1bd457c90490cfd41ee2b8907a8af30f84185856509124be427486f514b61f8c250864d0ae2103c2e48578a5f34aac57947e386d61f8a6e8c489157a2bbc1f08aed0ac23c3c2508e4715d617346e8519b86160dac37a919b0fc54bde1508292a07f15ec81f520585320b8a825c43315a540e60c7889a827340e48258138a3c348148f052f58b2a138a979c0b71f2d4bc62b291fa99230a6c1714c798ac23242264cddd1c5a132471440db81b6052462743c9879231e2977c0bd1f2d4bb62e392eb89324ac2974c45d1f11109e06f8426a5cf15bc00f4c2982ae30a28f9c2a323e63bca972c29d03fd3a5e2b0902c980b15946024e8f8aca4aaa5d2c487174936962f08322883b3694747841d1d2d) (ReplayFast.packedGroup 6 0x125484341898536126c6488fe11e62205c0aa814d1c164a3c7f4816881af195408e80d70312113c20c8453178e2b82227c44f176e1d3c77c868f056212b45e38e650e1b0ac45db87510d5a48d4860829103021c344d9468f9432285c5db874f1df21d442e58a15139a12947b390eb1e8615c490a898a889f127408e8af114422ba457d85d10abe13a42f787510e860f748ed848515bd062606b8189089e1a3c6048bc7254a1114497468f81ae062422784ad176e1d3c77c8bc71b924a9449844ad976e1d3c77c8ae11b922b2a227c11d15e2113c85f818b127d062606b8655023a288450c8a1124ba285c5db848d0ea2062415090eb205e262a0c4c11d1006288206bc6550fca062415880d708e710b4144855881af2edc3a78f790ea217442618111182e3dd41d482671572051c35685d102c6035c56784e9052611cc2564189823a2bc457d8189054220ca0c4c0ad205e08d44df893f03121a3a419c29b09362b4c06f8c8118921aa405b8d7e8fcb195408e8a21143228742e5883305424cd43f24833a05e262c78389068fcb305c50984a914291c360de81048b47047451085a31431195608e814b1066286c32a8bf723c23bd436a9031189d1956419811d0296195450d82c30e1a058c533470d82222ae406d828718da31440b189b1031e1c3206dc4c31dea1f9490d8c4f0ea21d4c06d83a902c6035c356914325e212b255cc1631595286e08e8a75143611045694a1b8ba2313c83280ed1a511956419811d0296286c32a8ab917a22fde53591d114cd2f465e88abb23a22ada5e8c11115e611145e3d2a512692bce2e88ef50fca486c36a8c4f0ea20ea409f80ed0962058c06b86ad17a212b48a14ab994da12c457046559066195450d470d8e1a03c434f4655893632b43f284a109be195426e4a1b823a2bc4562856510322b4a419c11d0296288450c88030586052c50d85c7050e31b419088329437159450888191425200e50b91d114251f5e06f8c548f37129479746c3894a33b22c5c0fd0916162a2d1d2a5120d162e6cc8fff20491566649880322d50cb683b8ad684034bf4449414b82960cb4500414b85460aa4510411d823a08040a584db85020adc809859105c1052e2ac84db02960474100858b1b6a168c3cd87d70d862f1c4cec0fd2241162e2e3849908b23c642c582d524de3d7a2c5cf190bf21ca4397858b1eb6392240dc48b03861fa23cdc9350d931b2442444db8402156426d861982ca32ba26dc14b023a08042ac856d0bf20a6429a85370b46159430c915d0302371c80180e709b61e6c12b86a30cd203d40ac80bd1f362b1a3cdca150e0b02f407e815910351b2648380f5126115662fc814b18a2047410081970d921e6c4ce915d0bf2314424e8cf31436156438291350d421a6c3268f79201646e47104705942a284c50e8ea318f61c146474559831e241c49989310ab224ea50dc98b136626c447889bb0316037c1b58d8e933b047410085f90296314424e86c90f3626d456a8ac9142e2b9460885598bba15623cdc9b7126e2b5c5708aed159644d42518e6f191d1b262fc829b093a171c22c92fa8d8721248dc889e8b47286444d8ae101ea2b2a26dc5a3112d08063648201123646e453842018d92047429b820109b6286c3cd8bc702c2062411b86c30d1e2bca3cdc9b515c62ae457244db8d9208040a5811d0932136c29b879b0fae299c5378a71133a439c2ec85588f37047425085370fae286c5e38189046e1a3c57991fd0f352f1e8dc89ba9437347c47846c994da08044db8937046e061c89a86a1025a27e4576461995c62b5450b8ac915ca12241b583e30d9108062fc814b023a314410086190a6e177c6da8a1b178e2fdc93489310aca4c2a5fbcae3126a062c2b284e7265d2f1e537891b2052139c0c5856521ed286e6da92691091186630c87d7926646e456d46198bf2314429b8619092e136c250879b127246e4579479b8aca139c3b8818b126217641f1909f0e99136e85d858f09b5186644e8895112e21241f1907a84030804536438188760d22100c5f90296314444d8ad701fa02f40ab881a823b080408e88a10c3226f4577831b15f2070c1c0932b052d04761008619137a2bbc08e814b15f20c6c3eb879b143d1f5e0e1838105220a8425e8af5093a176c56e8559838613a42b38c7b06d61cd487c8cf0870313a42b386b50d6e1aec096866109fa32d41c085588c33080430c8ae715de052c2fc8c5115ba22842b292e115a11866100811d1af6287c0a58ad10bba171c24c926d15de2b7418d83e315f2095c27486748b472274438889f112a21241b580df03423652100c2010aca1f5c30c85a30402047450d8bf715aa12445e34bf78296171c9368a15090645ca50dc6190b4608040a585f914362b542478bc79b1a26ca50dcc51112d186630c87d79af604723cdd013029617e42c58be88c33122410085a30c321e6c2e891e10e411e6e4c589cd1b3228743248c7a8c3304740a585c70bf2314493684830c3203f41248299178d18668b988708b47080408e85a302961e6c0c7825706621a6c7ff8ad9097a0a8430c8ada8f37171c24c926d1365168e08e8d7b0402303c0a585c7023a1264936928b0f361f5c50d80fd0b460f8c567818f17ed168e07e8e670b4647b45794a1b912a40e444f83e31e391f5e94588711426)) (q (ReplayFast.packedGroup 6 0x157c3a78f790d5a1a7439080a1186e008a0a4c49d053a15b41f940af8ba217ac3a8869d015e10a42e885eb0ea21a740578149074a0962237c69d236d05260a484831ecd05262af8a5e815f17442f587510e3e1a74057814887d3209463b83208293052467689248293439c7bd40af8ba217ac3a78f7907d202bc544814901be33742dc8266815f126c2b6829d0bd61d4438f855f1ef6296c18083f3031602ba1f9c5350b6e0d343b08e3e87d30a742e885eb0e9e3de42f4828b07e6249454485d10292037c24e82691eea06841f48aa487e717442af902d09063d9c8dc80ae8293052454443e98bd2445c39142e981863ce2050c55f1dea1d3c2e883f30e41008e0118c0b09d2174412c818516ce4a0417480a10a5a0fa4237921e8853327c44443fba3f62c4a1f3c30907f504ee7df89c081d703a40758c1d00e204ea0a4c13714f5000e06f8c81085210ac1f383e30292000c2574877892e47ec43b4cdf993e22122bacc9f11710c9e2758575064e144a66ec5f918a132ee45c8c37111130167b8815720d62a7a212c445180905ee2ea842482df05bc0bd4af1823a2bc206cc04b19b900963018601004a009c09a403980720362175c48505d52fd614c8cba83b308d40ec413d811a04f20bdc00902f5298e2448cde949f12245fa46b1941628e45278a6302c21ac27bacc1d26093dc64448161119d3d9e2f887510d3a1c7c274913914b53ba62af8a5b1dd20c04241836c9eb702f445e8c3711193d6618291491fae2ce27a3c56d0a693cbe24791069e3b2c3452f4f078926469277fc4971121329e0248ca687e713a460a83f30a993bde21684e3041d3bae24b848911913ba652f902d08a64542624c497189128d6313902d0d7616742e785d109ee28d2751c49b17b2029c9474ea188a6478a737c49711bd399e249848f128936d60738c1d07da3fca604c3e309522f6a485c5d11215289e24b8c08887310e46da8a268873111421c8a22939b125c4e64e49892e122442748af892e124c45749cd89262732721c48b1ed538862208a349c3b0ebc1d892da9bef173c2e88a3499d737f467583871bed0c4e189803306d9278e83489e294a717442e68a529b9311147214db5886628ca6d5d165088a43722c6c56116fd09de03882bb04ee02b40a7858d082536562498489161d363e31293029aff0b747b982bb23b92f1e2e68bc69af711345944d43949a11145154d1f8ac221f2679c3e11dfd33c62b585c51e8d33b689a89a699cf123c2498a26996b0a2416d4c7b892e124c4594c558926429a34cc69921ae2a9a624c48f11a53116249849710e5054624981509853125c4294bc78b9e174451b48fd92fa244c47e8bc7124d1a1e34381fe982f384400c4c0f82ba137a210cd290bde02dc3a8812f0d5a1082606c0970405302624488c48237046c7b54bf7855624fa5e8c187217d2f1e0e18d42976f29e40769060915b01f48a74819892612244e14817853a22b2127c24705320b7a017c02f049d0af615e85831d1109ee24d8f4682a3125c42540af923a206448f40a58b5e16f42da85bb0b8a09ec05280e500fa054405742fb80e60bea1cec39d102d184616a861083833eec0e040af89de06b40574bb38ac22c4a579c15b248108c60a682308d0f1a1c1014aed8bce0afc98f4ae9888211345814ac5855241ba55cc56106d642d2534c3dd23bd2886735917b1ee11ac625386b0943b15948f74a1b891213a45d94a17857e20ca500c0071fe9278e86f8b608e771cec94749cd8912229a25fc071097d234614c8c0c913317a4233489781fa4532419c3cf07ae020a40bc94108722512401c5610aca2bb23f2c00700c6492a38dd2b723f6229a386cfd30c551b5622a8ad28d1f055404143cd879a138a33cc4a91ea5113e8ce844e8cab38141de90128b470f8c263458b8ad219e2263c48b0e3512b624a84871189113e24d8bc309ba12d41e641c1814a30ea0dfc1bf03810fe615a8082865b0f7c0628e1d07f10c6e12985c0850f125c24488968313123c572417989122b5a0b1c2b11cca03f4819406580ca287c0b188a1023a2bf456e82b1091603f48e68ad082c701945778a1f023a2bf415885d702c62b9c57c855f0f362b720b1c163023a0a240c4416380ca29cc08e8afd143e058c84c88a082c7019408e8afd15de287c15882c30aca29cc0b1828718da314418d8ce715a1058e0328ac301af124c8d44065865a035c03285a302f2058c55c930d0aca162a196c0d702f2226c952884882c72edc3a886ad02c60ac414980fd0e1a0cb220cc2a1205d058e0b1889482f3168c06b84ac81b74a1c6d5406581ae04740a58419089e12b406d868f1dd6131c032815b0ba2195481286b50d2e1aac3bd81791591195607e8ad4898f226432a84c71f4d1a3e5db8c170ea21d6c35686a50526234407e8a691e4a2b5206dc44f023a052c06d842d0932278a32acced188a106c44a40db976e1d443568293065a4b64830815701b512b608e8af1114617442b284972059113e08e814b144228644388a01089e3ba4227842d0b96126426e84a10aca125c322444f82ae1b5220cc0d70832113c2568565250a042a256d2cd1579113e20c811d20962b1220cc0d7083204742e8814b089e2edc3a78f7904ce47fc830815715e6224a227c8a3185229d220cc11d144228644388a110b96) (ReplayFast.packedGroup 6 0x3ed2050c4a71ec9000e00180a10276110451c413b8006113422a8441014217445838acf0bda1d4434e813b193e22f209dc42d04b202dc1ae8cd08143000c050813b08aa11040a4c53f142504ee09d800308820284501844110ea055c24b8e210abe40b43878bc71b9e345209dc003014217a49398003085a02842208455027612745098bff016e158451884891ed504ee00180a1088210b4710855f02761224518413b946a3dac18080b719a102860a480a10006099c22684410ba217b43a886ad0275099e001844d014205242e8899f0bda1d4434e92508143000c13380a10006114c22a8441150e174453392f3214902861458499000611542208149014226c42388aca8143000c14584410ba217b43a881491fa602843158489167102862e880a085170a2c001414b86161f8a0a4c1490006052c220844d0ba24bbc452414b8296000c22a84410292174421685ed0ea21a741d2853f193e22521d2c4990ba217b43a8869d0aea4b8c60a414b8006114c22681490ba2052c97788a88297000c2e885ed0ea21a7414583e9090615848b94149800605240a583a484cf17442f6874f1ef20a8c13380f125510e9622684410ba217b43ad86a50e9e3de43a8869d04ae096407780f304d20b4c0da89408297000c22a85d1029217b43a8869d053a171c24e83a50ade0fa496083f302964aa4079825887e7416485243e988a611542208ac9085a41645ff43a5800611542f4828b074a0192145c453088217442f687510d3a1c7c2168b4304b202dc7744149800617a4907800308a611042f48149150e127414e83a5182d05260018455088217442f4806502920a2a1d2c5c719ba0c8437c82c306e200da145c00308a611045434149951202862f6875109d230543a183010291000e00180a1122a282c145846f132d0a2e00180a1141617c43ac865d05160fa443e428b80060284145917d14590a2e2f4852d0b8e000c05089150bd20a2c52a92b507e6337435840a18142000c2e885eb0e9e3de43a8869d1eb60962050c0a10af617442f5875b0d4a1d3c7bc87510d5a1a7400182570d9e0a8c1d246cfa3e623fa2dcd1fb12c90fce2b6829d06424b0481582c318d902862bd85d10bd61d6434487510d3a000c2f4905701420a2c1f9853f0a5a2c749218ac0814317442f587510d3a15ec82b80030bd20a2c0508b251e8a252a050c56d0ba217ac3a8869d053a1d3c7bc8cdd014216e41d28f4505562e5a2dcc98512de449c4bb457b8ba217ac3a8869d000624a42bd9135135515ee00185d10bd61d4434e85e90af62a9c296905714fd15ee00189290ba217ac3a885518d3a3d121f4c15705d302f407c400387d2000c2b082e888df17c43ab86810b710ba62a8846f0af617c43ab868105d216e611b818703750ba6174898c8af70ba4484446f88de15ec2f887510d3a095c2f8874f0ea2061c29f8531132a262c2e684eb227e263c18083251b8115ee2f8875323f624322a8c90523062622237c46f0be21d443ab871f0d0215449488f7b132608dc0dd45519222326c476446f920a11bc50343e980060fa42a88a5f0be21d4c43b45518be21d4495b8d1e87d315842f4800307d20a2c1f9852d19ce297a1f4c0030bd20a2c1f4855108de45f451445518bd20a2c00183e90ada17c43a8829d0142158494e91ef14950fa62f887510e3e24442af862b23ee123c2bd8907121e242422b83e888df13a42af818b1f0510a60ac89a4874b174412b8f91036a430a0a4c3dd0ec1008e73b8e3f0269000e0018023074a17442f5874f1ef21d4434e82590ba205240769064874b17442f5874f0ea21a741d285311ef2337c64f80df11150e9664f8846800717442f587510d3a300401183a50bd20a2c1f985d10bd61d3c7bc87510d5a1a74298853f08de000c2dc84650aa238ac21482371ca6401c74245b9a0ae3efc47940038bd2008c14583a507e614fc00c86130a62130c001446f8bd2008c14583a507e614fc00c86130a62130c2e885eb0e9e3de43a8869d000611bc89a85519bce30dc4e8446f874a008c2f4828b07e614c42e885eb0ea21a743a788fd09d6096486486cf09d6126c2e885eb0ea23b142374183a00e08bc2cd40038ba217ac3a78f790ea21a740019135134215444d440038ba217ac3a786f31ef21d5c32987510d3a1e743cf88ef124e246c48f8257030649ec27590c9064a0c9c1f2800287e7126c14e83e906c6305a1d2c4af00460e9429f85e9051611a471580230a621bdc0d78e530852399c1f940c78192031c5d643a5804614fc2f4849d0a6215ac1d2828b0b7238ac39184291ca61cce80381b1045e30c2391c5d10bd61d4434e874f11fa13ac8648a6904b116e6011853f113114b614e80af893a02ba257c18118350e962f48023074a120c1f94429836a4a8474243f38ba242221d2c29d015f14fc60b40a1893214d41f98ec518ed008e0578023014217442f587510d3a09643a78f790d5a1cdc65d40a1815e028401185d10bd61d3c7bc85610e423c1c0a4c2a304cd028601180af0ba217ac3a78f790ea21a740508149226a273c8d38c8114f209a415089f5034212f44f74149815e008c05085d10bd61d443568fbf11f502862e885eb0ea21a7412c874f1ef217a41458cdd0142052476283e8814342545db8fca804702bc2e885eb0ea21c7c7bd8a5b0e66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x381415e873b885a17a465687df09321b8632584e28b73074476b86e103a216e42168499206e13722dcc5e9195a0742297c5e90031032624e80c902690f2650089d284e7126c14d873a83a30744126804683a314c42f481d1088a052413982990a5e15bc14c820717ea002448a865f197a4392139c14904e616e415b82e0814b262c052846e86b30f244c54273829209cc1ac8e051e56011a297c2b705bd0d662b582730a5e17a472c83588a5f073c0f78c3086b3119c2ad8cfd0e8d09ce2b5814903a217142f484990b7217e415e82b70bce404c576858f09c60d64139810f13160d342de852e8e8f1d1c431902c8b73156c2f587570ca61d4434e875310da15a42ad902d0fc644d42dc486d8ab61d1c31588639fe221b20e8c1d1029217a400c82b70159074643181d088d348c47d2827483a317a44dd84690dee074480c8cfd179a3ce24e9c49b1d464c6a4ddc56b1376001c02249bb821e05241bc85bd09de26ec15e82b7035a37024ddc9d3008d21ee24b8455088222522d9c5e907ff14fc65642dd856e0b720a4c5e902920ffc0018445853602ba1ffc3ff0292000c2f486f7088a16cc0824445888a14c41ff8ce722e226ea222c1490bd2111414e80af00061114431c6f717e911160a48003088a0a6c2f480ae90bb347c81646398bd239822d9ce611966074a222c3ff161a11142b08bd117f111161ff856b161a45cc58685d122de27a42b485ed088a277c3a883e10dd22d9c2d983f687ff05242f482010536000a100c56b0b8a4b0473041498a7e052477486388293000c30c85311dd205248b485eb0ea21a741ff849704010ffe431884a840317ac8b7901682930ffc2198449040205221ffc0030c323ba41008c450a620ffc29f8c67018a0c1443843ff87fe1d442f585cd041221ea1ffc69d0dd20ffc422913510b91c4e1e8871290db15844364bd18bd2218629f8bbc84033ba400182010a7e17442f587510d3a422c37486f71eb62f445fa88609eb721348a48848840317a42248f5b0a7e08027adc5d1211d3c1e04c82069dd314fc9508ee89deb479c87e84b526013ba62f482890006043c71f846f05c50fce3a991fb0ea24adc1f9862a9db739dc00e81fc9d1f183c1034863a26a218a733c53f1dad08564d0821500e6074a17dc2fb03a5398629f801895cb227c5388f2515c939667f6924d19c13886959891c868f23044728325068d379e2e5902d1bab15946ea4dd788763e7a6eac56911f5373e1b58dd6949f070c5274dc18bce4a548464d7da07a38fa297c6df04fd00fe01f8e3e85f315f472385f90a5e14e417c467393ae19ca6bac60d0b360f4c2a246738c62080a0b5c67302d50d662dd837908020d626a6c3b1075e104a430c86310ca4524430468d96da0dac5ca462383c61a348b145798ada188c31285789a8725ac4c089549a77070c0d38d4d0ec91a0e2ee868289ef15b427b4d1f891e472a491c9251246109448e49bb9376297a68ac56124ed293e07e8a4e99eb17e461682288b0f0ae42c349bb937640b2626c5d11899337e24b8489119531b663688a507c6229a485c5cf1215336627484eb12e932ee38c902e98ef41545934c6d87c20f7c45a4c4f86163a3a341c6831e9520ce15c82bb10661da22edc5db1476176452e45db8bb617745ab4b1da08e2c72217cb5b171610bc5984c1d88a611044a943d58882273a01fc3d5007d305e1ce897112b610bc4a64bed88822d1a018c135006204ba5e4c4e90a992ede91f8afc975b23742488b808b5b2cfc2d68b649627125c4714ac396122cb41928ac29593126427149c193822e5213cc5e704f23e942064a6988b23c6252accd91a760032194c32909c5292e83c84de948707bc33b841094734a1c2064a35838e05340a7840c8af722bc24987510ea615ea27fc5cf0b9a08fc58284ff16991b7624b86dc938f15944e34a318bd211549884a0782c2281a516c5cf0b9a2d324ddc5cd0ba2350a018c0311375282e1518c4e940f055c43441ab875206aa501c5650bf926564ca918093a749343b649c78ad227d246cc8b9064a23621eac3d509c527060e189f2937704d47fa8071194526965988b2d0ae62cd24cbc565132d26868eb81fe932f15a44e247c38ad21f0a4cac15902ae2a8a4c6cbc916dd051e0a38dd4851f48b41478a4309462d7a4c5c56b06f11c1e1828b188997141c2a2431d89961c1c6ba4015802a0c724c4d24b05bd25be1dd840e8e973fec1b8874a922b15ac27783788e273dbc389490597da2b7243ed1e11dae21f247ece5b1cb20cf473048ef80160cd2454c2b90c2922668248b5b166210c457c488b93923b6c4f5488996a22db42548b9890fb114421f8b4890ef01a460c90ba908f242406f8940904b175467d467d81023ff20ddc67d03750d1618283448fc70a1c39b8489092e233445a8cfb118d1e762478489092e230a3b0c44116a51d1e24b848910cd1cde244823e8e4717342e78a8a8e37173c86546f9a28635f412c44398872297a1fdc49307f51b3e4e389d3229226ea1e4c5bb06ad0c0e18183c88d6316841fe45b3860213941bc45ab80aa0144102457b8ac21c6a2bac56d19e914b6247902c89ef06745d592a3010511c62d98ff70b561042237c60f0c1a3f0a1f9c48f11850fa673b8746874b0f8c864428b8ca6145a133c4e909ee44ec2a6413b829e) (ReplayFast.packedGroup 6 0x192c144914687f7006c1fd88fb12ee30a442981c312aa1fa44b043fb94a60f561c28187226a4b3c34d8fff088222e45a78b3901fa4a9a1c2c86b07aa3fc21c1c9cf17ae2712010c01b07060084205838507f60cac94e8973130a123c7b58a5f215a02dc1ffc42d26250fee5c18fcb07fd0e16010838300360fec1c2818b065610942748dab1f0510965c684251665102e0108383003614bc87789730656102a297c01b0a5e0cac94e452fa1de2e0c1ffc32b07fd139660a843d8ea21d3c180913e884348948164253818a389c851402184a6006c2f480210c310fee1c1801b07f5102e411895c87ff208c5a9438384a604140de8c5d0ea21ab415ac4190521008614c856d04920084798902f05120acc15a84f70a8a15fc1e8859a8633114c5f642e985123242010c49b192615b41e9902f09be330c010876884a7006c1748253138e326c94e890284a70ba418c801b070647d4952825311f10e0e8fa8c5d0ea21c7c952903d11e247dc47f431985d2006c100838285d3006c174897b06320fec24e829b13ea061c4e38b97226a070c3508c13025a03ec8de81e487f72ca42498b291af6436a18cc01b05d239bc46f89c71b3d0ba600d8c5d0ea21a741fd83ff05d2006c18c8c5d0ea21a742e5903d093a0a6c00d9135126e11542108976863331743a8869d06310ffe1fd8c5d0ea21a742e583ff205a44d461443ffa26a37521fdcc5d0ea63f4c8fd89da85d344d41744319a26a0c621f9cc1104ad0e164a7842512e50e0e6ea8c5d0ea20c648fa88f3068f124c3154319928e124c6f342e992d6094e2478de6842b327c42142018aca4a720e8ce2b08ae15120bdc29b1969052616d822d06c63f92063c3070e0d02966ab818f1799028612a82fc803714c4008c53f014217e400d8011053a314437b8e77197100462b58011003617a405280af02920de423780c7016e203c3e18f6a8293029418a8044814b00442f48bbd0be205ec2f48bbd0ac23c72050c52f0035004629f801b029217a40e88011014a0802008c14901422bb42f3801b03a217142f482bd1ee6119410a8005002201bc18c90a10b71085624d86e10ecd05ee3a886e90d9e15a43a9875107f618aa050c6390037028400d8e66814305ec174801b8292074400d80a10a7e15ac2e285e925d6029608780a482f705ec29f8ed702f6006c29f82150142052415e842d0aba07442e285e909322bb497580a5062a0c3c12984dd09ca15e41a3828d07da09e210ac561100e10f43f3417b8be21d6c35287590d1219740a480a10bce074429f817b0142006c2ae814903a217142f492eb014a0a342f38a35061e0c542ae87790ac20854200840b068e014466a8790868f179c2fc85c504a614042e042159d6e0e0c1bd8d21197a3af2016c02d04290ba62f883f31892297a0bdc561192a05ec9208a711442227a0bdcc9505d2234a050c0a10a7e1b540e88c5d0ea21d3c77c875b0d4a1ab434e853f014205ec43d810a82f715840bd843d14e219e456d417b8fc61c82050c53f03a2156c2f587590d1202840bd90ef068e40b42b08385156623a47dc8b8c868f156c2f587590d1215ec87787570c9e3a5c5ce8afb1dda2e320bdc0a1003614fc2b581d1029217a40bd8379014a16d429a417b82f60c042ad85eb0eae193c93c8347114505ee2ad85611fe223a2050c55b0bd61d6c35287590d121d3c37987510d5a1a7429f81d10e8e0ffc2b08ae501421f8c431832502f61f7a3a3c8610b6a006c2b581d1029217a43a38535014b0a3405248618ad61d1c1bc40a18ac21c840508aa08fbf23245b18b791cd51d1e2ad85eb0eae194c29f87df0e8e042a3efc53f0ad607442f48779051a0bbc18085eb0eb61a943a786f30eae193c3a886ad0d3a15843ef87e310c621847f8889e90c71d6c35287510d5a1a7437c88e090c33b94192837b1d551f8e37c88bc8fbf1c845568a71247a2a623a3c7e31dd516e614685b88dab110436a457b96962a445698af3118113962b4920c87ff1e745dd401b939a006c3ef85610a7e412200dc7df09ca17c43a8886d0eae193c0a483ff0af61bdc15e81ad03a6179c2b78779146a15843a3837f00351d1e2b08b2b00360dec29f8ee51581139624984e50fbe10cc3a3869b0d263d5c3ad85ed0b9a08fc5aa8cf311751d1e2b0908b1179139652f83ff0ade17c43a8874f0dd2218c2e783df1e760c041bc84e50a9915ee2f4874710c215ea436c8a5256e2c1a431c561215222f23a3c55b03a215ec2f687510e9e1ab477c8863139a1d1c5d9886d137619e4909486d976621b45858b330a92274a431c57b0866156c0e885ed0eb61a943a78ef90ea21a7421683ff11ca29fc431860f140129fe84588c0940315bc5df8235213a07fa472cc550e4218aa431cfb11ea51c862b08a8c8af70ffc2ad856f03a227342bd886317661c8407e901e90c727342f587510dd22394180837909ca17ac3a790a918da1532390c72110c6385c92a49e987be15324e9c3e30a9926ee5828aff15722c1a472cfd71e7642a445a486d962e417c45948638ac222348548a7e87ff17a41ff89cd14be17ec86d916e8af717c42bd8a5e8fbf40b42e785cd1176425c58247478e8e172c2e68c7b11ca425c59747478bda15ec81640c78b76031c94b45b98b7616d478041d18a7e16e476b81d08b7305240e885b915da)) (q (ReplayFast.packedGroup 6 0x28ec52e832505320a1448b81f91c4a183c306819106f23a7c0d785bb060a393451781b506a23f7473f41f983f2141c68d8e9f070e08e47564659831e1962160c07300e20b023f3c53d023905ce8c481728fc7278c4c640a381ce03a400380a28f931f246d08ccb070e36723efce451d2a06d473147c981e237cc67483871bdd188e11b86228f87055c96345938b264a6a3c8cf2b24911e3e0348dbf09c11e0e2b68766844f089c80381fc802b001c00a42fd85fa0dd23bbc07300e20b048e4476d921e037c4a9476793ae3c1c0234765808e1d1e04d84e2847b01cc11e41e19a4e38f40f08e8c8e77088c7af4737866e0cd403a8d488e4301a460c840e8e270cd4757470b90fa119c4ca8dfe8e0f35c46b6833d1add193e4bf898309d6193a37fcdbf066e306470946f788b63e22374ca5519b60cf408ac1151b8a04546218d408dc339ec9238f5e89df295461d833f19b50f5625283d4832315bc277819106f108ae1158e928cdb19b431646d595ea10c4596431b8bce17e42e2850106351b3e25384008ccf128c53144c19c060914260464f92b6261c4b38287130505be2b5838f02de06b231ec5e3202918e62758a628aab49942aa461989d61d92200c5d521c61ddc67d42dd85360b7204ec1ad2312027218dc31508020c3c18d41238cce048a2fbc8e7018a2cc22dcc9c9018a21ba2dac11d14e9168e14c82dc84f3062c0c788fe84a3004c128827880af0bf402b459f8c1a0b8a2c4ccc10c3915fe7dd86df025d15ee22c8f888af3123c5c345358926313a297c30719163802291c307215913fe1ef85d90bed0f2e18583ca89cb2edc5cf42419cea2e82064c0630191051e03e807f0b11015602a8fc4828b372458e41418282051c6c24141828205146d6421589ca090410a44f5802e3952272cc9322d64c5c05644ab84b22e8c14943c984e60f2465142e98bd212ac12482e9035512ae2798471832e0082224c4e50bd910f6144820a87fb0ff4242848b10d10ff64ec849110cd0f5625388b487a317440e2d137021506ae085818121f5042e0d5801b144e0f441ea92f907aa042c0d5801b16a62d3c6cc902d0c9216740e243d5803606ac2b08b4f1102236a089c11304b100b60168556850f12a4205425386160ff20d5c5650356094c244823f1dd617b460a84e90879094e2b2929d205a167c2e78959109a225c4a841ab939a0f442b2927d253a06ac1e6830b09ea40b46cc8649129607162cf85e7047e0dac85b8f0e8357159401081ab038a0f5464d927d092e0614143825321363052129c8e90f1e172c82782a9204622f47d3863d1f2204fc25582171fc5071601081ab038a125c77f888d0b960a1c60a41c58aca042c849902c83571594129929d07aa326c24b8493115e31ec3c187850b96413c1549023038a3e9c31e8f91027e06aa129c56518aa042c4488a8304a62aca210c0bd10950a1e18083070f3a0a1c39b92f325ad0f562b2929d021610821e8c02100050f36816859d18bd0f2e1838abe872b1db42cd83d126450e16061919a82fb05f423843278bb20c9a1c1c5f917d1093e037824e8663122c37f432d892a0cb210acc93149107462ea87c8817f044410f408b860e395a010c021011602fc0e7d013056e164405640bf8036008404585e9017e15b41248c61198605ec15d82b90ebe185441985e50a8902fe0e8801b017e008410a801b03a2160c0e78fd30afa16045298ffb070508560e8801b042a02fe7e980bf1216217210ac01b0042074419886771fa637dc10a8e4706e20e0e2968c1113ca2d845bf8c9d18f90cc67e984bd0822172410a929d10b908567e98385091e3a8460892ce83a300840458c9303a20adc32a8aed0795074600d8021011617a40e88c930536363c10a41d19926074415d829b042a12cc10dc28923b90856649829b1c160f6438941d1897a0f520a4c4492151022e0458021029205de15b902e829317a4938808a817f3f4c94e408b8042022c70284a1202615c41c180bf031e062c88288f5143623fa05fcc211c0a128485c833116aa23845b880bd0b45022e0458383003608046ea90f3193645cc476408b990a00842f4839501160e0c05f82a10292063c8ea833112f9052647688f5188e085205fcc8509fd022e01083830036022c2e89291217202fa045cc85004217a41ca85e9003600841c1818b190a13fc15d82b9011614243a885eb085a05241e68544829346e4904408b80420ae415d8c850bd2006c045828903a210b41e6920c811715141e9808b0c4a0d8c270408b87a60cec11682bb190a052465282d91e9e383c6ee8cf91c5e38a4259803b0436012404581771c5905266ba82890e16052227fc5e90042006c1ea859107f70a2417043d5882612cc25a8f4f1aea32d21e6c49907990e0e010801b07060f546108fd31a8643c47e9902d0bfa1734349913513dd0f5600d838321e20f546ea917312210f5600d90f107aa17444c992910ad209f21eac01b07a90e16529902c8707006c7e9802107f6404c6108571070628b41c2897710a625544b08cd90a450e1615e8aed1c0a0e140c392cf207a1cea212c4eb08170f8c5314383803600841fd90130ae238142508a2718420e0c2058fe7030e25dc52789608817006c6ab8ae909fe34a21c1c38310d50fee2f48021190a0fec1cac587072a12f4723857d0576) (ReplayFast.packedGroup 6 0x27dc04a8aaf12fe050c5cd41c7812a2abc12981d704ae48bc3498f510486071c5c341d78c26076c0eb91f11cc22e420ebc095155e0aa40eb82910d2e090c1e0c11b170d075e0c08253046a06f40eb89f711a6076a129c095155e0aa416786a508e626142fe4243812a2abc3bd841f16ad071e0e391fb16e5076e04a8aaf0552090a0e3c1db13ee046e0e3811b012a2abc41b82a3055229745cf85830b022bb45b98b9b16ae489c1f1889711c5071e08d82a1012a2abc15182a914ba3a245cf411b8ada046c2098b2d04a602bc2cd83d30782071c471849b102e1512129c09502361abc20984fd09360c8440b8b9101a22cb406182590d363ffc14881bd11a606047f7856504a513f62098b2d11c612544c64413823602542e384fd0d5e104a27ec56d0b8e046c057859b07a60f04209c32108250f0673b8fd08237046c20941c7818a12541f8908b0d4619c45ab86d51d01046e24d829d023615b404a8591038e3d341d59244838f0a34635411b8ada02bc2cd83c107a62bd40e38b910aca0c1c900811b03020a741038059072611ce2448b72838f071c2b680af0b360f4c00c8413812a2abc121cf3511c5071e2fc8413096a15b4057859b07a6071c2a2411b812a2abc4718b130e1e046c1c941c78ada02bc2cd85c50642238c5cd8b73190e071c6e740af812a02bc5578b9f055208d45df86c10d3a1ab41218cf711c6126c2554243812a02bc5578b9f046a2efc3608b730d5a03f48a140af81a2090c04a8aaf106e17e419088e3015e2eac5768a5d04272dcc07e80bd210902be03f84b3042502565b9890b14ba02bc04a89bb08e62e7c15888e301fa40040c0853f094b39dc6574473815e02544dd88e30ade0a642528b2d25da2e1c5b980fd09fa1ae4342847289fb106414944a596e602bc471908b0d4619a434d8fff018a252c07e893088e72f3c5ab40af812a26ec2b785c5053202bc5cf838325822cb45c387db16e502be04a89bb053211cc0578b2c88e72dcc4858a5d0562175c1f08473170e13f473284a50ee631043568dbd0a922e6a239c90b08e6416a27ec5d705621e6a091c491017a327c0ac812287ef096c70a86a309fa19c4358409596e60254471848b133a27da129c4930d421a8c326867109fa16841298bdd07ed02564c989f71736240c35a8094932727dc2bc85690c4e240e7a889029217242c59691c116ad242e4858985132615e47b549939216264c4ddcb91173646e44bf4993932612742e38b9b137627dc2b78f291cc126ee4c982590d4e02524d8c4850c5a1a148e949858ac22e6a485c0b701862cb44858b731326127414d812f01f62d5c1f18985091211ea485c0c3165a264c24e829b0e061c247a8869709560a844bf91351215261625084a91309264e58988e3017a096434d86a31ffe19a449880fd16e5263685e8b5692634bdc49849859c0a2e7a4a5c48b16e524c6090805d121740bc4fb46238552188a481d13512fd02560e192a7052203ec150809491ff126c14d8caf005e234204ac0ad09360a6c09880951fd209247fa48fb81862ff471848f997ee241a449c0c3017a224a479cf09063923a621f8f8e8d1f0ebc34748e584be037c47480a311c923a619d873691cb17d46d948d38ada4b92333c3e30ccd232688788af92f2061c4f948a58302006a451c5312499227e8b08f908e7f1cfc12c489587c612a43a6487b8bae09949198f808faf0ac43eb448da26a08dc9274349891a030c223834885bb0a0416e486b8bf24b9a3b1d223083d12be43d876314ce12bc509893110d62b3456784eb202615c415b888d205e26c2446c5631a2d12be4468ad10ec6299c2578020912306040104881856230aa43dcad3111a2b4443d8acb10d62fcc0c080108ec722444d8888115a621ec56585f90ec62adc9738895017a055c83e8ac68ec72b3c43d8acb10d62b343b18895092a14f456885cd1d2d1d8e44f889113622204569886b159a2b3c27585f910f62b2c40b8483158e0f84787856106d612846cc8553219215c43b18a12913f2b3c3308561219922465678931028708dc0a1488d90f614f4565488190d6462c43d8acb055222040fa861b03021dcc3bd86ad0d4a1be491c8bbf112a06f411a81d7136215bc972488190d62b342b98ace90f721ec0c5893090f721ac566886d89ce095c350864d0aca13e2435c5310a6e21aa0a1c18713f2050c89a486b92622b44565811d254a2b4a433c00525bd218e2b090b08df31a9434986970df1218657e82a914e5217666682611a01210e49582a9130d20ce29f856b10460de47b4801d0b35208e11c82630b3504d657a8afd0ae62be2053c1350262029c61c480fa1ce4b140c389a68fd3150c71f43ed86ba043a1e6d0d5138900c624e91e519a20fb401840c99046203c1e6829d0b8e0c842db80c91a8a01121e6c83306021fa42b283cc9067208c14e856d101e12742e392590699208e2798fd3101e208c1ff848922090ffe1e683ff14bd208e2798fd324f9203e29c8e3e900f062c98347e9a56a347a3f1cb73148e06844b344fb8fc6278c5a942f7830e05d2113c4fb1e8907e614c828519ee0a740fc82f71b7e0cdc177833500ea01fc523800b038e03f432f8d191ba507e651d8a5d143e0c9448b8299050a0a74306854503f21fa471288071c9a089c65e8182900f06d400e8e7e8fd3))) (q (q (ReplayFast.packedGroup 6 0xcc05541018e320b7a07fc0090cc502be37c85fc812714f4730406d892631fc7918305095d0176473836b1195016e29f805b0ad639dc29e900d25423ebc0878e3f09be382c1d5801b093223ca02dc4a10ad601b402d853d0a7e14c4034805d02aa12d40a3902f012613642cd823511c602bc1e082170dbd024e29e805d096a39841b88155006e016c8178531028e054c038853f00d201b4250856b0b8a024c2cd84bb01fe07a400d40ff99be025467b81eb0dbe107407f84e5064a241207fce09059a3b42049c53d00ba12d4730805b02aa40bc29881470a7e01a403684a10b32238c05784e303d61b7c24c90e901fe0c9470487c31dc5017602e907100b641d43b485310ad605bc471853d015e14fc200405d8a6214fc29e805b026a01b42b585c509662eac02e859b0ebe1884312824f01260a34128924708d103fe04a8af90c722b72049c6250942000c142822f012a024c0f587e301fe4ac497684d521d248ec31c889881ff02542ed860f03f2138c0d0842d1306256c3588cc480bb04d402d853d0bf214c429f806900da15ac2e283d909ae192c2c784bb0a4a000c0fc8285106a025475980cb03421ac202dc53d00ba057409a806d0942060c29884b5012a07ac110875f010a016c4b389e102862dda02dc531012a08cc1f19145091218e441e883b130627ec0c3823705e23bbc23d836706d244d4350812d03c6079c02d80ff020206fa178c7031ea244d2119d14505e2256c5ad89d509d6154c72e91348443057402e806d06e20884178828d1d750886250806d02ba0174298809503d60884275840b12ce050c4f042218a6214fc034806d02ba017404a8af9042f0c941468eb283d72ac454d8425151d060e0ae914500ba01b4250856b098214fc00c8cdf0a62193c03480950dae1b7c0b78153028e166c26c841d03061b541f18a9a830708dc8c389fe82df41c483a859a80bb14f40ae8531012a01b40b7864f0ad6398472c818325120174275881b111a275414389e0830705bc8388531028d05be2e2856b0a6204d444b816f2562085c0f5858f09c63b140c141eb826a07ac44b856b0a7a088210bc13503d614f444b856b042e08861ca83fa842f14f4298889702de14fc2c78e7c83d714f42e2856b0a62225c0b792b10a7e192c27184650636060e8078d7d08dd057609a81830a6207ac0ae889702dd07ae2988183090601b42508003184e07ac2ad89fd205907ae00d81830c0204d42e285e7065e3db47418a44830705740c180030a62006c2f481350ad612cc25a864b057a020c61181eb1d22238c2cd41eb865e457a0c1c531003604d45f3815d096612d444b818307b2403c27141838ebe4c8c04190130465057629f801b02ba07a20b7c56b0c1e135c16f83a70b3501765bb88e713f6017407e8ce480db01b409ac53f10cd023e002804280db1d143cd88e30a7a15ac4768531012a14fc1b8806900da184c25984b5175604d4271808f0a1e032c1c7818304420c6c0b7408f8ae23ab46fc8eab072e023c02789ed1cda085c2a783a310762ddc4c189fb0c76061c949865701fe400209ac5310a7e01a404a849b0932329448180cb0a1e3ab4755837d1a3501b6298853f00d21d143cd88e300da20dc29e809506e2128409a86df064a13040f5849909aa26942188eae83d708d43d581eb1cda3aac2a784128e8b20dc3a24903844205ba476c5990f3520de29e879b11c6225c2b58531012a1714036827b049220da036c5710a7e0dc42b585f9006e01b40aa853d1f5a14c404a80190ed220da471c53f04c6006a44bc4b3096a3d3a41bd145106e206e5d08b5f16f623ac40d89fe906f15cc5bb8b5b1812239a41ac531102f06bc00480428f3715c42b590108dbf1b7c5ad464b896a0af432542ff85fe18ca311c1c30c451dc657c89bd127a1d9e275888c8e830a3468e455589d615842aa8512880308d425083c108261b7c2008ba716f51b7e27586d716be0bc42b085731bf51b5e2e985d916bd104e2098b5a8dab2ac454d8ab509d615cc53143c1895e0f0457e44ed89da0de2358c09512b60c9449e46afa52223b40c789108d2b433c4bd818713e9196e47388dd237221622ebcfe71822056c40745a1956a2e3c0ad88ea8af31c6451c4549875e4022164c155059113f673b80a688e7056c73885f1054241143ac442f8342032a209cba117de2ac21e0cbef14e505160a2842e86930d242098b1886930f0455d83490a6e2c6c4a28307044d107e7d78766882714f41a443c18a860d2658f8b0d22da0d22109cc5d0ea21a741094349a05a173c5804339986e316c7df40b18dbe0394058835684ab0ce412a91a2827b1b5c09e869481970d246f240ab819a032c055835086bf14940cb40f98cb603e21a4c3491aba03cc7298ec51c960f041af8e51070e275c68043c18126011a1a4cfc90127024c68083491c96026c1c38e508693024c680809b1ca201d41be8e8b1c9d094e0c787708487070c3a042139122095a0edc83520763b7a0ebc00315620a8c530411b9f8e328a04ac1d70782076c2618095155e075c08d8a5d054615e44c281c683b70254557811b14ba084c471411b83ae046c47181db09220f020edcb9b0ac2046c6cf88e2838f17f434b827d03023c4c1488235037a234a08dc1c7173e179c0eb81c7173e0254557811b19ba2e1c1a48b2c83af) (ReplayFast.packedGroup 6 0xb6e300802281b740345e1401d803a0c8c2d8854301b60b6c1e5863481b7150c06d8e3f1ae500767c48f190039108614c92ba803b00740708fab05c10f2e9508c3f06a10efe2a1831685b7150c9508c3f0ec9036e16d80db1b4a0dbc2ac85430a7a18d418b80c316460f2c75240db889e36947c480c301b60b6c2d1894085b70c8c05b85b10ab5036e19180b70b62156c06d81110186113c6d28f890b1a032c0d0842081b736947c4858d077e036c061844f064602dc2d88da51e323e2406581a110962f7c43c84b7246e10ec75f40db8186113c19180b70b6236947c4829b0ab247941a484a705b6032c0d088470876036a1dfc0c3089e0c8c05b85b11e320efc8f285b3129d0efe061844f064602dc2d88da51e323e24459885b077e068430780cb05b708b480382da8b6736947c485a38342032c2c6c22d200e0b8206dc0db1d7d113e05b83230b62113c2adc3ed06ad113e29e8f89018628a42a18a111b4a28ac511852f0692156405e8872889b275c01488d087ff061c4e743198aca1632189c31307fe016c18c86230626156c859876086330c4c18c83ff9cce3a8218cc3130b46016c31183130ab610b42b08e69021640b42e78df7145a200422743138ab64ce42d984550bb60c6422684990ab610b42b283ff0aca042c45e8181062602f4055825d06023ea21ffd10b07fd16ce2d990b9031630722d9c55f089a156c21690ad0602442c96a444d8ab648242d98ae90abe40b428885cf089a2502311c3192412115481e85db888212ba2adc4890ab608fc2ed86230bda1d4438f842d0906099c3a7462388822cf22adc5db0ab6188c2208b388c4708fc2f687510d3a120c216801b0302168c8108bfe8bb7122490845a380b628c22adc48f0882122459b45538946233223bd13102ba11dc34142238ebe020c20882230b350896112873a8a9f1f246fa8da301da35aa214ca070852217a27fc30b09fd14968df82ab1e3606d443d4515861223ea287c56d032d13de0648a4c8227044c14944e5886e1452055c0ab06d901a603484de83ff3c4c13e85fd046a060434b86c703fd135e2b1862289ab4adc3a844c781861082260c3071aad129615e8bea88f714bc232c54301a510f62a080d2884b05843b1438b89120e2a1d1c07f0745107622892428827121c3a4440b978e176a200c14d01650c0e1e1830284cf157c13342f98bca0be201fc027007d0fa61ae83e887830a6c4c443ab86ba3b6a1d3c29d09ed0e2e2b0838a8747020470e43a1818a0f8407e84c722f6147a1c7c0bd092244a2143d0bd01a610fc4a283c7050e2534230838f218e24747c4890901be1f5c4a785df0af236dc1cbc58f0f22103a1c7c5650a7a251a143c5cf1e86128c4a140d3895e0a1c069892f161a42f2069c0d3093a0e3c48d83958536008a1c7c287126a123c1b484af050e24d476c89070bc605843b1893f023a034c43588f1087635a47ef4287850e24fc02d811c850f12bc1b4805b0a6e24ec49c8cd90ae60a1c4994371a54202b21a7c53d02f1034e06988491236055c1a7893f04b702f478140d39092034c12d892e81a7034c1a7893f10920da422c8935095e02f46eb820b9a7e1c52069c371126a0da47c489071092327c34d8fff0d42193402d853702f224e427390c907ba0df410588f10cb20c04069837284170d3c49f820b020a06f46de437d80b6200a1b8c3691f121b22105c20b069f1f9c1b4420b841621241b4893f069e241c1408f4912350d3e1b8805b126a0d3c2574371895e0df449c818104ae1a6c0bc84e706e10df629b8368869f03d4424425b892a42f4257420b86d21f9c49f834f04b6082a1a7c3690fce24fc0c08849125e12bc1a7863d126a02f46eb8cef0e290d3e1b484af0a6e24e41a781790302241c12b84e70d360dc686483e312650d3e29e836884b721241f883690302178c29e8323085a0dcc1a7420b8c260da412d82a111f2246c105872c84b721240c080c504b61a4c1b48537127212bc3c683df126a0e8402d817886d30dc40c0893b0ac224f41b4827c86e324ec2b0893d003604740bc893f09d2172c62e8c150ea21d3c180913f06e50da687d8179091e016c49a417982f20dc41b48a1906fa29b4140838f04ae3d447988dd10c4d0df649b839702f22bc415490ed136e200c0e3436995e20ac41b48a6d07461a6c12b8181072a1aa43568291037a04141be439595e20e541b843a395e20ac47bc8c81095d0da61b48af10d1612bc2548ad686d32bc41cb87730ef61a7435686a504ae3bcc5df818123e60da21cbcaf111360e5c7a48a6c872f0dc41c782570d461a2434d8f7911362bc41cb83a315c2375c25743a39f1210b42bd8abd065a12ba1cbc37115e228641cac937110214dc575438f830224dc0c384a5136d0dc65788aef17e606040858af115de2fcc0c08371004229b21bed1ab136d0dc65788aef0b9617b43ad86a50ea21ab45f981810552413c5df889f06d306f411a88d3136d0d9e829868b04fa3cfc1d4813f1dcd0cbe9158a5082932c340a4834885e713ac63c42f19f5e1e0a127c2810b4508ce2b08c6884434a8470c42179cbe323a0f5c187208644d20f1c181021506ee0c582370a1206ea0dfc3072361060e150843c82df2db40c5896682bb44b47a54147877225ba09ac2f321fd00c614d803080670c4424c90a508ae)) (q (ReplayFast.packedGroup 6 0x23541e38eb482bb3d041034151850a34720a3c60b1342182c17d8556826b182c0cc85aa820324ac42c815b12e103ae7848d4681b711446e140b99cfe3a6c1668df8815706b4611891480630d0461d401d8ee20252006c5370a7a00744eb844d195e08b4075800d01b63e240518543008a38fc950800707960f041b7401d845a03ac00680db1f12028c4eb801d0a8603bc29e8e3f1f5e1f9c657832507964b4c6d9401d8a7a08b4075800d01b63e2405189d7089a32bc00e80df1b2230446018694803b275c2268caf045a03ac00680db1f12028c01892910a8603bc6c88e3f008e38f425f84230201003600683ed1d96334414d849d0171003600689d71f5e00a4318854119560fb4055400d87da00740068f890fd20db41ab860b0b7646541bc80eb006208b44eb900d01de04d40c584fb1a6a02f4080843b119d04d669880bd01aa33fa077c3551fb5035646b84a70aa500761f6801d0c160db401380aa803b00740068bfb05b208b47c485df0af200c485d839b0b8603544eb8a3505aa081c2a189d71c7e0d5c2dd8379023a13bc7f3843f0fbe36442118e3c81ab17e40a3852104a9003606a800c81cf002402240d581d63cac0d1400d826a182c11680eb1e5622b425b8f1f0c1e3e24943803102a20b7c6428a350d1e275c7e4804701c2113c2a0800d01ce035407780f31b11035606a8d9082a303ac00e8f21096d04d60758f2b07da3f241b640eb81d612642a1855881d703ac24d829b0a86008a075c01d1f1204d4802928701d61384307859905bd04d629b8543041a275c2a1810f019a150c018822d1f12011c02284e100e6002c0d88633063a143c1b781a101be364c66383871b2d04066c18db901da3832075d28709b9039e7f3929101ea304206dc43508760d22060c0cd014f275c05340b993ae320c0c9813080633e2411680b9087e034c29d80eb0a8200c40608101017a0964350869b0c9a036c4ba896312fa0f8c5e440db845a02e421f80d30a8214ec06d896112ee33641d240db81b608b401880b9087610fc06985410a763e2407580e70932139c1d2826712c90406724885310aa213c42b84e707c60dac95c88950e9a15c48cc885a81cf21444af896d12d602f412c83e309ce19d2060c0db045a02e421f80d308763e2481e890e817300c407380db0202150436980c1017212641948cae817302e407380b7045a3e2409a890d0e0a243a09ac0f504b2257c34d83e31ef21bcc2138c81196e12841508bfb12e5040671f80e781820a6405c8031020202e406d8f89017a34cc6a8815902ba1db2060c0b901b600c41168f890fd2030407380bd079614cc2a0891301a6153c64640e79f1208b401880db01721fa406080df017a34ca060d19501ce07046ed8356817300c40608851045a3e2442280b9016e213c1f184a3084d0306018884f01b6126405c80b700623e24422822d07c63ec421340b9803a00c47c48845045a036c4278135018202e40a8885102bb126494192d482a3037c2ee877f0efa3d2c23b815d0dfa0bb43218c8104d208640b68547058a069428584e70a1a214c472843c826b213c42280df1a664a1c6da8d8309462142074cb0d01ea42f41a440db845a3e2401880db01d2054480e86f10d26131c12c41019f12039c08081c081d3131c066884b108e34cc07380e90382001c83140db81b608b2018c22d0062036e21f846480630a6c01880db093a150416d8cf081b704d4018822d128612242a080db050d04d68e0822c81d717642ee891280630ddc1df82c91f1203ac5f88c510b8600c400e8f890be6150c09a437785923e240758bf10536170c6d8847b093a3b2c2d885bf00ae1cbc1bb447b8a860dca075c0e71976001c07542c985361d541168f8901be24442a481970c4601cc0388075255e11ec48782c922d5188e0d18549845a3e24311916b178618d406a82150a9240ba31ac09b17850b2610a82c88c4708b406f8f89122211ec3b640d581be03543578de11f9203b41e5447b9f1208b429b847b1225176e3af8f5e8797065c6998d5b01be1aba116c22d079625042ed89550c46150425746238926030c182844b21a1176e11683cb128242bc4ac43cb8bb6127411689590a860f2c3b58cf111ea47544aa45db8bb6150c25745db845a14f44aa853712ae1b7442645b38d421934700422d8a6e08b22d1ce3d1c6e0cf4720444d889a065a116c543045904060738101000e447a006c00d0b66065c7f385a28b6729541c381148b4735641c38d548a1f02f406188728a0b1414287454f866a0bbc749422d895e0fdc1168f890a9e168c0d0810f008e1cdc051820d00e606c447e80f301de362a2d1c0bd10e9153e1fb8f890b4612bc950810f1cee011c71f8faf0146083403981b10a9e16cc0d081b5146611446ad45b39ac635941a18d5e8b470fdc1168f890b4621d40d08f7d0316061c45c88650ade0a6420f45a3895e043c73b80471c7e011439b820d00e2001c37492990ec916360ac905c8ab714f45a64559821e38fc1b6422d845a14dc2a183f7895e14f42ac430b8926062c2b2830b07ed15660df8b4c87ff062c1ff422d8a8608b2227c9d70346081a116c22d001601121b8c53d062d08b628584af066a0e5424e849b0c6a0a6c7c492a1021e39dc1788371008e01147d7809b045a002447e81a1039633f44c743cb8536) (ReplayFast.packedGroup 6 0x28604a87e3065e128c036ca3b085e256a027c05b1a290136298809480970a34066899501d5012656e8af90cce2b9a01bc049006e2f2c3a885ed0b9e012c02687a3009e1ffa024c03717961d44024404f8316304a024c5311af2067a01bc037009e046c02487890f161e1c5d48ef08093046c0368049101a02843e8404980da046c025804901661f4c3e784a307c6056440240b3816a046c059804b009e012408f80d90ff9047e245804b009e1c440ad86650cd23d5c362863708f9046e01b811b023e04943c484870f09049624584950fd9047e059811b0906116426e84a1016600dc025804f0f7e2f8c35c80b70d0a2f7c1ee8481017a1e2208dc0b3006e012c027811b0932116426e84a1153a1c2423e82c50f11046e3b780370096012408f811b0f1224643f6411f806e01b402580490f0224643e6411b806e012c024811b02ae047a08dc785018616a421a8786816b02d401b879500da1f7440f804b009e012440580d987c6055c19840b581b2046c025880d009e02d43e087fc816b02cc06c811b016a203424586850c5a14f42b288208237016c036804b009a046c3e88811052a1ad47a88f450f49046e05a812502361ffc245804b0aca3cb2092c04b009e2ea43e0411b80da1f3a05ac0370f1202d4025804f0f821e1a06cc0370096013c06c87950f121e6405ac7090d2e02d206cc06d0096013c02480d9103e1f740ad833107c6202a06cc0a1092202cc036804b009e1f443cc86850c5a159429e87d4816b00dc036804b009a0a543c040b3806e1e4c03687d9043a209c050c76f0e2100de01b87bf0d721a1440e80370096013c40483e3091211fa01bc06d034a00da02bc0c3069100de0598057006e012c02680a1052a0aa435686c1059e498405a823702c21eea05acf7f0f4d0286025804d01421f12059c0370f5e012c0268c13030e1e7a050d2530f59021e050837480af457401b804f009a015c04380b3024e04a4092814d0afe19dc6cd8d6701da37aa059c0370bbe012c027804d0165021e01b85df0096013c02680870167290c6e640879ebe2fec01b8057009e01340938129024a053c0f78d671bd615fc0768d9a80af177c0278049009a290c6854037809e01240268037010e015c68580d901662fec3e587310f7102ce05a803700ae0364024804f009a342c0598d232376325a059c04f00ae012401b811b1a5e021c0598d2c823700dc024804f00ae03641188d231f76333c0438d2d0336108c20d8d251a5614841a98c18816b00dc02b80d9009e01240268d0b010201fc3988ca280af046c040807f22b60edc16380b500ad046e04380370b860124026811b176232fc02b81c90bbe2fec20082fc839332fc024804d0462341c0268049197e3eec6648d0f1e663424211819a80af00dc65f8049009a2ec404385c32176072416184010bc6015a0e4c049006e013468880872176343c0598d068237021c62b90bb1f8e2ed405ac11b010e42ec01b804b0092338c6728cd70167185c0cd88290946207a043c037009601240268087029e055406c8cd318ae3d7c25b4087806e46b478f85c3009e01245dc80d9194602cc05a80130b8212e4024804f009a342c04083bd077213c40cf8087035a340a0cdc7cf0552202a01bc22d006e1474025804f009a066c0e4801f03e645746e641c9961a012c02681c8833700dc28e804b009e14f44108811091e1efc0cd86b9003e1a1429487ee845b00dc28e8c510096013c116881f0ff22ea4294422d806e14746288b0d045a0e441348d990aca14f440842698096013c143422d8096013c02687d3101a0d248268294806f04a401b41a58936069401bc76b0a3a497c116852703a641b401b422d8a3a3eec027804d17ca314c36c83b518b106960d2849b045a012c02787b30f7e1ae434287b71f622822116c04b009a304c0c7818700b61ea20d2c459045a012c02687b11826061c3d0406d834a09a4006845d08b201b4159c29b093613f208dc415023501b60d282690592003422e842d0096012406185a900da1e2415986f085930694134800d08b21e14162c0bd17c509a60d2821d843a09a441e42b38cd62462134cc0b153a1ce2133c4890f79087602d882e834b0694133881d090a012c027819b04d21fdc10e81590f260e0c420828797521e6210ec1a504ce2074027821d101109a606184470b51099e1348485033600345d4828708b6099a143c04f00962ea47788799001a0124230880b0706048c3c342698ff6003402592670fda116c3f087bf0d6a1adc35c8f510ca219a412c838f016e1e2424e804f0092123c1e3838d03360c045f485b70699099e025804f0a523bc43f541a5904e20343fe804b009e013413387bf18261ae40d286850f761f04127882884cf2034134829b04ce122c3c54269901a1ff43e380df04d21ff440685f90a3a20a425b8fbb203509a613487290912066a134c7fd07c6012c0278483175211fa133c04b009244043c542558dc60032116d0570d4e1efa0d2c1870f4d068e0d2844105d2068c88482e90346455c86c8750834b0ba40d19155150e159429641a38346069451981c1943a1d4422985f0834b15942e8852d0346159494e8952834715944c081a30882037c50541a3834606ac29584f68347159458691730871064e15983f882db0aec124856d1151017666a805d1142)))) (q (q (q (ReplayFast.packedGroup 6 0x1d72055c53f0ad616f413440a9857a179c04186150caa091204ec5e70a7e14c403582bd0bf2171403882bf211a054c04e827f0b7a07a47d0898a8143016c035846281032c34069894d12b6496c358834480fb0c3c276406b8a7e01ac036c0e700520652035c56b00ba01ac29e805b00360de42dd9159051a1c2a035c05d0a7a01ac0368e390a6215ac37f83150996006c280830100b620cc39e8571003a025403e808101422a8c5a48187040102860508e1f151d0286192843703c102064ad89710d62496c21b8ee080fb45144ea89eb091e19b4776406d8a7a016c233406b80d6017402d8591048a380c25c840e80d701742b585e50b5e14fc37f85e70bbe0a14001805b106617942ef80950bce15c4310822f009201b4065832501423ac2024c4af15f213ac024405d80ba0c44087405d8102163c0408581190a01f415d8f4f056e14f402e8289187d017603e82b70a6202042c0805b0ad614f420586cb0bf20b142e2853f070628d47088611015211bc0c0806b1ff20172054c53f1c7d01f6040805b00fa1604162840d0972054c29880ab059214f4281859105be183c054911b06d902a62b58383058a17e42e28e7301510b262b583790b7a14f42c8827f07f50b162b585af058714fc1344081810216bc20782ff08220aec642805b00fa15ac1c18f2b0c2a1a3c16c8ce11a3902062b5853f1046262a03ec07d01020ae42c18d60852b006c143c181029d09ae2e7842a84d33ebc087837884cb0c4c2f84037806e0d9a09ec0370279088e01b8302807300dc01c421b806e3b9a0fdc03717c107ce01b8fb683db43ec0c580d282d307ec0b441db80b615120ecc1ed187d072625981da80f3016c5a4853f20ce12ba00fc531012a256c5ad801f03b22d4200fc05b0bce2cfc29f83a1095e2c242fc856d003e22fc5a483c716b6056c24285611a6e18a426882a10cc212846c082f280df086c4d1405f839201bc02f80790b26380c12281f2843b164c0f9c5df0b2e026411141c98c26049c0f9806f0392087421f8950843b10fc0dd8a84840308dc1928e1a8393184c093833b0a6e017c88281c903e621dc279819700de353c10e82011c79087602f84f30c26065c8828d4f024e0cec29b81c903e621dc03785f51c4a08061928951046e2a120f9c53700be07cc10085f50c26017c03789a3220a13cc0cb81270a2a270c22c8ddd043705844ec42018c26017c0f9806f134644142798197024e0cec28a89c307da38fc96a92bf19a208720f9c613024e0cec90b41c98a6e01bc02f8a9713ba06ec4b1406f80de0aec08bcf5f0b220992037c05f04d201bc0f991af0b8609ac2fc82010b2e0b5c29b85df220a456c0e483af09e6065c006811717d2086a08bc613024e28d4652849f043a102408b426b80de07cc10081c9075e09ac171406f840201d403791dd013609ae2ef829b146a184c29b8269024e0cec43b8e7707da38fc374821c84d3177c7b981f300de0f641268265040230fc8a386251495099600685f505c107ce9918c850bb505660ac81571525017e30981f300be08c4093425195da0a0a118c56d067608b62fa87650c1e107a0f9c5370c26049c116818b102a07ca116c95112be14bc4b1421d916a231c29788c282ab1acc8c481d281ff163c85d405f9e3203fc2c78f5f2176055402f421b8c26049c19d84f3062e39dc68e40ff8c26049c19d856d0436092c2cd8e771f5e03fc022421b8676011a100c5f5001907ce2b283070d221fcc5b8406780ce4a6a0f7cfaf254238940da8e7e823f0a0415b811e83cb112c8d041dd8896145209bc4590019049e08d8127026e04742a1853916ee2db404a896703b3157c36841c99cf24c8c5fd41a58c9a42444b3419b8ac634ea09bc53f026d060e04a88cb167e2c5487485d9018a153437385ac826f14f456e41278bd2049c09b819b0a622b642e681a506d235e43a78f7902ee28540d0818304c9069609b853115b217342f489b30bda3e2c1b4419b824e14fc09bc19b026e0694174817719360ff447b908113bd069609b810b03021e7430f8b6a826f04dc0cfc19d004104de2fc82e9148225845b08f1116721d4409b869d161e44d462889da833717a402d811d07a6066c14d8c930936382c6c790fd0966404c10d419b8216016c0cd82e9033b05dc0cb419b8302016c4628b3903362c3c219832c8337016c2fc85c709320d7a093c127023a006c02d818115aa123c13e856115b5049e093819b047e016c1e98b6b0ac240b46ca8a2708ae2f0a0cdc1270336060400d8b61091e2dac2b0902d0b9a14e45b4419b84ae1a4c3ad823f0bd9053e1899040824f053c64d856524fa0604085812719ba2c3411f902c829f326c11f85ed0ea21a7412b81810216000c2b281270bce0af4576819d1ee6489a0a6c0c51f0d04a60398075244d049e4ef812725f2272a093c4e9103208fc224411982320792074ca25114e03a457f411f8bbe103412886e108d1046e08f8b7b0236150c56f411f823e2dbc08d853f15bd047e13590fa823725a408f8b7b023608045b7411b823e2dec00d811f16f6046c0c0853116ea173483980bd0126233208fc537023d04960d085510316146208fc53d16de25a40c5853d16de2dd42d98256823710fc5a040eb9a0a07640ee8e1881b3057496840b593ae0a649508faf0b3e081a059c18b1729) (ReplayFast.packedGroup 6 0x71206ac19d0215021e25e8c850afa161c2f2810b08e23ecc14c856d04921da4606816c80fb17e4043407985364c72025c01f00d5012606a88d707aa2302016c5d913d1007e0168181029e01f429e802d030214fc00f803700b62c34024804b15f22cc45bb8257180e0c14631404b80b62c3430f40498c3e2e2a00fc02d00b60574298853d0096016c29e90f502ba00b40c0827d0092007c2b08b8a80931584558401f80b614f487a802d030209f400f815b2325007e29e802d0302095c351868900fa179c02d90f50a62025429f869f05421044846801f0ae2128426784370091012e87a80950302371c14280cb009601e430f8a6080fb016c0ae853d012600b40c08531028e0d9403e809521ea095c35086930d3a19842fe86c1032205444318b8a832315845d0415190c6239c7928ab0828f024c016805b0a7a141c0c085310f3a12dc0ca81471d4e3ae41bf827c828f440c147407d8302440a03cc1a116ba24aa025c1a9020100b629f802d053a15bc1f48e770c7d00b629f81510a6214f400d809500b600b40258e890ae2164400f85d900f22b9c5c583250aaa06f473b81fc80f314c429e801b012a0544016804b003e176484684a11d1215c40ae853f00b643d403c8a7311422be40ad84eb0ac24adc6e18f0d0e56105c28940798a7a006c0a8804b003e0f1c03c401f82ba22fc00f8a8e80f300b40a8804b1d12163c2f3853f0a621c8429e801b012a016c192843708ce3b82025c53f0a7a006c0ae805b009623ac5c78ab515fa2d7c21b8af30e2a4adc5d0404b80b614f400d853f0a6202540258b4915ce23545c592b70e562092025c05b02ba14f400d853f21ea14c404a807d0322012c0a3815b00f20b420c8c15d0a7a006c29f81d1032221820e8c01b0a7a05741548a8e832314f4298801b012a10dc25386cf1eca1c5c35e923d16ed01f600d88a1111e22fc1e3843705520742016c15d0a7a006c29f805b21ea0a84016804b00fa23ac46a88bf078e10dc0e8407d80b6057429e853f003643d4150802d0096051c03e85a103221be43bd419180b614f41508531012a307c2c485730481051e5518ab50d9a2a3c1e381d080fb016c0ae853d0a7e006c150802d009614c404a82d10d8201e495b8b8a80f31afc77c807916be44bc59f40798d8a1a2421b9240809729cc57388a115fa12bc0ad82f4805b012c150815d0a7a006c29f815100b643d42f3802d028e01e467b8a7315ce2be40ad92ac80f300b40a885e7009617140a38079080a33d41d540798a6214f400d809519ee01e4192860f005a14fc2b7804b00fa0cd40a8819103c2014c0e941e1862a0c6c1f541d380a2336a0c8c5310a7a006c04a8cf700f20c940168151057e14fc2b7804b00fa0cd40098107075607c466d4147862a17e42b785c51c22051c4d08403185900b629f856f0096016c29e8191131616ec233835106ae183c016404b80b614f400d815d0095054629e815d050a05420d4c095065e0684506815b10fd05462b7805b0a6214fc39981510a7a006c04a815d1f4603841f48f6903f2166c04f82c10196068449586b10171054629f8e770ade016c29f81910352074c2cc853d02ba1de40a841d383fa07842cd41a98b22198a0cac53d051a05762b782990492065404981a90b3605742b782490352166c0ca88a282bb1a1c7fb80090cbe05720d4c53f032a024c124829900b615bc0d48191047a07a403a81d30d0d07a629f82490532016c2b783db205e025c7e641e1847a074a0d4c1950126141c65e8cae832b080429e927082d70a1c085403799ba01aa008c037169a00442ad803783de00dc1168b04806f255c0ca8b59031600dc12f81e1151608bc0ea922f037242e40b581a8832b08bc0ca8b4514d2150c11884ae832b08bc2a18cdd03d212ba01bc03716b206545a285f9045e086c45d8c5116761f6c582421b8aca06545a2848f03c22a2c51b815b1eed06560ca8b3b23f63d447a28956806f28dc01b8b4503c22a2c155821b0ee61dd43bd869d0d561a9412c918514f1086e0ca81e11516086c2fe84891675086e829868b07520aac35286930c860b3c16882571e7e023409f821a806f07845458a370556123c5018a1d0aca3c4c38786430ee6023401b422f845e2d344e881e1151606ec4ab422f8022078454589d112ae08dc02d8b4522f21b143448541083a12ba116c0c30616255a0f0c95703c208b20dccd3d037108b60088b4d03df07bc0a780948023004404a420182ee00720f0c1e107ed07be0c5895683d3419c45d41e1801a116c58280c3085a319459d41958aca016c5a6415390562f02008c2650ea21a746008010808324740f08a7b0082065453e853f02a62a0448e81e1052a29ea0f0c18b032a21b453e4041923a0784540805b14f606540208a7c83c324742a18a6500b629ec0ca8a7d03c215b453b85d9064a062c0f48737045a07ba0f4c1b91aee190433d41e180b629ec4cf819514fa414448e419b8e4e1a4c89a41958a6229ec29b8a8104ca1d4434e8257031624720a9c3490a7a29ec532852f14ed02ae7d78e3c81430964213869b09423de4617840c813b13ac0cd401d8a7a028429f8867015614fc73b809d0bce290c02d853100d62ef42b580a9013602642cd857102a6140c67e801b111600720a9c56b058502ae29f80ab0bce01ac2fc85c50056)) (q (ReplayFast.packedGroup 6 0x118c0b4801502f2171c01a809b018a32644168056818b171c1fa8c250691026e0b485c7005e17142e18bd5073a058c8138daa806b00d41ae8bdd17a500d61ae8c88802b05e42e3802f0b8a019422a809b1f9e328464c80d1105a32241a48015006a2f54062804881a3171c22a85c5193220b41a4830901a1026e04d83b107b505e630384df01c61372034c06902f2170c2e38363041e31d20bcc58f02f2027c638417998e60194965833d18dd01a62c7860702f20d8c0bd8c710a4201a20bdc17906c6019463985c50b8e0cf41ad8c6e82f3181c271416d868601920b4c5c70199058e69c8c76823b181c30485c7014e171c06685c3023a181c2e185c701323bec8068ef717a9047678486310215034e4648bc480cb0194069811d001a116415980d300ca047400684af08b2062426181631126096434d86a31ef219c40b4816d050205ec0ca8dd9113905b60698065095e11645088dd910e105a62ea82b11ec504760bd816314de034c0c48163023a05a4154816d13720a740bc837d03fd05e60b1930e82db0624154816c82d3058c44e8497031205a40bc86f914050626032816302f61f9c57b40d380ca14f40bc80650a6e034c0b1926b15c505ee29b806482c7034c032853d02f2058c93441698a7a01920b1c0d300ca0d3c2fd86d0823b183430585ff00ca058c0bd84f3031205a42da84f3023a26fc57d814301a506260c480d30aba14420c4c48f0926034c0bd880702d2182c0328189033a116497a419d82d226bc0209257158106264da818909ae29aa0cac06515c618f455f41918bea388a0b4c065001a17d40b4417b8c1a01942ff860b257505a630691c282c744f40bc406580ca058c14a806482c707b40bc4153855212aa032c15300ca007c4de415395ba05e40a98ae7090a05a20a9c17915ba013c244815280cb075456e817b143e019402d8ae7090a058c298806b012a2be403c809c82c7016c573816315b905ee0ea8add02f6016c00e8ae70032121445080fd08d62be20bdcadd02f2159c6f4416da1da034a0b1cafd0032058c45041698aca054e13e818b06d102860668e230982354a030c02f0bf21fc459385c3128e01842a180a1064227141e6819702d2010411b8221005e2c9c2fa815282d301e4006829b0bea35fa050c079005e2c9c58781690082003421680cd1aae2c0c1f18255079a065c0508d53050228a20b4c8ab161e355c0ab907c82a701e40178b270a860474587853716462c0c390832522ba2c941b5843f1db901860178b2700c201040a8cdaf001901861a48161128e01844e2815322690186030829d05e200bc2a18b2680c30d240178b271156419c03041498a7a2c0a030c543023900be017806104ca1d4458690d8828f02440f9406180c2000e0018139803e0072030c2650ea2014c0178b0d00c204e4189920a82730014017807906920104189847281a305244674061a106236a029c00300a6007c030405384ca1d6434487510e0200bc586831300a60afc84684a1028e13340e0862b06f61584592841316d5014e030829d0aea0014017856d057a01e406883a700ea014c30a82a1046a04e20a3c3190c5504e658682650ea21d6c35281390626053c7ea818b124504e631582cf026b158455340d180c20a742ba82bd00f217e47d9812901a22eac80184f502e6014c1f7819919521f92094c56d053a487430a4061805e2c341328751003a1c32017c16b000609943a88129057a2bb403c8f7300b6126c2fc829d074e0c842ba80d1010600bc03083b2825304a402d8fd3068d04a602d89970c563654284881880f3051c2ef85e7000604d403c8a570272062c48b407980f217e42d283210bbe179c00185e5012a04d406a90e90252432434d908b0cb5051e2ef85e70006179404a813501aa43a44648e870273177c2f3800323d204a41c28a3a826b016c03c412980f2016c2ef85e70bca04a404a90e9145e2c9c8ba894c82631d4c8fd407980f204a62f38003800a000a06ac4e709d62e52040cb5b0bee431203cc0d500f2177c2f280950bce28bc4a681a10b92007c59889c909d644d429f86a115860a2a03cc0d50bbe179404a80790bce172400f853f025202040d0813113aa061c0dc413187be068409889bd13f60c9427587430e56145a098c3df0342061c89a848d065a1a8434d86811ef215340db8f6109d608d415088e702f62ac2094c9171476298400f84eb133200b434d913481ab177c06a8b270bbe2d441ef8b8116da128c5b680eb9e1e2e5206ac0d50bbe25344ad80790bbe179404a84e7027103562ef85e5012a021e2b286d080f3177c5de85e700f2068c29f8d3880f3177c0a285df177a14fc2ef8c17161a420463b40639a0a03ac96e8d12800b0a5400282bb205e11c2002c00508e1014604b800e800b0144031819f010e035409483a3057200140418061001e182c03c8cc28253353478a40d58626172444892ce80f30ae41d18fb324323dba029c40d077a1042028c087000a01e403a875f0ed1003e14d83ad251d001614d8053001e00140288135026101e612380870bd201e2031c0870536324c23880d500c6382c2598247262a0b7a031c087033e11c406a8215192613640948063081a0e8c6a54063810e11c406a87f500c6126c2fc85a502d2008206ac49b19260aec77a80ac810f021c06a82e914a6) (ReplayFast.packedGroup 6 0x8346078046800b000429e801500360004019800513b60a742a182db0641006e00280010066006c01c89db0092015c026811b19ba14dc0308b0d16d20f1c1928344809b001400d8001084a015a024c123000100e629e80008037276400f8b60800b000429e896102862daa000c033009a000408d812700a600dc66e801b000a173402488131482276c13282bd0ea21d5c3a787530d3a194c37982e716d6189c2758f2f15da0c4c7ec84b31672128404183250e3623a419383e5010a145c135857702ce095c0c68038809300140008127009a17342f687510e3e3802002c0330002046c026805319ba00140648c9b13b900160198001023601340298cdd006e001454a89db16d2099425e87510eb60a8434e86ad0d4a45da00dc01b009200cc000811b009a014c66e80c92246306a024c0330002046c026805319ba049c01b801b05ce022a00dc0330002046c0268053000a174401b8a95054631347cb80ed0db50006026801b23ea184c0198e61003600040e1804d000a413c54a401b80ee00cc024829d009a09943a886ad0d3a001412b818100362a54055849b02a501de0198049053a000402682650ea21c7c52d83010abe13a4356869d0e9e172c019862b227e120c0a980d0809300144d1804d04ca1d3c77c8f5300ee01344ec805b014e276a000c04d04ca1d6c352874f1df21d44356800500660444069804913461ed48118bbf24423d4c09f8211011a0ea491c81fb0b0a191c000810322850126026826501a600cc3098e6123ea1d4434e800513b62a5489a804904ad034e02682650eb61a943a886ad0d3a00cc0698bbf046a48e40de8c0111a5034e0028a9881a30014026903f0081001602680050426046a053c2650ea21c7c27991051ef6029a055c04d16d631743a88f2f2105013602680de813b15947934091860e02fa026c01f009a00cc730803301222a6c22289e100b6447403c809c812302ac08d801d012102ae01986131cc102464f08a47054643b44b340498eb61a943a886ad24c22efc18f9238806703440558065009203a4048810b030200cc46290d304c9024607480d101a603a40688091009103a60d58049815601942a180ab024e012454d8f49119502ae02480ab01d202f408c8a9b02ae2cfc21f8f84823303a405e823f08aa078c839409180b60242074c84f01d202ac465823f08aa17bc3a8869d0a623d1446240e981560cec0ed80d081a7016c46240ab8232034c0748119116a10fc068833b0a6e1e3c4638325109e062c055414f8932156208cc0d102321264074833b0ab1046606680e901a20cec29e81190a6e112c58786dd1621046673b8045008e1d9461d800700e24a62074c0d1009210b422c80e90232055c02089210183030408ec53d152904660688459085a213c45380c101a503a60688459019a087c2fa8d4681a3046446180d101d104660248159023a046c12d8118829b02f40c591b30b19048e2a18064823b03a429e861300be049c462906716c1046602480e90a7a2a54549926b124103a602480e9153601244438119153103a607488c316ca2d8c08cc4d504c903a608c8181029e03a208cc10b023203a687a80e904fa2db42af8b768233042c0b780e9919614c404a80e902362ddc275804b030503a60ad8763167d029e4ef91f516d5012602480a7021606040028bf3023501a60f18bf2809301240748150809303a403482810dee14f426d804900ca02f407bce3f0189012625b8049109e23140c58faf1c5903a603492e900ca003422c8281019a087c062c0ef07da403438340a792ce029c0ae80c516d9029e0748b6d00b643d405340e981d202544f08567031e095c0d286a081d3278446580e900b62db42b3818f04ae1a8434d812d1ffe2ddc0e192a7023209f2074d0f50a6236345b6409d813a2dda048c14d161d01a6048806903560f445204069812201a406fcb6d12ce03168dc8b76817f40f40324091812201a402d90f502ba029e4f082e522ce259a048c0050236042c0c0815d1836016c3ce8a3f132247646254069801a029c22c806900ca10b404888b515fe14f4104830916710246048800d00d2019421680be8183062c28a40bf8a7a0302048c00d014e116421688a7144a02fc04840c181860f7c82b90bd0d4612b433883e6814f003421680c50182029c08d805f01be14f452040df8236017c07a80d38a7a2312062c06900ca2cdc83388b48183030406280bd01a3213c29e926b118903160348065094e003421682590d461a247b240c1801a10b4053c8c3147e02f4048cc9f01be1a8c32e80f680d3003422d845d161a03a485e800d08b61174074842d166e22d40918f550712082202bc53d167100d6048815f09a500568068015023a18142cd40158b8a182430280150052065c11d81710ce5005601a836300ae029c05b801500d2170c2e38f09041e170c4eb8bd90519029e00a811d0b8a18242e18605186a232404dc9d7040d015e30386090b8e0304302811d0c12275c10380150b8a170c0694035802a047430385c50c12170c2e386051f5e39dc27e82071e1205a406940158b8e00bc2b880150942015c61380351f31015e02b86070c12171c7d784fd0215015e1b1803502d22f5400a84a10b8e00bc2b88607184e0d842718daa802b005401ac5c70c0e18240534015802a0d840bc85c30b8e))) (q (q (ReplayFast.packedGroup 6 0x126c1ca4013802e008c009805e8047000446e80bd1c8600e400bc0231a2a2e0400087db164e2d4424e9115002d008e04b88dc8027004c00082cb00ce2e62009cb510046179c01688dd017a004c554805117022eb41c04051805a237405e8050804700b446e80bd0046014601c8e43000100b600081110c2600b4029808300a1014e000802d16a20f8c4f98013155220c45ca833914ae467c7ec402d970202840008b810fb633745934017a21601fa009c013239e2704016801711b900b6009806e802f27cc4bc88af226a1a8409690aa802705dc52b8053172a004c5a88539012a13ac03b8b2700f200b400b869b180101de5a8849900022e0425180a6802f04140de807707ba471c35a82b4802705dc52b805316a2019406880c5020a06f4086822900ee05f4009801702fe0f7474180851702025421b84eb238e3c2c35a84a122a60a42068c0790bca126404a8001170213ac8cb40c5818a161c2a240c590623ecc06288dd04920a642b6820300b2014c241800101fa4402062c24902520aec05640a7a2322e52041c8dd19ba2d441f1888901d500e646e80830002126405e85fb0aba096407e907d0d361a8c0ab8f571ffe19a455482970242077c5a889f3257a00e444440838bf6020c593409797021c14000408f9962019202fcaa900be025c554405f93ae23fa028cb99164e000424380790bf2023c554805f0aba189c31686eb0d0a01342fc805f0aba000402884a1014d014624d8e0b1c0a10341d180512645029e14d849b240e2e9407d842d251e3fa498c408f97322c9c00084870596029c04780c91731029e2fc804d13e6069c5ca40a1a39e123c457827c812f02845ca89f30386473c038827300021a3407d826680df0a6c04b806f04ee02860008489172a27cc1e4824d015a0a840d34097970227045a880970c160a6c05080fb251e04bc7f480b703ee02b4150873e814323246094097891e2e541c1807900021a342518eef042e1c242b88697253e1042047d1cf09262aa41518a570bce0a842088571097a2e544e086190129020e85e8b5080ff128c21d919113620a6c55440678912019c55482a920de2d42033c561172900ce04b84b3096a00cc22e8867043a00cc22e8e7700ce17d480780ef00fe011c022806300e600240e6407f806617d4019845d1cee020c03f806508b2019c0228e3f0e0e001c5e6808f0255025e019845d08b20dc429e803300fe1174032845900ce065c2fa8e3f018a382c05280a0810700cc22e845906e101fe03f8032806304540188cda80670fb4077800d00ce17e404183610e7a1bec73b8007011e04ac2c7859521760a7c019408f8bbe4c82041c4e30936138404180671c72150c71f9289011d020e03380830a7a3f9a041c0830116048a047c4ef0245022e2d1808b1c6a0cfc71d408b86820d0c71940838e5a019e03380830bbe17e4014823909c612640458f048107019c22e8fae80ff136407f4067812e092c04b85df00ce003478c82510a863dcc0478baa80cf025c22e845900ce182c30782250bbe17e473b80a70409019e041807b00fe12cc03384de8107117443382250106164c87e4097812e02ac2ef81fd01a6037c26e84590f96034206fc4b50391034e04b80ab0e8e1164039809703fa177c068c5f9014d025e04b849b02c9025e04b845d1ced03262fc804c812f015426e84b3096a138c04b8083001a177c25240ab8c163a3a008c91f00fa14dc00880ab010e2a22060c307024502ae29e807d951e01f40558a8880fb030403e85e9006f00dc73040c18a621c8c2f48041241e030c452907281572a3413287510e3e02ac7bd407d910a01f40328455017a078c89540ab8316247a03ec1ab0a7e2a2200ac01500f9029e00a8154811b00547a6408b802a05ca042c01505f101de00a8cf480df0054960405f802a09ea029c01524d9013600a8320807300547944033802a12ea011ca5717022d4407a88dc8037378c6dd84751bbd00169788001800214f40118005152a00140118921000a008c00d8a050002049429b8a9680470004019829b00a600340118053000200cc24d829b001a116427e401b800214f4000805300360034216806500be013412b86a30ce200e47ac8b0e80730054019801b00020b7408d80390a16014c0128281053612742bd8f4d16c212dc83482711d8101364b080530002006c0198025050206040c3804d13b5017e000803300a6006c012828100ca1594183920103024414026c105195e07642104039800200e402980650a6e2da40df8962804b0094022401b800a014c032800112420134549845100360304020401b803600cc24e8053000217d42ac404d80a60004019849b009a11642ac404d80020014490805300ca010422580c08037001402980650002006c549863d0082030c07b401b800a014c032801b152e00045428325009a046c02f811c809b130c3099141096e03bc758401b8a6e0002002c00500de058400d804d031e498a037c00500de000429b801b031e000403b8815010a077409140859622402c4a14077800200cc24d84590a861d92037c01b009a0aa4876895e8047118424e8022803700cc00d829d0002150c178405788a2019200dc01b009a0b2c4ec806f0ec6272a00dc053009a00cc24d86130035014e2a18000809b000408d805f0009012615481fe8037) (ReplayFast.packedGroup 6 0x45418080cf0b1e16641cb841100aa285a08ac0eb0abe4aaa067c74b02ee00b40b28740805b04042a180650216014400f81770e4200b42288117019e04541928011025a157c8dc93090922213208ac451022a04b683388d8822b157c8dc8855124e1244984402d805a045c08a8b432372254a08bcc0523724b22016c96d237200b2080c177003e0144085800f0a86019403c8721192a04045c28b47022b10fc19280ce8203003c2288101019e0c9483388bc820325f40a688e0819f37e42fa8e0680f32dfc83388da80d71a6449489ab155a066c8484067823a41fa00ac10b00ce00543bb806b1df63c62035c283002b019c2ef810b00d6045c15d84b9081e00542c7800d0bea0fb44eb8d1c80d7003403a8efa80cf014408580670ad614fc3998067003e14fc032810b00a201ac03c8305161a079203cc079012a017406781a10e42045422f8bbd1cb5019e001856502620474096818b000a042c03380691eee0a8c0e381008263000c2b28051012a04be8928256825b042c2fc8b0d18a203aa028c5390002391c29880650942042c29b8003001e04a452d871d0e4a3d5c3378051078e0e2a094c003024f0c1c032410b800200cc007836b024e042c2448079025a103c25084790e061aec02d80030dea04a47bd412d8066000400781270ae20dac02d80031f261cd435d8f7b029604a60c5805c824f0004019800f0912016c001903d0a46019206fc0ff1e8d034e00f804a81a30f1c032407d831601a2002c07d053205742b680050f0501f6798807d0ed20f3c1eb828918c2064c817407d8a720a64124856d205e481493a924d089d01be272806480a3323c06f40218ada007c00780030abe0144010806f23720312037c00f00de46e4064406f8baa003c2af848f094e49ac08d86448073062c0624021853a026c03e80df091e0122007c0390006008400780d300de159406882a9024b48a400041239b1a000a009cd990bfa3ffc34984aa8007000c009404f8006013a080c0030201048600185b8812b000c04a411d8006232208dc00310850466001925a822b000c561410d8006337a085c00321d1041600191ce8207000c78440ff800633da07ec003238903ee0018b2081ef000c8a240f580064432075c00321e903a6001883e81bf000c5a440d980062a8a06ac00310dd034e0018ab081a3000c5ad40cf800628ba064c00312e103160018986817f000c4e440b3800627aa056c0031359029e00189fe8143000c55a409b80062d7a04bc003171d023e0018b34810b000c4474083800623aa040c00313a901fe001895a80ef000c480406f80062e82034c0031255019e001891680bf000c45f405d8006253202cc0031161003e001805902ba01744738017001e31445c58b31226634548d4405d8006000402e87051715017600180590002005c47380bd01fa106428f40598002000c4fd80390026063c12b8693239e016461e88e680b3000c02e800300b20a6c4fd80390026063c24d825720021a8407d864d025e02dc033898280b3000c4fd80390026063c8e782a104ae1a84326812d1306017c056823503ce01645ec80b700cf000c1858dcb017e2cc202fc00300bb27ec01c8013031e473c8bf8b8a807300e401080928073000c47380bd04b21a8c34480211742016c5c58dd716b50086001806700722ac4010815d00b90086001802100d2017c5c5406980b6019e00189830166004c01088e70096095c350869b0c9a3ffc8488095097a0a8414980fd0001012e0018d148073000c01c804b00b62e2a025c0030042012c02fc0811661012e0258039800600e45c5800300022d6c1f1804f000600844738001091603f46cc8bdb1ffe128490f82931106298201cc03900060084473815b0922298468a8f768073000c01088e700720a8468a8d368073000c5ad802111ce42342508d150c5e0002010c00300be2e2c0338ab1007201a409c802100260a846c684bd13f6025466e80d516622d6c0a284fe80d3000c0338ab103ae01bc00f806880df000c01c80671562004c6c689fb1a2a071a034c9fb21da260a01cc00300be00e2033c00300ce01a40288b3080cf000c0338b3100d3000c02f8b8b091e42f45ad4067800645144fd805f1716123c01b8d870025017e02d8003019227ec009818f00a7095c01fc693000212245014039891e2e2a010c003004200bc66e8b5b1a2a000459884a30a7e023a017c003003a473a010c003038e09f44fd801d031e004a002ce7704c60362001c295000600840178313000a2d4c2e785eb0ea2237c95b8b96805f01a4010c021002e0014001802100a600bc14e82650ea21ab434e849b00720cac0a98134805f001400082650eb61a943a78ef90ea21a7401f802f0cf23aa44e7403f972e27d40a18aaa805f00146764021805e0a1c001802104ca123c3a88005007e420c553403f84ca1d4431584b1065500be1438003000a2e0c62e87510e9e1ab477c8021005e00fc54f402f800600145c185cb063240b2001c003005e05ac66e82650ea600047e991fa80a70a54002897704ca1d4c2b091fb000101460078c50800b09943a98004807f450c7a9846d000100e6000813104c900b629e8b7c804f0c14032400f801e17fc14d82490135003e318860105360b7c4eb800e802f126c00b89d71d462f6401f8027019d008e22e800c802f)) (q (ReplayFast.packedGroup 6 0x1b0438a8693005e0a9c152803f05a610ec5d7803507863d146c681f2807f0584010402f800615942478fc10041004e0018565002a0014009800300021224288811a802704a400a802f0002030424480130006012c6cc8c5f1df21bcc2ce861d0136025c02a8c32805f003c00a802f000a000c08d80c7217100be02780190042000c01781270002122479381c700ed00be00c8003024a049c05780210006023c0e380808033043400a802100060064041856500590066086802100063d2400c856d01fe15940ff402180b2008481e800500d2000c093856500fd00860028011002a028406c84a7091e000c2b285d51406191434982570316046a00ec2a90135004e009801d005e016400a80208027007402c801300de00fc94b83010006159400a8003018a01fe0639200807f000c05b803f04b1004e009800500fe00440008ba7001d01fe000801d005e0a7403f85ff00960126244804880ff007401780590222037a037c01d00de00ba009c02f003a000c028829d00b2127400280110aca02bc009406f80b204442db80de80bb034403740518952000200ec005021a000c00e80850aca367a00ec01d002a15b4086800300a2020c07f856500910146086801500063d242b28039807209f2016c5fd0d2e189c7a881130e1d007600c8105000a000c03f8051015a0ab41578005021a17f435286271ea20354056803d017602740c2801d231a062c086803d005a0e4c067839f194d00b601e8399028d0076002810d00b2024402e80b3003a00b4268409d821a09f2047c18f013901fe00a8083014e01dc00280a10b1608dc0624077802a029c0c7800280330064028c10d024500660828005015a09b406a400580320014017c11d001e42e400140198a620014028853f003200bc05b801500b621f40868077014e02cc02e80d10416133203bc10d00ee15a408682f680ef01dc062807f019204642b4806e805f00bc0288059011e0d64028853f021d023e028805b223501f603092c2805f01440c0802f021a03dc13e4051800a041408e8003001e001400a809509ce13e438e8649000208cc02882f280bb02cc253808080b30164069800500ba2c3407a80dc80bb016c0018059001e001408e80170a95004e154801280b301f400a80d301ea023c02e80bf01d6043402c405d802a03d4047807d01fa017207ac0d301ad01f6020849301ea034c2fe869300b601f207ac0d3161a17f434980f500fb000c03e825681eb034c58685fd0d2601a489a801f015903ae00a808f0552034c0e380af8912000202ed0ed00b90166057805881a7034c2b48105005e048402d80b3017e431404040dd81d609f205ac00d0bea04dc10689d7016a38fc0238fdd1f5e01142cf82e100e201d41718009000e2fa48da81cb19aa018c4348fe709721322052c80f18221a5435785d70d8501462b980fa80473c5c34d4017802e03740118051002e037402d8103001a02940cb8d5702060c5c09381908047008c08140eb817e061c02e40dd816e03745ec903d1ced037605e8137000a035402d800323aa003a06dcda901da37f2067c10d0dc9031e0c58002818303d404b84a3013502a625380551cd5019619e8064811b0f14032408b8682019203dc44b00c901e619f806480cf10fc0324061864a019202ac43700c9014612a8004806f14f401b403180c22ca2017c015012500b618682228033005400c401d81aa056c0564015805a007400a853d1fa500b600a8543005a0a74178401d802a14f400e802d00a2042c2fc802f00620d246288c1107e61a84326805513ca25ac11b81ea80ab1fcc4f381bb12d900c600a801d0a86463c032402f802a150c032802f088600041f080dc805f042c00a853d0a8600041f88b0d00ca031c33f827d08621e5a00ac015005e00b4085801f19ba000c0188055069100c600f800300a214d404a401d8062019c0288095005a007400f8cdd000614d4020401d802a00c40338051012a02b400e800309ce159c1294067805a073c00a40318062019c127801480cf00b40188cdd0bf2150c0328067060e01043b5848300a201e479e801080f31bb4378864d0d26095c0c5851b124d019e016803119ba0104000853d02161f6c54f40318a7a005426d803100f20a84407807b101e019a03dc9a704862a9a03cc01509b600c429e8e890ae201e44d389250ece2a9a03cc0150a7a136c407803100cf1a6409740318a7a01444078aa51352159c0609200805b00540168051003a019c01884db0a8900c601885f900f20234016829e80f3019c032802d003a042c7e9879d00f601e413c827c80f7042c2f3802d003a019c2078e8920261e747e984a1054201ec0328c050e1e2a7c60280da80f7042c016801d1d12404c3ce8fd3054241fc608880f1a6e3f9a033c543005a00be00e8003023a014404a802f025d00c6016801d090600c42a1800f00ce000a018c60b005a179c0188e89081e0afc08584b91e5601ec0544031805a179c0188051003a15142fa8a43032e042c2c7859108c2047c203901900c610a467540318bce0144390802d003a033c2c78065032e0fb480c8047008a38fc0458071000e3f9c0838030819f182c01682bd0bce042c809840f0f223cac889402d805a179c00a402d805a005202ad26b00b900b6085801f005a000c08080eb20fe06040288095057a) (q (ReplayFast.packedGroup 6 0x246ab88df000e0aa40118258801301340088024800b000c088801b0012001200bc0030026005c01a8015001e27d4018803f0d2a030c11b802e802f004c2e98007002e006400f800f0552016a00cc019002e008615480070ba6007e30d927f0ee5006600780130096001c3b3805c802f00640018013001e0f32009c0030a6a010400985d3000e005c0c581f4802f000c29a8013000e174c30985650002122400b8efc8033000c02080070ba607d2009c535010e000c00a894e8013004403d400582ae0062001c01100060012003c011000e142c00f85730042003c2b980090a16004c154806a8027065c0018013000b00142ac40218552015a004c045008e275c7d792a1001201cc6f8401f8006043c806873700f1004e0018b2513e201ec06181871c7e356a006c02700f64682003c61300fa0044023400380aa005400e80110006011c022807300e2002400381ad01ca016413a400381460074001400b82c20062001c00d003e003c00a801301c600cc4eb8ec51e6e002400581af00223bec039807100ea3eac1d3833300061abc71280651c45007e00789d70052065c318829d0765003600f80130042017c00e8fdb1cee38fc95080471d8a3ebc02280e300020224039807100ea001c01981070972005400781b119aa05047d580cb10f200ac01d808d1bda132410c81b5001a07540f940038196004c015826110ba0e1c00140218022007c2308012803f00740098039003e0084287836f00de00b406581a1098d00b673b81b30b4e0d2c03181fd179900860098039003e0334037802080573a640328e9a803f004c037810b01c639dc7628e3f1c1604ac09d8d1c8027403400e800f00660044009802b00da00b4021803d003e01fc357808105562b241b983171d323a9433e808b066e3a7a021c033002200ac036802d007a007c00786af01020ffc0288524805b38ac045816d1c4a0bbc711402b802200748068033005a00ac042402d801e010c0168012808700a40738198805b39dc0558764803f0044016801f009e019c042402d803e00b42cc8032805b007400f802b82da022c04c8fa3008623bc74f401f803e019c027401f801e01fc00f802d172646e45ce401f80fe00b400f802b00e600440278069102d00ae01581b1007b01a4027402b80fe00b400fc0cb034201fc016800f00224034027801300d228f452c804900c206ec4cd856d0b36027c27080770171004e015900d00660fb4045816d009e01a403f8e9f002619f400f402b803a01fc0078011009e01a40428e850106163c04f839b00663abc1cc803d00ca3a94070802b01ce3eac0cc8dff1d3a3f9409e40858022166401980991f46010c752800b00ca1c4a041c011001e4034019859b0ada141471580d11821007e0458e9f07760ee47538d0d098a007a03cc0791d9e3b540328ec880f3020c76680791d8d020e0b6808b1d85003600680a480d7003403540039b4e000a040c00d101d01fe78c800280fb00348dd4077801a09ba037c45d000501a62f1800280cf1784001405f88b6000a02ec00d154d016e0068924808300340204059801a0b1a02bc00d125101562fa8002809f0c8c001404b801a269a024c00d141d00fe0068aaa8073116400140378006150c02b4035802a00b2019cdfd00663af407880f31b521bbc6b8403386c638fc02280471ae2001c03880e501b500be821825c805b000c2a1800f12f600344968565005a253c4ae8067005e007c0b0848f01a220e2017c00308b2053a016c56501ad007e001853d1706049c4b980030a7a2e0c11385371711006e0068041003600544a784c71da5006e006804102ae000c01783490a8614f4019801f006a00b400d8f98806b003402080311aae3c0a017c00d003e0104261815b0022015406684611aa200543b18f98805b062c0338f5d04b9007e24b801f0292000a00fc941031602f42b281748037003402092610aa21b0200bce21001b000c00685f50006006c006801f002e36ba00fc0030036007c066801d001a0044010c10f01c6011c0228d6d1ae201d40058065066635ba00fc01105364a84171401b8006006c099800c8037000c006845b0036180c05a800300360034807845b1c7e11ba00dc003001a3f742fa82e28033030c93f80f88027000c29b8336800b000c2a180030a7a38fc077810f06ae127411580190932000400a8165008e01c403a810901620dd40098197096e00147f380671a62006c0768d90803b14dc00140198c1e0bc2009ca55187601e466d40118a86000a007c53d0005001645b884d24d622e2001c005003e000a002c005001e02b402c8011000615a400a80a100b600dc06c810d00260172007c00f0001004e29f8002801f003c0018015012614fc02d80c1002615a404080d50166175405480550e2e1af4298807d0129004e00a8569014d003e007800300b2005402d809b018200dc1f18bdb0105003e244800300b20aa4562802d006e017a001c0010912004c000800300962b140104003801e012c00080031bd20202007c02f00320054017804b002600840868d991eae000400e84a9191e003a017c29d0096000401080130ada0122009c0150026000c2b2810d0071004e000801500b2004c0178097000615942448f6b04fa02dc03b8d45053a16dc7a3402f804200540018565013603a42478a1d0bfa) (ReplayFast.packedGroup 2 0x44007801d0002001400180070316014a001c0031645001e0018948800b124c00640018006004c0028041001e005401f80c30ba6000c020800100ba0f8412c84eb0ce900160018013002a003c002800700622e0c223800a800f000c2e9800700420d240b0803705d60002002c003001e005400280170026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29867 : (runProg 6 (evenMask 217) (s29867,get4 s29867 0) p29867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s29867 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4600 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1125,Z5431,Z1125,Z1125⟩,⟨Z2164,(R Z6256 u28 28),Z2164,Z2164⟩,⟨(R u126 Z3198 126),(R Z7455 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4979,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,Z5615,Z1427,Z1427⟩,⟨(R Z2321 u61 61),Z6584,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3512,(R Z7691 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u29 Z618 29),(R Z5071 u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1712,(R Z5754 u107 107),Z1712,Z1712⟩,⟨(R u116 Z2589 116),(R Z6961 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3735⟩,⟨⟨Z864,(R Z5186 u84 84),Z864,Z864⟩,⟨(R u38 Z1931 38),Z5841,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2859 120),Z7162,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),Z5453,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2206,(R Z6326 u80 80),Z2206,Z2206⟩,⟨Z3254,Z7518,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z396 1),Z5000,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1553,(R Z5634 u117 117),Z1553,Z1553⟩,⟨Z2401,Z6690,Z2401,Z2401⟩,⟨Z3568,(R Z7742 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5119 u84 84) u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1764 u102 102),Z5773,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2645 116),(R Z6997 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3778⟩,⟨⟨Z926,(R Z5238 u107 107),Z926,Z926⟩,⟨(R u7 Z1992 7),(R Z5871 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z7243,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4731,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1210,(R Z5482 u109 109),Z1210,Z1210⟩,⟨(R u12 Z2252 12),Z6424,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3337,Z7557,Z3337,Z3337⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z5028 u107 107),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R Z1600 u93 93),(R Z5668 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6897,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3615,(R Z7767 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5148 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R (R Z5795 u107 107) u109 109),Z1823,Z1823⟩,⟨(R u116 Z2706 116),Z7063,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3833⟩,⟨⟨(R u29 Z1028 29),(R Z5268 u107 107),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z2030,Z6108,Z2030,Z2030⟩,⟨(R u121 Z2964 121),(R Z7300 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z287,Z4925,Z287,Z287⟩,⟨Z1358,(R Z5504 u117 117),Z1358,Z1358⟩,⟨(R (R Z2290 u76 76) u107 107),Z6508,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3443,Z7623,Z3443,Z3443⟩⟩,⟨⟨Z519,(R Z5047 u117 117),Z519,Z519⟩,⟨(R (R Z1657 u80 80) u128 128),Z5687,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6928,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3689,Z7823,Z3689,Z3689⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5166 u84 84) u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5817 u109 109),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7101,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3873⟩,⟨⟨Z1088,(R Z5290 u109 109),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6180,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z7407 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4483 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4615 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,Z5438,Z1129,Z1129⟩,⟨Z2175,Z6272,Z2175,Z2175⟩,⟨(R u126 Z3206 126),(R Z7473 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4985,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5619 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6614,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3524,Z7699,Z3524,Z3524⟩⟩,⟨⟨(R Z647 u109 109),(R Z5092 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1726,(R Z5759 u107 107),Z1726,Z1726⟩,⟨Z2611,Z6975,Z2611,Z2611⟩,Z3741⟩,⟨⟨Z877,Z5209,Z877,Z877⟩,⟨(R u38 Z1943 38),Z5846,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2877 u117 117),(R Z7188 u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4671,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1169 71),Z5467,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,(R Z6338 u80 80),Z2213,Z2213⟩,⟨(R Z3259 u128 128),(R Z7526 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z5014,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1557 29),Z5641,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2413,Z6885,Z2413,Z2413⟩,⟨Z3574,(R Z7747 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z687,(R (R Z5123 u84 84) u117 117),Z687,Z687⟩,⟨Z1787,Z5778,Z1787,Z1787⟩,⟨Z2651,Z7022,Z2651,Z2651⟩,Z3784⟩,⟨⟨Z943,Z5242,Z943,Z943⟩,⟨(R u7 Z1997 7),Z6040,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z7252 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4909 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5487 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,Z6448,Z2256,Z2256⟩,⟨Z3373,Z7582,Z3373,Z3373⟩⟩,⟨⟨Z484,(R (R Z5032 u109 109) u117 117),Z484,Z484⟩,⟨(R Z1605 u93 93),(R Z5673 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2463,Z6905,Z2463,Z2463⟩,⟨Z3620,Z7772,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),(R Z5152 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5800 u107 107),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2726,(R Z7074 u80 80),Z2726,Z2726⟩,Z3840⟩,⟨⟨Z1046,Z5275,Z1046,Z1046⟩,⟨(R u38 Z2045 38),Z6120,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3018,Z7314,Z3018,Z3018⟩,Z4351⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4930,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5590 u109 109),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2294 u76 76),Z6532,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3456,Z7639,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z5053 u117 117),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1668 1),Z5692,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),(R Z6935 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3708⟩,⟨⟨(R u1 Z817 1),(R (R Z5171 u84 84) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1876 38),(R Z5823 u109 109),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7122,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3877⟩,⟨⟨Z1103,(R Z5294 u117 117),Z1103,Z1103⟩,⟨Z2105,(R Z6196 u28 28),Z2105,Z2105⟩,⟨Z3071,(R (R Z7424 u28 28) u80 80),Z3071,Z3071⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4627 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1139 7),Z5444,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R Z6294 u80 80),Z2186,Z2186⟩,⟨(R (R u126 Z3210 126) u128 128),Z7495,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4990,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5624 u107 107),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2364 62),Z6656,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3533,Z7718,Z3533,Z3533⟩⟩,⟨⟨Z652,(R Z5096 u84 84),Z652,Z652⟩,⟨Z1752,(R Z5763 u109 109),Z1752,Z1752⟩,⟨Z2633,Z6981,Z2633,Z2633⟩,Z3757⟩,⟨⟨Z897,(R Z5214 u109 109),Z897,Z897⟩,⟨(R u38 Z1949 38),Z5855,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7211,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),(R (R Z5473 u107 107) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2244,Z6368,Z2244,Z2244⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),Z5019,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u29 Z1566 29),(R Z5648 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2427,Z6889,Z2427,Z2427⟩,⟨Z3589,(R Z7751 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5129 u84 84) u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5784 u117 117),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7039,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3801⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5249 u107 107),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2013 71),Z6056,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z7268,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),Z5492,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2260 12),Z6468,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3385,(R Z7592 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z491 u90 90),Z5037,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5678 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),Z6918,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3653,Z7781,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u68 Z1851 68),(R Z5805 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2738,(R Z7078 u80 80),Z2738,Z2738⟩,Z3859⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5280 u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 Z2064 120),Z6136,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3022 57),(R Z7356 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4954,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,(R Z5594 u117 117),Z1375,Z1375⟩,⟨Z2304,(R Z6542 u28 28),Z2304,Z2304⟩,⟨Z3498,Z7654,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z553 12),(R Z5061 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1692 65),Z5697,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6940 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R u65 Z843 65),(R Z5176 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5828 u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨Z2825,(R Z7132 u28 28),Z2825,Z2825⟩,Z3881⟩,⟨⟨Z1110,(R Z5299 u117 117),Z1110,Z1110⟩,⟨Z2136,Z6220,Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7438 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4633 u109 109) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1146 7),Z5448,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R Z6308 u80 80),Z2194,Z2194⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7512 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4995,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u126 Z1541 126),(R (R Z5628 u109 109) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),Z6674,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,(R Z7733 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z661,(R Z5101 u84 84),Z661,Z661⟩,⟨(R Z1760 u102 102),Z5768,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2640 116),(R Z6993 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3762⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5220,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z5862,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7223,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4707,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,(R (R Z5477 u107 107) u117 117),Z1203,Z1203⟩,⟨Z2248,Z6404,Z2248,Z2248⟩,⟨Z3326,Z7543,Z3326,Z3326⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z5023 u107 107),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1588,(R Z5664 u109 109),Z1588,Z1588⟩,⟨(R (R Z2449 u107 107) u109 109),Z6893,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3595,(R Z7756 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z707 7),(R Z5133 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5790 u107 107) u109 109),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7058 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3809⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z5253,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z6080,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),Z7287,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨Z247,(R Z4919 u84 84),Z247,Z247⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5498,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2280,Z6484,Z2280,Z2280⟩,⟨Z3425,Z7608,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z497 12),Z5042,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1637,(R Z5682 u109 109),Z1637,Z1637⟩,⟨Z2485,Z6924,Z2485,Z2485⟩,⟨Z3670,Z7804,Z3670,Z3670⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u116 Z1858 116),(R Z5810 u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2744 u61 61),Z7090,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3863⟩,⟨⟨Z1079,(R Z5285 u109 109),Z1079,Z1079⟩,⟨(R u120 Z2076 120),Z6168,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3032 57),Z7377,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4463⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4959,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,Z5610,Z1390,Z1390⟩,⟨(R Z2316 u61 61),(R Z6568 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3506,Z7675,Z3506,Z3506⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z5066 u84 84),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨(R u65 Z1700 65),(R Z5703 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6949 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3721⟩,⟨⟨(R u65 Z851 65),(R Z5181 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1926 38),(R (R Z5834 u109 109) u117 117),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2839,Z7154,Z2839,Z2839⟩,Z3885⟩,⟨⟨Z1119,Z5306,Z1119,Z1119⟩,⟨(R Z2159 u58 58),Z6240,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4603 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1126,(R Z5434 u107 107),Z1126,Z1126⟩,⟨Z2167,Z6260,Z2167,Z2167⟩,⟨(R u126 Z3199 126),(R Z7457 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4981,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5616,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2348,Z6588,Z2348,Z2348⟩,⟨Z3517,(R Z7692 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z621,(R Z5072 u84 84),Z621,Z621⟩,⟨(R u38 Z1718 38),(R Z5755 u107 107),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u116 Z2590 116),Z6965,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3737⟩,⟨⟨(R u26 Z869 26),(R (R Z5188 u84 84) u117 117),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u38 Z1934 38),Z5842,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 Z2860 120),Z7167,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4081⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4655,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1163 71),(R Z5464 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z6328 u80 80),Z2207,Z2207⟩,⟨Z3256,(R Z7523 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z398 1),Z5001,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u29 Z1554 29),Z5636,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2402,Z6700,Z2402,Z2402⟩,⟨Z3569,(R Z7743 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z678 u30 30),(R Z5120 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨(R u116 Z2646 116),Z7003,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3780⟩,⟨⟨Z938,(R Z5239 u109 109),Z938,Z938⟩,⟨(R u7 Z1993 7),Z6030,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z7244,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4904 u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u120 Z1212 120),(R Z5483 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2253,Z6428,Z2253,Z2253⟩,⟨Z3339,Z7558,Z3339,Z3339⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z5029 u109 109),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R Z1601 u93 93),Z5670,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2454,Z6898,Z2454,Z2454⟩,⟨Z3616,Z7769,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5149 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,(R Z5796 u107 107),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7064,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3835⟩,⟨⟨(R u29 Z1032 29),(R Z5269 u109 109),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u38 Z2032 38),(R Z6112 u80 80),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7301 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z290,Z4927,Z290,Z290⟩,⟨Z1360,(R Z5505 u117 117),Z1360,Z1360⟩,⟨(R (R Z2291 u76 76) u107 107),Z6512,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3446,Z7627,Z3446,Z3446⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5049,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5688,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6929,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3691,Z7829,Z3691,Z3691⟩⟩,⟨⟨Z782,(R (R Z5167 u84 84) u109 109),Z782,Z782⟩,⟨(R u116 (R u68 Z1864 68) 116),(R (R Z5819 u109 109) u117 117),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u62 Z2781 62),Z7102,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3874⟩,⟨⟨(R Z1098 u30 30),(R Z5291 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),Z6184,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z7408 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4619 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R Z5439 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6276,Z2177,Z2177⟩,⟨(R u126 Z3207 126),(R Z7474 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4986,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5620 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2358 62),Z6632,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3527,Z7706,Z3527,Z3527⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5093 u84 84) u107 107),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u38 Z1729 38),(R Z5760 u107 107),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,Z3752⟩,⟨⟨(R u26 Z879 26),Z5210,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u38 Z1945 38),(R Z5848 u117 117),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7189 u80 80),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z4095⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4675,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1171 71),Z5468,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2214,(R Z6340 u80 80),Z2214,Z2214⟩,⟨(R Z3260 u128 128),(R Z7527 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z5015,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,Z5642,Z1560,Z1560⟩,⟨Z2418,(R Z6886 u80 80),Z2418,Z2418⟩,⟨Z3575,(R Z7748 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z699 u80 80),(R Z5125 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1788,(R Z5779 u117 117),Z1788,Z1788⟩,⟨Z2656,Z7023,Z2656,Z2656⟩,Z3786⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5243 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2007 71),(R Z6044 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),(R Z7253 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),Z5488,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u12 Z2257 12),Z6452,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3378,(R Z7589 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5034 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1606,(R Z5674 u107 107),Z1606,Z1606⟩,⟨Z2472,Z6906,Z2472,Z2472⟩,⟨Z3644,Z7776,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5153 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u68 Z1848 68),(R Z5801 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2729,(R Z7075 u80 80),Z2729,Z2729⟩,Z3841⟩,⟨⟨(R Z1070 u93 93),(R (R Z5277 u107 107) u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2055 u56 56),Z6124,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),Z7326,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4931,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1372,Z5591,Z1372,Z1372⟩,⟨Z2297,(R Z6534 u28 28),Z2297,Z2297⟩,⟨Z3458,(R Z7643 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5056,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u1 Z1672 1),Z5693,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3710⟩,⟨⟨(R u1 Z823 1),(R Z5172 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1879 38),(R (R Z5824 u109 109) u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7124,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3878⟩,⟨⟨Z1104,Z5296,Z1104,Z1104⟩,⟨(R u121 Z2117 121),Z6200,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7428 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4555 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4628 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),(R Z5445 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R Z6296 u80 80),Z2187,Z2187⟩,⟨Z3211,(R Z7502 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4992,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5625 u109 109),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6660,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3534,Z7719,Z3534,Z3534⟩⟩,⟨⟨Z653,(R Z5097 u84 84),Z653,Z653⟩,⟨Z1753,(R (R Z5764 u109 109) u117 117),Z1753,Z1753⟩,⟨(R Z2634 u52 52),(R Z6982 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3758⟩,⟨⟨Z909,Z5216,Z909,Z909⟩,⟨(R u38 Z1950 38),Z5856,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 Z2914 120),Z7219,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4695 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1177,(R Z5474 u107 107),Z1177,Z1177⟩,⟨Z2245,Z6384,Z2245,Z2245⟩,⟨Z3322,Z7539,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z430 65),Z5020,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1584,(R Z5649 u117 117),Z1584,Z1584⟩,⟨Z2435,Z6890,Z2435,Z2435⟩,⟨Z3591,(R Z7753 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z703,(R (R Z5130 u84 84) u109 109),Z703,Z703⟩,⟨(R Z1814 u67 67),(R Z5785 u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u116 Z2694 116),Z7049,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3803⟩,⟨⟨(R Z969 u67 67),(R Z5250 u109 109),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2016 71),(R Z6062 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z7274,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),Z5494,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2261 12),Z6472,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3386,(R Z7593 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5038 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5679 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),Z6920,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3656,Z7782,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5158 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u68 Z1853 68),(R Z5806 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2740 u61 61),(R Z7085 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3860⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5281 u107 107) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 Z2073 120),Z6138,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3029 57),(R Z7357 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4443⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4956,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1376,Z5596,Z1376,Z1376⟩,⟨Z2308,(R Z6550 u28 28),Z2308,Z2308⟩,⟨Z3500,Z7661,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z559 12),(R Z5063 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1694 65),(R Z5698 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6941 u80 80),Z2560,Z2560⟩,Z3716⟩,⟨⟨(R u65 Z845 65),(R Z5177 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5830 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z2836,(R Z7133 u28 28),Z2836,Z2836⟩,Z3882⟩,⟨⟨Z1112,Z5301,Z1112,Z1112⟩,⟨Z2141,Z6224,Z2141,Z2141⟩,⟨(R u116 Z3106 116),(R Z7439 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4571⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4635 u109 109) u117 117),Z35,Z35⟩,⟨(R u7 Z1148 7),Z5449,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R (R Z6310 u28 28) u80 80),Z2196,Z2196⟩,⟨(R (R Z3233 u61 61) u64 64),Z7515,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4996,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u126 Z1542 126),(R Z5630 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2390 126),Z6678,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,(R Z7734 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z663,(R Z5115 u84 84),Z663,Z663⟩,⟨(R Z1761 u102 102),Z5769,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2642 116),(R Z6994 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3763⟩,⟨⟨(R Z915 u90 90),Z5221,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R Z5864 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7232,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4713 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5479 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u12 Z2249 12),Z6408,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3327,Z7547,Z3327,Z3327⟩⟩,⟨⟨(R u26 Z446 26),(R Z5024 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1589,Z5665,Z1589,Z1589⟩,⟨(R (R Z2450 u107 107) u109 109),Z6894,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3596,(R Z7758 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5134 u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,(R (R Z5791 u107 107) u109 109),Z1818,Z1818⟩,⟨(R u116 Z2700 116),Z7060,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3823⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5254 u117 117),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z6092,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7293 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u38 Z266 38),(R Z4920 u84 84),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5499 u117 117),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2282,Z6492,Z2282,Z2282⟩,⟨Z3433,Z7614,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z499 12),(R Z5043 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1654 u128 128),(R (R Z5683 u109 109) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2501 u128 128),Z6925,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3674,Z7808,Z3674,Z3674⟩⟩,⟨⟨Z774,(R (R Z5163 u84 84) u107 107),Z774,Z774⟩,⟨(R u68 Z1859 68),(R (R Z5812 u107 107) u117 117),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2745 u61 61),Z7091,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3864⟩,⟨⟨Z1080,(R Z5286 u109 109),Z1080,Z1080⟩,⟨(R Z2078 u102 102),Z6172,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3033 57),Z7383,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4465⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4961,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,Z5611,Z1391,Z1391⟩,⟨(R Z2318 u61 61),Z6572,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3508,Z7682,Z3508,Z3508⟩⟩,⟨⟨Z599,(R Z5067 u84 84),Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z5704 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6953,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3722⟩,⟨⟨(R u65 Z853 65),(R Z5182 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1927 38),(R Z5837 u109 109),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2849 u56 56),Z7155,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3886⟩,⟨⟨Z1121,(R Z5308 u117 117),Z1121,Z1121⟩,⟨(R Z2160 u58 58),Z6244,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 Z3191 62),(R (R Z7447 u28 28) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4591 u107 107) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4607 u107 107) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,(R Z5435 u109 109),Z1127,Z1127⟩,⟨Z2171,Z6264,Z2171,Z2171⟩,⟨(R u126 Z3204 126),(R Z7462 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z334,(R Z4982 u107 107),Z334,Z334⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5617 u107 107) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z6592,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3519,(R Z7693 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z626,(R Z5089 u84 84),Z626,Z626⟩,⟨(R u38 Z1723 38),(R Z5756 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2599 116),(R Z6972 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3738⟩,⟨⟨(R u26 Z873 26),(R (R Z5189 u84 84) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1936 38),(R Z5843 u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2868,(R Z7178 u28 28),Z2868,Z2868⟩,Z4083⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4659 u117 117),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1165 71),(R Z5465 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z6330 u80 80),Z2210,Z2210⟩,⟨Z3257,(R Z7524 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z415 65),(R Z5012 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1555 29),Z5638,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2404,Z6708,Z2404,Z2404⟩,⟨Z3570,(R Z7744 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z683,(R Z5121 u84 84),Z683,Z683⟩,⟨Z1773,(R Z5775 u117 117),Z1773,Z1773⟩,⟨(R u116 Z2647 116),Z7016,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3782⟩,⟨⟨Z940,Z5240,Z940,Z940⟩,⟨(R u7 Z1995 7),Z6032,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z7247,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4159 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4906 u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u120 Z1217 120),(R (R Z5484 u109 109) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2254,Z6432,Z2254,Z2254⟩,⟨Z3341,Z7561,Z3341,Z3341⟩⟩,⟨⟨(R u26 Z459 26),(R Z5030 u109 109),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1602 u93 93),Z5671,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2459,Z6900,Z2459,Z2459⟩,⟨Z3618,Z7770,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z720 7),(R Z5150 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1839 u52 52),(R Z5797 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7068 u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3837⟩,⟨⟨(R u29 Z1038 29),Z5271,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2035,Z6114,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7302 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4251⟩⟩,⟨⟨⟨Z294,(R Z4928 u107 107),Z294,Z294⟩,⟨(R (R Z1363 u25 25) u28 28),Z5588,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6516,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3451,(R Z7633 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5050,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1659,(R Z5689 u117 117),Z1659,Z1659⟩,⟨Z2507,Z6931,Z2507,Z2507⟩,Z3703⟩,⟨⟨Z811,(R (R (R Z5168 u84 84) u109 109) u117 117),Z811,Z811⟩,⟨Z1871,(R Z5821 u109 109),Z1871,Z1871⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7103,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3875⟩,⟨⟨(R Z1101 u30 30),Z5292,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2097 57),Z6188,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3055 121),(R (R Z7413 u28 28) u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4499 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4623 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1135 7),Z5441,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,Z6284,Z2183,Z2183⟩,⟨(R u126 Z3208 126),(R Z7483 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4987 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5621 u107 107) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z6636,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3528,Z7714,Z3528,Z3528⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5094 u84 84) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u38 Z1731 38),(R Z5761 u109 109),(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨Z2629,Z6978,Z2629,Z2629⟩,Z3754⟩,⟨⟨(R u26 Z881 26),Z5212,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u38 Z1946 38),(R Z5849 u117 117),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u120 Z2908 120),(R Z7196 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4679 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R Z5469 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,(R Z6348 u80 80),Z2242,Z2242⟩,⟨(R Z3261 u128 128),(R Z7528 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z5016,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1562,(R Z5643 u117 117),Z1562,Z1562⟩,⟨Z2423,Z6887,Z2423,Z2423⟩,⟨Z3578,(R Z7749 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R Z700 u80 80),(R Z5126 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1790,Z5781,Z1790,Z1790⟩,⟨Z2658,Z7024,Z2658,Z2658⟩,Z3787⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5245,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2010 71),Z6048,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2954 121),(R Z7254 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4912 u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),Z5489,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u12 Z2258 12),Z6460,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3382,(R Z7590 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5035 u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1614,(R Z5675 u107 107),Z1614,Z1614⟩,⟨(R Z2475 u64 64),(R Z6907 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3645,Z7777,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),(R Z5155 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1849,(R Z5802 u107 107),Z1849,Z1849⟩,⟨Z2731,(R Z7076 u80 80),Z2731,Z2731⟩,Z3854⟩,⟨⟨(R Z1072 u117 117),(R Z5278 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2061,(R Z6130 u28 28),Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4933 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1373,Z5592,Z1373,Z1373⟩,⟨Z2299,(R Z6536 u28 28),Z2299,Z2299⟩,⟨Z3469,(R Z7645 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z547 12),(R Z5058 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1678 1),(R Z5694 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2541 121),(R Z6938 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3712⟩,⟨⟨(R u1 Z827 1),(R Z5173 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1885,(R Z5826 u109 109),Z1885,Z1885⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7129 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3879⟩,⟨⟨Z1105,Z5297,Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6212,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7434 u28 28) u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4559 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4631 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),(R Z5446 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,(R Z6300 u80 80),Z2188,Z2188⟩,⟨Z3229,Z7506,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z363 71),(R Z4993 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5626 u109 109),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 Z2367 62),Z6664,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3545,Z7727,Z3545,Z3545⟩⟩,⟨⟨Z654,(R (R Z5098 u84 84) u117 117),Z654,Z654⟩,⟨Z1758,(R Z5766 u109 109),Z1758,Z1758⟩,⟨(R Z2635 u52 52),Z6986,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3759⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5217,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,(R Z5858 u117 117),Z1977,Z1977⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7221,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z4119⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4703,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R Z5475 u107 107),Z1182,Z1182⟩,⟨(R u12 Z2246 12),Z6386,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3323,Z7541,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5021 u107 107) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1585,Z5652,Z1585,Z1585⟩,⟨Z2437,(R Z6891 u28 28),Z2437,Z2437⟩,⟨Z3593,(R Z7754 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z704 u80 80),(R Z5131 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5788,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u116 Z2695 116),Z7050,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3805⟩,⟨⟨Z971,Z5251,Z971,Z971⟩,⟨(R u71 Z2018 71),Z6068,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z7279,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4916 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5495 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u12 Z2262 12),Z6476,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3388,Z7599,Z3388,Z3388⟩⟩,⟨⟨Z493,Z5040,Z493,Z493⟩,⟨Z1633,(R Z5680 u109 109),Z1633,Z1633⟩,⟨Z2481,(R Z6922 u28 28),Z2481,Z2481⟩,⟨Z3658,Z7787,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5159 u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R Z5807 u107 107) u117 117),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R Z2741 u61 61),Z7087,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3861⟩,⟨⟨Z1076,(R Z5283 u107 107),Z1076,Z1076⟩,⟨Z2074,Z6154,Z2074,Z2074⟩,⟨(R u57 Z3030 57),(R Z7359 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4447⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4957 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1388,Z5597,Z1388,Z1388⟩,⟨Z2310,(R Z6554 u28 28),Z2310,Z2310⟩,⟨Z3501,Z7673,Z3501,Z3501⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5064 u84 84) u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1695 65),Z5700,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,(R Z6942 u80 80),Z2570,Z2570⟩,Z3718⟩,⟨⟨(R u65 Z847 65),(R Z5178 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5831 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2837,Z7146,Z2837,Z2837⟩,Z3883⟩,⟨⟨Z1114,Z5302,Z1114,Z1114⟩,⟨Z2151,Z6232,Z2151,Z2151⟩,⟨(R u116 Z3117 116),(R Z7440 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4643 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R Z5450 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R (R Z6312 u28 28) u80 80),Z2198,Z2198⟩,⟨(R (R Z3234 u61 61) u64 64),Z7516,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4997,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1546 126),(R Z5631 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),Z6680,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,(R Z7737 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z675 u30 30),(R Z5117 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1762,(R Z5770 u117 117),Z1762,Z1762⟩,⟨(R u116 Z2643 116),(R Z6995 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3775⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5235,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z5865 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7240,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4137 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4715 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5480 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2250,(R Z6412 u28 28),Z2250,Z2250⟩,⟨Z3331,Z7548,Z3331,Z3331⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z5025 u107 107) u117 117),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1597,Z5666,Z1597,Z1597⟩,⟨(R Z2451 u109 109),Z6895,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3613,(R Z7759 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z713 7),(R Z5136 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7061,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3825⟩,⟨⟨Z1023,Z5256,Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z6100,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4922,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5501,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2285,(R Z6496 u28 28),Z2285,Z2285⟩,⟨Z3437,Z7618,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z500 12),Z5045,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5685 u109 109),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6926,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3675,Z7819,Z3675,Z3675⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5164 u84 84) u107 107),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z5813 u107 107) u117 117),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨Z2772,(R Z7097 u28 28),Z2772,Z2772⟩,Z3866⟩,⟨⟨Z1082,(R Z5287 u109 109),Z1082,Z1082⟩,⟨Z2083,(R Z6174 u80 80),Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R (R Z7401 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4467⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4962 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1392,Z5612,Z1392,Z1392⟩,⟨(R Z2319 u61 61),Z6576,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3509,Z7684,Z3509,Z3509⟩⟩,⟨⟨(R u29 Z609 29),(R Z5068 u84 84),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u65 Z1703 65),Z5707,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u58 58),Z6955,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3724⟩,⟨⟨(R u65 Z854 65),(R (R Z5183 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1928 38),Z5838,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2856 120),Z7158,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4049 u84 84)⟩,⟨⟨Z1123,(R Z5309 u117 117),Z1123,Z1123⟩,⟨(R Z2161 u58 58),Z6248,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z7448 u28 28) u80 80),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,(R Z4595 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4608 u107 107) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,Z5437,Z1128,Z1128⟩,⟨Z2173,Z6268,Z2173,Z2173⟩,⟨(R u126 Z3205 126),(R Z7470 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4983 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5618 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2354 62),Z6600,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3521,(R Z7694 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z646 u93 93),(R Z5090 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u38 Z1724 38),(R (R Z5757 u107 107) u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u116 Z2602 116),Z6973,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3739⟩,⟨⟨(R u26 Z875 26),(R Z5192 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u38 Z1937 38),Z5845,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2869,Z7182,Z2869,Z2869⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4667,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1167 71),Z5466,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R Z6334 u80 80),Z2212,Z2212⟩,⟨(R Z3258 u128 128),(R Z7525 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5013 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1556 29),(R Z5639 u117 117),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2407,Z6884,Z2407,Z2407⟩,⟨Z3572,(R Z7745 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z686,(R Z5122 u84 84),Z686,Z686⟩,⟨Z1782,Z5777,Z1782,Z1782⟩,⟨(R u116 Z2649 116),Z7018,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3783⟩,⟨⟨Z942,Z5241,Z942,Z942⟩,⟨(R u7 Z1996 7),Z6036,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R Z7249 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z4908 u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1222,(R Z5486 u109 109),Z1222,Z1222⟩,⟨(R u12 Z2255 12),Z6440,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3372,Z7572,Z3372,Z3372⟩⟩,⟨⟨Z473,(R Z5031 u109 109),Z473,Z473⟩,⟨(R Z1603 u93 93),(R (R Z5672 u107 107) u109 109),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2461,Z6904,Z2461,Z2461⟩,⟨Z3619,Z7771,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),(R Z5151 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z5798 u107 107) u117 117),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨Z2722,(R (R Z7072 u28 28) u80 80),Z2722,Z2722⟩,Z3839⟩,⟨⟨(R u29 Z1041 29),(R Z5273 u117 117),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u38 Z2041 38),Z6116,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7303 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4343⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4929 u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5589 u107 107),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6524,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3454,Z7637,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z5052 u117 117),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1666 1),Z5691,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z6932 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩,⟨⟨(R u1 Z814 1),(R (R Z5170 u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1873 38),(R Z5822 u109 109),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u62 Z2790 62),Z7112,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3876⟩,⟨⟨(R Z1102 u30 30),Z5293,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2099 57),Z6192,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3057 121),(R Z7417 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4624 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1137 7),Z5442,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,Z6292,Z2185,Z2185⟩,⟨(R u126 Z3209 126),(R Z7491 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4989,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u29 Z1461 29),(R Z5623 u107 107),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6652,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3531,Z7717,Z3531,Z3531⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5095 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1746,(R Z5762 u109 109),Z1746,Z1746⟩,⟨Z2632,Z6979,Z2632,Z2632⟩,Z3756⟩,⟨⟨(R u26 Z882 26),(R Z5213 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1948 38),Z5852,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7209,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),Z5471,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,Z6356,Z2243,Z2243⟩,⟨Z3318,(R Z7530 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z5017 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1563,Z5645,Z1563,Z1563⟩,⟨Z2425,Z6888,Z2425,Z2425⟩,⟨Z3579,(R Z7750 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z701 u80 80),(R Z5128 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1791,Z5782,Z1791,Z1791⟩,⟨Z2665,Z7026,Z2665,Z2665⟩,Z3789⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5248,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2012 71),Z6052,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z7266,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4913 u84 84) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5490 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2259,Z6464,Z2259,Z2259⟩,⟨Z3384,(R Z7591 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5036,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5676 u107 107) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),Z6911,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3651,Z7778,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R Z5156 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1850 116),(R (R Z5803 u107 107) u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2735,(R Z7077 u80 80),Z2735,Z2735⟩,Z3858⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5279 u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 Z2062 120),(R Z6132 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3021 57),Z7347,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1374,Z5593,Z1374,Z1374⟩,⟨Z2302,(R Z6538 u28 28),Z2302,Z2302⟩,⟨Z3472,(R Z7646 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z550 12),(R Z5060 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z6939 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩,⟨⟨(R u65 Z840 65),(R (R Z5174 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z5827 u109 109),Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R Z7130 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩,⟨⟨Z1108,Z5298,Z1108,Z1108⟩,⟨(R (R Z2131 u107 107) u109 109),Z6216,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7436 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4632 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),Z5447,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2191,(R Z6304 u80 80),Z2191,Z2191⟩,⟨Z3231,Z7508,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z364 71),(R Z4994 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5627 u109 109),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6672,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3546,Z7729,Z3546,Z3546⟩⟩,⟨⟨Z657,(R Z5100 u84 84),Z657,Z657⟩,⟨(R Z1759 u102 102),(R Z5767 u109 109),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2637 u52 52),Z6988,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3760⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5218 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5859 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7222,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4704,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z5476 u107 107),Z1193,Z1193⟩,⟨Z2247,Z6400,Z2247,Z2247⟩,⟨Z3325,Z7542,Z3325,Z3325⟩⟩,⟨⟨Z440,(R Z5022 u107 107),Z440,Z440⟩,⟨Z1586,(R Z5663 u107 107),Z1586,Z1586⟩,⟨(R (R Z2448 u107 107) u109 109),Z6892,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3594,(R Z7755 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z705,(R Z5132 u84 84),Z705,Z705⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5789 u107 107) u109 109),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7054,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3806⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5252,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z6076,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z7283,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4917 u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5497,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2279,Z6480,Z2279,Z2279⟩,⟨Z3390,Z7606,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z496 12),Z5041,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1634,(R Z5681 u109 109),Z1634,Z1634⟩,⟨Z2482,Z6923,Z2482,Z2482⟩,⟨Z3663,Z7791,Z3663,Z3663⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5160 u84 84) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u68 Z1857 68),(R Z5809 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2743 u61 61),Z7088,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3862⟩,⟨⟨Z1077,(R Z5284 u107 107),Z1077,Z1077⟩,⟨(R u120 Z2075 120),Z6160,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3031 57),Z7364,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4451⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4958 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,(R Z5608 u107 107),Z1389,Z1389⟩,⟨Z2313,(R Z6556 u28 28),Z2313,Z2313⟩,⟨Z3505,Z7674,Z3505,Z3505⟩⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R Z5065 u84 84) u109 109),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨(R u65 Z1698 65),Z5701,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6947,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3719⟩,⟨⟨(R u65 Z849 65),(R (R Z5179 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1925 38),(R (R Z5833 u109 109) u117 117),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2838,Z7147,Z2838,Z2838⟩,Z3884⟩,⟨⟨Z1118,Z5305,Z1118,Z1118⟩,⟨(R Z2157 u58 58),(R Z6236 u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3120 u128 128),(R (R Z7445 u28 28) u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4647 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),Z5452,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,(R Z6316 u80 80),Z2200,Z2200⟩,⟨(R (R Z3235 u61 61) u64 64),Z7517,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z387,(R Z4998 u117 117),Z387,Z387⟩,⟨(R (R Z1547 u90 90) u93 93),Z5632,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2396 u102 102) u109 109),Z6688,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3566,(R Z7741 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5118 u84 84) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1763 u102 102),Z5772,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2644 116),(R Z6996 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3776⟩,⟨⟨Z917,Z5237,Z917,Z917⟩,⟨(R u7 Z1990 7),Z5868,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7242,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z4729,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1207 u56 56),(R Z5481 u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u12 Z2251 12),Z6416,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3333,Z7553,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z453 12),(R Z5027 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1598,Z5667,Z1598,Z1598⟩,⟨(R Z2452 u107 107),Z6896,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3614,(R Z7763 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z714 7),(R Z5137 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R (R Z5794 u107 107) u109 109),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7062,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3830⟩,⟨⟨(R u29 Z1025 29),Z5257,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z2024,Z6104,Z2024,Z2024⟩,⟨(R u121 Z2963 121),(R Z7299 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4235⟩⟩,⟨⟨⟨Z268,Z4924,Z268,Z268⟩,⟨Z1341,Z5502,Z1341,Z1341⟩,⟨(R Z2289 u107 107),Z6500,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3441,Z7619,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z503 12),Z5046,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5686 u109 109),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6927,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3677,Z7822,Z3677,Z3677⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5165 u84 84) u109 109),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u68 Z1862 68),(R Z5816 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u62 Z2777 62),Z7099,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3868⟩,⟨⟨Z1086,(R (R Z5288 u109 109) u117 117),Z1086,Z1086⟩,⟨(R u57 Z2086 57),(R Z6176 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),(R Z7405 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4964,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1393,(R Z5613 u117 117),Z1393,Z1393⟩,⟨(R Z2320 u61 61),Z6580,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3510,(R Z7690 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z5069 u84 84) u117 117),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u65 Z1704 65),(R (R Z5753 u107 107) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6956,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3733⟩,⟨⟨(R u65 Z856 65),(R Z5185 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1930 38),(R Z5839 u117 117),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 Z2857 120),Z7160,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4051 u84 84)⟩,⟨⟨Z1124,Z5312,Z1124,Z1124⟩,⟨(R Z2162 u58 58),Z6252,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3197 126),(R (R Z7449 u28 28) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4599 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29867 ok29867)
