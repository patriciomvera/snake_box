import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s40197 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 6272640667264605274138) (lf 90117)) (node (lf 87650737709102135901454371) (lf 94568469331996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 48933703852101) (lf 1008911878103760960) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 1130517866685792292) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10537279629) (lf 3457381) (lf 7969786163542802956324) (lf 10537279629)) (node (lf 1417261) (lf 8412553061706957799468) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076880) (lf 9150611997831264501844) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 69826438324271) (lf 134705745166440) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295408787) (lf 10469212171) (lf 1071957878195994672) (lf 14295408787)) (node (lf 20669939732) (lf 981886979388424246) (lf 20669939732) (lf 20669939732)) (node (lf 12691792317210438565960) (lf 126459138850916) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303956185305) (lf 6272586616372495335436) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10478164982626875768844) (lf 14227767307) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356162593) (lf 1032246) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944727638820388896) (lf 1130500273559961622) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178765) (lf 7305703368091958116372) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3506497) (lf 1044919782925172762) (lf 1335431)) (node (lf 827429) (lf 102265050841116) (lf 827429) (lf 827429)) (node (lf 127557845983430) (lf 116561655005256) (lf 127557845983430) (lf 127557845983430)) (node (lf 7047274569) (lf 1130514568285077542) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695889) (lf 3285391) (lf 828755801064947750) (lf 1695889)) (node (lf 97318390292621) (lf 8633977040986658373676) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 1026943867054456918) (lf 5839151123) (lf 5839151123)) (node (lf 974931) (lf 134703462531140) (lf 974931) (lf 974931))) (node (node (lf 14563860629) (lf 105557411676171) (lf 909831590682116158) (lf 14563860629)) (node (lf 1531963) (lf 1116998268757737526) (lf 1531963) (lf 1531963)) (node (lf 6241869907) (lf 1130485979237498892) (lf 6241869907) (lf 6241869907)) (node (lf 2056379) (lf 7305649320498383061004) (lf 2056379) (lf 2056379))) (node (node (lf 1302559) (lf 1138774) (lf 1302559) (lf 1302559)) (node (lf 7121298999747529801888) (lf 8043735281518988918842) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 1130493676758532122) (lf 15504023779) (lf 15504023779)) (node (lf 3162391) (lf 8781623037976501747732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 7674638256163890004000) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 8412697168098940895260) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8634058124478159274122) (lf 9150593976835685220424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030211084331) (lf 1130517867088445482) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5436088337) (lf 3187075) (lf 972878685722574886) (lf 5436088337)) (node (lf 3288719399) (lf 11543429164) (lf 3288719399) (lf 3288719399)) (node (lf 51132995510293) (lf 1032278) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056419) (lf 1130531063375659082) (lf 2056419) (lf 2056419))) (node (node (lf 50029725442067) (lf 864793387331960843) (lf 972891881070067792) (lf 50029725442067)) (node (lf 9224227824150619963546) (lf 14227767350) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321755) (lf 1103490769752735756) (lf 6510321755) (lf 6510321755)) (node (lf 1941725) (lf 7305766414088694906892) (lf 1941725) (lf 1941725))) (node (node (lf 12819095703) (lf 1035951068926492768) (lf 12819095703) (lf 12819095703)) (node (lf 1017928978064261315) (lf 123157785346106) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 13134568226422340206660) (lf 1130494776672829472) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522845) (lf 828755799991205910) (lf 3522845) (lf 3522845)))) (node (node (node (lf 221195) (lf 3342681) (lf 6494001601647080685604) (lf 221195)) (node (lf 58827026571307) (lf 864785690750533676) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449747535) (lf 14227783764) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 1103500667773452336) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 9060401163) (lf 8781623047872106397734) (lf 10134659219)) (node (lf 105564995944592) (lf 8486529189186280128556) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839151127) (lf 136354072559706) (lf 5839151127) (lf 5839151127)) (node (lf 8523800631) (lf 6051198665889813790732) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043618172539944263818) (lf 12885426187) (lf 936857579513495620) (lf 8043618172539944263818)) (node (lf 69823350956087) (lf 1026943867054456886) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810589) (lf 138001058529300) (lf 1810589) (lf 1810589)) (node (lf 3260675) (lf 6125039689778361270292) (lf 3260675) (lf 3260675))) (node (node (lf 15100813471) (lf 126453166358630) (lf 15100813471) (lf 15100813471)) (node (lf 113812943986883) (lf 900825487046672448) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273252903) (lf 1130534359092019232) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244331) (lf 972859988790247446) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 7453232287984164061210) (lf 286731)) (node (lf 15235063971) (lf 900805692213346332) (lf 15235063971) (lf 15235063971)) (node (lf 7047028805) (lf 8634112159970596012096) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 1103512761596231716) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11610988677) (lf 3408231) (lf 101166076166180) (lf 11610988677)) (node (lf 59926403964965) (lf 7822284272944942678060) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573321) (lf 128657088397396) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584176538449985582) (lf 134702925643838) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14295408773) (lf 85771236130844) (lf 891809487940780080) (lf 14295408773)) (node (lf 34638307680279) (lf 1053944574500094006) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622493385) (lf 1053967665586847844) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445854497302812360920) (lf 693631312992616460) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103914386186389) (lf 119852807929867) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421881) (lf 8043645209526441345082) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709622460577) (lf 137998776172566) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293453) (lf 891813891221798932) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3195205) (lf 6125057710773940551712) (lf 1597579)) (node (lf 125905692565637) (lf 8412580074508629049372) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 1008916274136924232) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032777) (lf 1130522264866586662) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695879) (lf 3391859) (lf 828759099599880230) (lf 1695879)) (node (lf 97318390243469) (lf 8043735273822407524396) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 123153758814294) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 138004682096708) (lf 811059) (lf 811059))) (node (node (lf 12416458901) (lf 9060401206) (lf 1071961177267748926) (lf 12416458901)) (node (lf 11585104751532957909034) (lf 981894675969933366) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6107586587) (lf 1103472078054785036) (lf 6107586587) (lf 6107586587)) (node (lf 208915397443676) (lf 7674593209172499939340) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 270367) (lf 9329164374) (lf 270367) (lf 270367)) (node (lf 9445602264933327044768) (lf 954865384040333370) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15772475619) (lf 134702523695130) (lf 15772475619) (lf 15772475619)) (node (lf 3293463) (lf 7010456384819777716246) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 1044936279357980704) (lf 10000375941)) (node (lf 126455045701766) (lf 8486511165991677591580) (lf 126455045701766) (lf 126455045701766)) (node (lf 14832771213) (lf 9150611991234194735176) (lf 14832771213) (lf 14832771213)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 3416479) (lf 7453340380972290916390) (lf 14026940557)) (node (lf 4228243499) (lf 8412697176895033917484) (lf 4228243499) (lf 4228243499)) (node (lf 12544200348022960848916) (lf 123159932829786) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1859763) (lf 1103509466014089296) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 981886979388424203) (lf 1071975470918910040) (lf 85232590831888008332066826)) (node (lf 12685107373) (lf 123151745466422) (lf 12685107373) (lf 12685107373)) (node (lf 6510321693) (lf 1130517865075179532) (lf 6510321693) (lf 6510321693)) (node (lf 8523800639) (lf 8560181039900245147660) (lf 8523800639) (lf 8523800639))) (node (node (lf 53328528777233) (lf 15033524320) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042021381) (lf 1026922978078392378) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134568226422339960868) (lf 134702523744288) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3277089) (lf 7969786155846221561878) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1269899) (lf 3539291) (lf 7674593222366639472676) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 981879282806997036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647239) (lf 8634058127770183745620) (lf 647239) (lf 647239)) (node (lf 1639370194860933164) (lf 1103512762401538096) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10403111059) (lf 864776894657298443) (lf 855785095679164458) (lf 10403111059)) (node (lf 105564995944592) (lf 1026915281496997932) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511405016791359471638) (lf 8634103170363527299168) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 828743704692031500) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236565) (lf 13422878792) (lf 1044946171204288580) (lf 18143888236565)) (node (lf 69823216705583) (lf 1117015860944044086) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523620383) (lf 1130514567077117972) (lf 8523620383) (lf 8523620383)) (node (lf 3326211) (lf 720657308803399700) (lf 3326211) (lf 3326211))) (node (node (lf 106113677893777) (lf 16644104312) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 8412670166292385923136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 1130496975964553252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 8560181045397803286550) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 9518817198302440800260) (lf 3244351) (lf 7010555466210603302938) (lf 9518817198302440800260)) (node (lf 12013887651) (lf 1008892084880850972) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485877828) (lf 1053947874377547840) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 1130500274633703462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385041) (lf 3359083) (lf 1044936279626416164) (lf 385041)) (node (lf 59926672416781) (lf 8412580083304722071596) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322158224) (lf 14228111444) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 131407344877774) (lf 1130514569895690302) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 47832447049751) (lf 981879282806915083) (lf 8560181059691454447664) (lf 47832447049751)) (node (lf 65425170161687) (lf 900825483422728246) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564368585) (lf 136354877866086) (lf 14564368585) (lf 14564368585)) (node (lf 9445854496202495295672) (lf 6272613637970259607564) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 103914386137229) (lf 123154631229526) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744825) (lf 8633941019886220738618) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214430691488) (lf 1103496267982045206) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244303) (lf 936830091722784788) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 6494001599448057430048) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 109961632350236) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 109959619199048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899593) (lf 1130534359494672422) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 139277) (lf 3252619) (lf 7969786164642314584102) (lf 139277)) (node (lf 103915460010125) (lf 8634031084182186917932) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 125352782102614) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 1103500669249847366) (lf 2056437) (lf 2056437))) (node (node (lf 101165808402580) (lf 123154631229494) (lf 118759604551748) (lf 101165808402580)) (node (lf 105016045559979) (lf 1117002666804314166) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 1103475376589717516) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056381) (lf 7969759128750899150860) (lf 2056381) (lf 2056381))) (node (node (lf 4228112407) (lf 1053962166686400523) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 12482953274) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1103490770692259866) (lf 15772442787) (lf 15772442787)) (node (lf 3244315) (lf 6493992586751244533782) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3277139) (lf 891800691847757856) (lf 1237127)) (node (lf 401447) (lf 125354795368476) (lf 401447) (lf 401447)) (node (lf 129756332376204) (lf 128656283091016) (lf 129756332376204) (lf 129756332376204)) (node (lf 109412288176132714901618730) (lf 1130507971886301232) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 936845490254913676) (lf 3539325) (lf 8781505954281794551846) (lf 936845490254913676)) (node (lf 7449600047) (lf 9150566939844758159404) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109332) (lf 125358956118106) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007269) (lf 1103509466550960216) (lf 2007269) (lf 2007269))) (node (node (lf 120407194837147) (lf 12483387450) (lf 972881979022803006) (lf 120407194837147)) (node (lf 12684992669) (lf 136347495612470) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 1103466581033435156) (lf 14832853205) (lf 14832853205)) (node (lf 17249018049) (lf 7674521155976508391444) (lf 17249018049) (lf 17249018049))) (node (node (lf 10625756967207516225564) (lf 1053967666459263076) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630279) (lf 1053944575842664506) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611234) (lf 137999447261216) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3227943) (lf 891813891356016662) (lf 3227943) (lf 3227943)))) (node (node (node (lf 24740957921293) (lf 3277151) (lf 7010528450110397169700) (lf 24740957921293)) (node (lf 129204227498147) (lf 1053936877918666796) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 8412724220483030745172) (lf 14027448519) (lf 14027448519)) (node (lf 1941733) (lf 16443179076) (lf 1941733) (lf 1941733))) (node (node (lf 14161240211) (lf 85767678558219) (lf 1044936280029069354) (lf 14161240211)) (node (lf 417827) (lf 9150638997438796218412) (lf 417827) (lf 417827)) (node (lf 66526426882133) (lf 126458870415456) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161192) (lf 7453151215494289850380) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 51129237069845) (lf 116554004594699) (lf 1071975465952673860) (lf 51129237069845)) (node (lf 96114251522628260181950494) (lf 15301640246) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913153246644708950046) (lf 1130531059751780372) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795))) (node (node (lf 15101075617) (lf 1032203) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 12885606464) (lf 1646665) (lf 1646665)) (node (lf 128108608643271) (lf 134702523777060) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375413) (lf 6493974574551758274586) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 936849887898239002) (lf 1335429)) (node (lf 6778298403) (lf 7084387479601361141788) (lf 6778298403) (lf 6778298403)) (node (lf 128107668971721) (lf 954873077937373256) (lf 128107668971721) (lf 128107668971721)) (node (lf 57731273498697) (lf 134701315031078) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961593105864873607178) (lf 3506539) (lf 7969930278730879074340) (lf 9961593105864873607178)) (node (lf 11068532857727317475340) (lf 864785694911365164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933443) (lf 1053962166686400598) (lf 5704933443) (lf 5704933443)) (node (lf 16040902862) (lf 1130522266477199422) (lf 16040902862) (lf 16040902862))) (node (node (lf 10256777044239291965458) (lf 11543863340) (lf 8781623053369664536624) (lf 10256777044239291965458)) (node (lf 11437512780695877238806) (lf 1026926274868150326) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950553) (lf 1117021358905032810) (lf 16711950553) (lf 16711950553)) (node (lf 1007707) (lf 7305631306099873546252) (lf 1007707) (lf 1007707))) (node (node (lf 8117414157133615939732) (lf 128649974693899) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557105825) (lf 8043681238323460374586) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859683) (lf 1130531059885998102) (lf 1859683) (lf 1859683)) (node (lf 3178773) (lf 8560181044298291658772) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3457353) (lf 8560036935707285307424) (lf 303109)) (node (lf 6912532515) (lf 10469687324) (lf 6912532515) (lf 6912532515)) (node (lf 15772246211) (lf 981894678385999944) (lf 15772246211) (lf 15772246211)) (node (lf 136355080077512) (lf 1130507971483648042) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 270353) (lf 3449251) (lf 101166210383910) (lf 270353)) (node (lf 8707709976289488486540) (lf 981879282807259180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 46734814781461) (lf 15704342614) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 1130517869235929162) (lf 2056439) (lf 2056439))) (node (node (lf 118759605141654) (lf 1105974) (lf 972886383511928902) (lf 118759605141654)) (node (lf 105015911211163) (lf 1008922871206674486) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126020867820175514) (lf 134702523580428) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105533) (lf 891813890684928012) (lf 2105533) (lf 2105533))) (node (node (lf 10805829783) (lf 119855828156506) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8634058113476532584506) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 1130522264061280282) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391773) (lf 747680006079299606) (lf 3391773) (lf 3391773)))) (node (node (node (lf 598033) (lf 3539285) (lf 7969930276531855818784) (lf 598033)) (node (lf 860197) (lf 128653330300956) (lf 860197) (lf 860197)) (node (lf 1695823) (lf 981901273039814740) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234498218) (lf 1130512369932877872) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5570207763) (lf 3441023) (lf 8560181054193896308774) (lf 5570207763)) (node (lf 4362477613) (lf 8634085127377715462188) (lf 4362477613) (lf 4362477613)) (node (lf 5973401671) (lf 1035947769519194202) (lf 5973401671) (lf 5973401671)) (node (lf 8121147479) (lf 1130534363923857512) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194820755) (lf 981890277923356683) (lf 8781541996272953114686) (lf 120407194820755)) (node (lf 35738356244511) (lf 1053962166686400566) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843421) (lf 1130496974890811412) (lf 1843421) (lf 1843421)) (node (lf 3195139) (lf 7010456383720266088468) (lf 3195139) (lf 3195139))) (node (node (lf 10805829789) (lf 15435874315) (lf 10805829789) (lf 10805829789)) (node (lf 12027664488512367419458) (lf 7822320312737077985344) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1099008067021611172) (lf 1103496268653133856) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3457321) (lf 1044936278686892054) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9887652997286160605194) (lf 3514795) (lf 7010555471708161441828) (lf 9887652997286160605194)) (node (lf 1053936882281627786) (lf 7084387488397454164012) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714439) (lf 1008922873220038740) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 134704134553680) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5704491029) (lf 1008892087766876188) (lf 891813893100847152) (lf 5704491029)) (node (lf 12550824099) (lf 1116987274044571692) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 1053965466563592288) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956299993) (lf 8781316788803793485836) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10477894764999764770828) (lf 1026937269984591883) (lf 8781623065464292442182) (lf 10477894764999764770828)) (node (lf 105565935583390) (lf 15704342582) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321697) (lf 1130493676490096662) (lf 6510321697) (lf 6510321697)) (node (lf 3211529) (lf 7674593213570546450452) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 7822194192156302082076) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 8486511185782886891584) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805324288199) (lf 137999715696676) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506485) (lf 7674566195271317061658) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 828753601236353050) (lf 155653)) (node (lf 11208532131) (lf 774704906270769180) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 8486529200181396406336) (lf 5436416069) (lf 5436416069)) (node (lf 135805726941383) (lf 1103500666968145956) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11611021453) (lf 3506533) (lf 8560081973902582349860) (lf 11611021453)) (node (lf 26941055131685) (lf 8633913990591875072044) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1026937271729553492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438291535) (lf 127555697860712) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108525670547) (lf 10470121500) (lf 7453340386469849055280) (lf 117108525670547)) (node (lf 169328146415636) (lf 1008908577555300406) (lf 169328146415636) (lf 169328146415636)) (node (lf 12691900403601495457864) (lf 1035953267077333092) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141303956185273) (lf 6493947545257412608012) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521223397525) (lf 14228217940) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028272) (lf 136347898544182) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961617) (lf 134702523662358) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195149) (lf 7674638249566820237332) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3522881) (lf 7674737332057157451802) (lf 1597575)) (node (lf 3020201989) (lf 837755301054070812) (lf 3020201989) (lf 3020201989)) (node (lf 1044953874766045382) (lf 9150539933640156676168) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66527500738633) (lf 1103496269055787046) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 3309935) (lf 7010528451209908797478) (lf 1302667)) (node (lf 130304007577771) (lf 109962706092076) (lf 130304007577771) (lf 130304007577771)) (node (lf 102157552558725185994768402) (lf 1053965465221333078) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974899) (lf 134704133701700) (lf 974899) (lf 974899))) (node (node (lf 12416458903) (lf 116557292929078) (lf 936853188446388286) (lf 12416458903)) (node (lf 34638576115739) (lf 105561572507702) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869851) (lf 1103466580496564236) (lf 6241869851) (lf 6241869851)) (node (lf 1007725) (lf 7969732107153134878732) (lf 1007725) (lf 1007725))) (node (node (lf 2214846491) (lf 136348502523990) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545776) (lf 8265096210403906191418) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772459235) (lf 1130494776270176282) (lf 15772459235) (lf 15772459235)) (node (lf 3211543) (lf 5903651740395191353366) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 101165807730720) (lf 2483200005)) (node (lf 11208507526) (lf 119857237147676) (lf 11208507526) (lf 11208507526)) (node (lf 15906513099) (lf 1008916276150272072) (lf 15906513099) (lf 15906513099)) (node (lf 59930565173291) (lf 1130522265135022122) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 5436219409) (lf 3219847) (lf 1044936279760633894) (lf 5436219409)) (node (lf 4228259887) (lf 1116987273641639980) (lf 4228259887) (lf 4228259887)) (node (lf 12544200349672429731908) (lf 136347898544214) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056403) (lf 1130534361910591562) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 864793392365174842) (lf 1044949475108126800) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 1117009263874179126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869909) (lf 891789700288266252) (lf 6241869909) (lf 6241869909)) (node (lf 1941693) (lf 891789696731480076) (lf 1941693) (lf 1941693))) (node (node (lf 855771900802187414) (lf 1053965467436007520) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 46734143692867) (lf 1008908579568877626) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134568226422340206628) (lf 1130496975696117792) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3178785) (lf 828759098526138390) (lf 3178785) (lf 3178785)))) (node (node (node (lf 352267) (lf 3359067) (lf 828753601907441700) (lf 352267)) (node (lf 58827831877675) (lf 900814488306368556) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1117009263874195540) (lf 5302214727) (lf 5302214727)) (node (lf 7315742821) (lf 1130522265537675312) (lf 7315742821) (lf 7315742821))) (node (node (lf 10403094675) (lf 1105931) (lf 8781695105466144456742) (lf 10403094675)) (node (lf 12886352044) (lf 8634103141776224976940) (lf 12886352044) (lf 12886352044)) (node (lf 7986667591) (lf 14630764634) (lf 7986667591) (lf 7986667591)) (node (lf 7986798679) (lf 6124985642184786214924) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618171440365453450) (lf 12886040640) (lf 972886377069330500) (lf 8043618171440365453450)) (node (lf 34638576148527) (lf 1035951066443415606) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510305367) (lf 1130507970007253012) (lf 6510305367) (lf 6510305367)) (node (lf 3285391) (lf 6272613642368306118676) (lf 3285391) (lf 3285391))) (node (node (lf 10805813393) (lf 15704342539) (lf 10805813393) (lf 10805813393)) (node (lf 127007083520195) (lf 954868679890862144) (lf 127007083520195) (lf 127007083520195)) (node (lf 56631493189671) (lf 1103473179177041956) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260715) (lf 1044917583901917206) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 7674593216869081333786) (lf 286739)) (node (lf 11476983971) (lf 954848888547098652) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 126456722931776) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 1130534359360454692) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11611119757) (lf 3424615) (lf 891813892295540772) (lf 11611119757)) (node (lf 59926403964941) (lf 864785692227010604) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206729) (lf 9150639019429028773972) (lf 15101206729) (lf 15101206729)) (node (lf 13503584176538181550126) (lf 138001460527166) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108525670533) (lf 94561624227851) (lf 972874282441408560) (lf 117108525670533)) (node (lf 30239992635415) (lf 12482723894) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930389) (lf 136354743648356) (lf 136904298930389) (lf 136904298930389)) (node (lf 9445854497302812360888) (lf 7305604284502109274124) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386186381) (lf 119856096297046) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421873) (lf 8265006138411358617658) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345375905) (lf 1103490770423824406) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326221) (lf 936849887495585812) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3227973) (lf 6272631663363885400096) (lf 1335443)) (node (lf 94569074278532) (lf 105563585773596) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500754599946) (lf 1026930672914841672) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835916005) (lf 1103509463195516966) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 3424627) (lf 7010555472807673069606) (lf 1695903)) (node (lf 130304007577765) (lf 8265096202707324796972) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 1053967664244621398) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1130514570432561222) (lf 679987) (lf 679987))) (node (node (lf 14563942549) (lf 9328836662) (lf 108863999754308) (lf 14563942549)) (node (lf 11585104751532957909018) (lf 1008916274136809526) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6107521051) (lf 1130493675819008012) (lf 6107521051) (lf 6107521051)) (node (lf 2105595) (lf 7969741114352389636108) (lf 2105595) (lf 2105595))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 2080595991) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 981886979388653626) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007363) (lf 138001058578458) (lf 15504007363) (lf 15504007363)) (node (lf 3326231) (lf 7305631311597431685142) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3260753) (lf 7305766425083811184672) (lf 11074117765)) (node (lf 3288653861) (lf 123155772080156) (lf 3288653861) (lf 3288653861)) (node (lf 15906513037) (lf 1026930674659786824) (lf 15906513037) (lf 15906513037)) (node (lf 109412288176133265261609034) (lf 134702523875376) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 11879587985) (lf 3441021) (lf 7674701309857208188966) (lf 11879587985)) (node (lf 7449468971) (lf 8486484153190006341676) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429617172) (lf 9150593986731289870426) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1728691) (lf 1130531063778312272) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 981886982677020730) (lf 1071984267011932264) (lf 85232590957989897477251082)) (node (lf 12685107357) (lf 125351037157430) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 1103500665357533196) (lf 6241820701) (lf 6241820701)) (node (lf 8523735103) (lf 8560262104693537964044) (lf 8523735103) (lf 8523735103))) (node (node (lf 53330676293661) (lf 1117015861950873696) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953868501719538221060) (lf 126456320278586) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130307766132963) (lf 138001058627616) (lf 130307766132963) (lf 130307766132963)) (node (lf 3326241) (lf 8560081966206000955414) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1400971) (lf 3178845) (lf 7969741127546529169444) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 1008900880973873196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 119860995244116) (lf 7449731143) (lf 7449731143)) (node (lf 15906726117) (lf 1130534360165761072) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013723795) (lf 954848891969896476) (lf 891813892698193962) (lf 12013723795)) (node (lf 1466419) (lf 8634112148975479734316) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 125359358771296) (lf 1777753) (lf 1777753)) (node (lf 16645021926) (lf 7010429357724455305228) (lf 16645021926) (lf 16645021926))) (node (node (lf 18143888236557) (lf 13422362635) (lf 972891874627551300) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 123153758814262) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8523571287) (lf 1103496267847827476) (lf 8523571287) (lf 8523571287)) (node (lf 3350935) (lf 7305631310497920057364) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938193) (lf 16643981323) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035937878814244998) (lf 116561118134336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214755541699262988326) (lf 1103478676735262756) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506477) (lf 7969930271034297679894) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 855785094605422618) (lf 1106053)) (node (lf 15235113123) (lf 1026906483658768412) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013063) (lf 136352327729216) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076870067985174806694) (lf 134702523793446) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 3391851) (lf 1071957877390688292) (lf 647185)) (node (lf 59926403915789) (lf 8486367059599694495788) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1117009264277127252) (lf 1728595) (lf 1728595)) (node (lf 16040935654) (lf 1103496270666399806) (lf 16040935654) (lf 16040935654))) (node (node (lf 1252030385236402194) (lf 1035922481624170540) (lf 7969930285327948841008) (lf 1252030385236402194)) (node (lf 11437260579116744491030) (lf 954868679756480566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885013) (lf 15436071014) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 6493974566855176880140) (lf 2056315) (lf 2056315))) (node (node (lf 121506572181645) (lf 125353654517846) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691323553) (lf 105565599039546) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214430625952) (lf 1130517865746268182) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3260687) (lf 972858889278619668) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3227975) (lf 828753601639006240) (lf 1089541)) (node (lf 125355869642884) (lf 8412670146501176623132) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698537163) (lf 8265123239698251857992) (lf 14698537163) (lf 14698537163)) (node (lf 136355080093924) (lf 1103478677137915946) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214731789) (lf 3375481) (lf 8560081975002093977638) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 116559775957036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972369429) (lf 1053968763756265558) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007267) (lf 1103509465343000646) (lf 2007267) (lf 2007267))) (node (node (lf 118757994446996) (lf 125351036895243) (lf 127555697705028) (lf 118757994446996)) (node (lf 105016045559963) (lf 109959619084342) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 1130496974353940492) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105589) (lf 7010555458514021908492) (lf 2105589) (lf 2105589))) (node (node (lf 253975) (lf 1053962168901124186) (lf 253975) (lf 253975)) (node (lf 5570601027) (lf 102263037804602) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 1130512368456482842) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 6494001593950499291158) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3391829) (lf 972865486348386336) (lf 1368199)) (node (lf 7046832167) (lf 1026906485403975708) (lf 7046832167) (lf 7046832167)) (node (lf 1062970472298791052) (lf 136352864600136) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 131407411765419) (lf 134701986119728) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1204243) (lf 3359103) (lf 891803990382641190) (lf 1204243)) (node (lf 1450033) (lf 981879285223211052) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 1026940570264436826) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007253) (lf 1103512765085892696) (lf 2007253) (lf 2007253))) (node (node (lf 102814874558611) (lf 102263910547514) (lf 7674737351848366751806) (lf 102814874558611)) (node (lf 864795044787617948) (lf 8456421430) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1810651) (lf 1130491477332590612) (lf 1810651) (lf 1810651)) (node (lf 17248821441) (lf 6125012668180596998164) (lf 17248821441) (lf 17248821441))) (node (node (lf 87046201075363972919820304) (lf 15301640203) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 47833655337027) (lf 136351925076026) (lf 47833655337027) (lf 47833655337027)) (node (lf 9003074085041039229092) (lf 1103490771094913056) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 909828289865531414) (lf 3260711) (lf 3260711)))) (node (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 7305676355290286866468) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 11543167020) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 8634085149367948017748) (lf 16040730831) (lf 16040730831)) (node (lf 15906676909) (lf 134703463465030) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 981870489734168604) (lf 7674737340853250474026) (lf 1220629)) (node (lf 417811) (lf 1053936879261270060) (lf 417811) (lf 417811)) (node (lf 53332287348809) (lf 1035951068054077536) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307161176) (lf 7674512144379207122956) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 51129237069837) (lf 116557561380948) (lf 7969930297422576746566) (lf 51129237069837)) (node (lf 106115691405471) (lf 125352782102582) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913288357932333383710) (lf 1130534358286712852) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3547567) (lf 6494001592850987663380) (lf 3547567) (lf 3547567))) (node (node (lf 8265006124671624773776) (lf 1138814) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 119859653066816) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726957799) (lf 138001058660388) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391797) (lf 7010483408616565243930) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1044936278955327514) (lf 1597573)) (node (lf 6778298403) (lf 837755298369716252) (lf 6778298403) (lf 6778298403)) (node (lf 1044953874766045382) (lf 8265096218100487585864) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7047274597) (lf 137999849914406) (lf 7047274597) (lf 7047274597))) (node (node (lf 1187979) (lf 3539307) (lf 8560226089090658467876) (lf 1187979)) (node (lf 11068532859376786243596) (lf 7822320301741961707564) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704933395) (lf 14630469718) (lf 5704933395) (lf 5704933395)) (node (lf 131407344877774) (lf 1103509464806129726) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 86871553228934) (lf 94567329153068) (lf 8781695110963702595632) (lf 86871553228934)) (node (lf 11437512784544503480342) (lf 1035933474257109046) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885001) (lf 16644030584) (lf 16711885001) (lf 16711885001)) (node (lf 1007675) (lf 7674566187574735667212) (lf 1007675) (lf 1007675))) (node (node (lf 8117414157133615939724) (lf 128652189450326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115288670369) (lf 109963645616186) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483)) (node (lf 3195157) (lf 7969930269934786052116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3162443) (lf 828755800662294560) (lf 565253)) (node (lf 3691372583) (lf 1116978477548617756) (lf 3691372583) (lf 3691372583)) (node (lf 15772377291) (lf 8412724213885960978504) (lf 15772377291) (lf 15772377291)) (node (lf 1925227) (lf 138000118349866) (lf 1925227) (lf 1925227))) (node (node (lf 401425) (lf 3473785) (lf 891813892429758502) (lf 401425)) (node (lf 8707709974640019669132) (lf 1008900880974135340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51133264076869) (lf 1117021358502264918) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 1103500669518282826) (lf 2023651) (lf 2023651))) (node (node (lf 118759605141652) (lf 442379) (lf 1044943977549987910) (lf 118759605141652)) (node (lf 102816351084699) (lf 1026937269984591926) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 138001058463756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2007277) (lf 936849886958714892) (lf 2007277) (lf 2007277))) (node (node (lf 12819112095) (lf 119855223881739) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 119859250413626) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971941) (lf 1103509462390210586) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440925) (lf 7305658333195195957270) (lf 3440925) (lf 3440925)))) (node (node (node (lf 145140366835716) (lf 3359063) (lf 8560262115688654241824) (lf 145140366835716)) (node (lf 860209) (lf 136349911810076) (lf 860209) (lf 860209)) (node (lf 5436465227) (lf 1008922871206690900) (lf 5436465227) (lf 5436465227)) (node (lf 9224444023324234301610) (lf 1130514568956166192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1812127763) (lf 3539327) (lf 7969930279830390702118) (lf 1812127763)) (node (lf 4362477585) (lf 123156845821996) (lf 4362477585) (lf 4362477585)) (node (lf 5973401623) (lf 128657491050586) (lf 5973401623) (lf 5973401623)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 981890281211904064) (lf 7969930293024530235454) (lf 120409073868947)) (node (lf 69823350956091) (lf 14630469686) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304989) (lf 1103478675661520916) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 693635711039127572) (lf 3219847) (lf 3219847))) (node (node (lf 106113677910173) (lf 15436177510) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106405347394) (lf 900825484362317888) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1892455) (lf 1130517866417356832) (lf 1892455) (lf 1892455)) (node (lf 3522857) (lf 7305766419586253045782) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9887652997285959254020) (lf 3375461) (lf 792723698934480932) (lf 9887652997285959254020)) (node (lf 1053944578930204810) (lf 7822257251347178405932) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1712209) (lf 8486529211176512684116) (lf 1712209) (lf 1712209)) (node (lf 61030076833871) (lf 138002669437008) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5704425477) (lf 1026906486276390940) (lf 936849889374634032) (lf 5704425477)) (node (lf 12550824083) (lf 900822184887795766) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 136354475212896) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956299961) (lf 5682272791614206427148) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10478164982626875818004) (lf 1053958870097805396) (lf 8560226109981379395658) (lf 10478164982626875818004)) (node (lf 12886466718) (lf 1117021358502264886) (lf 12886466718) (lf 12886466718)) (node (lf 6510288977) (lf 1130494776001740822) (lf 6510288977) (lf 6510288977)) (node (lf 3227913) (lf 7969741118750436147220) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 8043555121041219354652) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 8634085138372831739968) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 1103490771363348516) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522869) (lf 6272631660065350516762) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 7010510430214329516058) (lf 548869)) (node (lf 11476967587) (lf 837755296490635292) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 125357211287616) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143297191) (lf 1103509463061299236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293049477) (lf 3539301) (lf 8781442902787499622436) (lf 95118293049477)) (node (lf 26941055131661) (lf 102266124582956) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448521) (lf 126458065109076) (lf 14027448521) (lf 14027448521)) (node (lf 69826438291503) (lf 134706147819630) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537312389) (lf 1116978478555529244) (lf 7969849220534656024624) (lf 10537312389)) (node (lf 20669825044) (lf 1026922976333217846) (lf 20669825044) (lf 20669825044)) (node (lf 12691900407449987498056) (lf 128658162139236) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956054201) (lf 828747003226963980) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521223397517) (lf 1117009264881107028) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028256) (lf 7379562422871689527354) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890896033) (lf 138001058545686) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244301) (lf 7969786154746709934100) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3547567) (lf 7969885237237047148570) (lf 1204363)) (node (lf 6778363941) (lf 7822284264148849655836) (lf 6778363941) (lf 6778363941)) (node (lf 127557846040777) (lf 954873080621727816) (lf 127557846040777) (lf 127557846040777)) (node (lf 8121032805) (lf 1130517866820010022) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695883) (lf 3482023) (lf 7453250308979743342630) (lf 1695883)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 15033172054) (lf 14698586323) (lf 14698586323)) (node (lf 1007667) (lf 134704670638148) (lf 1007667) (lf 1007667))) (node (node (lf 14563942551) (lf 116553870131211) (lf 972881985465417790) (lf 14563942551)) (node (lf 34638576050203) (lf 954873077803057206) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398278219) (lf 1130488178260787212) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007709) (lf 828753600296828940) (lf 1007709) (lf 1007709))) (node (node (lf 2214846487) (lf 9060728918) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545760) (lf 8412670162993851039802) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789635) (lf 1130496975293464602) (lf 15369789635) (lf 15369789635)) (node (lf 3227927) (lf 6125012669280108625942) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 891813892027105312) (lf 4630683653)) (node (lf 126455045701766) (lf 981870489130188828) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027415693) (lf 8486529204579442917448) (lf 14027415693) (lf 14027415693)) (node (lf 61030076801099) (lf 1103509463463952426) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805715085) (lf 3375485) (lf 1071957877524906022) (lf 10805715085)) (node (lf 7449485359) (lf 94566456410156) (lf 7449485359) (lf 7449485359)) (node (lf 12544200349672429731860) (lf 8412724223781565628506) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056371) (lf 1103500669920936016) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707987) (lf 954865381221548043) (lf 1071971072872398928) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 116556688949302) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869853) (lf 1130512367516958732) (lf 6241869853) (lf 6241869853)) (node (lf 1810621) (lf 7674737324360576057356) (lf 1810621) (lf 1810621))) (node (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 125356808634426) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134550210374361710628) (lf 1103478676466827296) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211553) (lf 792716002353086486) (lf 3211553) (lf 3211553)))) (node (node (node (lf 614411) (lf 3391835) (lf 7010510435711887654948) (lf 614411)) (node (lf 58827831894059) (lf 954857684640120876) (lf 58827831894059) (lf 58827831894059)) (node (lf 647243) (lf 116556688965716) (lf 647243) (lf 647243)) (node (lf 7315742765) (lf 1103509463866605616) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013707411) (lf 774704900767711243) (lf 7305703380186586021930) (lf 12013707411)) (node (lf 11879678096) (lf 125355869110316) (lf 11879678096) (lf 11879678096)) (node (lf 5839052823) (lf 1117012562812010586) (lf 5839052823) (lf 5839052823)) (node (lf 7986798647) (lf 6272559594774731063308) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 105561572507659) (lf 1044943972181000260) (lf 8043618172539877081226)) (node (lf 34638576148511) (lf 1053965465221333046) (lf 34638576148511) (lf 34638576148511)) (node (lf 8523620443) (lf 1103490770289606676) (lf 8523620443) (lf 8523620443)) (node (lf 3293443) (lf 6493974571253223391252) (lf 3293443) (lf 3293443))) (node (node (lf 12953329821) (lf 15704612970) (lf 12953329821) (lf 12953329821)) (node (lf 127007486189767) (lf 8043735284817523802176) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 1130494776941264932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309867) (lf 7674737329858134196246) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 6494019610548032061466) (lf 548883)) (node (lf 12013854883) (lf 85767678771228) (lf 12013854883) (lf 12013854883)) (node (lf 7047094345) (lf 1035933475868033088) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 1130496976098770982) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 936849888569327652) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 8043645201829859950636) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399313) (lf 1053958869493825620) (lf 14027399313) (lf 14027399313)) (node (lf 110621361574202983892762670) (lf 1103490773108179006) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 954848892909928580) (lf 837764092583575563) (lf 7674737344151785357360) (lf 954848892909928580)) (node (lf 34638307581975) (lf 1116994970222805046) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 15301853284) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812229816) (lf 7674539165976971395084) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88521223348365) (lf 123154362794070) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 8412580091001303466042) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214430691536) (lf 1130512368188047382) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3162383) (lf 1044936278552674324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3342661) (lf 6493992592248802672672) (lf 1597587)) (node (lf 125355869642914) (lf 864776898818342940) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175328513094792527882) (lf 13422477384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 128108608659657) (lf 1130531060959739942) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 927828394321723526) (lf 3473779) (lf 7305703377987562766374) (lf 927828394321723526)) (node (lf 103915728511117) (lf 8412670155297269645356) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 15301640278) (lf 14698569875) (lf 14698569875)) (node (lf 13651140118577370775602) (lf 1103496271203270726) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14564139157) (lf 119856096297014) (lf 111063023042628) (lf 14564139157)) (node (lf 11585104751532957843482) (lf 1053952271081603126) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 1103473177566429196) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056429) (lf 828755799320117260) (lf 2056429) (lf 2056429))) (node (node (lf 4228112411) (lf 1026940568519524363) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1008908577555529786) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1130507970409906202) (lf 15504007331) (lf 15504007331)) (node (lf 3162395) (lf 6125057705276382412822) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 7674701306558673305632) (lf 11074183301)) (node (lf 319525) (lf 8486529180390187106332) (lf 319525) (lf 319525)) (node (lf 129757137731786) (lf 126457259802696) (lf 129757137731786) (lf 129757137731786)) (node (lf 109412288176133265261609002) (lf 138001058758704) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14027071633) (lf 3473789) (lf 7969849215037097885734) (lf 14027071633)) (node (lf 4228243495) (lf 8634058105779951190060) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269854716114) (lf 1008926171754922074) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9224480056518695862450) (lf 1103512764549021776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957989897410068490) (lf 1026922976333217803) (lf 891817184522174526) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 128649974693942) (lf 12953559213) (lf 12953559213)) (node (lf 12839366271999406669852) (lf 1130534357749841932) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 14093884496544902529086) (lf 5682272796012252938260) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625612834976808796176) (lf 123153758814219) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11953940559313576148996) (lf 1035930177333149754) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474425509) (lf 1130507970812559392) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359011) (lf 855785094336987158) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1663115) (lf 3162463) (lf 8560036937906308562980) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 1026915279751790636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 909391) (lf 9150566961834990714964) (lf 909391) (lf 909391)) (node (lf 1941739) (lf 134702926594110) (lf 1941739) (lf 1941739))) (node (node (lf 14161207443) (lf 954848892238331932) (lf 909828291207708714) (lf 14161207443)) (node (lf 450611) (lf 126455380754476) (lf 450611) (lf 450611)) (node (lf 53332287348821) (lf 9150612004428334268512) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 666609715228344332) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521691) (lf 13422911560) (lf 1044949469739221060) (lf 51129505521691)) (node (lf 96114251527134608856825886) (lf 1035953265466703926) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8523538511) (lf 1130517865612050452) (lf 8523538511) (lf 8523538511)) (node (lf 3416479) (lf 7674566191972782178324) (lf 3416479) (lf 3416479))) (node (node (lf 123708011454621) (lf 16644137080) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177416278150) (lf 954868682575216704) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108203214782563847118569510) (lf 792723702625468452) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522861) (lf 6125039693076896153626) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 101165405077530) (lf 1138821)) (node (lf 8338730055520019054755) (lf 10469425180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035271) (lf 12885934144) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 138001058676774) (lf 1908841) (lf 1908841))) (node (node (lf 385035) (lf 3441003) (lf 8560145024297365651492) (lf 385035)) (node (lf 11068262641749675245580) (lf 8633941012189639344172) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 1008926169741606998) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877774) (lf 1130517868430622782) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1252047977422446610) (lf 1053936880133685292) (lf 8560226095687728234544) (lf 1252047977422446610)) (node (lf 11437512784544503578662) (lf 981890277923356726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 136355146301546) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 7010483400919983849484) (lf 1040507) (lf 1040507))) (node (node (lf 6936696433977169445004) (lf 126450683002891) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197744817) (lf 9150449853951027707962) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214162190496) (lf 1103500666028621846) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293455) (lf 7674737328758622568468) (lf 3293455) (lf 3293455)))) (node (node (node (lf 106501) (lf 3260743) (lf 7305658338692754096160) (lf 106501)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 8634058121173113978952) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542600) (lf 1130500274902138922) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288473613) (lf 3408249) (lf 8781442903887011250214) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 9150539918246993887276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132995625029) (lf 15435874390) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007251) (lf 1130531063107223622) (lf 2007251) (lf 2007251))) (node (node (lf 972878685320429716) (lf 125353654517814) (lf 909835988728627270) (lf 972878685320429716)) (node (lf 105015911276715) (lf 116554004594742) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126020867820241098) (lf 1103478675124649996) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105581) (lf 7305703363693911605260) (lf 2105581) (lf 2105581))) (node (node (lf 516127) (lf 14630469643) (lf 516127) (lf 516127)) (node (lf 5033746499) (lf 8265123232001670463546) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264549) (lf 1130514567479771162) (lf 57731139264549) (lf 57731139264549)) (node (lf 3326235) (lf 828753600967917590) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1630343) (lf 3424597) (lf 7674737335355692335136) (lf 1630343)) (node (lf 860199) (lf 126454307012636) (lf 860199) (lf 860199)) (node (lf 129757137682572) (lf 13422805064) (lf 129757137682572) (lf 129757137682572)) (node (lf 129207851638955) (lf 138000521003056) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1543675923) (lf 3383707) (lf 7674737338654227218470) (lf 1543675923)) (node (lf 3288719405) (lf 8412724198492798189612) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269854716052) (lf 8634112174264247173210) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 8523817079) (lf 1130534362850115672) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407060603027) (lf 900825483422728203) (lf 7969885257028256448574) (lf 120407060603027)) (node (lf 1564735) (lf 1008926169741606966) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 1103473178103300116) (lf 14832853149) (lf 14832853149)) (node (lf 141303889002688) (lf 6272586620770541846548) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10625756967207516225552) (lf 15301959780) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 12483280954) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099005867797004452) (lf 1130512368859136032) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3309863) (lf 936849887629803542) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9887580933094851559428) (lf 3408225) (lf 7969759141945038684196) (lf 9887580933094851559428)) (node (lf 129205167022243) (lf 1116987273641377836) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 123159530176596) (lf 13893198023) (lf 13893198023)) (node (lf 1941677) (lf 138001998348358) (lf 1941677) (lf 1941677))) (node (node (lf 1946329107) (lf 981870490002604060) (lf 855785096081817648) (lf 1946329107)) (node (lf 3959873587) (lf 136350985551916) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 128657893703776) (lf 66526963769431) (lf 66526963769431)) (node (lf 206716307046488) (lf 7969660049559096819724) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 18143888187405) (lf 1008922873824018516) (lf 8560226107782356140102) (lf 18143888187405)) (node (lf 105565935583390) (lf 15435874358) (lf 105565935583390) (lf 105565935583390)) (node (lf 12913288354633530064926) (lf 1130488178931875862) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3383707) (lf 828753600833699860) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 774704901438930972) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 981890280339488832) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 1130507971080994852) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424565) (lf 720660607338283034) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 891797393312874522) (lf 1138823)) (node (lf 368677) (lf 8043618171436002656284) (lf 368677) (lf 368677)) (node (lf 118761216090310) (lf 8412670170690432434248) (lf 118761216090310) (lf 118761216090310)) (node (lf 66527500755017) (lf 1103490771497566246) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187975) (lf 3195245) (lf 8781695104366632828964) (lf 1187975)) (node (lf 97318390292645) (lf 900814489246040108) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1117012562409111638) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 1130531062570352702) (lf 1007735) (lf 1007735))) (node (node (lf 10805764245) (lf 102258474139659) (lf 104465953226814) (lf 10805764245)) (node (lf 16711688377) (lf 1053947873035026486) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454554312) (lf 1103463281961631756) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2056427) (lf 6272631652368769122316) (lf 2056427) (lf 2056427))) (node (node (lf 8117414155484147122316) (lf 1106006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197695665) (lf 900822188511789114) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 1103469879971020826) (lf 7181475939) (lf 7181475939)) (node (lf 3227925) (lf 8560226080294565445652) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 7305676353091263610912) (lf 1409392645)) (node (lf 6912663591) (lf 85770363387932) (lf 6912663591) (lf 6912663591)) (node (lf 129207314800843) (lf 8634085142770878251080) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030211084387) (lf 1130512369530224682) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 663569) (lf 3506553) (lf 909828290939273254) (lf 663569)) (node (lf 8707709976289488437388) (lf 1026915279752052780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51133264076821) (lf 128651317035094) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023635) (lf 1130522267282505802) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 1138742) (lf 1071965575314260038) (lf 1269787)) (node (lf 9224227824150620029098) (lf 1035944469373550646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020317460381850) (lf 1130507969470382092) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2007261) (lf 972878683977744396) (lf 2007261) (lf 2007261))) (node (node (lf 10671579287) (lf 119856096591962) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 981886981804605498) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1130534358689366042) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473693) (lf 7674593214670058078230) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1138699) (lf 3178841) (lf 8781623044573571514400) (lf 1138699)) (node (lf 1333122667527847972) (lf 10470015004) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5436465223) (lf 1026937269984608340) (lf 5436465223) (lf 5436465223)) (node (lf 9224435015574619766954) (lf 1103496269726875696) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3422773267) (lf 85770966892555) (lf 8781587019075087368230) (lf 3422773267)) (node (lf 11215908654132681342992) (lf 9150593961442522431532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 9150639022727563657306) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679))) (node (node (lf 6862900449933387776138) (lf 1008911876090232843) (lf 8560262132181328658494) (lf 6862900449933387776138)) (node (lf 35738356211759) (lf 1117012562409111606) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810645) (lf 1130500273425743892) (lf 1810645) (lf 1810645)) (node (lf 3227907) (lf 7305604288900155785236) (lf 3227907) (lf 3227907))) (node (node (lf 123705863954589) (lf 126452897923174) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504854519879) (lf 8265042170506912530496) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 61029942616135) (lf 1103500666699710496) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162411) (lf 7969849206241004863510) (lf 3162411) (lf 3162411)))) (node (node (node (lf 95117487743109) (lf 3391845) (lf 7305703376888051138596) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 8043618180232095678508) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396644407632502259728) (lf 8634103163766457532500) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 61030076833839) (lf 134704671424600) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10182981046450943836164) (lf 1053928084040663068) (lf 972878686393663536) (lf 10182981046450943836164)) (node (lf 102266595197074) (lf 954865381221548086) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426865737) (lf 15033417824) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456473) (lf 6051225687487578062860) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478164982626875817996) (lf 1053958870366240852) (lf 8781587038866296668234) (lf 10478164982626875817996)) (node (lf 12819316894) (lf 128651317035062) (lf 12819316894) (lf 12819316894)) (node (lf 6510288929) (lf 1130496975025029142) (lf 6510288929) (lf 6510288929)) (node (lf 3260681) (lf 8560036929110215540756) (lf 3260681) (lf 3260681))) (node (node (lf 3422871587) (lf 8412490002516081475612) (lf 3422871587) (lf 3422871587)) (node (lf 5973286983) (lf 123158187999296) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 1130512369127571492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359031) (lf 6493992588950267789338) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155659) (lf 3391803) (lf 7305658335394219212826) (lf 155659)) (node (lf 12013838499) (lf 864776894657511452) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 1026926276613275712) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 1044925281758674980) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10537246853) (lf 3359079) (lf 855785095276511268) (lf 10537246853)) (node (lf 24741897609229) (lf 837764097147093036) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 1035944470984310868) (lf 15101206735) (lf 15101206735)) (node (lf 13503516619794991923246) (lf 138004682702958) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295474325) (lf 85770362912779) (lf 8560145030894435418160) (lf 14295474325)) (node (lf 34638307680295) (lf 1035930175722176566) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691900407449987481672) (lf 9150639028225121796196) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136904835801273) (lf 7010456379322219577356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86322065875085) (lf 116556688949259) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 7822284280641524072506) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345441489) (lf 1130507970141470742) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260685) (lf 8560081965106489327636) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3178821) (lf 8560226083593100328986) (lf 1335435)) (node (lf 125905692565667) (lf 8265006121918684200988) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 981894675970048072) (lf 1663051) (lf 1663051)) (node (lf 7047258185) (lf 1103500667102363686) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302663) (lf 3359091) (lf 7674611237864660615206) (lf 1302663)) (node (lf 103915728511141) (lf 954857684774584364) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916739) (lf 1117015860944044118) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 134705744511044) (lf 811091) (lf 811091))) (node (node (lf 14564139159) (lf 116557561364534) (lf 1044939579503476798) (lf 14564139159)) (node (lf 32439015923739) (lf 109956934729782) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278171) (lf 1130491476795719692) (lf 51133398278171) (lf 51133398278171)) (node (lf 893021) (lf 7305658327697637818380) (lf 893021) (lf 893021))) (node (node (lf 4228128799) (lf 8456421387) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 116560715481146) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789603) (lf 1130500273828397082) (lf 15369789603) (lf 15369789603)) (node (lf 3277079) (lf 828747003898052630) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 936849888300892192) (lf 4630814725)) (node (lf 15436406918) (lf 8412724189696705167388) (lf 15436406918) (lf 15436406918)) (node (lf 15906463885) (lf 125357748158536) (lf 15906463885) (lf 15906463885)) (node (lf 61030076801067) (lf 1130531061228175402) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11879456909) (lf 3391869) (lf 7305766428382346068006) (lf 11879456909)) (node (lf 3154468903) (lf 8265123224305089069100) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 8634085152666482901082) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859795) (lf 1130522267685158992) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 102260353220619) (lf 1044953873154637912) (lf 85231410240267290920763402)) (node (lf 12953559227) (lf 119852807929910) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 1130514566540247052) (lf 6510321749) (lf 6510321749)) (node (lf 9445858999802391134396) (lf 7969885229540465754124) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 35736342732817) (lf 15033171979) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042054213) (lf 9150611983537613340730) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568224772871192612) (lf 1130500274231050272) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244321) (lf 7305703369191469744150) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155211) (lf 3490139) (lf 7305658340891777351716) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 94563771793452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 8412697198885266473044) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 1130531061630828592) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 85771235541020) (lf 7969786166841337839658) (lf 14161191059)) (node (lf 12886352016) (lf 9150611975841031946284) (lf 12886352016) (lf 12886352016)) (node (lf 7986667543) (lf 8486529217773582450784) (lf 7986667543) (lf 7986667543)) (node (lf 7986667575) (lf 6493920523659648335884) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 1053952273296474184) (lf 936859778536783940) (lf 1286173)) (node (lf 69823216705591) (lf 15033172022) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523620439) (lf 1130512368053829652) (lf 8523620439) (lf 8523620439)) (node (lf 3318163) (lf 7010483405318030360596) (lf 3318163) (lf 3318163))) (node (node (lf 15100813469) (lf 128652189614186) (lf 15100813469) (lf 15100813469)) (node (lf 927851487757353094) (lf 8265096213702441074752) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108203214782563847118798918) (lf 1103475378200330276) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391789) (lf 7969885235038023893014) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 828755800259641370) (lf 548899)) (node (lf 15235080355) (lf 981870486713974812) (lf 15235080355) (lf 15235080355)) (node (lf 7047159881) (lf 128655746220096) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 1103478676869480486) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253969) (lf 3539303) (lf 972878685588357156) (lf 253969)) (node (lf 59926672416805) (lf 8265006130714777223212) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206673) (lf 136353669906516) (lf 15101206673) (lf 15101206673)) (node (lf 131407411994831) (lf 1130512370872401982) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 954857684640038923) (lf 7969885249331675054128) (lf 1237015)) (node (lf 65425170161703) (lf 102263037575222) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762026697) (lf 128658296356966) (lf 136903762026697) (lf 136903762026697)) (node (lf 9187586568371679461560) (lf 6125039685380314759180) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 121506840682637) (lf 123151745466379) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 8486367067296275890234) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013430876934635680) (lf 1130514567211335702) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211535) (lf 891794094777991188) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3162439) (lf 7305649331493499338784) (lf 1597603)) (node (lf 1026915284114751620) (lf 8265042150715703230492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328519692063694858) (lf 1117002666804428872) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136904835915977) (lf 1103512761730449446) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187857) (lf 3539315) (lf 7674638259462424887334) (lf 1187857)) (node (lf 130304007577741) (lf 8486457131592242069548) (lf 130304007577741) (lf 130304007577741)) (node (lf 981901281160872082) (lf 1117018059967332438) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023669) (lf 1130517868967493702) (lf 2023669) (lf 2023669))) (node (node (lf 14564139169) (lf 123151745204235) (lf 114361557975108) (lf 14564139169)) (node (lf 11585104749883086422042) (lf 13422362678) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733439131) (lf 1130494775330652172) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056413) (lf 7305676342096147333132) (lf 2056413) (lf 2056413))) (node (node (lf 253979) (lf 1026940571136852058) (lf 253979) (lf 253979)) (node (lf 4765294659) (lf 1053944574500323386) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 137999044608026) (lf 15772442819) (lf 15772442819)) (node (lf 3195163) (lf 6272631657866327261206) (lf 3195163) (lf 3195163)))) (node (node (node (lf 90169886736517) (lf 3342673) (lf 7969849211738563002400) (lf 90169886736517)) (node (lf 7046750245) (lf 8634103132980131954716) (lf 7046750245) (lf 7046750245)) (node (lf 120960239353996) (lf 1035937873914544200) (lf 120960239353996) (lf 120960239353996)) (node (lf 109412288167125515646877738) (lf 1103486374122078256) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14027202705) (lf 3506557) (lf 8560145025396877279270) (lf 14027202705)) (node (lf 7449468967) (lf 119858310889516) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 8634103167064992415834) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040053) (lf 1130534362313244752) (lf 2040053) (lf 2040053))) (node (node (lf 102815008792731) (lf 12482723851) (lf 936853181466968126) (lf 102815008792731)) (node (lf 12953559197) (lf 704566) (lf 12953559197) (lf 12953559197)) (node (lf 15101305051) (lf 1130485979774369812) (lf 15101305051) (lf 15101305051)) (node (lf 17249018081) (lf 675621312529612820) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625756950164884652048) (lf 123154631475296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953940565910847266820) (lf 128655343566906) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 130307766132901) (lf 134700912377888) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162407) (lf 101165136642070) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155085) (lf 3211615) (lf 6494019616045590200356) (lf 1155085)) (node (lf 102815948431523) (lf 1035922479140749356) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 981901275455766612) (lf 14027448523) (lf 14027448523)) (node (lf 15906726061) (lf 138001461477438) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 85770967367708) (lf 936849888971980842) (lf 12013756563)) (node (lf 483379) (lf 128654404042796) (lf 483379) (lf 483379)) (node (lf 48934106603593) (lf 1026943868799320160) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264484952) (lf 7305577262904345001996) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 15944730714125) (lf 116557292945492) (lf 1044953867785797700) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 1053967664244621366) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8523538463) (lf 1103509461987557396) (lf 8523538463) (lf 8523538463)) (node (lf 3449251) (lf 6125057704176870785044) (lf 3449251) (lf 3449251))) (node (node (lf 12953329809) (lf 1106046) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 1008911876090413120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 1130500274499485732) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309873) (lf 6272613645666841002010) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 891813891624452122) (lf 1204357)) (node (lf 1351717) (lf 85770363125788) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 1116998269160849472) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500755045) (lf 1130507971215212582) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 3457387) (lf 7674737337554715590692) (lf 647215)) (node (lf 11068532859376786292772) (lf 105564659515436) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 1026940568519524438) (lf 6107603027) (lf 6107603027)) (node (lf 16040935630) (lf 1103500668712976446) (lf 16040935630) (lf 16040935630))) (node (node (lf 1252047979033116695) (lf 11543085067) (lf 8560262124484747264048) (lf 1252047979033116695)) (node (lf 11437512784544503578646) (lf 1008911876090232886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272265) (lf 15704506474) (lf 15101272265) (lf 15101272265)) (node (lf 1007723) (lf 720652910756888588) (lf 1007723) (lf 1007723))) (node (node (lf 8117288054694580748428) (lf 126453166162006) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171377) (lf 864793391492759610) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746396616225063072) (lf 1103509462121775126) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326223) (lf 7969885233938512265236) (lf 3326223) (lf 3326223)))) (node (node (node (lf 172037) (lf 3342663) (lf 7674593220167616217120) (lf 172037)) (node (lf 3691307043) (lf 1026906483659030556) (lf 3691307043) (lf 3691307043)) (node (lf 14698504387) (lf 119860189937736) (lf 14698504387) (lf 14698504387)) (node (lf 136355080093896) (lf 138001058709546) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5435957261) (lf 3424633) (lf 855785095410728998) (lf 5435957261)) (node (lf 8707655931444491223180) (lf 954857687458938924) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132995624981) (lf 126452293746774) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007219) (lf 1130534361642156102) (lf 2007219) (lf 2007219))) (node (node (lf 118759605059732) (lf 128652189450294) (lf 936857586492899398) (lf 118759605059732)) (node (lf 105015911276699) (lf 981901273039798326) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126020867820241050) (lf 1130500272888872972) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105565) (lf 7969786150348663422988) (lf 2105565) (lf 2105565))) (node (node (lf 10805829787) (lf 14630871130) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 8486484160886587736122) (lf 13624729795) (lf 13624729795)) (node (lf 59930162520101) (lf 1130517866014703642) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375389) (lf 7010510428015306260502) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598021) (lf 3490133) (lf 7969885240535582031904) (lf 598021)) (node (lf 401445) (lf 1035913684658733084) (lf 401445) (lf 401445)) (node (lf 129757137731724) (lf 1117002667207360584) (lf 129757137731724) (lf 129757137731724)) (node (lf 9224444023324234498250) (lf 1103490772168654896) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812111379) (lf 3408255) (lf 7969885243834116915238) (lf 1812111379)) (node (lf 4362477615) (lf 8486511174787770613804) (lf 4362477615) (lf 4362477615)) (node (lf 48934106587207) (lf 126458467762266) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147495) (lf 1103512766159634536) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073885339) (lf 954868679756480523) (lf 8560181067388035842110) (lf 120409073885339)) (node (lf 35738356244535) (lf 1026940568519524406) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1130494775867523092) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 6493947549655459119124) (lf 3187075) (lf 3187075))) (node (node (lf 10625756967207516209168) (lf 15436144742) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630687883331) (lf 1116994970625966138) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099008066820260004) (lf 1130514567882424352) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408169) (lf 972878684648833046) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9887652990688889487364) (lf 3490145) (lf 828759099465662500) (lf 9887652990688889487364)) (node (lf 837764100167843978) (lf 94566456148012) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 138002266783818) (lf 1957999) (lf 1957999))) (node (node (lf 5704425491) (lf 1008892087498440732) (lf 101166881472560) (lf 5704425491)) (node (lf 3691405331) (lf 11543756844) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882121) (lf 9150639026026098540640) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956300009) (lf 8559955859918876213260) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 51129505521685) (lf 1008922874092453972) (lf 8560262136579375169606) (lf 51129505521685)) (node (lf 12886466746) (lf 126452293746742) (lf 12886466746) (lf 12886466746)) (node (lf 1843297) (lf 1130491477466808342) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 7305658332095684329492) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 6862963500321660567580) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 8412724209487914467392) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 134701180813348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473717) (lf 7305631313796454940698) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 936833390257668122) (lf 1204359)) (node (lf 6778363941) (lf 8412553052910864777244) (lf 6778363941) (lf 6778363941)) (node (lf 127557309112518) (lf 8634031099575349706824) (lf 127557309112518) (lf 127557309112518)) (node (lf 8121032807) (lf 1130512369261789222) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302673) (lf 3260783) (lf 6494019617145101828134) (lf 1302673)) (node (lf 103915728511147) (lf 8265042159511796252716) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839151171) (lf 119855223881814) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 1130534361105285182) (lf 974947) (lf 974947))) (node (node (lf 12416376981) (lf 102263909990454) (lf 891817192172601406) (lf 12416376981)) (node (lf 16644571321) (lf 12885426230) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 1130484879725854732) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 7010501415318493364236) (lf 2056411) (lf 2056411))) (node (node (lf 8117414157133615890572) (lf 704523) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197630113) (lf 954865381355978810) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181492323) (lf 1130491477735243802) (lf 7181492323) (lf 7181492323)) (node (lf 3277077) (lf 8781587009179482718228) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 7305703374689027883040) (lf 2483134469)) (node (lf 56628540203047) (lf 8265123215508996046876) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 123158724870216) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030211084363) (lf 1130514568553513002) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 3288604689) (lf 3539321) (lf 936849888703545382) (lf 3288604689)) (node (lf 3288719403) (lf 1053936877918928940) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 16643981398) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 1103509465611436106) (lf 2023603) (lf 2023603))) (node (node (lf 32437539397651) (lf 136348502523958) (lf 936859785516154954) (lf 32437539397651)) (node (lf 9224227824150620029082) (lf 1053958868151468086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 137998105083916) (lf 1810525) (lf 1810525)) (node (lf 2007229) (lf 1044936278015803404) (lf 2007229) (lf 2007229))) (node (node (lf 12819095707) (lf 1026943869671735392) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 8412724206189379584058) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 1130493677161185312) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490077) (lf 7969741119849947774998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106507) (lf 3277145) (lf 6272640672762163413028) (lf 106507)) (node (lf 1400875) (lf 837764092583657516) (lf 1400875) (lf 1400875)) (node (lf 663631) (lf 1035944469373567060) (lf 663631) (lf 663631)) (node (lf 9224444022773874507946) (lf 1130517867491098672) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5570256915) (lf 9060139019) (lf 8560262118987189125158) (lf 5570256915)) (node (lf 106114751766673) (lf 1008900882987483180) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151175) (lf 1053962168028708954) (lf 5839151175) (lf 5839151175)) (node (lf 8523800663) (lf 5903624713299868942348) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043492070650799079562) (lf 12886007872) (lf 8781695118660283990078) (lf 8043492070650799079562)) (node (lf 35738356211743) (lf 119855223881782) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832803997) (lf 134702523645972) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 7674539170375017906196) (lf 3252619) (lf 3252619))) (node (node (lf 12953329823) (lf 126452293746699) (lf 12953329823) (lf 12953329823)) (node (lf 12027736550504854511682) (lf 109964048269376) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61029942616103) (lf 1103509462792863776) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195179) (lf 936831191234412566) (lf 3195179) (lf 3195179)))) (node (node (node (lf 95118293082253) (lf 3424613) (lf 7674638258362913259556) (lf 95118293082253)) (node (lf 1053944578863022218) (lf 8264979109117012951084) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513254010252492816) (lf 125358553464916) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 69826438324303) (lf 118759604838488) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537312403) (lf 10470088732) (lf 1044936280431722544) (lf 10537312403)) (node (lf 20669939748) (lf 102260353220662) (lf 20669939748) (lf 20669939748)) (node (lf 66526963769417) (lf 1117015861346893920) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456441) (lf 6125012663782550487052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164980977407000588) (lf 14228185172) (lf 8560262142076933308496) (lf 10478164980977407000588)) (node (lf 1581121) (lf 16643981366) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 1103478675795738646) (lf 6510223393) (lf 6510223393)) (node (lf 3326217) (lf 8781397857995132813332) (lf 3326217) (lf 3326217))) (node (node (lf 6644097059) (lf 8633850931400998748188) (lf 6644097059) (lf 6644097059)) (node (lf 7047028807) (lf 9150593972437638709312) (lf 7047028807) (lf 7047028807)) (node (lf 131407143526599) (lf 1130514568150859812) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408183) (lf 7305649328194964455450) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p40197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc10292c584ae3792961c71f0e3a119c23592c19c42477c70f52bf81321d9c08c524d81a6036c92652bd85fe481c19552bb91aa2012926d24d1b454ae638f871d23be35142228eaea56f0bfc95ad21b0de14ace26d8c98a5631c745bc52af9c42179475552ad91861e0a955c71f0e3a368c6da85e523be36ca8d3c6ad0e52469c45352a980960232953c8c30fbd4a960d1816b013201d4951c78d11821e025e5c7210e3e335c5e5814314a94a86233846b1d551dae41b80990ed61e5a94fc79101314a764588832a50f1cc43958721250d4a6e1da929989ca0f7a94bc5e507b54a569129293805609fa948d2731b8d4a3e38f871d08ce11ac946ce5b23be3962944c649076a14ac218423380d208ca92fc7a502251d6e743925f0eb64a22945c721250306ec1be526f80da491e23780ac8eb749bc92380530e621cbc390871f0e3a490c1be8243014602ac0d081bf005e07d4101819b08824a043ad8dc71b4e34dc6f78e351cb605ac295828713f51d6e941928b251a1d6c14182851a554a361628dd71a8e36d405f816b08da494a945c7310e5e066c38f8d331bd236946e18e3f051a05ac29589faa50307040519247250235f292fc0532452497a944c7310e561c8492781bb250f0eac1bb52858ece02623b1c76301311fbe45887a48ecf1e9445887908ec71d8c3c942dd81321e5416e87670fdd4a0e03080631b4949fe033818d24711e8646087a0a47b48f43bb525fa4be49960298242a4bf1cc4396806724fa0ad4743871f0e3a0064015802f249a493c04f80ab034206ec046844102ce497c0e0927ea4bf00ac926806305964a0c93282571b4e396c06d846d0a561924217925f02911ece45087b28eb70b2c031871f0e3a119c3248acd04d21f7c3ad878f013202fc2958d9ea4cb37bc6d08dbf1bfe036c05f9264a5071cc4396927d056a1c841be928180564934017871f0e3a02ac0e084411b0235e46ba8d8f050619242958acca4ff49fc6be4df99bf20fdc6fe527f9b8638d46d28e3f017e0b1403080db24cb11b42959264a4fb1c8438e820b04fd49ee2ed83dea4f30dfc0e652778e420e341bb47638ec61e9c089527586fe0dda939c18524ad1f3e46087cea4e3230c3d7526f8e621cb4390871d05720af4936c06b040a09fa935c71f0e3a477c2228eb71d523b3c1d783f324cd49a6460882ea4cf11740d780990f1a1e443ab875f108a20cc23e856307b149960a487af0eb6498e3c78098a4c306ec390839306f1497e3d988a1108149763e181cea4a3036c928525b839a026492cd23d0f85495e390871f02c301a40b0523ba47605ac0338d4ca4ab027c170525381b60264928c78d0f1e1e443ab875b0ebe1f0c3d787a5039e05242b18114a49f1c841be524d837e4892925c7a711421f4a924c7a111821dda923c7210e3a4916035827a8fab1d9c3ea523f91ae224e464889284671c8438f923e845b08b400c8232a4871c84920c38f06ed3a1e9198e86a47f03a40b2523d91821e3291dc16702d205ac6b98d4d2473012404652378e3e1c742348465246b3adc8ef8ec2a4671c84053837ca46338c41288e6a9d0f1c841bb8e87071a39ac12882571c6248be9148e0aa45b027c1be522b80a648a61018242a44f1b543a691990ddd234e00d802f04551dd636e874d11a61dd4462c8c50e514896390871f244701a40b2519b8daa466a401c6d30aba13323b9c77310051db61958805100e1dd43b687f111661ffc17f86f1049e0c52903d20710094886106820f0d9947c61a7856123e1487e367850f0c5e1c223b8c771117948760408456a3fb47f4402521b916a1fce46487f28edf22dc3b7881d070548661698382a42f1d5c90ac84508fd484e8e38030a4231dd440c520f870a0c5c906c8190ffb23543fe520b820e06623fac7f5070a1dbc40e520991a6481e46a87f0a40b0c048e4c72923921fd28bcc4f307aa45e2901c2ed047a0c52455c8ab0d59215645c885490c7218c46a87b6a403219c43c880ca3ff235443151fd91aa22ca8fdc1ed0b2d216e46a885aa3f31c8419f834105f209e28fbc7bb23eb22e43fa51f38ac202040f5819aa3e307a48f7c081033547b61a78746a3d71574338844ca3d319b42a9843b0899479e370836106294796103820523b9478e8ee91e180d6081413c51df80da11d41db84408e231d3c38843438e420d241a151dd8e420d0a8edc34d0e8d476602a83e6a3af20d48eac8a10f4d474e1f491d18be217e436651cf814a02a401851cd8b92472e394887f239322e446551c7840e082436651c580aa11d41f351c380aa1c2437483eea383156422951bf8ea21c428dec6e90e1d21b6460886ca377156422b51b9813a029c0f951b78a2a1c428dac6cf0e2146ce38e872117a146c606591af87360b9a2c5c8c1108916162c585850e8d46b6465876f0fea231c3b688b5231546ae2b083510e8d46a62b08746a34f235446251a58de2170c8d1c8b510fb232443e51a18d861ad48cfc675233b15643a3519b8de21d348ccc8b3232f2354469519581e2057a8c9c6c70d7a090c3075191a32231d42788ca4a32313d427d8c60a31f1b6c379518d894e12a4018518b8de6462635182fea30f1c6c17a835706514616105824897bb461427a84f717b946165ed84ff17dd460e8c18b2709fe2d228c1c4f509ee2caa8c0c23d04b9) (q (ReplayFast.packedGroup 6 0x6fc09e876d036e06840558251049a39446e38def0cf622843d387c926a64d8c9ac536788da48da9b1c71f0e422d7c1ad8b00a6a71f243d381a101461c7c3908113022e034c2b1816302ce073a98ec09f05ce06dc12693032532068405580a30e3a1c841bf9363059a4c749b38de9268609fc69581f50d2e017c9a98e0b0e960dba9b3c27d034202ac04f871d05ca1a5c1548e491a6611b43a5805f01320dbc3c988a110254d966e1827d1b7d4c0e04f80b9016236fc9818d26a63b0b3494c813d0eda06dc0d080ab0e3a19ec45087a70f92204c1b7931d26b30684051871f0e424d629b1d299027a1db40db81bf034202ac051871f0e4237346fa80b904fa38e433d88a10f4e1f249acc113039a034c9ac5299827a1db40db81bf034202ac051871f0e3a4d8c1868dcd04a2093411d823d017239446fa827d1c72018c34b8e9f08da192404c8e910f22477c22088b11d1e0eb44199298a4b3026492c81d4a6c706fc119936304a249e29b1c2331822348401a935b037e361c16681b71aee02e40d0935d01321e3446087c30f02027c051871f0e424d7c0b18167039a01cc1bf936185020b829afc233036e35dc0718d4f02ea01d2608c23326b606fc6c382cd036e35dc05c81a126ba02643c688c10f864b7c1268d7918224aa29aec06300be35f49a18d20a6b71c7c38e846508d2363c8ef8d8ca6b3059c0b15357837e06dc6e680b903421c7c38e93571ac6035408a84e51d1e477c748806508ca02629abc1bf036e373405c81a101461c7c39092df01c634f40b1805f02ce0264232845f08d2493474852799ca20c346c04c1182ce06dc11981a11af235dc93c8c10a6a3068404f87310e5a0aec6df927905c119ee16381fb00c61c743c987d3013209042ed867b26a14c1e05780b90162367c692839b260d49b606d81ab00c60c941868147265e1fbc3d84b9196122e423f2c8730fc937be38e87211bde49b471a53558e3a07ec9a9836b06de0c943a586971b794d4e38e8811102a22c443987d10f2a090404c85db08da4d4634d9236a6974d2c6de427d840a09f29a7c57f08be162a9a6c84509054d2e1928e48a693110472d482b916220aa9a3c205057120de40b8836a68b0e34173534380ce1c7439082a104f54d069518098a67f012c152933d840a08aa2c5c0990906162c3c652e3817202c46e092e31a5d4cee06b80d51b4608cc6bd533980d649f299bd2eb070d4cd60b3816b255234ea13ec71d0e4201ac14e827ca66702c4039805b26631d7c3c2532f81b6044a996c32504cd4cae2b18ceea6531a5c735532780c6099a992d22501c6067a991c2d9070d4c8603487310e5e1c7c3908017009a012c0b18165036e067a98fc35b07054c763a5931b8d2e378298cc8d7100f23244035317817206940e68113262b1fbc3e35313813e0b9a988c0cb05cd4c3e42788170f154c363f288730f114c2e6d09309818e4c1e15482e0a553019c06382a925514bf60f88596a5d722dc40e4baf87ee36ba3b6c76d175e4bf438f871d16b22df42b592eaa60b1d2c6cd530385520b92980c6f125ff1ca445a88c9118d4bf61b3871d1a2d4bee12e92f98fee1f6645287d8a5eb022c0cf523d813248f402d52eb8e3a2d341b38cbca57b1cc4395811f023a0e92958c6971b351dc63b88856999f095c6d0476d8eda2ebe38f871d0e422ee45d791b298231cc4397809f036e30441704baf8ad62eba3b6c76d256132ce36a86f08edb1c4c17a876d042e4af2608c2a9033d21963ab8e10900b2324432476d98221b8417a87130eda0cac402880911aa22e43f8880105fe0c54110823d25ea1ac4360872d199e4bac38f871d19aa15ac6594ccf8e3e1c74667856b19554bae31585d28edb1b8438982f50ed9304617a87130e3a304468c86db0ed9304638e92eb18221c8418e8e6f25ca36aa975c71d2562345c38982f50656202445c8801100a23543f892eb25ef479c12582fea5eb1c7468c871f19ba15ac65d52f38db61bc418a8253070522de45c88b6a5e31e5404c52ef9b5a08cc6c348539192214a976c2ef06012c762208e9096130dfc38e8721163a2c248d94b1d8e3a2c741ab836718212c7638e8b7d06b62c72975d2dd24230e0c908880496130d8458452e985de0bfa973c0690e3a1c8413d52e5837e0df28d6d1ad0e514b8e0db9272846706f411952df80d21c7c39092dea5c301a438f8721006a00dc69e8d6325bf038c0c38162a5bb0bd41b3832aa4ff031493f52db88e61a5a3cdc79b11861de296ccda50c9236d296bc497234d4b463ad92d104a2385296ac47301594b06234846525814b4e38e8696a5a30b4c12892cb0ead4b3e101822aa473027c0519238a59b1c8418e8376a5971c841be92c98e3a4b1e0558696a5870bbc95e52958f261f4c04c868304811f7646087dca4b71c7c38e8e3f23be38f2926d2b9006a01d2921c8b10fa149060898d7c8ef71f1c3afc8b10ef51d5e74382c50eb61c8496180bb0ebe1d5c0e082332486368c1bb8dc106fe068c08f8d5702d2496a3abc75b0ebe02ec6bd8757034a490c6e0475f8e421c7402e806100c6368c70681bf25291d5e3ad8d7b1d0e4b0c162872101321e343c887570ebe1f0c3d292c71c1a49349208dc0a49b4934390871f0e3a04541bb837f03aa13942b185671c3e337c8ef86491c414b1e390871d00d6) (ReplayFast.packedGroup 6 0x4a2c70b8757131e14ac71091df0882387c01784e504fe38341928aff06c22eca4c7c71f0e424d8c1ab836117791d5e055871d0eae4dba3e9c71f0e422c545fa836717111d5e11b8dc12516385c1308da30e421d2c3ab8e0d064a077c5cb4757846e37049458e170e9609846d180ab01461c7c38e872104fe00bc10284411bca38842958bf51c2a0e6c9ba4237a5be49ec11b875724ee38523abd27b25be08dc0e280ab0e3a384494386970ead08de05c8261034202ac051871f0e3a1f4c4c78d3b0f8e1f2445888a10eba1e943c98d5d04a208ec11b8da700c2036c04c801108ca0eb49a44d5d817206840008003006a0454128823b0132139422f84652572396a69dc1a1017207340ea872b0e420ddc39881c5131e0eac13082511b4e05a42be8d5d025a398a4c7d277131e09346f9498f84c236ac03080b9034209f499a8e37039a494416387c90132228422f846508d21e1c9268e768fa7098412887d31b4e36ac1c6925e8fa7068412880b900c2036c99793170f4e059c0b588a124be1e4c3e9824d131e0e3469d92a91be54b7e390837f06ee49ee0e2810f04c2070a6a9c0351aa5497e130809f04a2497c1738da6a4bf068412880b900c24cbc3d388a10f261f4c989824d131d3ad62ed869a9aa705ac0394c119c9209f4705498f834202ac38e8def03f60b1c04c8241251e176c417c69b1cd519ee1308251049a4c2c6d34261834202ac051871f0e3a1c840df81b70cf63044417826125c6385c6e0935724f63834973827f050200ac01781630882059c7108065131e0e049b18e1126a64d0c4508d2f0f0e01ca4c7d35725c6073498b87c9267622846ab878725be01cc6974261982206dc055871d26721e0c75a82608f071cbc395806300be01946e18d331c7e496c22284e50b2639042bf898e84c34ce44178c11036e06fc0d082611c72370c05c8d5301321e443c188b10006497a6a9d33901561c7416886971c911e0e60881b72672370c05c81bf1c7220bc0d0809f01461c7c390878d0f22230445887810f861e94089935901a60dfc1c081631c6a059c1708d53050201ca130c783105e30440df81a104c2000c970811305924a12130c783105e30440df81a10156029c051871f0e3a1c841308163005600b4069844102261e9c4508793106a026416482cb048a3a4474f85db0c0a4a6c747478381624c6a130c1b704c24da40df82612642059c4178c11027a1db40db81a101321e343c887931aa6230445888a10f061f0c3d28813050a098c08b8dc71ca2073c2b38370a6430b2415f8e5084c3059c0df81a101561c74130931b1aa6026416482cb0d2e3a7a6a9c82f182206dc0d0871f0f1a1e443c988c1116222843e187a50226045c06a8d5326a6073c2b38b5e9aa7349c96f8d52a63704f43b681b701561c7405c80bd1bb6349c222931b1bad09860b39339027a1db40db81a100de02c43c1828104c20a1c04c878d11821f0c9a88203264208aa3c1c0b1105e30440df81a10156029c03993330f0a1e0c1f888b111861e943c781170132139416482cb1d1e3a7c30283ec9d83181434d482f8cf606dc0df81a10156028c38f871d0e4220bc9718e171b823b049ab927b1c1a4b9c13f8281005600bc1028163088237940b38e2100ca4dcc461878300e634bc9a1937584ae38429b9c78f0f8a02641ae81cca4f719ec76081bf1c2e4b8c09e876d034202ac38e8063059202643c888b1106649ec710864926df1a5c7185357806a00dc69792df1aad4b0601d840900b549ee33d8ec1182202ac051871f0e3a477c2208e1f075a13941ec83f71c353b0638f871d258120be055871d105e3ad62368697246d20be99c8c11037e3ad44178833106a230445888a10f021e443d3927b1d8238e49ab82cb1d3e09646cc8e9c9d8349ec75a883311621e4499c81b703424dbc6e180b904b23b0472380651b3202649b8c2d11c914dbe93d8eb5106622c43c8813d0eda06dc0d080ab0e3a018c164809901723b0498dc649263549ee75a883311621e440db81bf03424dac9b68df51b7e018c16480b901313ad660880a71d6a49ec9148df98156028c38f871d1bfe477c2208dfd075a13946fc83d8a6db4ce49b58de8a4f73ad476042498156029c051871f0e3a3a448ef84411d1e00bc1d684e524f60922760d339182206dc0df81a10156029c051871f0e3a1c841218247005600bc0b1844102ce375c7488e3f0172018c16480990f1a09644608ec10f8617f40e68eab06c20d5c2728bb29d6b4ce4608813d0eda029c75a864926d637a412c82471c8e176c2fe929b1c794dae05392289d6b3ad4608522f814e48ba75ac0a70486091c10185db25363ad475b8e0b0bfa096476c4eb58c0a36646fe82591d694d7e05580a701461c7c38e91df0882363401783ad049236242ed935d87ee0f6a98ec5db04894a662bf84829b3302ac38e85f70d353046119867b1af64ce46be813d0eda02ac05380a30e3e1c749148243048e35e40178259088236646c785f70c92366a33dc13d0eda06dc0df8233034202ac051871f0e3a1c8494c867b1aee361c05c82cd26b64c749ae8c11013234843c68791006a230445887810fa209346bc827d1afa07ec9af824102c6176c0b3869b00e6366c131874b161d4c76119867b04a2360233dc1b7263a19ec9b4c0b90176371a33dd31d2532))) (q (ReplayFast.packedGroup 6 0xf62188c3250e421c7c5de82dd04c208dc99c928303421c4c04c878f0f221e4c46188b111421ebc419881306e234fc0dc831101b6051c2a28309093a2eca69fd3390e621cb4390936b1b7e0ad41418a86862308dc9af8d8e86130c4418491a6963b4a0c0d087130e42370c6d2846d037202646be878f0f221e4c06d874b118622c445087af0f4a21c4273925b09ca04641ab8bb289cf1d2c06d852b0c8a18fc0a681490ae615d4191854909ce13848d3442fa6724a0c0d083079b9a36b474f8e3903720c1c6c380990f1e230c41e842f0493068418380990f2222c44198248962b139495f467f846e4ce471c8261250602ac051871f0e3a00e40fc801104d20eb43248b1c85bb1cac39881c5046e02ac38e86970eb60e9c99c872105ba0b6460a8b93181e098c724874b1c710b7611b933901561c7434b875b161e1cac39881c5074e09840d08b1525061c7439082dd182a2e4c607867f26963a7a58ac381046e095c58a4d2ba5423adc2318ec2972f1e3404c4b89888a3a4258ad36b1be92c3e99082c31c7108de055871d0d2e08da3abce670bea3962291c32517690c1e38f871d08ca11a474891df1d1d08de11b81c1060e137e26f82cf05a2385a26fce31059a3a7a183c757046e06e40e080a30e3a1c841838e311bc23a7c26f8e4904fe08141268e0a89bf09846de8061034248dc04c878f11861f7c3d7809f0e3e1c7419281fb04ce0a0491d814702960034001852b1d86477c75b92a51d5235341fb844524ce3b3a183c757046e06e40e081a10e621c7c395846d09be0e9c1838b0f00c202643c888b11066148c5c48dc11c2e3884708874b16292e26128824d1bdd2c561c0852b17e92c3e1308920860f137c13083071243368c1288da689bf11b43ab8261034202ac051871f0e3a137c3b68da312424a0c6d292d9013219248ef84410f224aac6d983ad116236bc419935c924309843e9c27d049a368226fc23703720c1c26f8dc1049a4d9226fc46d0eae068403080990f2222c441983070a461e4c45088710f1a23043c082370372070413080a30e3a1c8426f87d3161e1d2c490852b1c7e09ec9a182811aa6351a587c06101461c743908e3904f64d0c1408d531a79248611b81b9034202ac04f85730aee15f42bf89211c7a390c5cb8e4092430984398872f0e3e4d0c13e819b148a05ac408c24d1a551f4e398872f0e3e385c7108e0d0e9614ac9a1819b1a5e05ac52244df88da1d5c0d0806101321e444588833060e148c3c988a110e21e3c461883d046e070438f86c10d721c4c39083d10c261f4c70b8e210e9614ac1da8431177a15d42b98cd90b3e18fc19184e309be15e48d347d388da068403080990f1a23043c080a30e3a1c842f287d304f64d0c13e8281049a354c69547d38e3e38e471f874b0a563362291c0ab01461c7c38e8721084e110401783ad04fe38ec70687d324b50c1e23687570342018404c87931142204c3c888b110661e3c461883d0f1a23043c082370372070405580a30e3e1b0435c871d060e477c2208613075a148c23d84451022263c4908d4502d649324c7c0611c3634bc01d816b00e9248603085e507b6015c1fb92a51a7d20466e08dd51ba21f4e2f2935c8a47028c055871f0e3a08dc0e081b908da068403080990f1e230c41e87931142204c1838441075a477c3c888b11066148c6e08ddb1baa0fec94b4523846e06e4395872f0b261c7438f81c108da068403080990f1e230c41e87931142204c18391df0f1a230442287810e42148c3a5832506da2f345e181cb0afe49342f28e248a473a54747857f07f611f2183c06108da06841838e91085f14ac187c649085d0c1e38f87130e3a1c843a58325177a0dc45e8852b0a52148c32386411c420c3c18391a68cf71c7c38e87210cf637323abc23703720704130871f0e3a1c8405c80bb016202f46cf8dcd1bc2371c6938ddb268611146e1867b9bae0c94324852b177108de11b80a30e3a1c846bd867b1afa09fc102824d1af119ee11b80ab0e3a4ac411b8d7b058e4d6c1308d7500c2068438f871d0cf6363c295864919be1d2c6c3928b1aee02e404c878f118620f4217467b8cf609846ba8061034202ac051871f0e3a477c2208d8d075a17946c4803b07ee0f6c4188833118622c43ac87910022026406b80b91a9e35dc0948d848cf7028c38e872103ea07ec13f8d7c846f08dc3ab867b131e0c341668261034202ac128824d0fa6367c6d58da71b420e6c13e930712424d546d247d3849a094418682cd034202ac38e872100c21f4c6e3930326ca07ec1928b0f06d6204440988b111421f4494a82411d6a37823e9c24d04a20c3458a83251bde2e241cd87d31646050c2b28a0703ba2c5a5c4ce3704fa37ca58ac71f0e422c54580498f8eae08dc4c78dcd04a239bc728839b171135763248e38931f08dc3ab928b013e09446e593451b8d19ee33d837f0eae08dc04f825117124a2c4c74b89813e0b9c72848a9919222a4356467b8cf61d5a4c7c2e71b8d19ee186936306aa0dfc08782610e42070c5c4867b06b6263a33dc2610e3e1cb438e8b5309b613942b18db91b662dac8ef85890cf6470269dc589172f104c2484b8986aa043c13081c326c62c541ad8143142e07745b5856316a52c563908b0f131f15ac57f4757846e098405580a30e3e1c743908da31b82) (q (ReplayFast.packedGroup 6 0x1514294874b23660c241b84d778a56363a6b1c52b0cfd0c4638f871d0a560c4475546818d020b241658e8f105e3a7a340d3391c7238f44178d5284d7354c6f44141828208dc99c813f0432098434081c31ac63a1c1658b092506068438f871d0a5609ac8ef8dd724a6363a135c13f04c208dc99c9283034237549298d8c8283050c0b38261046e4ce494182dd027e2c240d082190d02070c6b18e87059602643c888b10f4a20cc3c788c30fbe1c7c38e852b0282477c6eb8d8f02d205ac6b48d47255248e4140826a828314ac0a0814303421cbc39587211baa3634755811502d64ae42b1856b08f6164c5e14d6385ba08dc13081c324ee04fc055882f1ce91a0611b813f16124ce410c8261250606840e08645064a0b2404c86810f1e230c3d787df2592051c00582670502098411b93392506068404c87931142204c09f82dd013e14ac33f874b1b7e0db2584c0ab25a64d9a340c237267204fc10c81c10c8a0b241309283034202643c988a110264b2432282c9064a1c7c38e852b0cfe1d2c1b686811baa477c33d46818e5e1cac390816903962f0c2c881270242358233fc71f0e3a48d2322c71f0e3a3a3c8ef852b1d210866295925a827f098411b9339250606849648469027e36f46d28645059602620a2c6491d2104fe38f8145027e1c845dd81451aee11a49648261046e4ce494181a103863a1c10c80990596362406d8d7c843308640a28d84843305146bb8469259205046c48d62828b35dc10c92c9046e4ce438f871d037638e474f867f1b0e139474886490a56326209fc13f1aee11a49648261046e4ce494181a1028a2c2404c871f0e3a070c3408e86961335dc10c82dd04c208dc99c928303421e3c46187af0292036c5848d86828b04fc6bb84692592098411b9339250606840a28d851b1202626f4ce3905963a7a6c4c237267209840d080ab01461c7c38e81c31d0e0b2c6be84e50a56045471f87a7088222841d6883507b20fdc71d4d858f1a23043e18d7705ba09840d08721038649dc6e59275039935de10c84692592098411b9339250606840e08e391d3e0b2c04c878f118620f433f92891d2119fe130823726724a0c23481a104324b2474f8e390596026405580a701461c7c38e82498882353c745413f84324b24130823726724a0c38f871d028604fc33f81b90376361c71c8e9f09ca0b2c64c8649049119fe964867f1d0e070411b93390e3e1c746b18681859635f42728c990d02327a6b1c67f03820b7411b927708d2098499c9283034202643c888b10f4a361469fc4e5022919fe0b3821908d24b2416e8261046e4ce494181a11c723a7c6e682cb02d205ac04c8d631a7a1e3c9549239118637d414087590fbe19fa413d2830e3e1c844138bbd029a036c9824827a6960c946be874b09ca15d2135c261046e4ce4941826704d607e470586491bf1191623492c9046e098405580a701461c7c38e8dab0882353c6d7463f9b8605a46ac44e38072016a184c6410c8e0c22191c0e102190866130823726724a0c23481a12592354c04c8793114221c43c788c3107a1ebc38f87130e4234fc6d58e631c9238fc1da8d771b86362410c874b0a5610c42b98bbd029215d4322863f0af20c8c06f84e3234d08661da878f118620f43ac878d1182209c23482dd04c208dc99c928302ce4aa46f480391c760fdc21583cd028208640084e63a59234fc6d58261046e4ce494184690342354c04c878f11861f7c1928eb504ce0a047314eb5846e029c0fa82429cc70b746f9c09f05c9379604c8791116220cc1fb83af07b637462ed82469b7f0dfc1704db98e3e1c845de8bb30a5613946c74dab846e4ce41308d9f8eda4b646de4d998c9210c26c4c2372672370c1308da50e621cbc6998a45833605ac38f874b0a5629126bbc1a1037235f4272874b0a5615d26a9c2c926e134fe05580a30e3e1c74220802f1a7d353e3c888b110660eb401783f7263a0f6a69fc237199f029c1214b1d9b5e00ec1fb805a961349dc6c2442f8ebe212216ec23704c20684055871d05ba369c2178e5103821d6c6c0869b1b3220bc06d85db1cce39641ff846909ca04548eb83dc885f0b74055871d085e4a3c994442f846e4ce416e8e35059209846d39283034202ac38f871d01321e3c46187af0fbe20f42178e5923be396c136882f1cd61924216482f8e3a3b02136c2c9064a0034007814d085209b2217c261046e4ce494182dd1c6a0b240d080990f2222c441980ab01461c7c38e842f1cce0ffc41783db075a0ed49a4482f81561c742ed85dd105d10be13082dd1b4e08dc05580a70146366473593391c6a0c9438f871d0e421d2c5de852b1cb60c46220802f04850c1e272874b17650b76055871d0d2e0b74130823726724a0c0d0875b161e0c1c217846d085e1d2c130823726724a0c3ad8b0f034202643c988a110260c441b68b0904ae4db2584c261046e0c949b58cce885f08dc12b922e862308dc99c875b161e0b741309283034202ac051871f0e3a10bc1888dbd1bc24d2c0dc8d9b01b648dc04c878f0f22230c45887af106605342958ec323be110475b83ad09ca0f641fb8ea88623098411b82dd0eb64ce4587842f2506068405580a30e3e1c745848b1d0c821924323846d01321e4445888330e960c446cf8db50372477c2208d751b662ebe1d684e5175e) (ReplayFast.packedGroup 6 0x3a3c1bc838d1ce939de3c688c10f8604fc73b923b9d1e48ec930857f1ba92f2e09f87211c2e2f2c1bc4e778f2a21cc45182cb1ced38ee036871f0e3a38ea927c13f0e420df474a523b8e423a3c1bc926106fe074c6ea437186222e4410c81af00c21c84192923b06e148c6063845686e30dc405880bd17110dc671882c90d721c7438f91df0d82184c9b380990f1a1e4c46088a1108a204c918871d0e3e477c75b806d26ce04fc1b882dd1d9e38ee23780cf1a7734ec22042dd87f60b721b8c721179a08f41b842dd8aca11f210cc13f0e42086416e933906fa38e26a7ce171023094472842dd9c760c4410c8e9f172204fc39082dd1022137c16282cf06f238445e5c38d1c29204638f871d00da1c8413f802f088211bc102827b05021ae48ef86c10c264d9c0d7806101321e344608781108a4944408808b1a9e15945e584811c4a17947574e9f9d0e3a7a71dc2191d7a38e2705cd37088a397a6a7c72f0e5a1c8422b808b24a6297210ccb9100da0c449b381af00c21c7c38e82dd1c16014c99c82191aa60264926846f1c76353c220524da67239041fd936700c206bc6a992178132485c3c642dd80da04fc38e8721015e02ec05880bd05ba09fc01080ad08de397c9a18d489c170c441aa84df0e3a2e440369367035e018439080990f1a23043c08e0b0e96493413d827f040a493c929c14317a9494601a8076a49f0a0404c878d11821e0403c881101162972408c8111a5d49363a5831126ce01840d7835509be02643ca8873114608647068e778bca1a2a705c06d00c21c743908e4904f609fc14082051c1649ac01c80771a99358e05c80bb1ac6375a584c7931142204c2388eab1d860b2c0d783250e960db4584837f246a396c1c08dd7024639da91ac0a105cd2e462958311027e1c840a08e3f246a2e4291dc74b17a948de2bf8bc282831c743908140a46b3b0c192922f8e961c845ea51c18ebe1f828d9c45b076a3b061fd83da9d7b04fc9274e558bb61a4a69bc0bb016234da70dc83307b60fdc70d82511ca93ad671282511cbd3a2e70f82511cb137fe72d8dc784a238826b1d2611cb50c1e38e872100d609fc010830686231c7496d8310860f1cc4396871d0e4201ac13d827f015a081418343118e3a0c446b14db988be02f46d5c3fb0906158c1ee4d898006016a6b1c72f0e5a113269dc02301592e461be8e90862311dc34b430781920af2130c0c5015908de23992d2828b1c743908e3f028301ac93e827f1c4208141268dfe827f1c740558261027e02c405e81411a4a36dc22286971b55050611b8311027e02c405e8307257205040dd871f0e3a1c845c88bb9177a34ec3a581449a770c44390871f17222ef4055813f017a4b4c0a081b91b363b3c5d584db0ace3b542c48bb4972308dc055813f017a0c1c969831101624ae40a081bb03721c7c38e83251b0e3a7c748864917224acc74c4b91828206ec055813f017a0c1c11b83251d2a34ec7474237815608dc09f80bd060e4b4c1888141037606e499c80a70e3e38e471e8d7d1c9239043a58c9f09b6390c2098c3907da17f471d84091c8d0c4609f80b1017a02ac18392b9028206ec0dc823726721c84322821906220c949698d6317221d2c6c48ebd09b62eca6c4c307028202ac09f80b1017a4ae45c88eb91a763aaa5c8c307028202ac11b92d31ac64ce410c81bb0c8a0c9438e87210c92077c5c84d3b813e34ea6bbc58909210c1e0a081bb037204fc05e80b1046e4ce438f872125920c1c6908d27064a2eac5de874b09ca366a693c71f0e3a361c74f8e951a7a139422281451931348638f8e391afa3924272874b193d0c1e9648141037206ec09f80bd016208dc99c82dd062219ec19283070a562c22183cb890e420c1a5c4cd4d088a3b3a584cec30e9636e233dce951a7a14ac5c443119aee34842228d9285bb34cc720852b088a38fa0a0c13f017602e46e3814124ee372a0a0c13f017202c469380bd1bb6111411b93391b864b2433d8de0827f08dc13080ab0e3e1c7409f81411b66477c4178daa828304fc130823726724a0c0d080ab02820b740dc81bb0d022c2404c878f0f26230c45087af0fbe20f44388e8b105e1c7438f8e8b23be3ad46fc831101b605341928d889bf3366c6fc8e9e9d6b1c7c389871d1c72496c6be8e490e96139c66f4e8b9b1a38f47478df981b60c940a64de9800a016a188cd871b1e09b46cc42dd846e4ce418892c9015604fc3408e8705960b7493b8e3686234b2411b82dd027e2c240a0826126724a0c0d08099062249dc7438df91bd21c7438f91df04c208dc99c9283034202643c788c3107a1e34460877702823a2c6cc8e769d1702ac05383ad000a0f9c731c3f100b537e609f8e749bd308dc99c8e3686231e4c45088710f1e230c41e87df0f5e4a0c0d0871f0e3a070c188814b029200346f483251d1e3a7c8ef8d991d2137a63c788c3107a10ac92d43118342027c38f871d06221e5c6c28e8f1b7f477c6c4c30f1d21361638f872117eb0c943a58bbc8f2f378474f923b064a0a040a6800b04cd0c4638f8e391b8618fc724874b0ae6072c95e8bf486131e5c04c4141827e098411b93392506068405580a701461c7c38e8141037206ec322868104322c2419280990f1e1e4c46188a10f5e204c964831123be358c6bb830901b6051a184c3250e26)))) (q (q (ReplayFast.packedGroup 6 0x11e475c8e251d5e0ed416680990f1e1e4446188b10f5e20cc345929b07b6364c1fe8ec7024a386a345c71d1ca918fe41883e7918620f21ebc06b0159003e23d821900c21c7c38e83d7001e117c1f38e171d1e06bc8ef8e9125a6137c04c878f11861ebc41e879508550f9e00783d704324b4c26f830f0e3a1c7c8ef8061035a026410c87210c7e102c1f3868b064a2ef43a581ad00c208643c788c30f5e148c6fc81251da91a2e3c788c3107a0864030868a87cf0fc402a83ad07cd18fe3c788c30f5e1e344608777035a0864030863f0fa30c946c4814c8c7f1c7c10c8e7506210c3e38f8e751d6d003e1eb821900c21c7c38e80a508b2003c74781af23be11e474884df1d3e02643c6878f1182230c3c0883d0856001431f830f1c7118fe38e8721268609ec31f8d3c8f2b1c7438f91df04320184397872d001a052412681671bea4aa4229400f88b20f5c10c80610e3e1c7439081ad1a76137c04c878f118620f46a291df1bfa003c5fa868b88f61cbc396842b1cee496a007c3d7043234ec22c8061035a137c04c8dfd1a8a1e3c46187af0f262284438871d0e3e477c6e08d7907e21e5443988a30f2222c43e880a9075a0034007814d07d6176c12083670d1537f63c788c30fbe1ebc0d680610cfe0c441368dfc9b8306b422c80610e3e1c4c38e8e211c621d2c66f85730afe15ec2738e7b1b8135e638f82191af237f473ac74b19c537f63c788c3107a116410c8061085619fa2bac74b0ae935e63c688c10eee37a26a2c2190e3e1c8470f8eb70e962ef41928e3d04fa09346fe4d3b835a116405280610e3a1c8423b84791d56387c16680990f1a1e3c46088c30f021ebc3ef883d085600141368e3d268609ec6a2863f850201da1ebc21900c21c7c36086b907a211741fd863f25a6137c30983d71c2e3a7c0d785e5013233643c68791118222c442288330906159c6bc43d78c7e4b4c26f83fb08ba018409f871f0e3a06b404c8791116220cc6bc8e7501960f5c0368d3a87af1e4445888330f1e230c41e86b907a21b04309845d043201841eb8ec1245210ac957522f9c1a4d0c697522988ba086435c83d10d82184c1eb878f118620f4030842b1d850f5e38f83b507ae3b0c745c74b19b139d69698791116220cc3c688c1108a1ddc29183fb08ba37a476085e525323702291c47b0e561cbc2c982190e3e1c846f083110afe148a6bcc3d107b20f741d683b51b724abc761463f87f611741e8821900c21c7c36086b90c7e385c0d78d791d3e137c30985e5013233643c68791118222c442288330906159c1ee4d7988ba0864030871d08ee3a441da8d791caa46ca6bcc8311aaf230c41e842a904f34f49a18e388c7f0fec22e8061035a39d426f80990f1a1e3c3c888c1118622c43bb87af10663a2c413863f023a016c00280371d8235cc2f28d568c7f02a410c813f0c7d209e03081ad01321e4c45088710f1e230c3d78219027a209c13e84e51af209346bd4e8b8f2222c4419878d11821ddc1fd845d1ba939ee6bd81251c5139d623b81ad08ba11ec030872f0e5a39d404c82c9059a383473bd34308a539d623b845d0e3a1e3c3c888c311621ebc41981451caa3b0270dc0a90c7f046c0d680a500c21c74390802b01a6038413f814d02920c9431f4145835a0864030800d076a053419281449c1702643b381149bab016c00283d89ba3031c5c44db98e3e1c74608c06d08812f2e91980ac97230b141678e109713014c056498f9a924d0c72047579c924d0c6a6467b880611f2322c25104aa1d5a1b8c0a105c90c46724806b24fa38c41268c1085bb0b0c1668e1084330c4409f8b9104320dc416e8645017202c405e867b131e1d6a322c21906222e441b882dd1d3e0b2c9b381af00c202643c688c10f0221145c4875b1ca219141b688130cf52e26188936700c206bc10c8b9106e20b7474f82cb01321e344608845027e38ec5c48bcb027e38ec38e871f23be1cbc39587211cea0db46ea4b89827e38ec03081af0596050c5c48bcb9d2a49dc73d4b8981321e3446087c30e3a1c7c8ef813f2476219604c878d118221141b6c3fb08fd0b760d78061064a0b7405880bd17121d2c05e813f00da014c05780ad08de02e46ed871d0e3e477c3908059173a10740978e7a85bb0b2412f836d245e4d9c16480990f1a230442287810e3a1c7c8ef87211d6e39ac43282dd17a921965c48813850a49421b6d36701321e4c450881310ca1d2c1b6837f00a61cc439682e7018e48a415d82e290cb04fc71d936701321e4c45088130f1a230442280530e3a1c7c8ef8eb71d9e0b741b6837f1ba202643c888b1106601b438f871d1d820eb491a844086e32e4409f837110ca02e405d80b1017a19ec705898f9c7649846ed486584320c441b88e9f05961c7438f8b9123be01b49b381af00c204fc04c878d0f222304458878117963a2c432924f088a11bc2208023075a02b470d80cd0bca263c6e04865a6ce01840d78e9f059602643c888b110661e34460884510ca17946dc48659c2e219470a4bcb86224d9c03081af04320dc474f82cb01321e3446088450d721c7438f8b9123be1b04309813f0e5e1cac3908e3b249e39d45e58bcd1cee375674792611baa164c91b4e7787f6179494c8e1724c237025e5c061035e0b2c04c81431cee2f2a73ac71d0e3e477c09f872105ba) (q (ReplayFast.packedGroup 6 0x2fd413582191a760944124426b846e092406f82511c49092606f800f043204fc38f871d0e42397c13582491cd61d6c708826d1cb205cc23883071c6a19245dc8cdf064e09541268e4d259a337417f86918daa4ad2136c75b1c2239ac398871f0d821ae4396871d0e420f442f2861319aa2edc1268def04be19241318e5b1596111415c426b801e1a44124c00f01be08dc72f40df88be037a0b9c71f0e3a4a3206fcebd02e6037c10c882f267209ac12481ad04d9092638f871d1d3e3a3c71c91df049109b603080990f262284438878f11861ebc99c817301be086409e826d176920be4178bf5043205cc1288d3b8c8a38c25dad34b176920be00781730d23086438f8e511cea39aa322c71f1ce905ce09f872106fa037c007821900c21914348933925a62c3c23b8479035e3aac74781731c791a4606f864525a611e4340c2511c3d1916007871d1cb211e44178e110c8a1a4206fc00f04321b0435c83d101be1a043ad8e871723184c5c84681835e037c69d93390d0135161928bb49a77003c06f821907a21ae4360861319b22e441288e3099b30f4435c86c10c261c7c7288e111a7639aa06fc0df25a52fd61288e1681bf06bc06f42499d22192466d40df801e092499c80df0eb61a061358680976b08643a4c71f0e422eea06fc1af027e1c841be80de828b13946c040df88ee003c030871d028a11dc1249339001e018438e8e391c6a0b0c06f424987a2086436086b90492184c3a481ad1d3e2e4638f871d19c6336c33c8cd68e93003c12487490d012c267288d851cd51d2626f8b911d0d1a060308864849306bc09f872106fa11dc0078d4f001e018438e82dd01bd051699080df81be0262007c749035e04fc390837d04920514007933900a6086409f89b925a61e543408a448f2b3a5474f80cf1c761e52340c71f0e421a02522c71f1c9238e4720874b019e05024dcc7970a4636143e8ce9508e23a3a291c5231d9e11c475b47979c8211c471e452388e611e47574249827e1c841be8145001e4ce410c8061027e092496985228d030c945de894b0e9602b40678ece8493051400793390432018409f82490a4709ac04c878f118620f42918e391d2a3a7c71d84e71d21148e0308099001e014c10c871f0e42148c1928bbd1bca1d2c75445238f1e230c41e8145001e4ce410c8061027e390471d87971c7d0926030847708e63ae474a8e41076a0b2404c8d570f1d05160d78ebd00c2051400782490d0202643c788c3107a4ce410c871f0e3a26e429187d084930514007933900a60864030871f0e3a26e413580990f1e230c41e85231c723a7c2738e9100da0922291c145001e4ce40298219027a04fc38f87210a46032c056894b137a1d2c9a545238f262284438800f2672086438f87210a461d2c5de8573064a15fc6e149b9a5a6051609f872106fa0512273c3b51b31099638f8721177a2ed42b38baa828b06bc132800f26720514135821900c21c7c38e80990f1e230c41e84e70fa338e4389ce8f1b7e3a7a273c00f26720514135806101321e4c45088710f1e230c3d78265043237f4136d33900c21c7c389871d0e421d2c5de8cdf0ae60c942bf857b24b6139c6e18e43024a35f2132c00f027e09b40d681ab04ca361a136c00f26720514135826c8f2f0ed4215426d87f60514007821900c204fc04c8791116220cc1368e9f04ca1c7c38e8d8709ca32641ee8679193d09b603080990f1e230c3d7878d11821ddc1fd82190fa211ec926800e84cb014c121802b0235051600793390432018423b8479035e05147478e3d1d560b240b9c0990f1e230c3d787df107a09b20a2c061028a02640b98265059239ba132c00f267205cc71b414588ee05120b9c4770142003c99c806102e6051404c91af1b9a0b246e1417388f6003c99c821900c21cbc39581c50b26051404c857f0e3e1c743908bb5199a331c13283691c71051638e80df9caa1e4445888330f1e230c3d791b31d82051474840dd827e1c841bc838d24c2372a007cebd001e037474a80cf043204fc38f871d01be4b4c74f81731d1e01548ef87959d2202b438f871d00d635744d941739d3e385c38f86c10d720f440b940df801e037474a8e1704321c7c36086b908e211cc747861301be3a7a06ec0dd0e934d9c188c45925a505ce30980de81bb003c10c813f0e3e1e5496980dd1c4a38c43a580cf137205064de80ac81bb06b4030800f0f2a4b4c26f809904321c7c39080dd07a205cc5fa871d0e3e477c1e883110282496a2f1c0cf07ad0c4602a8219027e1c7c3a589bd015a04f4398872f019e031c065898f148a376a0b9c1ad00c202643c788c3107a1f7c3d78219062209b433f40dd89be003c10c871f0d821ae4309830f01ba037e2f28cd681bb1e3c46187df0f5e06b410c80610e3e1c4c38e87211d9e0c44067832503f62ee45de814b029a099c5db87490f2e035c06f80dd050219942f191a71ae605cc93f8d4c8f2b003c10c871f0e421e5426f8b091a8a11c47128ecf0e962ef41928e4104fa09347004b09835a018404c8793114221c410c871f0d821ae41e8861316123894718874b0aea336426c83d50bba38a461c84191c592c2610c871f161234ee2f28e8a961306b403080990f1e230c41e87df0f5e0864767831108de2c24136c26d08551e560d6800f0432018409f847708e6) (ReplayFast.packedGroup 6 0x4fc0b2802b04fe354c1fd80bd08b206d411b8d2100c6485a188cde124e6353211bcd53017a08dc136806310c909b672485e51c1908de1e886b90d82184c6a980bd04ce018c11b42679c9238346be874b061a2dda132c0bd08b2003c6de82d104ca4ce494181b510c909960078dbd07a21c7c36086b90c26368c2f28e8b001e36f46d185e507a21ae4360861305a202f422c81b50e96277c11bc0990f1a1e4446088b1108a20cc6d540df801e04fc398872f0e3e1c8411b826b01be36b474a806924ae059400f80e30852003c9778dad25c2116423b84791d223a3c1da831081bf1c7434b8265046e09ac007813f0e3e1c84052845908ee06d413380df1b6e3ae4119816500ca364c06984e5193e2eac1b4826c84cf003c0da847908b202a4052823704d604fc38f872104ce36cc03182c90466059404c8d8d01a61e4445887a502261d241868e1e81bf003c0da847708b20294132823704d604fc38f872101be09246da8063059208cc0b28d8f01a6139464f8bab04db0d9c95f40df81be4ce40da84590152029411b826b027e1c7c390826d0466059401580d3048a176c8d980dd106a0b244508d7d0f4e34fa136c0df2672003c0da8459046e09ac6d282c90281037e00781b508ee1164052823704d604fc38f872101be38841248db5059a018c13640df836a1164052813f0e3e1c7439080df02ca00ac13f868b05920b34706468b846e0c9e135814081bf003c0da8459046e09ac38e8da3059a037a132c23704d6003c09f87310e5e1c7c39082651b5a3a54034925702ca007c0718429001e4bbc6d692e10eda116423b84791d220c9c747448980d2495c0b2801f01c610a634580ac84cb1c7411b826b04ca1a5a135c00f027e02e405880bd1bb635249398db684cb003c0da847908ee116405480a504ca0b240318237027e1c7c39080990f2222c43d2826b0e9212246db823302ca10a46c94749801e04fc38f87211b661c4e0b2802b04851226007813f0e3e1c840a08db5046605946c7842981a634fa135c26500c60b240da845901321e3c461875908f211dc0528237085212241358eb88853018c007876d027e1c7c3908db31c3e3aac0b281fb0852034c0718011006e359a244c00f036a11dc22c80a5027e1c7c39081411b6a3884136c23302ca363c069830d1629099611b800f027e1cc4397871f0e4209b413293391c82369422f806924ae0594071848917121a2e06380cb033d12260078da5046635f438f872100d204fc0b280e31ab200dc3b6847708f20924133832788520c461fd84e5061f016c1ec8307a4d21dda10cc00f027e1c7c38e87211b5a38e4034821884cb4b4c13680a508ee11e41328267049206d4166826a84db02c405e898e84d7019422c800f01321e444588833028236dc34582332536364a133c00f027e1c7c38e87211b66086471e4265801e04fc38f871d0e42368c10c8e0c8493003c09f871f0e3a1c846da8e3f04334a4c0b241418e3a037e72a80dd80ca1dac8d9400f827e1c7c38e8219001e02bc05d80bd01be037469b8e5f00ce11146b181411d0e1d6c1368e111cb211c41838e350c92016412a8249186905062398bca81bb037c00780b901b9037e00780bb0432037c0a08b0900c2086400780930282037c1328e9f017a04fc13580530f2a1f4405d80b104ce38ec74884e7107e22c441980b91a4e0ed46e6805907b2049426c8e9884cb0504192813f0432003c05d80b1017a037c13380af04d61c8438f894b1712003c10c871f0e4201645cc848904c909ae0a08219001e02ec05880bd01be099c1358d3d1d3e385c2228e910c920c3c0a080df1d3e086400780bb016202f41338d3d088a3a44324871f0e3a016412a8c35082a3a72187ce171d3e1c7c36086b90e3a184c74785e519a909ae0a082191b0a09ac0a0832501be38c410c800f017602c405e80df04ce1c7c390805904aa2e6420a8ed884d71c8438f821902820c9406f86c10d72184c5db80df0e3e086438e872117722ef433c8e31047a2c020a0c219001e02ec05880bd01be099c0a08d371ca239ac71a806724fa1d2c7088cd91cb2003c05d82190e3e016412a82491871050609f8219001e02c405e80df01721d5c413814100a64ce46e18a450e9626e4690871f024a327c26c8e428283003c058922f01be1d5c09f8219015e1c7c1358311061e01543a5814086231c7c36086b907a217943098e8a84d7086400780bb016202f406f82670d821ae42388b9084cf397c74a8ecf1b0a263a06fc23701bd092620a8e66829749c441840df801e02f405880bb1cbe3a544c78325001e0864397871f0e561c8402c8b9904ca145c2c6400f801e4d9c188800f801e092406f92d12596037e124800f0432018438f871d035e09ac99c8b0f01321e3c461883d0296099c06f83270e25037e133814b01be06bc0308249001e09ac99c8b0f01321e3c461883d0f1a23043c082190e923a5474f84e71d2211144098d3c8e9335141334327864a1d22133c14b04d64ce410c8e490c8a38e20a5c0df035e0184124800f04d64ce458780990f1e230c3ef87af0e3a0c9c0a58e9508e61a6c2fb825b1d39052e06f821900c21c7c3908325129605340a5800b01ae059c1338281050a0a0c11b8d6d1a923804969804d01420232193d3390e3a3904239869b0bee096c723426b8492))) (q (ReplayFast.packedGroup 6 0x1352268c6d309a1133636984cc89a71b4c269465b8e3a196a32fc71d0cbd195e38e86568d171b3c38546818d9e1c3a33fc6cf0e190d16390834486831c841a0433d8e420cf2322c0692329057e034815e82bb01a40ae416380d2058a29ec71f0a790fae02a83ea87db01541f64523876e471226fc053230912263388746878316941e0448180c2035c0b48146888316bc01844298eaa1d1a1f7c7f7075322943f44197889616120cac1970e8a06521d0c753069a467a188c1ad06224c540e643278cea1132188c1ad061a4cba16ec05507dd09f6439881484f70ea439c83a084d742f41868fd284cf205c421426591821eb2121c0d5022508de15d8233818e0b9a10cc221234905ce0dc80ac81331e4c04c41658a2e165a0a2c0cf08e202b20a0d34100ed04fe50283611431037e450879e801f3af400781411b5a1c7c3908069027e059400f802b01be090c70b40df81be20440a0c0df0282051499c8267043206d438e871f23be01b4213800f027e1c84119867f02e636cc92d80bb02ca018c016844108b211bc04c8eaf0f1a19143a588c1198221142b1848084671c7438f806d027e1c84119823702ca09ac01680d30882116423782650132018c02f8d7d1a6649cc3c142658f1a1e4446088b1108a1e941b68d3f1b2508de0078da71aea4a0c6de80bb08d602643c68791118222c44228833046e2ebc6dc4233801e08cc6d392831b7a02ec23580990f1a23043bb8b1c846f003c6de846b1b4e02ec237836d1b6d086623b92d2828b037c38e871f0282477c21381450d0205ca0a2c0df0282051438e871f00da04fc3908219046605940168441046e11bc6c98e251d9e0c343a584e516a50516007813f08ee36e40169225124105060a081452672099438f872100d204fc0b2826d805649920a2c1b501be05141368dc702e509b60a084df01be0864136846525ce0a04032871f0e4201a409f816501a6495c0b3826b046602643c68791118222c43c087a504f609449ab80731a5e0a94962427b9b020da4708426d862209f20a2c14101be003c3b6814526720994119826b0d16354c132871f0e4201a409f816501a608cc1e88d2b001e1db4136806501321e4445887a51a7e10a46cd426d9c7e363c031824989ca382a0a2c1b50282137c06f821900d208cc135871f0e4204fc0b280d307a234ac13680990f2222c43d282490282037c26f821904661c7c3908069027e0594069826b07a234ac128814484db1ae41e886c10c2601947618d8f255e13944ca41459cb649e46c0814500ca4afa135c13f017202ec9488d36849334fc6bd414182824b4a10cc00f1241050606f813f0e3e1c8405280a908f205040b2802b0432396412882431c3d086606f87210e3a029438f813f02820594015827f04ce038c0da84730152086412285db0bee0922133d321161e38d2124c7571d96096c72f421981be11cc75a8dff08b2037c16e81b508e60c9a0a0c00f036a11cc135847908b2369c6da8db71b660b0c0a040df801e1db409f871f0e3a1c8406f82491b5a4bbc74f806902ca4b84016821900c60b2c3248e9123be1104747845908de09ac74a83fb036648f210cc2190493037c09f872f0e5a092413d933904da099c132847b00da48c45c4427b8492003c09f871f0e3a1c84244827b00da477c2208db3005a059213dc0df049204fc136827a86231c7c3908069027e05940698233001e1db403284670c9238346be830d02261e9c4508793013202e40588dc324e634ca13ec1b50e3e1c84034813f02ca034c1198e4904fa018c9b387a711421e4c188809889131ae406f86c107a2184c26f8249001e04fc38f871d036a1224213806d088200b41d692251b5e36f495583f708d61d2c1ed89df106622c43c88099016209ac2228d248913037c124813f091209b42914311817202c418845238d721b041e88613001e04fc6db8dbd1b460994067874b0bca01ac4ee80ac8913037c0da84df049204fc13680bd07a234ac0078dbd1b4636d42f280dc84db1cc4397871f0e421222132c00f1b3d092613282490152037c99c874904cf003c3b6813f1b6e36f471d92d88493003c13281b5014a037c3b6813f0e3e1c7439084df04ce148c136823302ca00ac069827f0f2e192412491df1c763aba124c24904d611c4755426d9b6e11c46d942678d72037c36083d10c260994007813f04ce38ec7678db71c4a1794119874b1b26139465b4267801e06d406f84df014a1db409f871f0e3a1c8413d823302ca00ac069827f049202e40588267062219246eb92731a8d099e35c86c107a2184c136826684f7003c3b68dbd1b461f4c96c42658152029406f813f0e3e1c8413281b50eb64ce46a9871304f51d6e13281b501be137c05e8459014a04fc38f871d0e4209ec11981650056034c13f8249084e477c92d8e1f1b1a018c186876284931164007876d0492018c04c879111621e9413e86491c420da46c7427d9b360da4718424988b202941248e0d1afa019418680990ece490213dc0bd08b20294007876d0e3e1c743908db31b7a477c96c8db504fa4d0c13d80651b423494140809900724a8c03b475787f602f422c80a501ba09246b48063006e48f2132c0df04ca08dc05487498e3e1c84052813f0e251a2e0d88d9b1b1e10a63248d7c86d30c34089423784661c8438e80a50e3e) (q (ReplayFast.packedGroup 6 0x390e295842a9c8307ec039930d264d38fe0d580db028d38f69988072911b01144464e3b8cda196271cc4bf0a011e6e20384bf0f36016a71bc0d501b63b723cdc79b01f938d607792229c63028434b4e2d85be0d3433a8083057138a60de80e90235373623a8dcc9c4b069494281169c4306fc19c83789c3f19341aa825f0679386e8fa881c9c2f158497a4e1183e2155c2c84e0d847a42da700c59b0b8537fe24a84ed098937f626c84c49bf314642ad85909beb1d443a34def8aae13326f2c0e302b9378625288029bb7142c6dc4dd7863a19fa6e6c3b707d1372e17687d105fd371e36485d69b871eb43ae4dc1838a16426dfc2ed06c236f697b83829b73154425284ce9b6f198c6a94db5894a134a196c35b065936ce2a9808b02ae06726d7c4fb0de536b61768361062d36ae3ac87a50c9d369e40491f525d9369613983429b3313c46cc84c49b47168c32b4da18aa6367e21d85349b3715540ab85369b331eb445e86f29b2721542624d8f8daa1bca6c6c8b50de536262d385a5006135362a48d4c9b0f13ec26280f3033e115c0e2847b0b01361625285349b030d243a34d478a86351a6bed2eb070907ae0f581dd015935ee08384ce9af303e40bf4d758f9a0a626b9c4f10de535b62788d4e9ad309cc32c4d678e521a743794d63918a0bbc95d832e9abb4bfc3774d5984e60cf26abc2ef065d354e03280631a91353e97f86f29a9b018402f81cb02f935262ce864e9a8f125c2964d4586724b9269ec06508ce1fa2130c06704c134ee00b822a9a6f15848f8834f015a019c0cd4d338bd21e7c3a448cf839a233c0394d2f809a08c2695c1af036a06cc7d4411989ca20e48eb81189a4f1b441184d258b52195a690c0b50082050266cc55b033d335601d83f707b60c1c02d4c35986a443c2039108986b0fdc1fe910a97eb19d422a45958a2e163e2ca87370b1d2f2e03988cf039d0da60d88368977b038c0db818302b9219616381fb10c92ee605b804100ed233633588cc976f05740b080f10a692ed606782e4888316c42204603805a039407382dd0bff17fc30186cc87770eec1dc86cc84d709ac89042e9871a2eaa0c7c18f05d20e661cf83990e8d0ba604582e8975f11c41f44bab819e0b9a5ccc45f0fd12e5e02881c101592e461cb8746963b00d42018aca962b1e342414b0f8cda1972584c5a30ba105ce02881729597230402d4a4585964a7a50cc39305cd277e2ae8746832f0ab40cb49dd86e602b24dcc6990d2e26562d4865c931f0ebc1ec492181c2046a46ac1c100a24b52468c075119f4ab43e248cd8b461972465c79d0f092326217847c918f09940a448c38f0a01d2460c779255a01d245cc2ef065122c62ed8634915f4ba49038328915b11c48ec48ab8f860734453c2ff0fe6206c1c148a5822a492c12048a3822a22868ea872c832f03140cb489da576231244bc3910e8d22463f4925c911b12fc07e488ba3ca08aa344c76d0d11221e07e80df81be1cb2440c32106e921fe190814690f31cc43f84877875e0f6a15bc47105b90ace15b8743056521ce336874690e3036c0d187810f0e09943b28147039a0c841bf837490d71f9413448678cde0ae2432c073261a09a2430c7290fb60e1242fc1af0fd1215e18a88518ffa1fc20cbc1970921050602f8140909f0b3c94a484380aa474a1b6c0c306d9037623180dc907b018c996467b817a19ea41dc45f2531139e03284e68aeb11b42ba483988ca4a6a419c05f266520be38a919a905b1b3c8e14243834a090a0a2c055028920a60d28114904f1174760482580be4942411c71b2585205e38d92dc902b013411548138e2a489a408c6cf236d194638b86508c9f1c5c327464d8e2e1932325c7170c95051e030814680ef017c03b407b80be01ea134c06304d105260308148829b01840a6407380be01ca216c065085910ae032842a80eb017c03a407980be01e2218c06508610ca638d83288a5b1c64296432f8e360cba196c71b06590cae38d832a8e9b1c543a6480f917222aa400c8b911151fee45c88008fdb22e443f475b91921d6a3f3c8c90fcd1ee646487b88e2722c4389479d91621e723f4c8c1172d1f7e460883a8fb7209441147d3904a203a3e8c8250ff51f3641287ec8f9320943ed47c1904a1f023dfc87910ed1ebe43c88668f5b21e442b47a790f21efa3d2c8a5112d1e7e452888c8f2f229441c4795914a2202398c8d50e61080646a82008f272354448479191aa221a3c7c81710c11e3640b884e8f07205c416476d90e6228a251c8a109451da645088708ecf228442f476591421f22334c8c30cd11c4646187108ec3230c414472991a21ca23aec8cf0e511d6e46387288eb32334394475791961ca2356c8af0d591d2645686ac8e63229c3564669913a19a22a6c86b0a99128e42884a284031f3410040118ed20042397c76500211cb63b080108e271d7400847118eb20042240c1a309011c3e374921e8e1b1b3c388470b8d9e46f2384c6cf237d174e36885d28cb31c7432c424580a60912123c053048d09fe035827e84ef01ac13b427980d609e219fc721067d1ae63678708899f1b4c26745378e3e14da32ec71d0cb914e638f85388a771c7c29d45358e3e14d21f4c05507d1046e028811a811b019c04645d18da217422ecc6d10bb1175636885d48baf1b442eb44d58da6) (ReplayFast.packedGroup 6 0x23ea144cd3705110a4e2b08452851324c40ca86db0e36019c03588ed0a8e13ec37988b50fe61d6c974829305123cb20cac5770e36019c0348fa911ce0d3c49a8f0d124e151c3ae87ad03ca066c0ca855501e6475a49ac34f00ce01a4495c55f03ca066a038c93500e2249c7d1892d0ac624aa038c9350a92246438d8931239a01c4333875b116a3adc8c784f512e53ade8e68931123224d42a4871b00e2199c3ad88b50e521f4c17a8fa31d6e0cac0a1918f09ea262a75bcfa3136e0d9c2b189a893271a6432f40718db6152438d806d00ce017403580691eb21d6c45a86f309ea01c44cd88cd132501c617a854904c63adc8078fc11e5a43b41b2836300e2119474f4f5980da019c03586610cca2754466897d1e67157422a4935923224c449a4ec18cee1d3249ac54909f624d43d684b102ce1c6c0338025002a03e408684c50d421bcc7748eb9116924d638d88bd0eba463c7d44931801e473418e89ed1262254449a89189b5f0c043e888bf0de524d6799802724ca0e6c1c6839d069a019c035893d0db624d476086730576085c9748f590da21d1c3e889030abe156c45f89831b5e27227acc1672242277c8ca4ec1871a0e6c49a834d00ce01ac01389d51a5e3d6415d493580ce01a40ca89031a4e3b0419289349eb31b6c330866f13ca3d56110859d0c4a4692799c34d00ce01ac15c82b30ce646f278ec50909993c462e18f038f2a1fda77ec2ed060124c649889509df70d3c033806920e1348e079819c9263473469b8931004e0a0400a822b1df6009c932828100d6417c691825120dd348e034806b1ff6009c932838d1cf6348a77dc02724ca0a0404d806b049a095c172909e9b3b0d9c41749378c4a2752498c28101360b94498493580ce01a477d8ec0926324c43a28737014624d41be83a6926b0a040338015004e0e3c49a83251e2208ac6ce4935850200540138f1c926347341408935073624c479982631e0624dc77e4f33804e499403580692002094480649319a6e07c44984f11850e0a0c799493780da00540358027045e23344f24931871e0e6c01392650502019c00a822b1e2224c449b8325043a3672498c71b12623ea42a4821d13a34724974493785020054013822b00d608747d74935863a27b469b893513a224dc4818d27028646547a6cfa3136d348e7d78d2311cd24de7a68263043a24da7a6c06d00d602943368f1f9372196a49bc937236e1b6c7d18f590de63c0645a87f325d127461408015004e3c044e88f1d9e0608ac77e4f018502026c033806b00d23c047a68ffb051a0b948064f0380ce01a414382831e053c461408015004e08ac932806700d6239c10e8efd1f5e0c946cecf1f050a41e249acd3712060a0400a8027126a08ac1cb8389239a34dc7888f1d1a4e3b041928d9c9e3b0a0400a802704560e5c1c49265232a3e8c832892c9e230a0400a80270456050c6cec21d1df926be131889c926b1d4c69b800f135e24d44818d2704c619b44f24d518b3a170a693c06b1eaa349c0b5816f1ec5349e7aa806700d63b940b48f109a47019c0358f1d02d640aa4d7c06d002a01ac01380690e8e1ad435991211a4e14ec32e8d51135e348c4d94d51802a009c693806b11fa348e10e82631bcd26be03380690286348c6a881751b3924d68ca8fa3004e0a0440a9265135e009c9328281013619c4336893505ca489a4d7d1951f46009c14088150ea60bd44d749d185023b2a4d7c281013619c433682e5074e0d5491388fb135e27442a28eb6a44f01ac10f8efd236e098c837825120bd46de8db88fca0e3156c0f6819a9a6f0294051801d00d2079469b506580d6087477e8faf064a419412890789f5f41c47d7830d20bd487e24b84c4a3af131424b892c9f4701b403485511f45474e26291c586023ff63e888589dfb019c03580691dfa3fec1428ffc9f47129429d4f4d802a009c1154efba38a0c347a68fa302ea3bea8e6c0a3004a046a2f7c5ef0d99471603380691fda3d4c0ba8efe913b1c6c44e832e9fdf349c15d4f5580ce01ac0348f011fde05d47aa49bd937a0d9c49651c3857246fe04d82e6a37b00540138230a36f050c4d9519f8e361d6a7b3c9e50cca246275bc71b1d6d3b0e4ea866313c93b0603380691d823b0a78ac6db233d3b067608f6702de3c527f9c8070ffd3b0e7618ff2a35f466c18b519f862e1bcc8cdc773117d4656012801502193ea6036806b0cca199c7d48936a3171244229518585de4812890c025002a1b4c0864fd3806a016c99888249f53233449a4f5992fa13ec4e14f0d924e13ec4984f0780ce01a42ad8ed583ce066a767c17502d23c32765c09b05c93b1e6c987569b87370c2614ec39eb205d47834ec182d205ac7754ebda58249240894eb98fe61d6c14983048eeb1c5433286790ee93ade3328263118a4aec1944eb58422084c3664eaf8d9a084c8ee4eab84060912754c467076a17941ef4e9f81b6382a74ec06508ca1fa274cc25b21853a5616681b5253d3a460df833902b93a3e36e874c9d17032c743c1bb015939ee1cd82e29cef44c420191409ceb11e41f64e6f853a39ae10282769ccf3cfc01e8f8c9cbf0e1440d881d0fe622dc8c54e5b8c46313272cc6672399395630e8617188d39468d186f09c9b16742e34e49a5fe463a723c26700210c6e06680c51de50c4e18986a30635))))) (q (q (q (ReplayFast.packedGroup 6 0xe661fe83fb1f350e5e470839924f20e5c80643998e7e1ce43a1800f07e202a404e84910b220e645d548e191c2015493dd27b227249f6203912aa4f70fdc1fe9130a4f3015493c83fd07f6450293cd139081644da470c8e1073a40328bbc4e51339416682c9163081e459282cc407081245da470c3f10152027402a88e1025216442489058a49f0fdc1ff83fd22dd41667128feb87f60fdc1fe916a9c4b3ab42018ea091c3003c3a381290b2240341f88f63071a493c234805300a20fec1fe905921b63fac8ad80b909ca2384712524f87e23d8c02a924f063a48ca93bcf030b9149d627b84ef130949ce169825121d949ae1cb8baaa4cf4ad477e5261813a0b9290fc543243d497e3388638a4bb0934846525b8d460c0292bc8b50fe63bf2929c30d22a5494602a805321ae102c86a524fa49e102c2069176a49f45cc2079174a49b0fc47b141ff83fe07f4398524b8b3a198c2e152418b42174a91ec01f002615742b0810ca47718e431b92378b42175a919c09d0c7219cc17246118fe60c12306c6110d7618327fbd13707ee44ba785cf0b1fee05bc78c4f0b82ea05a4785522f8aba134a914c43b0cad389618682cd1c49489e33a808b08ad483e1da842a9d3f06ac74f51db916a475e3f982fea3a7088497451b7844a199c2e448cb919603f2815c34b205546a601d805b079a1d843bc519587f6100c8955121892a130a453c2ed114d3eb626e8fac99ab0ebc66a50ed80aa014c833d06704ae42b2874c96909f2271284fc87905fd41c678182fea0df1d841e550658c6208c282fc37f201940ee1c187db11b5385e1a88e16a05715540ab8198a01f1fcc180500d813a0b9a7fdc5550e8d3fbe7c382551ee53f06128824d20ed3ebe02a80530b42183a7d4c055049a422a7d3c0551f47094487c4f67802600841184f63815202742484f598e7e3fba6eac77d106a0fec6ea4f4d835606b49074f2da41a0e12786c6c70d960852782c349067d3bee1d783f507b13b0e23c83e89d6f16a432f4de58bfa3aaa6b9c2c5016a4a7a69bd22124c934ce1a591a8977b14ac0a643bf877e1b324f3c2c704812756076811a939f01342eb49c99afa1bd20c4c1891bc9270e1a8819b19b2038c91149bf8db21b6c5a749bd884e14e24d9c1f10265218e0298245004e02b20bec86302f926be39083470e8d26ae3a991da856f108415b84249353143c40149a18d520c0a2e0c59d0b811a8635086a323a5266e2ad8592932b12942c48537177a36e24c8c1bb07ad260e36a86ee8b8f1a9c25c85c692ef10ec22a48e78b42239a4b9c7370e6a10d4229496786a219d404582b88537199c10f82d9053524ae1b08384923714346dc491380da01ac4ca426b84d6254403889311236244a493d0b907ee42ea3e4c8850f92097248dc7510e360d34036806b127a276c17a823d0dca246c4ea89270b3619bc495865b11f219fc33b86350a1e34cc4d084951305249e4ea89db1d86249c43d893584423802493c9db13ca167c372823d0f2217a433c89f29237019c035867305720aec169821725f64ba2489c02724ca24c4052806d00d6244c31988cd0d2a24f44ed89e5047a245685090bd0c924312489c26b004e4994498893d13b6242611e90c284d709ac30a893113b6187c31089ed12da146c384426b92a224c48e680a312121ba41be802724ca0294036806b13da24f44f9826b0c4a0d9c4ea90e9119a279434b86492251242630a8071126223e44f6862513aa19cc47ec5a10ba123ee37488f98ea21a2a476c75723ea0bfa0cac7510a2619fa038c951126224f40ca875300e223b428c867f1256245431d80a501461ba4489869b06fa246c33c8367225123b649887531df6028c03588f911da23f4131837d12120d9c87448f992621d4c47c81430a3219fc49588fb04c6266c2b589e691f701ac034900e91f324c43a9892711f2098c47d88ed91da24ae052806d00d61aec374899291f701b403489b30a9e23ea493c753137a153c036806911f714ec35e88ec91f3028c035837d21d123b628c867e80e301c44f648e78c5a17420cac07113da01b403481950aa614e20cac195131626442b289a885170b1c3f44195832a0a2c4d5856b139d0a2e2b189b68513009c9324195926206542a987510d1619fc0368067051210642274289814a026c03680670922113a0cac06d00d21af429e4071927a4734498891900e2065414489031e9a019c035802700d215140a182f50e36403c7828fa705161ca43e9832b061a4994801489d83e20eaa144c91900e224c40ca89030512260c131866505ea019c035854b113a239c796816b03e240ea473c6650a961c6c3ad88b50db635cc4c84289923201c40ca89030e3601b4035828912ee270c2a588cd137e199c39487d111cd0a2614488ed0eba25f2476c071032a0a24481871b0a9623b436d8f670eb622d4379875309d613f44b381f111eb122c2cb48ed85121d7603680670cda1152144c91900e206542ac853f0e820bd436d871b00da01ac47c89770aa626ac24b81430512270c466865d137e166433391a685130bd433289ae832b3bec4e440719232019c0348071051206541a7892a832b246403881950eba0a22473c22525d11d767d188f50a821c6c3ae875b116a1ca43e8855d0db64bb437980f309d613523aec06d00d6199433388fd119a) (q (ReplayFast.packedGroup 6 0xc46028813683ff06cc69f414186660c44199814100a201547e880d507e207fc1cc8f63226e02f40d9845f0822027450c441180a201547e880532176447c166830d11be1d8a1ccc14100a20ccc079813686d7094486c433383fe0ccc02a8053025e30d41b5825121ad0dae02a8053080e10421b4c369080610248ba4369a2c210348b243338736403211dc4091d4107fe0a0805503fe411411d903f0666498415780551ba6003c93e844906d50cce02a80371e3202c419988c300aa01447d580d500a640d43f7836920960ba41b5d05108064152199c0551e3201447d580d500a640d4053809d003e059c785815d06420e6482581b1059a0c341b487a9049a09f4817836b06fe0b84140829d066640f21ccc01f014e0574190809d00aa0e34748903d26c20cce0298055206a07ec16380b1264e1f943c48824847707fc029805504a240d20ffc1ff04760154029839900aa014c201833308230944869433380aa4422188c05500a6238211dc33304760504079809d06220e3470b82e086230fc40a084110622100c20681ff047621c420588ab01aa417c3cb487180aa003c1f8805324a2387443890d89157015400780511b163f9c7f488718e0e1584941479780aa4c5c186914c862310440ff814100aa014c028913721aa3f9406a900d06fe0e34929931684770b4c20881ff028202e4079805500a6014409881330f2e08ec86a8fe5204622ac71f832110e20dfc1c6831122a521c601b805100aa3f9402990d50172029c04e824d212e0b841548e6f05023d14879807324da21c48a948ab834a035405c87b104ca1fbc126836904860bb4455423b89d623740a080b907e2100c20688f70aee143428c88eb11de24140d4845f092a1b640e786ef0f8e1f0c45a88b30fde1fa4429885b098613a42a1824311e608ec6a0479791ba050405c83f1014e007c0af8797081a35046a188f70aee06a422f88909a83015400780531c3a350486c4d43814e007c0af82cd22e601540078e8d22ae35062a9870725051e5e00f80a702ba0c8402a805321aa1e5c16682c722a63a44879479780aa014c86a80b9006e004c010824d212e08ac14082a9053a3d1472090f2882307fc0a0805500a6059c0ba841121aa3d146a092a90f2d350602a805307330e6486a44118806015402990d30282029c0b3801f080610346a1815f081605d402a800f07e236c479c8f491a823d1c3838553250610426d8c0a7003e057c0ff814101e602740288013011a19d46d881310aa601540078e2524f936c6201805504a244226a1c16900aa407247bc57f11ed1e5e12690968823094479a4333828203cc028813083ff06a41f880a9013a12440a080f3066607fc6d888ff013a015400980211c2e0b941159024872f160c7bb41ff828200dc3e292ad08f603cc02a805300a20e5c66c8f4311ba04cc275850d0a3223ac4778905092a1b6431486ef117622cc3cb885b082213a41e180d51f321c447938d4303fd0e5e0a080b9006e1f149568f4100ea0e5a812d27321da3ffe126907c872f1d1439f874300aa003c0298f391e4e09441cb8f349e83029c04e805500a6007c0b381751e163c9c0ae8251068e0d247ff43338aee050405c80a7013a015400f81cf03aa059c0ba837f1b623c2c0ae8f4306920ccc7a083811fff0b8479a4f43814e059c00f8055028236c4785815f0a9e05d479c80f307e23ffc7a1840708123d1c8758f489fff014402a8d41001e1d1c2c381329b6305a40b380a7003e15647ff8db102be11142ac800f204a1ad429a50258ab203cc0288f77026536c602a800f1b6240747bb840720493ffe04e8167002602340b480a700aa014c00f82b1069205747ff824d200d3e660ba8f989f9f0a940464fa980c607ec3884f99816601d23cec79d0f613e262e88f818d8e134a7bbc58708961d1a1cbcb91175505061cb805500a63f3c0a090bb025a3dda0a0cfcf001e0e5c02a81411f3244342c185871f023e2473987471f52007c009850d02193ea6009802106a208ac7d44f818b06015409691351aca003c5c88f80a26b2eac7c0c2511f0144369268f99a512100c7e7839700aa44dc0968f9482834a242048fcf072e0fc40a0910d00aa3e64875c70724bd0506944803b08063f3c1cb83f1013a015402880211fee3f442218f63036644d482286750cda112c23280b904f23ce487582c702820a1417290f8a5170a3403b4f638b123d8a944c0551f9e44ac1cb812d1f1d4a1e45d86f49f9f0fdc1cb917700a23f3c0968f4ea50b09447735283a46649f68068b91873a2e4293ac2511ef148f645f86f4a2e70e34806510d825a0e5a874c263230d1dc63b886f49f271f441824397872e3e4c02a83fd24f93e4e1cb805522720fdc8984397872e15647c94f978db21bca7c9c39700a215742b0910d1f2643a4099831d23713e4e02a8f9707ee3e4a886d23d072d43a61f890e924ea25ba7dfd1730806458a7ddc407081645821ccc25122190e5e1cb805107320ff47dd8fbf04a23f227dfd17707313eee029805122ee3efa1ccc05500a6014494190d707323eea941c39700aa014494182511f8d4a0e1cb805504a20e6488752798de2486c1804fa7a182094487e48e19f4e42ea1ccc4db13390e5e1cb839907ee0ff47c94399873201540288f8902660e6c5d5439980aa0e647cb840b1f29) (ReplayFast.packedGroup 6 0x125494953778a8e28429bac2ed0dca1cc290cc35524314dce9658c70a6e33c0c182536f8696154c0ab85370d8e1b2c8f185d6a6db1b248f150d7a1ae37fa9b5c49526d34a4c77e53678b3a1c5c17686e126b21fdc3f887950e6212d47265365844a4c6e98d918ea6c708948edc2ed23b61bca9a5c7212695130637988b510fa1fcc72684c106094d2e1a5815726954d8604081e303354d7e0e28386a6bb13c45a553358dae4cd29adc22526b30bb417f4f63897e39321dfc55506963d8a1dec3bd077d3e4e7c98728a6af0d1c6fa535589e213ec6505353844a0c129a8c59f0cf2192a9a5c5370d6a1d1a6e5cdcb0e514d2627d934581f24a529a0c883110a1f443d6934106054d0e27d92958d424a52946c36125194d0635584c8a4373bf490d86eea4cf1b5c30f9266a6771ff418a5339895a056c29b533789e228da99ac6170de13f9e7f384c8a667198c3ad532f836e06ec1a0532d867a06fc0af5329863e04c2990c7170b3a198c98ed1cb0b854c6e17691daa6330ef407891cf18214c5e7f289d2a62b157423784cd094e12946084d818e423602986c46f09214c2e3748612a60f02846085305a5da0c041768b04a6071b6465e52ff998e326627a8c98a5f7493c37952f7a4361bd297acc1108de115a977c0ab06f5325e2b38c96a5d70d346fa52e589d61332869c36121a54b8e4f789c50ace267291dd23b0bb14a9605592a4a5c304f46ab52df89f6361c37a52dd8056488a96dc0f306014b6624a880ea5a70bb418152b3891a02b2011c02325654b46367874f0e8d4b3699b86f2a59713d462e4d498cc63522964c0f31c2d4b1637083610e994b0e0ec80aca57b03cc09e819ca573053c0cd52b3815230426c3c561116a22f442987bf1b0d4a2638b859f0dae22a494452b1892a326a957d20711714aae38d91848d231a449764213842608142e952a584fe00bc60852a3893a318261ec4fb09fa30f2950c4f109fa30b294dc4fd187d4a66904874ca52f06f4074815ea52b1bcc7f4c8b50fe6214c7f452939ffa1312948c2170bad4a3e0668490a51b1fd477e528b8e2a4162944c8b50de14a0e45a86f4a4b71d6c3ab88b523ea496c378527d8396060247ec62b11f949ce3748608a4db296407c8c88a4c31fc417f525f8cf23132929c67919e1494633c8c84983313d427f8c18a49f184445a524d81f2072c77e8e1b070d485e0619216a467198c7aa42198c4a0862913c38725d61bc26ccc4951b3145e63318bf6a2ef006c1184921924204e28b9c2df057937d63678df4a2cb355c90392e8a2c3167c33c8650a26b0d6c5d8510d840a175a879c6130c1618bc8ec49838f5a22f44c1487589da03e40e588751bfd43b624585150b19366607c86d91b3143ae92b918ea1af21643e88efca1a735f48c750978452175a833ca5b01f2323a82fc1b7015941663ad88b5196536ae38b8daaa0ab0d6c41150518e2a1d6c45a8982a09747dc182503f882a184c319503d81c60432617c4f909f613b4617503594b240be3318a50a04b377c2bf8ec8a047198c675501d8cf245e27ffc367102e4c643a64ff78cc631fa7f2c7170cc63f927f4c4c51fcf1aac1804d638e36358a7f2c59d1b553f8e38a86d51a9d3f7e97f86f49387156c4e14bcb81662f2a467c469119d3d6639d8f589bab02f46ea4d7380be35ca484c61f12113f1605c81ce823306cc08c460388f2180a1b6c46106d9037605e80dc89d31b642744e2588f63892470c66f11c100fe01f928a9f73493c82c4bbd835e2ef24bbc55312ed26562ab89949bf3079c6fc4e5b8c2e396a05bc0b700e936ce1a58db2963b02dc58e483d859220f241dc0c11075139e23184e68aeb06d42ba4833806a20ca78ec5571e393dde2aa8f769aeb15446ba4d3f88b634fa7ccc03d1f313eae2b092268ebb15643ae4e4d8cc639320cac31d032937fe2a38dfe904b02c441248118e9e20426d1c66b1b453dde0ab85389ec7055c7a4c5370d9647727a3c06100c6355a7a2c2d3074d3d0e11282989e8314242c64f3983da266a6bac1571a85354e33889d30cc2017c03186750cda278c48b8d53044a35d444d4f278c36087c3338e009e3300ac00b82309d43168c33585d29cdf492402d4921924204ea72ac4770ca61a524f3c1fb13cd3906026810c89d313c424a84e89c7f155c2674e2587f60da2624d1dd053a478a622cc491caa31126d8c7450e8209c415d422f840a08ba6a1c4a50a6d35062d680309a7f0ec42154c3586fa0dec1a391dc943317d4761498d841609e24bac0f10a66488a482d06704a23ffa47bc5f7048d23ce33685af0872195a477c21d044227f2475c1c106f5238613982b491bf488412248cf80c213640d7876b1df50cce199897509ea25ba199c4fb09e226320a0c333119e050402883fd07ee3f823c4c561033d0cce46783330282237c1ff83f707e2014c0288fb91fc61e241288fc491bf0504467805107ee0fec7ef441188221bd246ec543092e130a43ac85310ea1602208c8b50a86125c20848cfa2ee0502461c49110e3160c43848ab8456175a438c5870e8d1e5e05988ce8f13003c054809d0e0e2eac91984910c720b942c186d11355104642984c287330fec7fb433382820fec02a8ff702820fdc1fe800f07e202a404e8053226239c485c824d04a2422487b82e517560aac24885831355))) (q (ReplayFast.packedGroup 6 0x36aca20c54718fd36ae0ab834b1b361b2c8ee825f0aaa14e421393d31b561c5c354821d1a45106e011841b0cc64f3a20dc34b02ae366c365841b115550962a38ab2a3971c5c8e5441b82ae0d2c6cd86cb23ba263412f851b0d7a12ac36385550d9e1c8405581d90d2e066c29c90f3088a109c9e994251a92106c44a86150fda08846a8543f820a021c0ce543d8aaa055c1a588ab03b214e4a1dc447033550ae2a3942a98cf151c2a08c66a8730f1c5a054378e321c5c566543585da50ce1129431a0e23542a17c23d0bd150b608f812303314ace24292b2a84f08944764b2d844a2b3a550cb2d276e2a82a12c3bb05b9466637991990e99084e35f8212a5372d1c9eb8ab88e13146c18e870884270c7447c402380464a6c109541589f213b4616536da7ae2a8a6e3cb5b0eeb4f5c56742138eea0d2c338936d029e174410986c906f60cf2611c1290cfd1dd6611877491570dec19f477580464fa438187010c6219c4a13862b1b8e50541a5940f0eea1b2417c88aa8eeb1dd49ff856527f91dd6a16877515ee23162b28ace8eeb0b8c3ba8c15284a31523bac7170a8e23143c987750aca335aa16d42b1566324438b88c50f261dd4642542b8a8231aaa13cdc7282a008c9f4870319121c043189426a85300ac01784aea84f0b8c5778c0f18a2509616c84f921f94a6e3a893e89b8f33f4a12936d0046509494d8cf50e2e4fc43ad88d70c56494c6e383551d1e33c294dd42718464a6a9b6c67106964db2a12c15727c733249f18cfca3f30dec8fc4d198e2a1c5c68c4e1fa7c23924a1245d58b4217526b6c6d91ad91dd63ba86790b3e387aa13d41518e950967f18b5e998f1c6438b8cc6a7c31c5c9f054239ace1f4417f86a50d46353aa0ecc890cca2acaa0dc5610ce250660438456a81f1584338801b010e4bd29b7cc7909fe30925b4cb6909f22cc294dc5431991462e17686db062944362a385431995371e1a5833f06820be413c4ca785b20e0a617cb3909fa2caa011c023184719c49b74c1980ce01b404d80a523150e461c88c2f1832308a109c21304f1306ea06833c8723306c94d839098b715046364c1b98b631dc27b8c1a988301a401393b2872331042778ca680474fa4a0a94190eaa19c4a0d856125ea021c886941d27d64fa41a581e50dd6503ca00805100461134a118391067a08ac6e35423869604e40988419030e174436493b2a81f158433892f5283a019c0439401281d308e63184f31845508636a93a6a83f159c2b28c9aa83b0d2c36386cb095e175c0a991e2a83319c4a0c941b805e006c2d288aaa8334fa43aa94150a3a1584338834b25ea019c04380812836113424880a92831506e338856125ea021c03393e90696008c6089419a81e5034055802b221a046c19e91dd0722061c09b5415a7ca5052a0bc1bb033150569f4875527d219c42af834b020e0794269878903321b1c36585d71c5204c499f83910679504e19f834100d65032a08c06900d60d02a07c34b281a00c40a993b292d305044b4504d8afa15ec826504fa09e15fc8ad540d85f20bec018540b83c604caa04c7190e2e33726b3c8bf1acd4bd697a8454a80f1154a02c0c90921500e36c86db16915006368872105f2169c36653ff9a2e199457b53e58abe4f929feccdb0cca2b3a9fdcd150cca2bd29fcc62b0d014fde3328a72a7eb157c083851109a94e1e0839386a5b7124c35592daa07740ec3a653f3843a0bfa9b6c5d126da17629f8c66515b54fbe307860b27db11e48ec53eb8ce2239a9f4c6d10ce234ca96dd2db09a54f9e09e852ca7cb144c9e053e38ad632929f0c7150e32337a9efc06d08ea4d840564d238eae1d648fa83a906060a640378d22a7bb03cc0e28198a7b7146c38553d98dd215840ab83bf086e10cc29b898d0d2e1b1c87953d7843a4d629c1c71927054f5640d8386a77b072c9de8180a7a733d468b8567197131a62a3854118d14f461468304a6071b5498153cf9a0a199c57753cd8db2353a8ebccb3234b469445a86a923ad4f2e3519070a793012404653c781e613ac9e2d24f0de94f0e5668563157d4f0608384d4a77f2bcc3338d08a77b1eec3e091f50e521a9418053bb9e0638029dcca4f0cce27fa9d1c2252745325e2b28c9695a32b449ad8b5ca76f08946e553b58ad6159465353b384f247729d8ce4916e54ebe1768daea75b2d842a08b56a757094485f53a989fe30aa9d3c6d70db232da913c1cb244d4e96364833ca7471d5c9ccd1f527320c0a9d0d1a30ddd4e7e0798efca73b188c8d2539ba6e239324fec6630cca27f29ccc0f309a5434e78883048af315e48695397839624aa9a8c551094a0134269523f8cf24d4491f8e8ea72b320c9bd8ab6a03b2adc5558a9b155e40745535393a3ea4d62886d10d04f12cde59b854116714e46554854115551dbe3b786f0a71f0d84453538d8cc639442e0535f85a64d7a9c5c49d18c54e263a2855b02be477290ec5612439472e8e585c0a70f07940cf510d8b4e44328d6d38519be2bcc68c8cf90e32199c11284fb235946263e89188a70b150c2a38cc69a671c846995383892e370a6c6c2ed115236329c0c56b1941171e2e391a6999b150c2a38ccc995313c4654537f83964a329bec4fb16c14dee1129320a6f3031404651c58d5e1acc30444cba38a132a9a0c0f90a964d04726529389de) (q (ReplayFast.packedGroup 6 0x47d43f6939496bf171c20d940324652afe65d86630e2e31e456f8ccd0eae47d43f68f6284331b5410c441b96be2b0c7aa84f50836150438c8abf0cce4edc5a64b5f883615945af51a389fe13d49048aa696bf2b0c7aa84ff09ea106c2a0871916be157c8d19209a7ea2a728d1c66309d608943ab91f5060a41c607984d4966f150459b4f559eaa106c561802320e1427e7248a70a0e3150438c9449157e4f3c9e64f5588362b0c33185411eaa198ca234f558e32397e9e68e4914cd387e94385c2966f199c7f149bd8cc608948ed8b371c3d106e5618023083635d49e790710daa26347aa92fe931b1b544de898c885316742af8428931b2b349b18b588837106c5618b5f131a2f9438a8cbb18d22b34a218b589977198c4de498d95862d7c1a58157067e4ecc8ee8021131a32ec2b38abe9977008c9e789bd8daa3d524c6c98d04be0dcc1aa8d9b0d8e1af436a89bd0a8e322401193cf1ea9316645a88930af12f9627a84fb18b12a9e27a84fb154d2a3672f93dd25f526f611286670aaa055c36a8715069648243ab875b0d521fb446b85670b861d3429c86170cee4f7c3098cb48af326f46a4441b958641c436a87150836157c6ba8be5159a2a345348ab90cc613d42bc91a297cb494c2ce842996b6089484f84932505106e8388715158610a420d8acd15522ae433185471ad9106e38a86671976151c5f284f5083510a60ca834b0e42055c2aa8d9b067e22ac35a81bb0a72066c2238428a50708948d6c6db05da0bfc3e888bf25ca1bca838cb5f158635d49fe91a30e4a2b3c691855f044a041c929859d235a124c2694e4da0e23932929cd2316b24bfc9b151ada13e2d6a8d1cd23197650dc55c84f51a9d32eea2484f525fe2d1c38b93b690f3089417688789587468c0ca85410e32147c5788cbb235a0894561849d24a532ee57886a70b3a4e6c65d51ad8a821c6428f8af10eae4e4c96c51a38b8e06546ba8ce09e93198c8d14d238db21b6c5a34be58a822cdc2bc8be499bb2b4c24b8c6f9b1a29da5afc5c7032a2d7c9f08c6f19ba46b433187290eb21f443ca92831ec62b4a66ecc6f156e3234312937a96bf171c0118c910a8e13ec5af8af3277e511a5afcb5f1921171e0ca80230b8e342a5bdd3671b95171e0ca8cfb032a2bd47a485c705d6151c0ca8af11a32509a2e3cf49032a2bc45bd8d230b8e159466e45c78b3a06545788d230a8e346411287290eb21f443ca856516ba0bb437085c70605348e2a38d19044a1ca43e8935917052dee2a38af11a322d7c5bd82251a452d7e1a5815723ba097c2a38b5ea8ab4d6c5c154538d96366a578c6670cc62bc27a4c195191d348e2aa815705da0d2c691825f1e9151469ad82ed0dc21fc439884931b35513e0118ceaa6a706546854f638cce08949a98f6328455136987847ca50713ec2a394230eb64e0c2de9282a897030c23f54498cce511e1129422a88b1f7c3c052878f2a4a1a6a8cd510de94b5e176854325ad510e3338e489b1b1b6c6c653d988ce10aa9cdd40924a616742b18cdca4a71d5c407925288372a9c59a841b18b113062a088ec8977130425d84bd27354e5672684bf0609327e64f853aa6c3199c3318ab0a3471bbc6a8d1a31aa14b665a892538ac62d7291fcffd09911f3691f8ada832b06540118ceb032a1f3467a509f85da427a666cccd18f11f360ca87cd24a62b6a94dccc90a8631d2929c59d0e2e48fe5b38cc9194a395611282ed093a21e6373887926b136ae37382ed10f11e26043878899bf1b2c72a4c9f8aaa055c1a58437287e50323e6c1570696510c3e64ad780424f6405647cd82ae0d2c6cd86cb18821f348fc48f9a4a633f23e6c1570696366c36591dd131a097c19f83550aaa12ac36386bd032a198c05581d91b56066c29c806f084e352444d87cd1e862b7c91f8ad6883715049db419580460654a229360832b106c0ca841b11f25114a1581950ea21b3c64f86611a65327e64f87150eae47d42b28b5926b62b3264fc7150cc61d5c2b291f50b3a4a6c38a8c6b25b22d6a5afcfe5084e3dda47cc41b004623e45af81958abe06525afd3e1279e2d7c66f856319792d7e6378b5e901f0bb4373880e98df151c2a08c6e96bf16743ab93d3193e2d7c63792d985da1b9c96c48f98836008c6cd84930d7a12940ab85551a2e23e42a38c9091f31c5c3678751135e19841a5875710aa0c740f2867f11f20664275861501e613149ca544588360d2c0ab94439b361b2c8f8c33f23ba4ecc010837302ae47c41eb93d988663dda0cac1950d7a39529e7d3cf0cca198c572441b8836507c20d8ce327a7158c6605361992e3432904c2251a452cde2a38b36a03b151c9c84eafa4124d6272ac1070a26133a326c59d0c9936ae34b90f29b2715046684c5f8e423abc9d9441b8696055c6cd86cb276612942aa9361067e0d548ee825f0042124c20d80230a72109c9ec84331caa26440cc819b01e601bc9e9944318be36ac6c984f909da30aa62fc55502ae14e4a218523084e317c80e85471fc940766a4889b0f9a3d0c80e4c5f81e615540ab853909d6317aa21d3ff0cca159c5604dab8e2e364c2a38ec69b27320c91f8c7a98bf109c3318d4918be22542a38d9298bf109c6448c910ace48fc62f441b8046106c6d593cf0cca2b926d5c41b004636ac5748567157936ae20d93f50046) (ReplayFast.packedGroup 6 0x425c21c940d0d323ebc316849108ad266e337871d0ab626aa3f6c351067a4fa41ca89668a430d4403f82df0571077622384eb14c6077210cc22521a50776223802303ba13ac2ad93c083bb086422393cf0a42077457787170b3a2acc3f686d5159e4b5c53947ed94ee2b4c36d92d683bb13ac01181e703b9148610c8447279e13ac01181e703ba148464493e1279e336c2a193b716f11486275802303ce07744cd852109fa1fb461b45218b3a1c5c55f86d518d608949ce852083bb008c2ad834b02ae066c54e81dc957f1894568499b804621560f3880f89161652290cb250a4230923f6c5430fd9110e5ec84f717c508669e78447158a2bd468a8d19043235d46708d1b16fe1674290421989d6008c1a587210432110c39a873303ba161455f44438432008c2ad834b0e42266c40786cb0d6e21542218746901f008ca1e8ac8843334542ce8d19101e338410c82ed170615ac5a841dd8046156c1a5815703ba22ac365885500da47e20eec02303ba163a4cdc4eb1336008a566c3c723952afe011855b0696055c0cd8a9d888a3dda325d27705fd111e01184470c9614345314a8da6ca2e02531c023137b156c3a981ed0b21266e2ad858c90f308948eb464f84be193a42ac1570a75192e223864b10aa008c2ad831f10f2266c71481070269266e1a5920a90f3079c0114855888e008c2ad8cdf0046111c3a7864b0da621e442a464f884e193a4c6c09f06f52156011855b06961c8445581dd10a925ee31c860890f3156c26a81830b21192e223850d0045131e2ce864a8977186468844478976111c577936516f112ee39080230ab612ec3a9834b12f61adc3a382eb0d9607b422388790b3a1c5c26388b5137e22a44c692a318d5263624b92b092f712ec4de859d0e2e111c4cd897b159e125c6c68a7292f726f454e899a89830d547a244bb888e12ec53182eb279e514c260897b0a862632531ca63088e2a343318717153a2b3c2a18e5e953b198c11294232636150c5ad4a8da8a612ea531c44709760bac5598663044a1894a18498d95624d9459f44bb931a4f3c22389bf27c2266c54684bb14c6336a546cacf14c7150c6a744bba7c2089425d8d4e933726fc559822523b62d024c6d3cf088e008c2ad834b02ae0cfc8ee898d06aa097c037899b14c62a346c788b518b21f9c7a18aee951b2bdc68b8cc1044a1b6425d4a639fc6511c57b499b97d6324455982250daa2a324bec7150e2e323244ac3610705215644a819a898f26fc3794447898e111c42a48958ab61d1c225899a90f30d2c0ab943b0a75215657882eb1a32203ca2982190b3a345210cc8550432150c3ab91a723ea2b34a2a8af8901f346455a8c8b1686203c649859d28a1215664e849512f9203ea048c63156a322c5a18c6d093a21e2223c44700460d2c2ad872125a2198455f8c8915ae4f8466d8543092e2252223c0230696156c39092d10cc20bac571844710aa2afc4078543044a1c5c17588ec90ab2afc567822510aa089438b8c3916f62ca2407c4970a86167438b93830eae0f1c54e880f14c52b8e56b8ab318d6167438b8c611caa2d0256bc023088f0d2c2ad872125a21b2c0ab853b088e3b52568d43516892a861128af4931b008c2ad834b1da9148611286e11b964d6c17687d10a421ab244acdc3078e2a8242ac3c71c99131e5628d151a36131c670856b197d131e64780230ab60d2c0ab91dd04be26340ee8d9b1eee06640cd8493084e11140798d49112a215426383c70b2a314a566c6df0dc22d42564c55b26952b16561802295731ba455c4ac38e9e37e2243c4870b2d2afe3a7855b21d92ae63a785150c5e1ae247ac74f0a2a23d24dec34b02ae47c24c6c34b1882008c0ab93b323e62b5a43cc59d10f125f65ae8dab15a1106e3fc87ad2241059624581648433125c9c54195891e121c05640238432513c10c81950046106c683897d09ea32aa4bec023032a086420d8d0715c62dbc214c21d2635106e20d8219004610a46ba8d928837008c21493cf1aea106c10c897d09ea13fc9fa8c2a92fb1c5c4be85631c922d2a214c21900465104214497d8e2e2b243328e4916ad10a60118219083610a438b93cf276239242b38b4a8b8f39247f18b7288534d54965441b80464d4c10cc19508361b2c10c842919ee2b645b282250b8e157c8d645c78432106c2148ad90cce2d946398cf90e2a4edca2993848853106c21486cb1ea910a62e3821924122afa10cc41b0d9610a42af821909d635ea260cb5926ca2b3210cc41b043210a42608ac292f7359c3e882ff044a50dc84f44c185d61b2c3e680f3260636ba214c21908361b2c2e3842909f64d844be8b3f191a25ec5588715276e14fc6348157193d10a62e38219260610a490493c327c2199c9db8b7d166e2d62214c547167e4d8c55842199ec6198c20d82eb0d96366c2608429131a468c2ce86630e2e0864562849d18dd263655c8ad309ea2632214c55f0cc61c5c9d185411a4610a2260c41b0d96366c7b1859d0cc61c5c17584c1154e086466e8ab68983198c38b82250982348c5f289bca413514c20d4f6388361b2c2e38f55820e1f362af84d28837106c3e68cf49a834f2c2e14b5f8d8e129c9f747cd8b3a1c5c5af8d7508361f32666c5ab1a812d7e20d8b5f15b2089433385c719f21b5431291d68fdb198c38b82250eae)))) (q (q (ReplayFast.packedGroup 6 0x516e1128d40a8b309bc1a15457844235028edc6730ba53dde21d8f76a3370d9c36d861f2106466c6595083847a476a836d06d04a20934841506da0da095c85941d38afe074aa2ac0bb057e0262a29c7410e86066aa28c02f004e008400c834b1835513e1018d2e90f31b543338878a8930884540432986ce0bd419454478ce21762847c06b211d303639f873d03312e3e0ba81691dfd2c6e6068b8f06ce2c6aa21c1a701820c22a20c6e5047a45caa1ec47107d948468c38357242150ee2ae84d4a86f16340668590a26b152c3ad4ff58e9e142c35c4f1797e244d46604f099e1205bc0b48f169e133c240ba8ff49ebb3d747774f539ea63b8a7abc16b1ead3d867ad816b1ed13d767b5816b1eb93d4e7a9816b1ec1508e016811aa813508ca0454358442087453654238c3e189468054099a16186c68853fd8c4e342a144c28901594f7e06d8114a7bb471c69753d181b605229e6c34f03354f2e75a8276a78706fc19c8bb6a77f147c0af5259858649629dbcb9702714ec626e8500a74f00d402d4b278db61b645934e558aae39529cec55727390cae17a832aa7474bb4542539d8a1a165a9cdd2710f894e563c1878aa72719cc2e8504f86a219bc5ab504da09a413a9c5c5a10c56174a9c2c20b24c94e0e23a83b705b94dee91a8698a4ef19ac93b536f88da1a32450c8a12685469621d853c9a83469434f8d40a34b4694378536781f24d8e2a59294a6a7116c23f534b8e6a23f24c1c49509e2260c2625343862a0c640d8811490df15c40a4927110dd4c9638e866d1be9088e11192e8a60715143ad52ff80a2504c0748030a2fb119422f846d22f921463708850a5cb14ac80152dd8bca177c89d5247836e01a40669246a5b306dc0ae52d78cea0b8a965c18702bd336601b80d702d202e40a48cd900b54b0e16e802f04894ac60d984db193d3bee2348efaa547118c1da83d8a533035c0d181489597101c5654fc58afa06a47e2479b806e1e6a943c3af07ea12fc1e552838ca61a5a93bc5a30cb147e68fc881a9a8715446a14e6f9ffa37fa121c0b9048600dc73752538b52272a7e4cfc909ca443a905c5472685482689c85e1218108fe11f85e8a25344a42f2911e9af7157c6bd51f9900e47c28fbc5530a6d47ce07c8efca3e30bbc1954db98a2236e28edc2f50629475e1fb916c96b34b145ac91e6a39714446f051af842e4f128d6c71b05de1cc28d1c7f30e360bbc398875b0a7e4b6a8ccc4e5061d45ce17a8357062935661a48d58a2e319cc7c085d69ad3272c13993a4939719bc6b449858666261427689caa1db181412250978ab243b257cc08b15f123d62ac88f4898f198c263464d8cc6193279cc7531e713d3633a90968b83198c2e048e18ce2175a05ac34911c100fe05a803e92ef19b44bb499b8aaa266a798c6731e612f4638a8bd09c23068c7a644518ea638420c7c0c9031d113e2288741089d439e0d28c9e9bab100c01d805a861f37541fd91d510520034001830e9d73439c148c72305223ae49ea50e78eb61d5c40d91f527a20e1a869c2df0159427e07c92eca11f033496a4d7da3ee4bb2639c50d1c7d30f66be86f0983f30f460f84ff18e541d603f91729fc7019c03684549f8337345d7844c9f5f139489c4f6388ca14ac9074f458b4a174266cd2710ef12d0e1a781ed19b12c965928b429e87129425492229e63169c11385d29e47055407f819c97072e0c60b4ed5849a42da757c03102a6504a74fc3610edd397e0f38e558a1a1642726c1bb115537e61ad929925d1370e131829697b737041c24443888613c427e8bda9a470bbc6914bd18e361c5c5e84dad894e134a6d5c2831171364e3a590869aeb4b7413b4d679ace439c79b82872101359e6b38283051a3cc26b3cf23050a41d269dc36106b6297a691c35b0655341e2a3858099f31d2c8b8499b82aa266a67bc747264a066a66fc0f3278902de02080b699bb06fc9114ccb805634ea64fc0d50229327632482689927143426a4c2fa76a32742b38cca964b30bc27f8b248feb1fd417f4529900e22a4294832a991b445c12890de99171b846d64c6f89ca3a7a5c1cbd706ae2e0a636c35b070931a618f813698c744943a5914890a34d644288dac9663054429b4b25964a2cac27d8b3096fb1b548d78d8e96432df45904afb86b62bea62cc03700b52e1e5c38fc120c5315e10e8add85b20a5255ac21d04b92a9610e92e895372a7c27d8a9a89f32a9456e84f915692e1e12b8b869883441c12890ce972b1b548cc4b21972a0d9c5904c25a18209348474bf5863e451a5f2d0ff04a2430a5ecc19f033a07649114b6997ca2f649b741c383b2070a149c08b05252d0e5b48b4297cb315c64984f919fd2f6627e84fb18852e860f3858e970f3f048544b13970e0d9c5894b7d86c20d6c5864b5d973e15ac5d04b598ff623625abc55b25a12cde07280e70d99078e0f192c29653096c12a90a895f315845fa4af1a5d20d6c9574ae385de0bb45814ad79e0232ca568ceaf25892b2611e91e6958b2e041ab8bd4957f19bc54ec65d08ee1a62531c07f0335270e0f580ad00fe270a4cdc4ad0a6d1fb63788cb3274d148629085a30cde09cc32e806d06a2022c2b0909712ce10e415d822705ce0274065803102a6066a290c6d1133609cc2d1866f0cba196423b85210fda1afc036808b0ac2) (q (ReplayFast.packedGroup 6 0x83c771830d034202ac04f8d1f1a3a1ea408b8251049a3b9c26d84e51dd23b845da926b1dea3bbc155841311851ea61078ee3061a0b340d080ab0f52475413e87d5049a09447708ee71dd22ed45d591b1053a0dfc76f8ee506de02e403181fb13ce213c2ed86991df1519614e8bb4a61f083c12a8ee2a40b3ad413f420f813e49941018ee104ae3b9c1738ee904ae3b9c1cd838d041e3b7a667c769106917ee209852287bb13941ee439d883235da107cccf1dee02e477581a10156027c68f8d1d245649949c282471dd23b84107820d1dca17f42fd85f704ae1b347778ef91dce11ac851875f09c60fc41fd8ef3175649ac1ce82e523421242900c0610ec5473614e82e4999f333c12c82031dc146661658ef9057e3b9c8e691988383070408d48a5a70a3b920b9c0cb02e5090622d83b10859002e0d8830d00124a7c95f924300160902004c007001222928e6c5f7237f096477b51ab89ca3b6a8ccc0cf1de646ac1268ee323323bbc8df8244a333032c76f80cf1de602bc8cc51bf805e028416e51ab88b611748d3cef127063bba803c4e5200d464e779841504b63bda864c29d05c542d60b3815ca14b069c16187e8a147018c164929e8bc70b041638ee70bc63b92836c1b31b4d41861058203069219d415d5009871a3ba2803c11b1db540161cd8ee88907030c2415001a4563b827f8cee51c423b726d3cedb1dd234ee0918edf034638a476e4bcd9b4e47c22f7c5f30bdd01fe1a8807f033d2e366538e1b27e52c6e58d8bcd06ae2dda5c1cb73180e0d5c5e44b07960e2c641b38b8c960f0d841ad8b0495332c6c1b0835b160d29865c18a6114f20d9c54c4b839a7629dc1ab8a8696432c845c14fefa31e2dca7e9cb1706ce2e2a5f2c34917c92cc62aa8b309f6f1584226460588f243b4302802f05b937a60c68f64904f37a44134fa581623f4a7b2c04902193d7642383e708593c4e05e840b28c93c3e36886cf1e1e51c4278822119d93c3e36886cf0da613b427a947a9dff11e416e4c2b89e230aa75bd30f08fd34ae367831f1d01003600683d89a4f349c848824d2185349e12a825920c530d628c86b897cb0d0c0df833c83c307842c84b2996522f9257dca6b044a2d824f0c35b06c22c0a135cfef04d609447be49db81de05724e0cf0f20d9262e1b08afa926f2d145d4835717d9007600e898b126d16d62da91a6932f0d2c78380229317262c9f5801d0c3e276a4c5c96d0c5200724adc2171f25246624a84f10989240e07c9204856719c4159470fa31e47f48c3470980ce01a42af93cc856715747f1401d803a27b2109c06d00d214e200ec213014a00a400e82dc84d7095412d8f72803b0294014821323b2185438480a305661c3c03387350e72029400e809b002a01ac01382e705120ae4115826a8567262c374895b0146026c0368067004a0054035802700d2185428d86b90d02265c39a87370e72246429c82e7057208ac15989c117b207cc69389029383019c012801500d20434094819a931718544c5851b132f1ba4052806d00d61ae439a89b89317084c30a898b014a00a439c851b1059262e37480a5005201ac013806923ba1b2493290f292b7084c052802913da476455c82dc929719bc489492d8cea46aa48fd2010a592466036806b1d6d0da630a83ff06d1084e10989ec8ed73d94789816f1fe109ae04d82e71e1d084e00e80a3014a026c1448213002a009c1bd826b12320b841158f0e84d7096c12a801d0146029404d8289042601b401380690c2a09ac29e85390d8e464c2a789930d361dac8df90b50bba42b23b5c9e1132e159c4e0426b8426007405180a501360a2412a837b00da01ac034826b20024294851852b1296256c1ab892c84d7084c00e80a3014a026c1448255239a01a41bd8d2b00da019c02e826b2012401c77f8fa5200a11941ff80b109ca0b243b592a284d7473410980a306f6095400e80a501360a24036891f21923edc863852b09ca262a109c615042624c447d826a8427028c30a806b00d225441098c349e1f095412d825920c13c2e3388fe292a705bc78749439e163d7248fc3251286247c1b0895293270294036806b132527960b581ce92a301ac0348838923301ac0348349068120e61a38340829720e40a58bbc8567019c03582b3123227941318950a91b143c26a548b9b9a2ebc2295489805e00b417e54878ce217427c0c55d1f0223829d0c4ab0a6928965f38549144917069d085c0a90b0d2415091dd037e02b2a41c72728af1894a2b4a338a92151c519548183ca041c70b547f80d601b446654798b4e089c47040f585e603d418054758da251e2a33d4671d914cc69988824a8cf0fec7594c0da8ea30343678cbe981b303427d9466a8fb02f405d8e5c83fb07dc0fe82fea8f7088464052b58db64ad49ac54659192016a606c4eb01e604cca328e2918192b56110821d15a95196a329474a8f30aa411654778d520bfaa3ac6d318c151ce36886cf0c7151c636886d3044231c2183c3072545516e333945aa8df4ab47cc546d8f1e1f2aa35c4151d4d51a605e8dd4a8cf32940f3946581f228e2a31c62519594a1e0229286865f0bbc131832ea8c319bca2fc5a90cb151761108ad6a85f1b94a1752f9a5f22ad23c8c2ed0dca08f49f985e90f221fc2902c54b240922be17788aea5ef03cc97684eb25ed) (ReplayFast.packedGroup 6 0x14186800b1dd500160d68eef02963be42f280971db606cc272800501a6046400492be8017002c76f82511dce06b477780251dba025c76d800501a63ba41c68e211dca018c05c81b30491002e1288ee7035a3bbc0a58ef90bca025c76d800b017a0464779830d03923baa005c1ad1dde052c77c85e504a23b9c04b8edb09ca0014005947b1dd5052e04b8edb036606b477784e5000a034c1988e0b004a3b74016802b00c601947728ef108ee194c13f815b182100960d68eef012e3b6c0028061004a3b9c05d846918dd00960a58ef9012e3b6c03081ad1dde001400f8025022e0cc423380ad019e3bcc22e8c6e88cf052c77c80971db606ac03081ad1dde001422c847708e60c247788ef3106e0ed427283fb07b1052e0d68eef04da3b8c2f280971db6034c00f8025022e119c05780bd017604640568ef31dce0c342378eeb1dd23bc41c688810295119e1368ee3250a025c76d826d1dc615cc774830d1dd6045c2334575a3663bc22b9c1ad0ae63bba08cc1ad1dde025c76d80d3003e009408b80af017a02b4779846f02323bc22b9c46b012e3b6c03081ab01a600143b141ad812e3b6c0d6826d1dc63ba41868eeb022e09447738467871a0dea218c45f1de506b60d680971db611640d984711de602f4069800508ea3bc40328762835b00b48ec846723aa1df42b98ee3035a3b9c05d84311de602ec4274431882a3bdc9608eec835b00ac08b81ad086115ce23391d50efa09442b98ee7012610c22b9c2551dee10544278ef288cf025c76d81b3012e3b6c06981128863025c76d800501a600b400f8025022e347c68e80ad028a02bc0658ef31dbe0694089876323aa0184000877d1dba016c07780f107e210344218ef6835b524c8768ef8812f009400f8117035a02b404b8eeb04da3b8c1288ee71dd20ba61c6898c83930ba477441ad8142025c775826d1dc60944773900905cd025e0748edd00c203ac00280d300560d540d681c90662119c3d9857308b211e423b83091dde3bc4133852b177a0ed41928097086115ce0e4826d1dc603b40758d1f1a3a15cc2f794708ae71a640e444e7a3ee3042233c02d01d603b40e480e91dba06b4030800506620264012801f022e11640568d1f1a3a117c2348ef31dde033c2ff8ec323263b9a198c01f004a045c05780bd015a11cc77941c981d23b740d6835504da3b8c075800501a6007c012802b022e3be419880af017a02b4779847108de3bbc77885e50e9614ac23384d91dea072444f884126de139c04bc63b012e3b920e4c0bd1de611bc778852b01261ecc3b481490ae607240928ede88cf3aa4667857486633be430380e91dba018400281ad04da3b8c233830904ce4bc43b6802d066217942ef8eef1dee4e0ca4a8ef11de614ac69f8eec86631d2c002936f0c760cc2233c46b08ce469a303cef901d200b400f8025022e0cc4303863b0bb63be476e81ad00c20014978876d0e961a32198c0e91dba06b41aa826d1dc603ac01580971dca07ec1928331107a0a041268ccb1dc1181e230846b1de63bbc95988ac8663018400280d30fc64a9c3d99263029a11ac233851f1dde477c778409784fe3c1413c40958c02181c36640058056499400f8025022e3b8c1678ef9012a02b47188ee3058e3b941678ef90ca63bc431d82cd1dd60cc419c8edd06420b047738025012a007c7458edf012e034c016852b177a1ec43da875f04ce10c400283b51dde4fb41f8948e86633b8c1608ee7022e009404a82cd1dd6007c05682c71dca00ac13b82df06e9025677182cd1dd6045c1be82cf1df211dc77884791dde0ed400f82c71dca0b0477382cd1dd6025c04a80d3005a005c0128321281a0ce41988edd0a562ef43d887b504ce10c431d8c491dc207dc01c87128bc70b3c77c811708e6178a7aec45f017a49aa324c02f05ba4e0c77f83eb08b23bc477c94971dc6082c7728649237e105c77a8eed0af60ec47ae867aa37f080c8df8ee0a92f1164a4b9470a69f06a49a75497882e3bd4776857b076219ec423824d07ce3b8421682050c923b92a4ac4151159524e230846b08ce3bcc7778ef100da0512a32c0bd109d42d623082d1253d3ea677280630eee1fa47748bb59dd606c476d81a702463b7a0e6c77905d210547758eef1dda0b341d794651dca07ec7d480d328ca3b941748eeb0efa1d943bb87dd022e2eac5da91b106fe0a0476f9327107a069c1908edd216a0732a48c0bb00b5523e05c805a841f083c0da81a91dd63b7ca3dd0092621083e23582cb00c651eca4785e5041d523e03182cb08d602f418488370fd21ddc1fd8826a8f702f418488370fd21ddc1fd85db104d32761658c9c841f091c7714117841e045c77984031dd9083e08b8ef308be083aa38c2551ded4c3e3c6883a841f083c76f81171de602f47768dd50afe2322935d29f0ebe3752900d29f0ebe213e6ea8eec841f045c77980bd041e3b8c0d081b9036e06ec4278eda9c6f016c00283da909f3bac76e8e37059a0c3490047a988ba030418743a18742124208bc20f1dc6045c7758ee905d24a1208bd30f1dee083c77181a10156027c16681171db606f40dc8edd1dbe018405c884f1dce49aca3887c30f5151c60d08e9d0fd23bc423684691df23bbc20a83b7143149ae1bf8baa909f083c3eac2511dc51ea60ea85770afa124420c8ef4822f))) (q (ReplayFast.packedGroup 6 0x35762a98671086e115269dc4730921347e2cf86790bd12fb65f680f91459347607582fc999f1a6432b4ca79996390264ec275042931de9b88e0098df483418a4c5b8cda34ca624c6db260109263358248988b08842e148018e360bd44544759900250ba23fc45d08fd170e3ac87290f2a1f442e14be38cce089443e87f30b8751dc2e1469f8b321a7c760865897c30ba436391a4977b13d47cb46e3834a073a356c59b0dc61ab2325c2ef0c952ed62528d9e959b198c56642c18b460ba4338824912ee081402582a50581185e30b86d7256d2e6629a816297130eec8ec4a9d88ae154c608844e93431d4c4d7409390621de41ec809300b525461ab836717c124c6203877b9f8a1deca4748a581ae1e6a44fc4651c8522060cd8049033121de026804b033921ae33792ea8c47038c0af461d81c606dc0af44bb985e33fa08bc1170976188c30e8d00897712ec68548638cda48a2427c02f04ed2106110868d06091f8e27d8d5c8fab1f5412b824d20611f56816825120511da6337827306920aea3b1c87d0fe626842e147418e6e115a346cf030b89192602681368c0f122c8dd45ef9992507c67145e3852a0fbc17f45758ce6175a2b9cf011b1d119e45a87f327ad10c68e493d6873b136c18b436f84c60ca2198c361194d0c6e07f8e16861f19bc139865c85d310ec58742c1811a03248f48278852719b433a80228513443462d8c7684fb0324046420f8cea0a4a06ec45f01b907ee07192ca839b02fc1ce415b869e0e9a0a5c0c11731045e6228e5b18a5044e54e8692809f019c1a5804e810f031c15082e4809f021c757400b886a001e3368d24800b002c77180051db6001c027922b1dc24664452400b80163ba2068c31f0e0e04ca005c04f000e0b0477382cd05d23baa003c04f000e002c22f831a8017001c089804f01a2119477884691dde002c2914113800e013c0678430800f001c77180051db6013c057824724563b8412b82591dce3bdc06780cb0bfa3bcc76f8eef23560c3a003c007000a3b6c02780af04a23b9c77480cf01960e347798edf034a480403180611fe1001e0028edb009e02bc77581b102263b9c0678ef3022e3b8c1868006822f044c7738eeb009e001476d80cf1de606c405793851dca428c3af94648227095c12881131dc2080c771411384a249947714007a402013c0678ef3000a3b6c057800702264754776877d1ba902a627a84fb17c5001600281170235013e02780a90fa903760da87e88153013c12b9000809f3b9c2f78ef7009e02a477185fd048d02a60548ee91dce013c02a811705ce02b4498838d12a102a606e8ee503f60b1c77480a91de602f4773804f08b211d423c8ef11df2052c69d81b31db5052e03192f10fca0cc206ec24d08cd02a677381170bde3bdc027847101ba3b8c05484150922046496b82e31a3e093477082a71dd24b4418f40dd8bfa218a054c5ef1dee013c23884151a3a347c04bc3a105c9013e02785ef1a3e347477780a901ba052c77c82e7039a3bb41d78eed00760fc423583db106e1dfc04b40dd81523bbc02781171de6083c778827d1dca01ac1eb8b891dc60dbc0288edb02b60374166857482b706940d8815a84fb3bbc0278ef3041e3bc417382891dc60b1c13e8da701b90a26054811700a60a22107cef3041e0b9a1b7c117201a0f5a107c0a9022e01b45c48ee31dde013c1078ef9015a014476d827d25063b9213ec45d017a3ba41c68eeb176a0c34851924313cd083e22e83fb017a013c167824d1dc23ba41cd838d1dbe3bac0d391cd1dca3ea4851929d1c6d02a6777827d05ce0b9422c804f0bde0dbc77190051dbe02e40548ef3041e3be423b85731de24a740328e950aeb4024775420f849a3b8414e820f1dc902a68028edf017211640548005022e052c23785e31df23bc40d48065253e4a748038ea88ae7052c23b85751de50dbe17287450e8209fe9c2922b057509f61728459000a045c140827d0e860b9c15182ab1dca3b8403181f9049a3b8c77491b1071a3b7c0cf8eeb0172069c16492f124ca1f94830883d04fd09f61738d1f1a3a2e44774415b8ae63baa027c2e7009e0b9204bd48f012d013e2ff8ee30bb617bc3468ef304fa056c777804f1dca018c1638eed20da3d72027c055000a045c14e83d7009e0f8432491ce82b717bc2ff8ee30d1a3bcc14085db0bca117477c836f1dca0a740ad436f817a018c16381fb20123bac0da869325e218ec435427d8bde17fc77185db1dee18d413e8eef0bca3be41268ee1053a1a643498477119909f62f785db0bfe3b8c3468ef3022e3734303827d08f23be213ecef108b6019405e837f059e4024775874b036a4bc413e823d06dd181e02a860701591a362ed8ef7022e052c77c85e51dde11c40a284150c0f00a41f445ff8bb6091a2f7c25504b24004771457387263b7a233cee7239a3b821cec2c5253d0cc61728281193909fe0ae8edc84db11741f988768493168c2eb414b82963b9c77b88f70fa906b606684730739052e77b84731a3e3474067814b035a073608c8ee90393033c5d58b910cea0b920d6c5f71dc60fc4776803b1dd246c476f80b9291e07340adc24d1dc1052e2398698823315642484097a00a3b7a012c1a91d39002e20a8ef7003a015408b92b28013033c96a4005835a3bbc234800504da3b8a002c0971db6) (q (ReplayFast.packedGroup 6 0x144173831f0a36029c55c814113ae08f47d984dd215905060298013004242c412682552102419488b40a780aa01444e284ed1f91007e18884b11272029c04e8051003e004c47189e90a36043409981f30aee050449480f911fd24a62588013003e043404e82e700a6008411e826b0c62095c1188f6e8283004c00f810d013a0b9c0a08053125208f47b949299252014c028823d1f6642c406a80370a0a21743b387a10efa045449fc08f00b524a602a805300a208f47d990ad09ba42c2491d2490355238e4eb892311c62ae44f448e38962014400f80132372238a491c51b13d1238e086813286670c7c0614311a2f2030e061895f1346238c18889c512de2ef445a87f300a20ccc09880f31dfa248a199c1c5138a25bc5de88bf0fb60ccc029838705a6248c98d8217170d0c464b480a7013a014428883110272041c0f948e391c601444b4851702720c440e280f312be24a494689a491c725a428b805511c6136c7d748e380aa01447e884d91fad030e4b483f112be014449f80f301f626144e28547026e04c427581c5134645d437992cd117a22fc3df87db0b020e1422f80c3036a0b0c02d877711c61fa24d1c9ef13d126160798517062124fe258896913de24fc4c2920b138a0144a19498592be27bc4b4893f09620fc4028801f134604e409b90f3038a37a40b381e7138a26142a38e7f1e7a3ae44195433a86604e249fc4eb127e4a542a38517138924fe4d18517138a37fc42c87d11dfa24faa19c1e721e550c6a18908a93df27bc4b44e0d8dd219fa4f7d4330c5e257c053837b00a624e44f789d706c23832a19c96910224b8aa18c5e521253d062ab8f40a7fb155c2c6531990c61b1c6d04fdda6323f72531c1e914c54f7e13a91dca797129432251d78d9a0cec9e551758db21b6c4944e259c4a475c8ba53dba0ee1c1c8404f898ce215747c453bb842e511a9d3c5a70406174a55dcaa7157613c45554f1b9e3605bc0b58f6c9e3700140b48f1aa0bf01a482f53a1a74218943148c46a7434ff4629538995ee0b6460a538189e232d29b8c34906794dbe16c8af4a69f4634269533586ce2e4a98cc4e509b64552268d01d09a14bce060934ea5bb12b42558030a5ab19d43034fc3a1f213747e152cb8c622c2295fce410bad4a9e187847713954a66025823097af1c5438d8bd6a50b464467d8cbf09da323a941cceb24d732b42b38d0c9f2719bc2d882710cb1219e1a4827310cd28b62a580f91f2523e647c8cf490bf018442f49db89b606aa19bc1bf066e276a511c09f0156124209fc13f145a288a2e2c59b04421712921d38119dd30c62b2856318613c0678086ee93bf1b4c4ef5229868e0cf254fc4fd09f62a7a8a5d14b25ba430a90bc461242d484e2358cd4a41f033c2484d9f9b3e346a31fcfeb0c7e4a8a906c27324ed3f6e26c84db1fb5481e35f86c90c154806045867525e947ee11091d30c364eea8fcc43b000d47a65c486128b8b186c2e251df90061b1c47051ab827a46aa8e7c511287531be63783849ffb3ff490f4f2d9e5a51028e6c32b1fe651028e4cefd240e0caa8dfc6db24f1403e351900e973b262c5ce51b38dae187c37851b18c5a49028d5d1f90709469e2cf942ea34b0c7c09a519986ae0bd418087f10fa21fcc3fe88bf10364bca8cac3b71b9a2864a305193805a006c0864ba997520c12879c013003e43ca8c2c9bf24f105ee0a180f902f545e6376831e940b281407c8afc9753288c07c8ba8827f28b409f50f3821a04da516d0f3145a0d9c503510d816601da195c357065543ce1ad8357142d43b61778ef784423bda513c54b01f24612512ca250a96151c5134d7d9922151c67e417b9afa05ea5fdd17917f5425e5d380f91441420e5d291f3143d41d668b86631a1941b65b8866316f1418660290558cc6303a827c2cd0592428281fc21720a940c60b48c6c9707294463f93451a152c1e5838b82a05b1afc35b86c50d964812814c0eb038133966178ce4a03b0404084803093cb068c4f24e37819a38da68fc6dd1a3d3b8e62d8ee299b3068c66c4931807624c21eec46907b9403621b93a09b8719946e150098c4a5172803c06328a94016230944aa0030d3c83a41dd8b660772223c5b3088d35e62a58d789fe3094474c4feb88c6483a74ac5571d29375e3a88dd690d71c744354fbf8aba52326e8c0671ba13eee38e904e9f5302c49d34f9788ee4a0a77dc4d91df53d760b492989b0b1d3c84b461d8aa236120c1c1830c392c263358b088a531c6c2944c938aae324a5bdc71516f53be681f86389d5f0d2c7574ef78cc650c277ac6e921e521d62a5887488a314342284e5f8ab6397a779c66528653bc62a7938882cb15640b24eef8ac250fa776c577203935d62a59348987314cc98c4c27984e30e42b38c3299bb013490949e5816627920d5c1ab27bd01fe19c809f19ba35d4071807e87170e2c1ca87469dd7194c8f04ee99fd63eec7df4ee7a32a44da772c5590ce2122c2264ee39dba008a770c7fb06293b7e11e85ea9dbb19d46994edb8dca420a761c2451d56169c2e94ec18c5e23ea754c50f1bc13a5628584ce9af714346bd4e8b8ab647ea743c5a111c1375e3748dd69cb719d46c04e438b3650ba71bc4731d0d388631793da9bab08242e68d2e82f703e42a5817a9b4f4cd445a91a31165367e68886791a29) (ReplayFast.packedGroup 6 0x369c44b862527872dc49dcd0eb275f14449d2c0f32875369e3128da6a7234e44525854519914e4627a854914714e1e2a085491486285404e938181e643aa9b9cceb09ea32b29b0c89709163d4e7a993eb248d3d4e7a992cda59a28d42a48c74a59b151c2a58a4a9ea7457c7a992cca6bb187c9c08c84a6ab4d7459d534998fe13c465652cda59a353c36d934916ce35d450a52cd8e2e2de49668c88a40f187c5ba4937974e24dc1ad8b129fdb04ec07081389edf0bb45854f538dda2e0c2ddc5bb0cc64c6c5bc4dc1a3e62d9a679d1e5195306fc1bd4c978d961afc69b920698f314442664c65992e46325c7d2e926b22c12199c59f06652c6e63284fb19512a6654c8b1a92a73d4c5c789531fd92ab69aa937293fb27f49b38aac96df31e41154b65990e13ec6794b3d96c613ec59e4b3f96ca151c59f4b399ede2ce42a48a0a94e32dbc536866314e12dbe332866716dd27f64fe93b8955b4d84556866518f928ce5198dc118e14d3e3128d08a693189459d4897a69e225a25bc4b721d530262a38d4e952730243328a929c6332146788e3126922952588c6ed16214d3e31486150dda4d3c58853778cea277a9afcd0516e22b945e28daf18094d3e2d09486a67710341ff9136a5c71b543a652dd804633d45fe8b6715b636bc5e052cd8db639249d7871701f22962959cc510cca2a8a763c54b1d8d49be3f887fd23cd3dbe2a5937682b33dbc0ac853ca4c313dc27e8c5c9b5f098c3874b3385da1b6c8c79367263636bc45f8a51042e03cc59944b7896e36328fed1fd06dd3bb6095812d07492b1e77693910a862b1a924c08308a5491e30f8cb5190a366452a5243809601340cf520b8ce2482a5d1c55f0c2a19c47c4944702062e8a8f6c55b0ea647b2868c67313553d1638a87171a2d38c6642854719e1343e687866515d9225e314861f18990e261c488969a7738c469d4c79802e482c5d1c6151e8a1b4400e85d10d8e1b0435d90d089a314442684b9f973e13d45d14c6598f213d463240a981522fbc2788be689a318547a2801d0ba21b1c2d384d0a41718542ec51e9803a18547a28f890ba2169c7b34e37814202ac0f94dab9c6e04ca2b9cd8f117e1f6c45a880706b615cc6d5931e9d8f03e476351bf8a9e1d1a8bcc62522f146e61a79386a31b490c66251798c3e340a8bac8ef0a922b528b4c5350e7a1b328afd15f0c4a4dca8afc62526a9456616882c5220943ce3128ae8943b157426685ad8aba129c7b384d48b5716b436385ab1ece133a50dca1b0ad62872869c2b525320ae2868ccdd09a5423e2388b889b33152c6cc5065a5d2386c98f505f81e6385c9e74d098e2a1c5c6844da798fe37046d38cea9b8328cc2a58a469b4f1bb427d8b829ad30d246b44b11a7422cbc58888b50fe6311c615c2ed04420bfa430cdc110c130766158c1c8b2f15642cb4c29984e15942b58c28973b0d445c2c08b0ac2066a599c7db1fad22763a9889c9657311c5cd900918a926962b089a496231bc465986db1665275e4eb8c4693171a3c056495193162c444c589511709262e5ce835713162cca43dc59b0dae369a0bec17d0a591e4e43d87930c9928265048549165540860a78e7e90cb3cfc01a80b110c940769ac8efd042e03cc7eb4ff5a5b636327ebce1726be007a5ecc35101162f624d1c351134508de11b82b49fa352245c44fc98d8e1b2c8f44fb3837e505a7d7c6d926013e3e78185c48027004c9a74f738026417a7b7c01325b9134600984d099bb004c66e4f678026407271bc0131c6d33360098ccc809f004c0274f4f802649ba004c01300113c5600994849b13004c6c44eaf8026423a60dc013183539fe00990d29c7f004c9234e1180263aba0f1c01303c5277600989dc832b004c0ca49c38026270a6f4c013256536d6009940c977b004ca094991802626421ebc01307ad0986009826083d7004c0f540ad802602b2018c01300612ede009918c93df3e3c2728f4e93d3198c62849d78cce2a8a2a6ce5b18b607720b6cbb70a7105261c1825f05a6259a06dc2f506560d5c78a8e11070a036c0b6814904ca15324e7c67525d52716110859b05da4dd493049a586a2022c57c819d084e4f9a4d1c67501160aea4cec9bf260126168b4852b204125fe13993a5061d25be4e784d292d31c5462a495f9b423ddc363855308760ba49e185388883004c22049398aa621ca494c66f0e8d0ce600980671eca463440141618672058247fc3af0795238e17680f324f11f5624a8ec68c2f0bbc30b4423a27243042f291488027004c4b44333892a2002188c45d19a9075e07c90d68027004c97141d18cde1962047c1d7011e0742009c01301871d4c0f88164813b15446da4055849a3eca029cff50a161af471f4051a2be43442f091588043179483e401392d2004c4bf80210186014402940219ece0082029c0550a221082028c631063d008604e82e700a20084061895f00a60c7c47a89c50faa072c47f414185da46fa053c59b10810146061812900a204bca1d4051802625fa010c01327ea25fa00fc3510621004e00f801303ce4b8a009c0a705a624e4061895f00a60144009802102820ccc317863101a208c407989d705da3bf43ea86e5047a1fc41c0933a8623022c33a82bc828301540a0842309164b8a0a0c0c30a360c7a053c99d1272030c04e805500a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d43f987170cc616e42e04a938e2e1b6c3318f4922ea3122514c6db0de222cc3fe88b50fe64ad45148a8f86ae4eea514d3d728911f963f293a919411f9627b8c3b0ace312a199c33309a21f945144a8b856651e450e4a898a1a200a53cd3830839110e1a484428fcb1f94471c4d10aae143483881408fcb238c19984d10fca28a436d8bdd0dde22d43f98efd27c24d623f2c33311c6134436d8bdd0dde22d43f2855d15563012471c33309a2238c514c6db0de222d43f98a2b23e62faa471c33311c61bb42888de10ce2473c40182b30aba129c2d6831f25ea51e4512d23924fe2482471c6db09a21bc445a87e50db6134437888b50fe64e7c8e747e5944a1f9438b93328fcb2fdc5f48d751451110e17c826f23ba2f94311433389a20ccc53c84a303ce1b6c47184430dde22d44038a8910021f9496e86db0e2e40ac980854317e52a2636d86ef01e6495a53cc4a311c6110c53c84291511128e25187391cbd29e61a884a317d5238e36d86ed11c61e62463c4f7162120060f38e168f33156c0f38517234a38a40cc873902c91e0e36d88e28e5b19c491d44a38ab6079c083850d033238a40994333894602a436d84d10dda1bbc45a87f306661474396878327ae2a3a3c1c5610dda0d440459381033a38a4634472d89a21b6c251871717d61f8c5f88661092a4b74327c3510e59149646387988667149426886db094602a437788b30e2e0ccc5f38bef092a4fac5fc859f26e90cce29284d10db6128c05486ef117a1efc45a871727d64e045f587e30c9e1994549802315160ccc53c464f9f56385c23d81c51a0d1496251852509a21b6c05486ef116a224c43e8be717de2fdc5fd84950b3a492c40082171716193c2234525894602a4292472d8116481a292c4d10db61c5c2928be920c21f8a292c6db0dde22d444987f30e2e198c87487e30a49128e25193f517b9128e25181071f02085c98d44a389a230141d9c55f1555037e36d87172601004636d86f1116a1fcc77e92b500860bb444987170cc616746db938d0436037c89a8c49115203d42a283b30e5a0044251878309ee0f2a06fc0430de222d444987170b3a36dc9c6821b115203641d980df111947a626893bb27ae47a29a7c7171fbe4d3c2ce86630442387a9f0c21701e63e02501d3d714054f0e4e38d4d12014eee36d93590ede092c8c553b985b22b029c3d3d715654dce70b9361a622007a9aec4190c71040e08581031b1143d612890f4a5ff15247ef4a6b89a229c43ad934f28b629aa96fc54715f54b763328a969b5f2f546d78af68fcb2a5c60a836f17251cbe331918f11661c5c36d82ed096a353a293d35b098d14965f4935b1511131e0238db70b3a1c5c77e821b1b1a0ecc06c872f0e5a1f9425185250a4e131c6a4832b05964c9a874c66321d1299659d945b14c90c2e24a86db061543a67a4859d1feb085c327430b8b3e4a241ea85eb061613a22dccc490a7e16e211fc59f0cfa08fa5d8cac121d22ec22dcd31b0b723fd2923c3eb07721332565c0b1159515362b0854c92731c7c49c4a63869a298a0e9c0c103a53a2e3a98e8a82c306fc0b0497f869225fa806c5532019486e2d29486a05b0cd48165217894e48ba903c54725bd0e7636f839c96f7198c5bd47e38a8e1f8a61ac74f1869468e16292169e2b019c78a4acb80822b2a437c1af10dd2ed62a98bb4a14b02fc852414b8352052a0e9c1a903a52a6ea0892fe93a31c6c4e844f9953613e260dd4111835299ea2d859d14ce297c36c91a28c9f268c3278af8a3d30d5c5414ef385da3bca555c6f5116a1fcc38b859d1fe92a7e36d921a95372a6c54f84ff15553f2635e8fc8a2bf13449804d87a59a457c8c88d86896b16749c684b50e61457e01192cc9fdb2d9c2a38b409c9331fc89a8a509b0f4b742a38beb168232245598daf174d33be641854719dd29062a08549148127de4fb854514f931c659d854716c129ae4fa854914d530266338c709667299489a89f4912f18945e245c7980a2ccc63f44d189a24f9c268889727d6481a268d1e909a2491c44b8e490b8e1c5c60486610e4e4f3c31293f506a2022c63f915f231e361c24a946298131b6c9fa8e4922be30247f652fd8e6a1ce415a524789a2215444b51e989a2225c9fa889727d618549ae93bb263544864f18db713a53fb63128c7e9ea704e47f681c09c93189467545c78c4a34122ddc5171c91134630a85c70b76225c26885090849171e923889727d6171a724c75325f9171e2e393e705da1c9c3928625282d171e9f3862518fe294407c91f30ff21eb448c8cac8b77171c2dd8a0b1ea536e68908a389b4f2d9c27d8b408b8f225c96693872772171a2ddc8971b4e504c9b988970b764f9c72490eb27c203cc6dc4b6f81e60272505c67123d116d650584f1141913462da8615290e169ca23867109a24d842ae8b6ea72350749f8866501f213ec8758a72a6cb07c409d534f96c2152450945b5a86613449a793cf112e122c2ae85b50b8e4dcc9b2938789d637849c85365a6ca4e1c56d5373a6e64f0a2e3cb67281a4e1a2dac9bf28961ca43e885c705da4d6496d85b4a8972d9ca20cb81287f159c5a745c7a6e6171aa19c8970916369aa0bcc7f120629429f3c62516e1134644b848b112e4f9c33984d11ea73d4c44b53e7a7ce504e3129372a81b2d9c27a8b4ea7cf) (q (ReplayFast.packedGroup 6 0x41c0118f81013a085c197854125d22c0a197d2e91601088e15988b50fe651e42638f6701e616944708217060903f61d98727002213441ae80fd0c8631c453292df1a8103f61ae83b30e4e004438b84d10dea22d44598a6b0046088c07e8c7114ca167496f8e1e81fb059c07e888684471c9c28f8541275a2bec6a840fd8962201c3f98a6714da2c14982832f0446098c06b88b901fa0d64292488794ce2c621aec3b30e4e0044268835d0c86515c638464389d6190c4438a110a8a37845aa488789fe15042a48643141e472c5044643a7ea460a1aec727269e231c32186f5117e1f6c45a87f30e4e041c4438fd706ba085c9d68db3171d231e37a88b511261c9c59c8c710b3a3fd470f48878db2041c7eb8b4b042e3502321c6f5116a224c3938b17163215242ce8e1f1fea281a1d9c8870c86004438b84d11b4e3f7c46383b316cd231e00893f687670ecc4638b351aea2832463c3b31682366450a43b38ce22d041d98b4e910f0044321871709a2221c275918315164faca1093f72601221e26880110e2e190c7ef93f709a20acc2ae9479098e03cc08081091b1246bc47044c7898e45c23bac21725f5190e008871709a21dd43218b610cc6500c980464389ea190c3318b4a900303cc92d477580221c5c268906d1fbd1c3e9be8b3a8c871c5c4ce44f7937e1bc2008c64300221b6c26882ed09ee4ad493c821701e63e04936464f93fe03e455844f7802213dc32786430db6134438786f1116a22cc3f987fd23d21b6c26882ed24f203cc95a82170ce2156c0f38997069606643c481530e5f36242eb470f952a1b6c26884670de1193e327801109ee1b6c26886f1116a1fcc45987fd23d24f5c54a464f802213dc32186db09a21bc4176927901e622d43f99359042e008c9eb8ad913fe35d47c08ab08c9b01ac03391c289ef13dc00886db09a20bb4321864d24da49e2326c2ed0db6134454584eb24f24f8498d46438022190c68245c78db6171a321c6db09a2171e37885c1916a16e63f98c2a8a4f1a9c26444f78db6134427b86f1116a22fc3f987db203913de0088c0e89af3e04a3c84c78452004a259d21f01e626921aec6f1116a224c43e859d1fea492a199c59f0cf250ba18bc0350f2d086e6048c670a863312023ccc50a8a291a008c04709d6004436d84d10de222d43f982ed256a3bf410b821b23be0c5c07a91f309fa28c218bc6db0de222cc27591df0ce222ec3cf871727d6175c2cc87310966318464284d71dbd086e36d833309a21bc445a87f31dfa03cc95a8217008e13ac00888bf0fb61c5c37691df203a086c3cc80f5097a13f49599300843713ac8ef93d7157503d663084f71841011e023801106ba03d436d833309a21bc445a87f304360c5c9b393d714010c5e26886db0de222d43f993868617145c9f58ee5091629e210dc6db0de222d43f98efd256a085c38b831726ce086c185849f8b4215d2185c6db0de222cc42d88bb0f3e28e4518830b14a9086e33886ed0a2e0c7c10d43178db61bc445987fd116a1fcc24f8c90808f0d740f380f50666134402383170a861b6c37888b50fe622fc3ed901d0eea1b6c37888b50fe63bf407988bf0fb6407445987fd205636bc24fc36127750c5e36d84d10de222d43f98efd01e622fc3ed901d0e2e353c18b866520562b04567856b27fd011e376835d0db60ccc26886f1116a1fcc77e80f3117e1f6c80e81e70ab203d429386db0de222d43f993d7008d0d761ae80f500221b6c19984d1093e361c38b8d4f0cca4e44500449fa56a1b6c37888b50fe63bf410b88b30ffa1bb418f93bb06ae425c39687211dfa03cc36d82ed0da24fac7188575047a1b1c35d831911be043c5c3931102610ece24a864e86bb03d436d833309a21bc445f87db116a1fcc80e80231b0e0c5e36d84d10de222d440387171a9e1994a0e8bb1150a125438786431b19086e2eb91310b3212e46c64047808e29ea0bbc50d0aae128c338880328762a2c6f0831f094e289497a40f580221b6c26886f1116a1fcc95a93e11df9011e36d86f1116a1fcc45987fd151d00462688317008e1b6c37888b50fe61bb40088efd155a03cc06d879901ea47cc99b40f58db61bc445a87171fee392206dd2611839011e18b8333076616e42bb84d10dda011c06d87271705036e38b84d10aee011c1769416808f1b6c37888b50fe63bf495a8043117e1f6c44988070e2e198c2ce85c11b6e011c779821b0e5e353c6c680f50a8a05dc263849f01b62724389835d0fc220fc993864d27b235222dcc167062e0ccc26880470b72171c9e745b987661b6c19984d10de222d43f98efd01e6059c02381e7062e22fc3ed87171a9e407463f854326be40ac668452786960664250ce2926510ece1d983170db61c5c2508a331a9e171c4fe44a18db648ca1d9c3330db6134437888bf0fb622d43f9901d004628a2023c6db1e92170402386f1116a224c6db859d0cc6201c3f987171dfa086c6a78d8d0e5e149c24f84a1110d0c5e18b83b30db6134437888b50fe63bf40798cad239e231a1d9c4d100220c5e471831686bf041c400431789a21c5c1af93cf07660c5c1d9835f00464d7a1d9c35f09a22a4c26883b286bf134419985b90db61bc445f87db116a1fcc38b92b5203a0c5c811902f04ae489a18bcceb25fe2942088c35f02220c5a2dcc6db0de2) (ReplayFast.packedGroup 6 0x32cc45a87f311661b545398d870b6e1b4c4d08a8491df27d447792b49ddf09cc5f44ee785de3dba64ec2f919390e763fe839c9dc322d445f8edf8fe6201c3ed80fc8b6f16dc9764ed58a1a37822dbd2e901e616dc8d6849318e539266ac92190169391e07c83050b7e3f9a56fd45b15bd2a365468af69c87496c34e86a524f127e6a2d89f89c03186c7214c9d8b62327211fc6e5047d028e00b80a297bb1b4c5ee4a958b5e2a525ecc4a71005218638a886095d715845ec417d8a8a05f219cc04906710a4697391d682b31c9c14840a3814605620b0c71f22d101fe03f81609507031c78a48798c6621e2387c70f1fbd185e27e86a088832a0c30b8aea810b19bc05a87692002019c0428e0113ba4a9c364844102a63692718c6db168928263698a089c0309cc4bf88391ad211dc8104be58cde09cc4e58be51316044a504c71d0cde28225b2c62515c92abe78191b690f3091c693476394da466c54045c9844217247008b65196622d443c8763097e2aba27cc6ed10f213e20adc1e502b5389612389c095a74a2c569875a9c3f52241de4e0d869e2c4a663c21d20ed326638c87171932331a569c71915a532f638a87171979040e36381030f99157e2af91b89b672cdc95f44119682369c2088b5a9b5f2acc3f18ada9b5b2acc46e8ace8d4303e43508fe90ddd363607c923f23e5361e55991f31401254678b895107aa2a6209dc13b026e06e408d4d6d8876218c6678473089935463a3819f1a93079c3aa4acd8ea62b326a0d3f716f1348e27e88dc9a0f185475084d09a0b3b548434ce584aa42c2107cbab0a66083a669d42515b533166f4845698d32a3c5e18aa709f631fa633d36f1825312e21a80ac8f271e4c9254c43876a391c7f546d79fbe1b5c98049ff84be109c466462d8c5a27fa61dc21f263930c607984c7813a131a520c61516121342023ca41008d30be2b0920097872f0c6754c299a2a198c6854c279e123d840024c1d9e6e09447954c09a1c2094488c484f8882213c01840f5a54203d2554c27d08991496292854b0a86290a4fcc9f90a9615145544bad97d613c45f84b9f8cce29ca553cbc30cce2a9a59ecbc50cce2a12195c32b17c2461a4fdcb9f09e213ec5d646d78dae1b6c59e49f993f2150c4fd4bbf8a8e2efa600cbc10a8e2e9a5fdd42b25352bfe54b86671809278657f89e11fa52f8612f813d17c12fe646d8e8e97ef0d6c1b08b0a97df19dc98c4be9867a0dec5f3c33d037e4772547ca8f15e92d7e26786bd16bd2f762ae88729787199c56d4ab19786101c5584bc3a29a0ff48a84bb18b5239ac32e4b8b9c6e4a3a5a3d30d08a92cd608d813095772aec8214b27992249446444b178bbe17748634b138e3e3fea387cc490e1d2c062d7884f909e2a5257fcbc318020d5c5b54afb8dc21d3477088d887c30edc1f08cce95b32c4c1ad836115f921ce38e8872959b1c7c8df4abb87ee4112558c3f722a92aae9958cd2952b10e45874a938e6e0e7c9e64a8f8cce342a25dcc2f097633942b18cc294f319b40894a7188722332535c66d18321102533c6db0fc529967ea9123061a42fa523c24d21b527f6523840f13f9250e4a183f71e120014532816b1eb529967b483f71ed5291e4fe8407081645b2519c471092127f64fe8403081245fa514d095049a433a512c5231cea368a507d38511ee49da3bac77518a128363a88e0c9413155c4d5465f8a464fb432f45e19412177c2f0913c941342ec2ee90c4940f42ec1fd90be8227044c32c49ff8a4617d46d149fda2de10348b549c9939209341289080939342c412b906a8f5313943d443bba87a0eeca4a45b58b6a411a4d2d0631e4a0a1c850499d9ea60e924cbc471241d0eee2fc83ba930730a46138c311885238e01b80350009231e05c81d486d30da471245738ae61034201913290034cec400439987323b9a443c67113bd20068a183fb227517be2f793e28f3318ac47d4775a4be31522f7d41f27a617ba351c4951981190e036844e8b6b100c8214573a2861024897452598d6151451a44c79f020acc2ae86711b5a4bd4025801328f2023405080c9182247aa1d9c59f0cf213642f3435d83d6220207ecd2320624bb2008c01101fa2de2111c67916e905de27e936681fb05dc00883b306ba05dc11180fd002213442638b41137e2d3c26886f1116a1fcc2a180fd03ce088c00884f1163e19c45c08a73127a2d6c2b98b0b0696055c8158eef01e603fc6c492910609131e0f3853f0116385c1a8819b01e603fc0828f071b1226fc37888b50fe62d042a184c7168e4bb40ab8afe898f13c43ba857486bb00440bb835d076728545a08d99169d0d7607e8177002226fc0f3871709a24c049fb8e1701e62d045c08983169d05de11180fd0dda05da197cb450a96285a111c01116e2520c268801104461c5c197835d0cc6284c59d935526890d7698083b31fbd0cbe268801101fa088c38b81e7065e2d2c59d9355252a35b40798e1714e10cbe38b866326020d7419743b38db21a8c2da890316690d7637688010f310cbe36c8b27159a2cd2111c01109a203f4286871720da4e9492d40fd8766004407e86431fd903f61d9801101fa3fb426880110dea22d43f9853f04460cbc1ac821706ba28449e2854501e602745aa435d8a9215045078b6f27890d661598f8111c204040848d88865f))) (q (ReplayFast.packedGroup 6 0x1ea0a8c439006102a6045866d0ac2007c5d5845680f705c42b0804f02ce1bb42d9831f02a20a041a8808b015212c408393f5033a38a431c8fd91e7e3e3473380d5119601ea054c17102a2013c18b83e101521bc218bc17102a2022c376804f063e00442d9836912ee0c5a1b4c08b050218e41b983f11f4a3cf218bc04f0dda1bd445a87f302e205440458281063e3cfc7d28c2b287210420a8c6ed009e0c7c0b885b3045a054418b93f50c72088484841518b6608b402786ed063e00440b886f5116a1fcc53d815127ea18e4741909115aa1d6c2a08bb51659054602786f5116a1fcc53d801102e20da448d8f7702a20e2a1b4c6f5116a1fcc53d836907110f8636d8da6815322fc3ed88b50fe602a480e8da68717353c828871b28b62a1a0a8c04f02e200447bb891b0e4e1c940a8881315b21f8c4f043898dea22d4a2d8ad286fb04bc0968e1686d3516c56341c3891a4872027c625009d0556336843508e63eda038c37d0749013e0b8804f290205c40f280708103003c8f6407180e21d4c0278e5f02e101c60b8834f009e042c384808100e207744ef84a71ea9054e1f183e08217042c3c4407180e205c41a78155009e16cc0a980ab16021bb49fa8b2b1446476431c836880e3013c0b8834f0dda16cc038815527ea1b4c7aa81530d7a1b0c36386cb01564b1c5c4897a80e3070c45a887d009e05c43848561069e01c410b81550f12004c2699245048e3c320aac04f020e05c20a9c56107120662040c04f02e21c242b0834f020e4fd42af810503323ecc0408441071607740a98a6b02a911060b8834f0ac2013c08381991a8a04149fa838b03ba054c5358a78871705c41a78561009e041c7d9837c87133d0c91743178b8e369a027c17103ca013a0e1ccb30dea1bc436d8a68809f013c33a8171011615849e683170d821acc0e18d450716259a18bc171009e022c2b093cd00d219d41a785b3038606fc6a28e2d13460df453792430462081c5f2815725e9070e0b8804f088e1bb42d991911c2e022c140837f02ce070c31c83f106e6003c18b83890cea15845c88967003e0814697438990663cf21b9c4191f550c5e4198d4a83870c5c824912703863cfa18bc12d20b645747a581c3834e0c5a027c04f088e070a0a8c95f15be299c0a841c38b664f3c0b8802317a226fca2d8dae82a3516c55b4071a496516c220404f82e2079403885b3045a19b438e81710ac21bb40a886b30b52013c1c4887882a319b40a88913132505460b8844700e219b42b081510caa2a9c27c81c302aa020466241c3a84239442e44151869e15841b9814f02a250b40e1465582e2111c0388f77118916fe4798e3b04ea00c225ac22d138105564c5887a82a337cc1b9827a80e305c40f28071088e05c42b0834f02a216c42d494210de222d4082884f01fe06640aa84b50b7d0416082878882a3054422384b5963640244fd41518caa01c42238171096a218c3478151010225da32ac44728421bc445a887d0caa2a9c2e44655888e508437888b5100e05c42b084b508760ba412f8539027a516c6ab8a84809f16c42d786c90cda1584914804f0caa1152462ca8d28b6231456d487b8cda312c32b41518cda10ec43181511316333a25ac6f5116a516c563887b233e12d20a8c5610876054429c45bfa842214ca2d8ac7096a3c048cf85bf1b5912d653e8a7f0aca2a1a223c1710dda16cc22381ed1c2e1d4c79c89bd091618e4007892d025a3a02223c1710b66111c2758e8b09162c4427e945b1565111e0b886f5116a22cc53b844717a212d253bc1710dda29da53dcc2b173d29de3a9834f0ac221cc2d9822d018618e41108e04896b2f8c2d993cf137e3b9c5428ab315de12d48cf487b8b662cf45cf887b15ed29be017917693bf277c70844f98dda13e45b44a6996d613d45a94a098cce30ea409cbef102527e68ab85e5219d16b62ae85110b5a31e20b8c6250b8e05c24fbc34904e602d43b48a9500ce02246da8c1b25de2a0a0b8cb8102e227dca2d801114e623bc5ad856b169d27de2e384f713ee28545858ee1170127de0b88b1e93eb1da472480891b69277e13a8c1a92371b5436d895e82e318940b840a38b5219b42a9891b0876403400382e904e200c4051898b1bd249220b8c1710b8e2e023aec71d0cea15643ae89ab0d6e1acc2e0464f96f2193c54f495fa8b629da0b8ccbb02e232cc45a87f318562de248dc08912ed23be21d895f12fd17061398d59254e38b44ee45258a4a15042a28a4a8a4b33242a48a4282e305c42e08cb282e314940b88b5b0b6f15945b34525887618740b88cb3116a1fcc6158b39142a2d046d386a082e332cc45a87150ea605c41a68a09234236842db85250eb516de0b88a09196622d43f985b30b6e23bc0618b1091df1fcc393861718562d022dbcc2b142905c638a8cb3116a16dc3ad87f302e216a447789df0a8a152c4fa887b1dfa516c079891a93eb32cc45a871528b62ccc5da8a6893bf285443d8a2091df1d4c2ac866d0e3a0d1c4d089df0d6a36844fc487b996622d44038d9d065219dc12f8e3a82e31c5465988b50b6e1d6c40387f313ea23bc2a5887b1dfa516c0798171102e246e53d891b13ed21ee65988b50e2a516c5378b3310f6297a4fac7530ab219b438e83471342277c3598d6d13f123be2d9945b11dd16de33686670ab2) (q (ReplayFast.packedGroup 6 0x1584368886117be32cc45d879f116a224c36a89a1187e23842cc85a10b4631343ba8c510046179c2b28567134618fc12f8650913b06547d5486181fa314c65988b5117e1f6c45987fd0fe636fc59748398e52462498044f9907203f462984d109f230842a5889c89f303f462984d109f2311c0b384c701e62182476d2af25d9218643080fd18a6390c2a28549186e3b5461f486189f2311c0b380fd18a625b441c92b309a22184263947901e621f440184eb278a085c396489d81ea1a82430c0fd18a61c9c61080f901ea4a5241cc4f9188e168c07e8c5311c2521c10b8615256a2cba342c8e1290e085c30a8ad68b83168c7a6834904e629c46da85c11ddd13e60b380fd02e2314a0b6c4f9187d03f662a8cc901fa05b45ef8519063a375c31a870c82db14640b68c2c8a6315642c8416d8ab231545618a310e9e14c407e86cf02da2e6c72d89d710c2152c2a28c211bc230da0b6c321158628c43a780fd188e31544b4856b0b2216340f08c37038a26540b68c6d1842111440d913512ee27a2298c0fd188e31543678b2f06c20d9c5ef8b9b0ea215343428c5101fa311c62a8b2f06c22f7c2988aa3044a0bb43708a31107230fc44e8451184122762ce896901f20c0c3f88731092a30b241cc0fd188e2cbc2988aa3044a275c17689690a9223b2342c0fd0a62275c62a8b2f06c22f7c1b38b9b068e1d4436789690d0a28c45ee93250ab224e46108c3f186e125ca0a8ec68a633154597836117be0bb41b38b9b0e420d1c3a886e101fa311c4b48c2b0fe214c41398c510b3a4ddc43d87311842125c61b45318d0a28c462a8b2f06c22f7c07e8c4704420d9c5cd8721068e1d444b4853113d228b49bb8c208a633154597836717360d845ef8355107204f491486c901fa311c61587f123fe21ac18784270a6230dc6a3855d18411a1662a8b2f06c22f7c07e8c470ea20d9c5cd86cf0a9903f66168c55113a1a145cd896b17be0ddc62a8b2f06ce0bd407e9125073a1fc440c8efd18da03cc0e281351c52159c8098c3f02d22b0c518496b98aa2cbc3428b9b01fa1d444948c2d189a25ac63287ff0fe63bf42b380f326ca30fa4b5cc55113b14644b546858d0a0b4c44e8bdf0e42333c553834905b22a8a553cc2d18aa159c5538c3e913b03f462a8347113a33224b5c567187d1a165978685068e30b43a880fd18aa159c61f851903e22672494c6e912511a1662a86e117be0d849c7903b0706085c33b881b0fe64db4339920d27161dd22b7c21d271d03f66168d1d189a315459786e105da25ac18e8bdf047a2b241b08c6f0ffe1dcc3fd8b8d0fe6201c46d881d15463a3c2b383830cee1a1434187750ade0b6c906889101fa2e6a68ec62b0baa23f433988d319ef168431586e924564fba667cc550e9e332661f8567185932ee11e93d705b24be263cc8530fe644d42a58e4698cb0d9c76d4c4185b23102625c4d12569310610e83ef9b860fbc5524c3b931a0b9a5fac91b18092fbe16c8ace97c7144ca1d4bb78fb61f443e980fc974308a41138030868b36d41a24b9f840e34721b5cb9f04b60daa5cfd11104aa42b2533ca67221d2da6620825b04aa42aa59cc06508c64a7a3a0c7350e812a46110821d15212cce882825121990aee39c873505c64c4c1eb82ba965b18ac8ed4b2b980a29440e58cea9637013c0084b018976013c534ca6918ca32c2575c4d120b12b7e4fe8baf1f712b666d286c9061d0da611386710aba0da47b384d695a70e2411844858492168c9f58671199e23346d180a1090a0554227804b1f9d2b1e7c791d2956f148ca1e844c95570d242d182731e9a2a546da8eee95533f448ec4aa78da2257a54fc50928752a3630d859b0bd529fe2fa8e74812f02ac04f8bab0832025a53ec45b0cf529ee3ef8d3e8517018c145400d8f4249a42728469001a07fa53bc03b00b651a405c903694d750a48e34a6998ca2aaa533c4db09b23f1a02ac055120a095c1288fac94a72acc16c8bea80ab241426e80551f6127ee989837885570aac17149cf84b6096483c49bda7722fc24c9d05307ee415a4bdce4d1e09257e338919c925318ac345491b85b22b92462c02d01163574575431ba4360c6c46248cb9e363fe478d8ecf1ebd231679880310452511a43ec6c71e9a2eda43dc71f0aa6273a43cc48b1e81218e7ab8004909f1c7433591ec9027085c12445a79026169ca434813a4363d9c7c447e3850e43923c4d2dd181d1c262b0867119ed12262b084888d83294c07c8c828cab33ec2a38c8e8c4b088499045c997fa151c5f545c788722be22afc34f03ca041227ccc2d0ace315213ec04b04f9134e2918454891b15745548f3288af262c305444780d6019c15c444184de5142208c71d12510f8604492d4871701a4035806728a60aea1b4c55d152a10e4152845480f70da4275807b009e05c4376838b020e35ec254831f02750e2e03d838b091603d41b4438b82e201ec1b484eb17410e262b0941886d3013c0b8807b06d21bb40f3831f101e0f821b4c1710716022c1a8807b009e0044336871d0dda16cc1be836907121894740887087c31bb42d986390c4a451a1c5c04f071601ec37685b307c2122c31c862517e90f860b8807b17420e2e03d804f05c61bb42d985170c72189418f822d21fe095c84843898cda158422b43179d660fdc753407b8c4a) (ReplayFast.packedGroup 6 0x40cc0b985c710be037480190b701d200d48548547015e3ea43bc92ad0655172602f836f217e117c0a585c78a8e0dbc85f80af2699151e85c836f080642fa1b7c0af01923c9401a854700b6249c1b790c5019e42a40648f250a8e3fc401a80af00b60fc453f454786de431405087770fbe151c1f889272172102486185f51432373434a83ad217a18ec232842c8a8f1de4956836f218a032479280cf2152151c7d2803f05020a148318eeb2141151e06790bd0a8e42ec07e84151651151e2a390c10eee49a426c92a28a8f033481980c91e4a171c7ba8547082603f22e3d46f0ef1151e85d84898eee00340908fb486df033481981a901923c9423680cf21520b1485c8d730ebe096c8618fa9124e2e1ca4a8d210502234a195c07700ea0a140b38e9121410a5e14080768437400c109ce291f69083e9d3926483d335c46b7874680f301e40f4821280f34b3403c828103d2008c60041e980f20a049668bfb044e07a410d8c0083d301e414092cd17f6089c7f681e918021724107832b101247d49ad428991a6332c257421b8b4607a403c8727043a2a943fb83a917f60ba412f829705b21722109c21b03d201e462085c883d32fec2a392cd00f20a0411382130dda0a2439a836f08762ec44df81e927d6482c1c886ef116a1fcc7f693d700f107a65fd854706de47e433b8213009e31c40f48cee86df084c268804f0a8e01e410793eb06de2cfc60f842886df4b345fd80790502089c1098c011afa3fb48fe8cb28513084c02792cd17f61c7c1a7820f0da212220f4d2cd17f601e414082270df20d9c10992e303d2235c144880706dd151e9668bfb00f20a041138c011afa084c03c854719e2187c65988b50fe62a922a3cd7d0a8e15e62b38c60877b1f247934213842619549668bfb0e3e1b441a787510911084e109820e851333a42a38c7c84274b345fd853f069e1c7c1098df50ca9084e03c8bfb05024b34113866d1802086c03c8263259a2fec1408227044a14fc10991650fee04f43d28578842701e411292e926b6084a10dcc890a8e33d2109cafd0a8e2c0a03cccd3259a01e41de808b12ed01e610992cd19a601e42e38289009e086a1dec5c704260ef40278654877b084c9668cd300f2171c1de8c7109a21baa37ccbbf17491bae2e38213259a334c03c83bd03ca1e0c70b45c799a6084c43d8bfa8aeb067412f92e0877f09cc1df43bd9902151c67643a186ae0522109c21319a50dce383910e844f3ddc011421397f64b3429f8213044e01fc1a88157170a4d844bd8a6f10ee36d218dc60b0c1e11e434b4227a59a0d4429f85c91802089c2a38ae719f9089e1a88ae71921083e63f854719d507a637083670e9a235c403832917c2205a0e4c6e90d7103fe0328c4280ff1b4403f80f1801e24b203fc07901e203fc395807f1c2e0d445c280e30b8e01a404586d103922e846ae8af9077a0cec9528e34839301fc70b8351170a038c2e380690392503c6c485748393007c1a8807f170a385c07180ff0e56171c03c86d102ae083c90240ff8d7615d407f807f1c2e0d445c280e30b8e01a40458ba11aba2be40e492a52445072603f8e1706a22e1407180691742486c37b8079029e22743aa40ff80f203c64b38bab1f5501fe0e4807f01fe171a03fc1c90a4223141a88561039203c4368887300f201fc3aa40f1839251fc2b086d106a221cc38e808b0ce616144b981ea80ff0d442b0808b033a0724a3f871d0da221cc2d1807f01d203c407786cd0df607a20e4c1c91f5507a637c8136839301e42b08f0b03924d84045856106a22e847918c2e8393079c03c83510da2486c57c846f001e12246a48631251e3eaa03fc07917424d8203cc1e50ac219cc03c800f25d501e6045872f165e385c1a88b8501c62e846ae8229044e07a418d8af918723eac23785cd0ac21b44339807927d60dcc03f8e7f037a04e400781c880ff385c1a88b8501c6259c5ee86eb0d9a0ceca444079a9022be41db8351170a385c0718fab08de1584045816705022e6c4b38f9717ba47b41d080af00fe09ec9c2837d07223074604805f00f245643c0898308da2ac44c981a70fd12f7639092a524492e6e16f800f07411cbe59783510ce6079470b8b8501c6157c397431b86362cbe0368af883d30d440f48e17170a038c2e3c24928fe171c5d041e983d2076c57c8f4f1f550c6e0f2831a93ff427c3f891ff2576351c4ff8d56962309bc13a81dc82932c4407992ed0fe21fcc95d881b029222e2588c56101160d4470b819d038a46aa573c35b01162b9c40d87f3100e4bb495e91f095cf31b498f81c505a62e1400f813d207d2a9e6f48faa954719bc6ac82730d92044a538c7d11855149e3d68526909f1b444274a45964201ec58349139226262a518d0db04a2444a4f4c5f71d55015602a89c893af3f6c7ee499589b20fd477d88350ece14124b6c3b1113e511403a496b80c629124b4cb7f009e2dc249cc1e9015921861168e050e5b088439647759dd203f2396c21d15cd13e6376872c82db1ba49fc40fd81fa314c3ba80f509f228c4251816c8eeb1dd430a80fd18a62c442688ea1042e4c6c597477598aa03f46298b1101fa314c65988b50fe61dd410b9359165d1dd64308bdf09f228c407e8c53196622d43f9877517361a4407981e51c2e2a94551477581fa314c33884f91462)))) (q (q (ReplayFast.packedGroup 6 0x61c81990031246523a06ec18701b902de05b8f24800704ac86090bf02f2086c0b38003022a40ca001c00302e504561f88fc5261e1f2a001c21b02ce42fc22f812b218215ec0bc83f10366136c13b87a10306045481980030ef5086e85f845f025643042bd8179043640cc08e8fb5030609de1f882768307136c0d987a110da276c2b890030a3e060a13bc0bd08be15ec9a6421ba17e04ac860857b02f20fc441d800183520304424884b00021d7c3b28fa909c6231c79282d720c64aa48544207a8d21dfc3c6867a836b1d7ca34412ba17e04ac81990b928d21dfc3c6857f08be19ea0bcc1b502f204ac8194179840e06d4057919302423ed410d88ad2176249c0bc421ba17242fc20190b9217e51a43bf878d017211fc85d852326a642f2103d0b9040e42fc108c40301f9081e01e80b90436400c10882070eee1f7c248844508e242f47b190ba840f42e401d820700b5084685c803b02ce084210dd0b90076059c0c382119e4a01d43c2875f1f52081e85c803d0806249c51990be83a70bb49378efc836b430405783910dda430485c81d3036a40ca0e9c11d1f6a101c26d8c2c836b42e42be89952176148c85e83b108ca00ec20380b900b6260c3bb851f0fbe10aa0a5c4d9029506be81e900282f31394616414b87fa30b2057c0f3096202bc85f814b218206bc0da8fb5081602f40e98107027228bc0e284db0a0221743b387a10efa06ac7d484e3209605e20e9c0af217e052c2bd90c0836b052c86080af217e102c0a590c1015e42fc0d781b5217615ec0838523217a1874619929725c906d60a590c1015e42fc1fc80fd035f052c86080af217e06bc85c841d28d21dfc3c6857b14fa42f49c185f5218a118433d41af829602bc212415d88be15ec789414b8a2202bc85f90b9080612c401d94690ef21d8447f83cb21760ec429190bc81df51a41d8906f0ef103a625d807b14d103760d59002818b0c1c7d440af818a04ac0579032818b041c25890c117b242e46f080c507e200ec06e811d206615f4a4787790efa1d843b383cf02e2141a06ec03b21823ed409c81832006136c0d587a30f561d843c783cf02e2140a062c8ad21760fd426c8c2c816f0ed42318fa90eee49a426c83d8815f12c401e90b9017202bc05b8a33124d02de05c80af0076016c3bc876111fe0f2c85d83ad115902be01d83f10826016c85d80998ef21d8447f4083881a03f203bc1251f6900f601e8f25018e42a403b903306de42fc2a380992142020c1528b868133018c0744083807a3c9406390a900ee40cc0d4836f217e15fc22f80830d921afc36580af1c26084413b8291066a400c85b80610702496201ec077206606a41b790bf0afe117c2a380af08fa212c3b281cf007a3dd403b90330132027c0b3816b06d900f61b790bf00ee40cc2bf845f0a8e02bc01e8175289a01d203bc0830142027c13080cb1e4a42a405b8f75018a1ec403b8281050a120c8509003035e084413b816f01ae21fa03bc0c50f0a027c05082611e4a00d40578076818b027c050826102963c9205bc09f01420984792803501061afc365854706de42fc04d8e131c2a039405b80c5040e33741d68231045616cc14090b917724e541e640c581962e1a05bc0cb009a2e1a04cc0830d96147c8fb809902ce0dbc85f845f0106027c077833702ba42dc19d81b5214202dc79280c7018a42a481990070afe0e043b288c6816f020c04c8167066e42dc077809f02ba0cec85081b506de42fc22f80af0296428a04cc36f217e117c05780dd1e4a074c81980cb215202dc2bd90c1043604947da809927a209ec8014099806a017c3d9878701320b54039427b819642a42a384831065086e0d781b3043502de057836f217e151c22f80dd1e4a42e4a2680b683a706a41b790bf0afe02bc0e7836f217e15fc22f8547015e2c543e540dd86de42fc22f80830a8e02bc06380c5215240cc2bf858b205242dc13d83810586074c3e1832b01ba16544ae458b86de42fc06290330afe151c0578fb50dc61f1c3af8a77217115a666c90028907020c36486bf0d96384c1408285052242821b6c62320050cae1aa8381214a09ec4aa4241883e03f2041c36f217e02847098e15010615fc2bd90332182032c854824121763fc420b8a7f07da3f248e84241848242f404f80a106de42fc2bf903304c23c9402f80cb2152117c2a3832b05020a34142906321423bac8f090c50c760b148d1836d0ad21a24426432b813e02841b790bf0afe40cc1308f2508be151c0578eb7104909061b790bf0afe40cc06590a9013e02841308f2508be151c1da8241104a1e143c0929d0fbe4a8c2b1842a84830dbc85f8547015e0a04146828520c642848f0863b085a1f7c90a4173823a3ed20a5c5470ebe3ea2074c2bf25e5020e074814b217a05cc79280c721520b1415f90c52142020c7758b8682e70dbc85f845f0a8e02bc46485471f51052e1b790bf08be151c0a58849108e1d7c41583e702e642a40638fa91e4905ce16282bf1d32151c1b790bf0c2a42e401d83b104820f3412b87928297151c1b790bf015e11f2074c36f217e117c0748f25018e0314854817320660dbc85f8547015e000642488450ebe052c000805a82e7151c1b78483217d03a61b790bf08be151c057805f01d23ed40d9858a81d3017c1b790bf08be02bc050809b0b92) (q (ReplayFast.packedGroup 6 0x1e014809100063dd485c8045000242f42328099000e0fc402d8777015e42ec66a84d9001a43047da841901c201d486190a9003a00242f040af87e2000c7ba803d082611c420a90c121864ac400e8fb500ea02b2003d0b90002384c70a80fd0812249c861847107da17d42fc90c5000e2e2416882cb216e40b48504075800242f40de92e5016d00a604880031eea42e40228001217a02bc7da8115005242ec4938074805300f423888ad07da30b40148409172e430c85b85f505a2431208ac0031eea42e40228001217a11941f8805b0eee1df49348767131e42ec20990c10afa38e2070c03d05860afc16290b72142431403588d4815f000c7ba90e7013347543be87ef0f8e02440018f75217201140d4803d00b6249c1f88471092215dc0ea837f05ae2eac85440778006071409a4049a50e42e2020c77f0f1a4d4a000c0031eea026403b903300023c940ba80410bf6000479280772066000c7ba81752172011449380ae800301dc81981a9088a42fc0248167088a42fc03b90330afe117c06080e1000211f2024c07720660304024857f039d012602490b881c342e41f883f30a4642ea03bc0e11e4a111485c809900da00f485f80bd28d21ddc132811500ee42ec23a83b70a46105c86181251f6a02b47b981a10376400c75e90b708be217c168904f06c64314329814d01bb147c6084077813201dc04c811501ba42e208ac0031eea035403b40e181c20fc4291892681c3000c7ba80e1200605bc85c8045015d038671f8099024a3ed40018f7501aa42e401e90bf01ba42ec23a8f7281bb0fcc22e81ff09ca1eac41b898e818b005c17d8da50119026621390c1217a000c7ba80370132057485f40b780063dd40dc81bd0ad240ca04cd0c108de000c7ba8037007a111479290b9080e02bc0ba816f20663dcc8014097880e03f203ac30700b5010685f8b1d217100fea34842f14f9000e001807500823ed401f811d0b1d00fe04c90bb08e2025c8ec8099217601d401f8003077237bc8c940978916000a020c099217601d4860803f1c263854062802d01ca039c0719003012e010485f80dd016e04aa06ec471082a210a020c0c5013242ec85c8e131c2a010423086032189025e07380e5005a026485d90b900ea43047098e1507e210042028096818b42e403a90c1080e031480180752182000c2bb84db13b61eac8ea878f0efa1404258803f1f523d9479240c5a172031406e90bf08be010206ec099217600f42388f72818b01d40878138813342e403a90c1000615dc1fa80c5096202647da93b1001a217204cc0c500ea12c485c90c107ea0474819803b0172026402d40c5807e031479280e101ba3ed2070c00300ea430485c83f507a21374616848b0839031603a90c121720fd47d4877724d23bea05bc7770f42276a04bd0bf218611c44214075a172031401e800301c23c9401a80b100be02dc2bb8e131c2a045485f858908e240cc0d48075217a11941d88145200601a40bc88c7030620fc133875f0f16025c184418386fe42f401f842b0a3e188c0df90b7070249548544179816200d40a2900300d206a401e8e131c2a1f1c3e287c30ebe4ab474e8097a582443416a90c3015a025c854414582d625b203ac0b700ea148a08ac075042103160708f25050203141f88fa4818b031485e8523016d031608a90bf08b6031208ac281000600fc0708f25006a02dc2bb8e130b12160c2c38413206619d40d48bcb1b0205ac8018523115a038c1dc8b9881c300f4001803f1c2638549e4867501c2418c08a90bf10e20ab412b90a8822b11ec001803d007e15649e480b7064e145c29140e1800600f401f93c90cea384c70a82b110e242fc22f80c4816f42ec05b90bf08ba031602090b8816f42e40018589206602e485d83f70076122402d40758a2e000a020c0030aee081a01fd0b9008242fc01f8f25031a40cc0c390030346000c2bb81670182073c024c1b50f8d010685c803f1e4a063481981872006068c0c8800302ce15dc7098e15007602e40e787c70ebe016c2038397218100fe85c80b1000600fc86080491f6a01040b38577163a42fc2c4903311a21b8a024c0b7007f00fc7da80492006000c2bb84071f521df43b289e5023a40ca024c213007f000c02081670aee01d43c387650dc6079c819400382f20fc400190b9009200fc0b384451e4a0104057cfa90162230201fc049000611140bc8f2500060124237803f02f20fc40578fa50502329a01fc3f11e4a3ea43bc92ad007a418c7d2803f050226948548df307ad01260628049016f04848604049816e012479240dd81c23d9205bc0b72186007406284eb02f2108485c90bd0762000c1f88acb01623e948d482810b6616f4831804d023a08bc81990a102d60a1480190a9037a051205bd0bd000605e41f88415217602dc024d0b90092059c0c689312065012602480af0646031685e90b9000605e41f88fb501ba106420a90c12176137401d80c525463c9441a883723aa1dfc0d5948f0c7e400c819851f036e07ea06ecfb5217a03748608115009a349a06ec00302f20fc420990bb030603149518f25106a2ca469391d501ba4aa20c1c00302f2104c0b9c4e5217504567da84db1f6a05e41f880af022a04ac3bb87a1035606ba095cfa91652349c9548f24822b42e401d817907e2059c5658f25031a) (ReplayFast.packedGroup 6 0x3eaa202ccf1047a2d9a200d34705790fe60188db528b10546036815087eb005c9a887cd02bd0fce1108ae487cf110401143df8b36186c50443cf985201fc9fd43cd9abe35843a3428f863a0a3a1e5c20325310ef62728fe0876b27f407e43b395be03f21d8c523115a113a1d1caaf26b50db630d8c768677088419d428f86da28341478397848e01d21c8c4ef01f90a3e147944a871714dc2f7438193962c2a1b7c34d07460a74914436d941a07ec6788a0d1a260d8e2b38cb4866b32dc5bb8c8714ae313c24a854b09de4da20fdc1f10ab207ea147c1f10ea216443a2899c844f295c07c8c86835706ac52441c781f2284a084c80101f903d630c80fc81bf0d6c58540298052037c228801080932a2c251808c805301242788c8901ea0124278897d066a198c01440f5809213c44be80f5066a31f40848028809303d40248b1b1955012600880f5009232f407a833509a22c6c6248b4a8093198c02441098cc64d2207ac10901be0cd426880f5137e122c0618ee50ce24fac8dd8bad084e01bc37888b511761ee43f9885311261e7c1138c61147232e46608cb501f235e42cf867922c2347c2f381811fce0b1c0e388ce844f13442788c911912089c642410981ea215406fd1911636037c27a810919d21c5c36c8363066a457a084c4eb23be085c06f84f518962d9a046c55d17b2131c33881091bc2023206fc363066a13441478b4901be328a147c363066a13ac26884ff185a0db48e58c99051d0db61b18b1b066a13445a580df19550d8e58d84eb06da13d465c836319590db658d84eb09a22d9c0a092b501e6085c8ef91cf0fc90d8e3328a8b15810cee10e8abc866f03cc182428f851e477a19ac011066a0cdc22880f4866f0cd40618010866b0cd429284eb1bc201e219ac4eb0a7e4f0403c432b83962852193c2d915b50c8e536804f14e90c2690d8a6e860f2a546548c1a85ab0bb442b8efc85a3166c50442c386a2104215fc59b1856088430d8f10843f186c16c821f07790ac62a582ad81f20a9611083051082149c3fc42919e2e2ac4616428f842e20e213dcf81004909e67fe8efc84271ad410940939eee024a107c8f7041d03960728e4084ef168459642678e424d5a0c7c2b3031d099615985a6845f0d441c5400b8d1e002a113c6dd0765086e7f18cc484271b0c7e442078a9636320a9c5af02a50446373811083f71d3c28c859083ab1524146828f2779072636d938f06c2085c0e441cfa5d246b410b859911c10726683876e837f3c640af41bd80f2185c63a41b98286247c196404590a6201402241b786923bba0dac48b0a1221e43a0927f0b1d06be6f093c7013906b62d182e9267e25da0d5c0f918e9065e7c587071f35063e2ae84d6831b33dc920418b9a360d6c6094187873203f20c1c34d082105e631581c882eb156472d4173a70a48ac15a415d8dba40ea0a6c5a50bad051618f927a826b050c4ff412b8bc2452a08ec24d28610456110821d15d103be3a386b7067903862a586a081af262c92940b7a90e0acc08140b38a661912057c6d10e420d1c3a9895e81331b4486840938ce21c7c368807f044e47b40084091818603f2046d2f5011a4c1c2464077a8f221f45444075847a0002024c0db01862ab2022c497096501062b08351011615d44d1403f8ab24b4201ec251220100de0a18816805313447d740258052009401b8ae5043a4ad45b84037805200941108037256a29ca01bc02528b600a6012822d16ca0c7c03d82e317ea331a012c2e318ce08b4396831f20ed001e9f88cf48007000c12d82572139000e88d82592109000685c8029218200f41f880031eea00dc01280072066000485e8e131c2a12fc07790bf082a00fc3bc8fa902563c940208b28807f000c7ba8029218212fc00090bd076200f401b83f120dd00a601e83f1004a000485e8413217e00a485c403d809200fc85f80452172001c819803d080e35dc8604049807e42fc012804523b2006c0018f75000e40cc7098e15009231647d480bb1e4a42a4225818f032e4de2024c001217a1194012804523b200b485c83b1000e40cc3bb87df0856227c28f9003036e057c0f38982807f000485e803f2171011685c8025000242f423890bf007f100ca34803f185a1ddc2b18a7a8083112c0c740258082001c8198025000242f485d83b500063dd4092803721820ff404987610091010685d804109b24302020c00720660494012cfb52176000485e80031eea00dc0208045004a4a8a022c04100063dd401b8fb501aa000485e90bb076a118c003903300ca281c1fe83ff2182430c0d690c5036607fc45187a30f5607d41f38837085a0f7c31d89150cfa382c05d80b121523c941508278808305cc7da4029a8d202f40204025906a20dc8ea877f127e327a003d0b9000242f400390bf0afe00fa003c1a9000242f40018f75217201140038029004a0fc42098091217500960038001217a000c7ba80751e4a02cc7cc80250f0101d603a90bb124e026203ac07500ee00a204cc00700063dd485c80450352000485e809181722ce43af805a80ef000401e8e131c2a22b41dc801b005a11c4225844911861ce40c58b991b02023203ac001217a42e41d880031eea400c2958f5d0f6a099c44f4029a182000c7ba8001217a42e401490031c5201da014c0d702d214ac446879d1eb9))) (q (ReplayFast.packedGroup 6 0x73602e81cc8a03017485a44f580ba510a278c05d1141139602e8e0a89c7017438844d780ba498a25fc05d0fd112ce02e92f0893b01743894493a02e0fdc80a448da2660fdc89d4489915e2f02117d1bd045d121631982950c6911fe99a8c1488fb1f4c19444758872121222fc631290e1aec340445b8a260a3a224c9290e6a4e2a220c6670b8510d68f980f925250dce1b991108853000438390d887cf2fbc5f94063860a1c9c3fb879500c50ea652092b4871303e48c2433180f63342196c0a113850a6e1f38e10853303e416a42958a360a3a146cdcd1b450a1e1a58b5684f70a14146907284ef09dc143828d1c6509de6f382851bd5099e133825104b6437a133cce5222d06fe0358991276d05f6774841d01f9042e5b88ceb195a2b9427a8428816f3b9c17f40939cde0c12032c6e11ffd018e30d893480c303cc020405f8b520ba202ec9f102fa099c02e88b5127609dc8d989d90b52017c46b881b258a0cc433b89cb122d017e4a7806304ce24ec0be921100ba22d436d86f10ffe094c8b9405d80ba085c02f806104ee099c1bf89f680c3017410b8061100e05f47a3891d0db61bc4683829a80bb024c032805f0fe609dc133837f02fa017455581710751024e032827700be1fcc290809280cb201c3f98f47016d017e032805f122e08944e9405f80ca1f9c02f806302160a6433389d280cb1f9c13b85a311c2085c032410b8fe60a5205bd3591239024e0be807b07510196133805f00c62b7448b4061900e3d1c4a780930fe6099c13d8217060a03cc17f86ab037e1f9c02f8063013a02dc0308add1221018640287e700c2019402f80630a5a1c9c2a2829911c902de2ae943b242e09dc336871d04ce0dfc02e834b045a02dc085801319e6277a085c55d0da6012c1c4810b019a21c420c8b4682ab19b421a81550cad09ee13d82ed04ee09240be807b126509ee0df826702fa024c3f9837f0dda0c04079827a837f099c04988bf0fb61fcc13b805d04e62a544fa8277069223bc133832d04e6085c18282ff01e60bac6d28d5917ce0d541c281c51c2e06fa196c249042e0c140bfc0f3031d024e403827700ba024c0bf8f47128a0cb42e08978865b01ec0be417f812620140be806100ca351c0bf832d00f626b2196c27711de201c0be829b80f60cb20bfc09304ee168c02e85c102fd024e04987e704ce017c4e984410536243a220c9d30fce099c02f829b00ca01844028d471222201c3dc827700be3d1c6bc890d1eee2392049c805100e1ee40be806100ca017c04987e704ce017c0318c56852b4d64485427782fa099c1bf801084cf05f44b0827702fa099c4df8a410de1099e4b0826705290ea69ac8932865b3d1c4a6429582fa09de02789d284cf22d43f987b91276099c9eb891684cf018402f93591dfa085c079807f1f0224046bc898083731704349417f900e3d1c3f9891d26b2085c4704093921e3d1c6bc8d47121a2394049891082fb099c4b0817f02fa245a0bfc21d05b211f44f5806100be018c14a87eb0f4e35340dc81c51af205fc497892508b639520dcc3a9103e4c8a0bfc2ed00be018c16c821d0bc505f613b844100c2019402f817f1376241c0be848d130d05f64f5847f02fe27343a78441120e09dc4dd806100ca017c4d3849d02fa071472a417f88fe271c22489eb08be11f4030806500be018c23a85450ad612cc244832d0372203424987a702fe03cc74a8980891327ac3a786cf091210442ab8970896711d4030806500be12366a388690f8235e2244c349128d117e4f5874f08fa09dc03280630912226c3e9848d08be12cc2a29316896709dc4f586cf04ce0184032806312b226b41968fe5129214fc72d445f84ee26d433989eb0e9e122444c87af11361f4c367826700c201946a389810aae360422f448d936215ac4cc4489a242278c4f5806500c645844ec84838dd218ac61a447f88fa099c13b806100ca017c23f89bb12ca072c0be849d134d11fe2b28475936a09de4f8826712c20184031847508fa35343db92bb065a09dc477894e88fb1104480447584ee19bc4f586cf0882099c030805f08ea23a44ae874f0a9e36044a08f47101a1e9c6bc8bb512ad11d613b88ef129e0184031832d101a1e9c4f5844100c2017c48089c71af226046ed893b01e6472213bc27713c5117e0308063129e0cb44b0427788be09dc7a3894e88bf09dc032806310161e946db916113b2253c4e989eb00c2018c339938b042e459222dc74f138d1126133896084ef099c4b089eb0aa6003c1a4867525a2112425684ab04ed11264f58553001e0d2433a92d1267214d421b827793d6110402e806500c624044e389e3278615243de8fe50f4a274c8b08ba104ed11064f58ac3088109de13b89d88883271c4f88567133d10be0bc8bf484cf099c0fd89ea84cf271c13389eb085e26242b389ba885f0a3c2898d530ea21b3c030805f085e21a43e087d31e8e11042b189711af234cc47844418ac6251a217c06100ca351c2b1897084cf27ac2178d530aa6099a217c7510d9e10bc4a78f4705de20248fa84411302154443593f3122d1106030805f1aa63d1c706880d12021e9c6bc442f885e018403189c71202253c4f185491ac6199443d8916885f1d44367834f1aa62c4a216c97f19522b62215c6ed00490296035806d014a3c7a206c08b168e) (q (ReplayFast.packedGroup 6 0x3a9a05ecea508123b42035c03b007237da033c31707fe08ea00ac6d10d9e4e82004c009002a01ac01380671eb23b2a004c009017a08d406386150d661cec9c288f70cb2030410d82d30da21b3c3698cbf12d2323c68a82210dce0bb424a87170b3a09743ec874884371b3c3688d0b01831cec3598009017a23dc9c286592456031c30a86d1009e030c06093cf134608ba060c009017a1b4c4df873b0d6623dc9c286590052031c06180790da2013c6848d4e817b02f406380090da2121205ec73d0e76090c9188243043602f439f80c70e660e9400485db059a2e5c22c83e51b9239c473c8e7301823352166c139082e372473c8e730f52360a121c21b0e7e031c39980bd074a002436886b30d5e1b3c06784191df2235409c40bd818e030c063838d0012086c36786d3048610542fa8417250a3a947628e97017a51a43af8324848700241c98df305020684063838d0bb6086c1f8836f048610647528ddd1d623e9405c8cd51a96118c2228eba84870fc439f8733083a3bb409382cd1bb2388c7498d6b04863642166c2cd1b9e374c1cdc0bd06210b361668d651b1638747468243861a090a166c0c108ba0e6c1668cd51c310e6e66a8e88859b02f4166845d09ea12fc41b8777104d0e4e06386d106de0edc1c9804f073639fc085439b8d661abc30986b70d6a0e6a1dbc0c70012105c1f28e7f0ad10e6e23b816182c21a821c9c6cf19f632fc2b38d1a86df1b3c3699284864b37747628ed3034e1402117c6d10da618fa10dd31103ca0e4c1cd83f10e7a1b4435b873f0e661b4c39d821b1be251d41168f1906de390469c828125b20f34419816f1b51086e0f8839b0012010473e8417083239c47398e7908ba02f41268cd50bfe0002020c6d10d9e1b4c7878221155a32ba004c041076e002202fc60f2811002600486b3045e1bac02086d10d5e1b3ca04860f270a017c39e86a1091616ea004c22f0dd6086c02083f10e7a0c9400486e30b761a82192c69505023acc359863b0d5e1adc5f283e30bb6183c915938524ca381472281f5083e11bc74d82c9064a09a46dd87e11c524a741ee8d9688df0e34740441f8da21b3c1108bc687c71b3c68882470d3238ac2f28ed6845f1bac10d8041083e11bc11783e288df086c020873d0d9e1ad42b6824708de47122b6c21b00821acc357860f0cad107e375821b00821cf436886cf0d6a50248e2841f08df11cc23b85bb0a6a12ea20fc0410d9e1b44a04822f8d2e471210dc56d0082086c06182e684371b4403d8ceb0da626fc368807b155a1bcc45e87bf116a1fcc03c86b30d5e1adc35a821b083e11ec2c086d9038a058423786f916964d9c9eb8a37157a366c598822f0d3a2e3a37cc6d3137e1b4403d8aad0de622d44298079123203cc36989bf0da201ec55686f3117a1efc03c873d0d661abc35b873f0d6a11ec2c086d90ace07140b086c1088a067a10dc6d30da201ec10d456d80820ede067841e843731742b38c8280830104063d313246a02b4063873d0e76086a020c0c300821ad46d086a085bf05a46dd4041808200a42688e811da204bc20981271bbe3b247538d9728d206943be87651a560dfc81288c680830edc16f80c300810b7e36886cf07ca15b2020c3b705be0102229c6cf14b5010636886cf0da6323c1f182e5015a01e461486b30d5e1adc39f86971a32182c915938517ce2f4c17792ab120603cc52d86cf1a321b4c03c86d118521ca43e9804087c71b44367856c85bf1b4436780a1019e031c16f869528120f8c39d8a9c876f1cec91a86eb019e031c22983b71539114e39e873b08a51bae91a9313015915b6a048656801302ac05086b30e7600242b646e38d661abc35b86b5087a058236cc6d10d9e03a2350c6d10d9e2c0234ec6cf063e1a7439d873f046609fc12680008d3b4c4c367831f0da208b46f88a91286a0dec08a83611cd91a5636886cf10c1195e36786931b3e3b5a2c5c6cf281115b67a786568ad31b441168e03049a389a270c55b0ad104461b082ed092a0c043f887f90fe60e743d6881b098a0e142a583610ffe206c46b91e702220e0c96282cf017e15b428143978aea1ca216dc5db072d036611e938f15a217e442884e103a60b5c16d868301b2162a143c721050e008a2b4c7210ad11a3e6c990928d134ad49f081408cfb2edc5fc467b86a22b9a32acd7501f22d849338ce68ca719ac2d186ed0c6e1742327c6ed05fe4ad43e88b25247919168418a048c7f2ab42d3460380f205c455686028c4701ac0368b0e8c3b0be49ef459980f6166230cc105094d145e27e85168c2f2acc5608d991401180e3768b828bf7125465645f9938a1c8c15f45258b9a14922f1c51d0ee9171e2e386f48bc3001c27d941c8b2b165410e864e8b931c6498145c7916a1fcc05b45bd8c2a521a2d7c07909a24f3c38745a794a2038463f422f845e39fa2ccc0790e1d16563328d8727ed15c698d8d4080a3275c65a857100a1162e0d984e48b0f0d2471b8f7312f50d661ac851c8b074ba45d4457586c20bb43ed87d10ee636f219ad3d71c364c8a113c227066915c658b89f88ad30d2c96844a78696277a112c22508810f0625383c08a8f0e64438927a8a5b2a143328bce8133156400780988a4f20e434e86a5256d14963688db28a2f13fc63a44e190a213844e2405d80ba228a281c05d1121) (ReplayFast.packedGroup 6 0x2f467080c182e2334205ec08719c22d6c5218a4105da1a241c48c6a810f0a3c28c8087017a326c5ad81d7148502f622d8c6a810f116c03c829501fa28fc5aa8c75086a3252035c1cb27a9019e0da8a9e80bf16c4015827505f21874174932c80b7016c0b88c0480b705c4686806b002205c402f8067017a0d84043892b017e18ec36d86ed28122fd4929889704a60b5c17a805a80d705c41b0806700d6021c49581c5272e19dc5ca8ceb0dda4e84275848b0b1d02f644a8087903a22dc8c7881906c2518c176839c80d705c4528406780be0d8400886db0de220bc45f87db07060b14236863b125606a405f80410d0d017e033817106c2176c00886db0dda50245fa86f1105e466c11e866f117622cc3418bc5187a1e7c8cb87fd04e606a40e68ac906261a7c3f7805e80cf176c36d86ed28123a7a02fc2f703fe17aa02dcafb18de11b434381a900831db4259403b84be196433b8df904962bea00ed38528bd006e0e38b3a802b31fc006c0f914a1002600d8015001a002436886cf04b609447118e2b0c720fc471585db1c3251a43bb877f24d21e341368e1d0bea4014717400980821cec004873f0da2005400e822d21a607d400d800d0d9e39747198e0f1c9651f412a8e650c72394c2ed80090076016c1888e5680b70fc416386d1045a0a0478c85db00121b3c2fa8e6908c2016c3bb87dd0f9e0a2c99389e703420d9408d8e4f063e35fc1c781a51b89010600680090da20104116933f0502019c72e8d3500be394a033c0410da208b4140933f002a00341288e231a5a386402fc4031f49010600a801d803a095c063401d801201046f5401b802a002436886cf0c66502406a8e64802b002436886cf002a18cca0484df1cca007400486d10e7e1cec10181c0802b1b440358067045a006c00a85db001a02f42fb808700be3ab205ed4670481021e004800d28fa176c04382571c11021e23082571bf633546fb406b803600542fe8257045e3812033c0090e7e1cec0b9405f801251f476692131d45006e004800d0bb6005473285fd1cae39741cd8e52802b0024368873f0e76086c004825b04b237aa006c00d002a0024730825b0035005600a86cf0da6122c9424015802a006a006c01b0da21b3c9d0800d00121cfc39d841300be019c9c282b480cf104c02f938500ce11cc33b84eb001a1cec4dc8087088a01aa043c01b0e7a1b4439f86b10e661cec04390f3172a02f41aa80ee817b1b443678b9514c2013c19183671501021e3678af480d7002413b8d351a520a0c69840678826006c30a86d10d661abc36786092811017e00d86150da21acc35786cf00bd01061268e0e8037006c004804100ce10640604067808251cc00480c08083006c00686d10d9e4d74702401b8036176c00680090082019c1f880871bd638146fd806b1bee0ebc05e877724d20f6c2358e090bee031e1288de2817b0024a488dea810f010400480870179030612b8e64810f006c020806701820024210808704ae394a043c03907e2176c00483af04ae09347258e0f0bee39a423583db106e1dfca478dc50252021c6ad40c18012095c73040678082003436886cf01fa019c06086391da1030607e800907fa02f612b8e5680cf37ec1fe8e028083003402086d10d9e105431c40419c0a3b44033848b0081019e06080fc80370034004801b1cca007612b8e0480371b443678632801b08bc00e8355001a185400d821700121b4435986af0e7e1ccc36786d30e765024305831f074e056c06681df122613446148d19191e28b4229401d80121b4439f873b0436006c05e800d0012007412d8e4e803b0584079800d003a185403386b30d5e031c307860b082636aa0b0c00d0da21b3ca04800d00ce006c004873d0e661b3c3698161082607a411a8129047639842c892848477096c00642358c2a002413541e980121b44a27825b1ab5058630a8160818f0034368858a801b019c004873d0da21cfc399873b001a105473280c703d2513c06ac2511c55031e033800d0036002420a84131da23034a358e650176031c3cd80d509b6365a06ac1231c520b7c6ef40c781aa02f46cb400d80ce0fc400d873d0e7e1ccc39d80c7084204b40f4800d024e365a117c0090da21cfc39d821b84064e140e0d0d30459003675980091cca02ec62c800d0eed058635986af2456183a063c0670da21b3c20c8633018e1b44116801b00121cfc39d81c102c2080c9c290d282c3043c09980090d661abc35b873f0d9e1cec35a8613063e26cc0ef8eaf057211140b041c18da23c6411680090da60702063c6d1045a3c6400486d3018e07066978e41040a259a063c6d1045a002439f873b018e356c12881731aa9031e00d8067083202f46ca80871b1502f63688f190246002439f87330d9e0c7c0e083a6810f1364606406781fa51cc03386d108e229bc8ec401b9ce2002436886cf1c96006c74086390c6610542ed8e73010e094400040878012392c05d89e924263a1200dc00904b6392a004c21b019e0b9436880c70012086c4568a6f28e61b3c29186d301fa030405e851d2742381439e873b09a6021c72281f90b12377c05c81a91d7e119403583ad003600b4238873f0e662be408681e91c8a1cec74081271b2e035424e896b13723b5a10dc009018e148c39e873b0899031e00480fd28e6019a060c40f080e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc02780292396019c0468ae328060384520927881c301ec8c6408d809e472c0748067239600ec52086890ac62d3a033c0fb009f4fd42848a9f09160384027947900cd013e014848b0a124fd42bb855d09620fc42dd8377063e2914891911d224a011c28387670efa51a2023c171009d00a69fa91cb0052142454f80671e3a4b5422184a9067100a68e5803b0e32023433086710cda03ec03d802909a2011c7ef40fba39612ea046d1cb097600242ae91cb00f602344d7801114d24fac1248a410fda085c45a87f3275e0c12046c9bf00f615747f191cb00761c6407d802909a21bbc45b808d008e473c2d68443279e1d5a046c511011903ee39c855d1fc6017c2d640e197b204047b383390c85023e007819f042e023c8a380e119be03de07e804524f64d94081801081c303f40cf914724f639dc4cb8de51f4d023e003819f042e023c98d8b40811f01140478011021e040c0cf82170dea22d40e480f701f603cc3f980e101fa0e640d185770b12051c09883c31c520504895849308d20f4c43741a38dda001c28e4147873203cc974858902622aec17f8e2905e2124c24e87b10901043e02281cf021d023e00386ed011e1472087c0fd0ba215cc24685a50b422eba047c00906fe03840e7819f042e03f42bb81f123da26fc3778f0125f622cc07980f710b604c40878e29028e023c55d85b5077621c41a38b9e811f067c10b89bf25f603f404787c524e2120480a83f709d228e20a3d0492036068c047939b028d073e33880448393403c97d41afa8fe0da2003c1c9008a282c4df86f1116a1fcc0cf8217066e067c10b8007008a0b0450589bf0de222d43f9943b192613ac0d7931b17010236545808c839b134c23894048393011400384c7033e085c07989bf141600a492786ee838f278424441af80764d642db4007808a067c00384a3035a17ba081c62d1449001e022819f042e03f425182b3020601fc5d18023000e2f0495a868516d5001e0038bd109fe3f7c2a081af0075001e2b884ff000d0706a0e875a837b32cc71886f0828313f43b88d2281ff15e46484043a8421bbc45d879f116a224c7a280e114b2285452a8a5d05da4ad40a0859f047e19e468f9289008603dc25b85e71b3a07dc24c8497093a3f7c07f87e10cca4c9c32841b5a6ce28520cfc4f9008905de2a9803a81b74d640de8a1080bb4d645a2404580f600de01b8c05006e10ac01b8045009f016c5b8404596e2011402e804f1a1901761af87e4809f013c2ba88be808b00dc07e804500b6284c0bb8b3a808b004406d8beb1632301c27e82ed009e43ac45a88b301ee03ec3f988530ffa0114583918b172a2df40fe81b300b9011627e804f116a301c38a8011008a3ddc01d854315fe1d6a02ec677033e23742b583c300b9067e98c803a81b7036c215419588da140a06dc0110cde0d4406d8b0724c2013c45a88bf0fe6201c3ed8b8f0706085c16982b504be22e458285751791036e930804f116a22fc0228b3b0aea320a022c011077e00ec2a18044809f363c7f74037806e013c06d819f0db6013c0ca86f3116a1fcc0d0cc7f23e629420cfc04f032a284c59d801b26c506560ca803788a2013c01b810a832b00dc37693a1001e1bb44b48009009e03c465988b5100e15840f2834f256a05040798199033e04f440b819523da112c79c41958e2a16642d78ad5167a15947bb803a81e32dcc08a92b4806f013c68680fd034200dc07881950dda159401d896901fa13fc6c788b50fe62dbc77e41a1806e013c6754195809e18a431f40f1801203f401b816705020dfc37686750ac2022c0f294810a2e4e8431c800f01e22e441be8967270a3232078cf3f209200d40d48796806f00dc05ec0090ea603c201bc753069a013c0ca84d1006e2dcc17686db24f203cc05e86c0806f00240ca84d10ea60d3402781a10cea031c8d08acd007606d46598141116a1fcc403803701e631cc32241b5801206540d0834d0cea2b3401d8545009e34248368aea834313440278a13149e0bb465988b50012201c36a8753069a19d40638acd143e00ec6ce83670652191c294419580121d4c1a68559082105d62008030803b19ac107801c82e7095489d415b8e2a0e5a01dc5ef02b62b0c01d416185da0d843fa415b82e605846708bf316b6056c1f381c919c505ce1988ce082c333840278ce119a20584124821707522d6a0b0cce119c6134465988b50fe633446e3815b80fe00ea0a2c34b03b64ae2060c667284d00ee0608ce100762d6a043c3610fe6206c5ed403b99c61c54176803b1486240c63585ef0a321d3c2ab89b70b1a07840ca403b8076021c1f38bf319c62d6c2b78ace807703042f7803b0e9e338201dc5ef018e00ea06cc23d03a500ee0438bf3018233840a28ce301b219846688b5b17763b9c66b866304420d5c3708cdb20ca2bc42d4803a81b3338c3918cd116b6088406c41458bde14640bc8ce316b6290c5dd8ee719ae1b841ab91cd047a074c0b48c6e81df0f1c07e40c1810e2fcc07780c119c62d6c5f781c881df0304043801128fe03bc6358b5b148603e42e09199177503be0b88cd10bde155c4df8a4101de338c65988b511661fcc96d81cf177503be2f7808705661bb42868049143a0c2c5ec85a304ea197c0a280fc81ab341c8ef92f71f01031e0048174817b46846394087810e) (q (ReplayFast.packedGroup 6 0xdc0b380070dda502431987ed11761f64022808512ce085c13982810c760b4c154825d15460e3443290f0808b1bb4003940900f61fb445f8633048e0c7c172890916e1010e02280070ca6002201bc0090086011c124803728fe00a416085a30b82521c30a8217000e1fb445a87f325d2160c1828b5d01f2286a023c0070dda18dc0048b09008700dc02380090e3a0b7c1968602806f001c03d86ed006e0174021861f022e2db45268c7b00b6030c32a4043811e087402e8037045a001c03d86ed0c660094528804318fe169c70380c318d228b2047c61700bb00dc0148043845a067a01bca41000e010c10e80090b461bb495a87ed142a22d43f98037060a03e45a040438012168c00386ed04922bb45008037042e46cc166924e806f00a431b948680170b6458f4007800e01ec021800700f600dc00586ed01860092021c00b021500762ac81ce8017001c03d8009001623bc00e875d14d1007600485a91296002c187843911de0d24003807b006e3bbc6da83e114d1002e003807b0012002c38e82df2505002e00e800700f6002401b871d0dda010c0d1875506a2022c005894b0cde0f840f583110626385c5ce82e701c605d2021c03b00f6016c5b9856b16950076004894b000e01ec0518036800f1bb49f580fd000e18a40218517011e035402193eb01fa18a400385170dea22d43f980090cd602bc10b947f003a170405b401d801219ac05793eb000e1c740d6801d0abe4cf411592770be609da00ec009001651fc00e81df03de02b200ec0090cd602bc10b93eb01fa001c02181ad0076036c653800b199618a428b86f5116a20143f9801d02c64cfc07b85f51b46109c02e813d12a6309c12884031196483c3b5816910c501766a38c750aca017207bc0fd1286057c04f80f681b718a428b86f5116a1fcc0b285650a2e1bd445a87f301b505965018a1682c74fac00380090cd602bc0d6800b1996010c07e8629042e49dc2fa80f7013e057c07e80070a2e171c1a391dd05d6193a07bc6ed0922178a021c0430132002433580af27d603f4003804301aa07c44278ccb194e03dc99f8559035a073c0b1862d0076250c51c856b14b903de004866b015e4fac003804301aa49dc2f9866b0b521c742ac81ad039e332c144827705fa013a06acb090011010e9f580fd0c52002400e86ed063e03540218b291756102c8a14043a7d603f4004866b01aa13ac376831f015e010c07b92770bea49ea07bc00701fa18a427e81bd116a1fcc27586ed063e085c102933f02ca205407b41658012219c05b404381fa19ac171829d0086465446640d5a7d603f431486ed011f0c7c04740438e3a0b8c15382c280130cb400440119b7228d2004c165001200440218673015e085c26892b51682369c03f81b4815f46c40cf404382ca004400493eb033e085c03c84d1064a149a008c00900f213440218bd1015e004468786d6802300240b284d1002102be021800902ca1344057801180fe0042057c4d10fda22ec459879f0ffa035457780af14e6319457b40d597a2508403c84d101aa2f3c98093ff23362de206ac0790cca1b5a057ca870666297a021c165015e01fc268800900231fb445a87f30022134402184fb03a902be00484d10fda22d43f9802300f21344057875b0bc2165419240af8fe61c540d04011968213443f688bb0f3e2c9c64491a719090026004832d00220ce49ff80af01aa22d43f9875b03431a9438b93f315e5035626884f6815f134405788b50de21b6c19740af8e4a4ffc52e91351921004600883390012134465988b50fe61c540b280af03424a2c2968aa501aa1a440e080f914010686004833909a232cc45a87f302ca0cdc01d81a10a960d349d18c3115650d3610e8aa5060a30c45d343378e4e134465988b50fe6150c2e48336815f02bc0b2433982ca026400843379442035451a400982ca19c400480108343059438f84d1196622d43f98671002208bc50093d71429059619b816500f600dc2688cb3116a2dc403d87f300520682198ccb3116a201c3f9806082cb004403d8037066207b43a98164866f01ec686433180f64a0a06ad2e9042e0352196c029000d0ca61a5887711150c962f08570864719bc11b431781e6027604e803a848303cc1204313813e0cb2009c55d1fc6004a0a7c14f154d0c4624585590872113217bc2d3080108ee1a7856104750bc629a803a85d3350c01d42e596da300c2ba8d0283ab3704525409189de02420acc1591d724ef20acc72702b249f43dd87a723ea208418281d5070d0b7e33a855902050b5e896852b20290b3607c8ab2858f138c4184061a5d24bb410b806081032ae465a400980120202161c0090a8d0ad60048e1e830700240c1429580120b0a145c009211d09de0048a6a84eb0024554426d80121c22121c009159909060048d50847f00248e8423b801221ca11ac009192d08be00491ec843700242a6420f801233720ffc00918b507f60048ee283ef002472d41e980123b720f0c0091711073e00489a0812b002404a41c980124f720d1c009125905c600488de828f002459b41418012317a087c0091a65040e00489aa8203002491040fb801234da074c0091d69038600491c6811b00242c2406780121d1a027c0090d9900a602780290a1e26a435e8fbf0e9e308c47a404f80523aa42f74029a39e) (ReplayFast.packedGroup 6 0x1ec047814d001202dc078818b0dbe05a43a68641015905a60aa88d71dbe236a09ac165026a05a40dac56b01e105a633081518622168c32e81770bae0c4c22a8e6b008a09f209ac07f28fe198404c8243029a02dc0a8813502ed05462d18f4d213e04d43f883112576197412f82711aae04f40da8325058600c2042c1ff01090446552805a81cb084416b40d78a46073422640b586ca05a2052c21106ce44aa044c07d00121c8416f407d81e20126085856702c90026024811104e619bc0528009016a012c54a8db5036d0026024800902224aa44fb4049809226340448110809300240248111002609cc1a49371068201f43b4886701ca022406584a081130b9c433407d84e64dc417c82fb12fe02240a8401384e619bc0528349036e1b2417d865d01ae0d0413d8013013e01f49df82fd1b6909ee17c86cb0ed2219c173809f04f608c206bc273036e1b240e892a70cde19744c6869901ae004c9898866802719bc21c8012822301240ca800903e20554078815b00b901260248111013101261a487210486045c0248755110d044607884b1001205340e1815500ba4dfc08881648697055c01d431382ee0c44226430fa23a03f488f42f7a04e14ac8bd416f9e7640640b78f8a85cb00ac17c91e5040a2f9c9df4293866e41fa071cd670296038a117cccb1d0d086689780fd226d076e38a80f0809318ec02440ad838623b2022c721015a08bc022414588620172056c155015a03c402e836105da2e32046c08d02830a4c022c0d5008902360368721045e0512036c735001219b4042404791a6011a022c157008a01b4046404586960b0402281db028218740da821905860d740184219858200ea0a0c0090696086436386c90d76050210cc2c1007600241a586cb23ba478c9d98b110bae001a0edc721045e0d2c16080ab00761b2c45540458e420d2c16080670012008c022830f011901161608009004606d41a5861d03b62204022803083b71d540ed8938836b0b9417e8324828b002401240ad80b6002605680bd001102b61a580d502ae19d404581fd0eaa2a4c2238561011605140ab8a63015a0c4c046c15705820ca2004c00901e1007e05b818b02920552004c07f01160d442b086750e420e5400f881b0fe6002200fc07f03d21d541ca8721011619d40aa808d036a08641698d2f003d08669c7805c836b0d44137840124325142046c08b06a201fc33a93731c2e0714046838705ee2b4a0c1c7530ab218cca04821905be060c0da86931db10866a0481d5000e0e6c0e0859b04310c061c887d48433086402d42d1815e0c02124c59b04920b421cdc451073607ec0e1439b801e03cc3a981ed0ab62d0c2c9844b045d0e662b18164872f0adc17843958442001a1c9c98d25de12421c7c043056e133a1c6cb750c362dc21c4c357069a2db20cfc35716e905a61b3914281b715f47e2946d02d103560cf80d50ac6036a1bfc905029627221b8c31102ee0bc21b7c17706220ca20b4c3f102d10da61f883d881fb0fdc07e436787f603f202bc05701f9016602c80fc86cb0ffc07e43578c4203f21a6c62701f90ce620480fc866f102c07e4333881e03f2198c3d501f90cbe27980fc865b147c257403b8a6e00ea194c53900750c9629d803a863f14f401d4313886600ea188c43b00750c3e21e803a860f14cc01d42fd887e00ea177c43700750bae297803a82af055c01d42e5895600ea161c4ad00750b062aa803a856f154401d42898a9e00ea142c71f0075053e2b0867a80d301a40a742838dca480a13dc04d07e9035e4a580d6848312c4120418d8c56063213bc6230b7d08d63628234848751fc2e0424183e201e42a1834f048600ea0f8c14d0a8a00ec1208ed503e10926393821881c7038c1248f2f05063cd2124c27b0fc5090604c854b029907c60a68549021507be881852b202107ae822870720ad077e5e08ad513a102be17782ed015d077615b83b281c741cc790828520f903165e68bc080270d2402f806d011200c400980e301890126286804882b3072c0ac4007800e342a0c5c007031507560038d10839f001c55041c3800e419a0e0c007151d06f60038bd6836b001c6cf41ad800e2c820d0c00727f5067e00393b4832b001c6144175800e27b20b4c0070a0905960038cbe82c7001c5a8415f800e2ffa0aac007182505360038a5a822f001c68a410b800e33ea07bc007182d03c60038d1a81b7001c66140d5800e33fa05bc00717a502be0038b0c8147001c51d4099800e323a047c007013230a2042c00703ba4fa4685407b800e0f3a02ec00716fd016e0038af4808f19c40a64045933600ea021c4a5007500de05f82c5032900261208304800f001c01b807f0011001e0048043006e001c03d86ed281234341988bc480130024003807b008a45e407840458012001c03d8d01008e011423391b2808f0024021800700f62c14a1a8b6d0c3e2b5a022c0090086001c03d8ae90ec62b82004c009000e168c2de87ed116a1fcc124821700864ba477393f31509010e01b80090086011412480470ab61484194884f0cd60d2c245860728364cfc18340478012010c02286ed006e51fc2d1866b03fe11d40aa81c30eaa27742af84a6808b001c022804705c63b2c1b88699006e0d2c00481ff11e60e541cf8618808f001c12386ed0c6612d4022c00904e6))) (q (ReplayFast.packedGroup 6 0x10ba09ac07117e1045e253829a822b40dc1289040812701c4864406d8ab2163202cc66d0625015e144858c8063016400380571c4200c4714800700ae01b48a186311d5608b428d91410c9208c4102820900023f5426d8093157e1a4a049ccb5228a074411e8b8104462d32036c00700e2015c30a8811006238a4755800104a643ec9bd9313228a0dec2ef8a6500d900c600380571c4200c48a180931d56000408a825321f50456003807100ae388428d803101263aac00086810d7e450c171937b053a4c4c8a2834306f2177c54c91228127001c02b803122863884846824f012500c6018805980b249740004059800e015c71082468063001c02b8631237a29bc78c822d00b20fe401881f5040a080c87780710502015c80c93ab21f64c4c15483791e76448c0588035107a47047314059800e015c28d91412032012c026912f1e7605bc7c580b11149015e03881350002045c0a080a1028a44dc2918479227e451416792ef224604549d5805900ae43ec69e930905c21e0414b8f3a828b0f4410c4141828201dc1f682188283045c537809c822b04540d881a71faa04948234135a456045e92e8001000e045c2248246822f423412c925d2286000431a85fd043104568a08097225d044667e832f1981042e1ab8d1282070d3468640ff9b6a09bc9b840f780e208b408a938905c60a4c06140f18a26001a06ac071045a04549c482e31bd9030e038822d022a4e24171908080c315749234049800e142c3a7856b27fa01240309314817b318405e8c910ace31d205ecc9118c22d04038800717d615ac14482ed06c21b7c3a78519010e16449ac81c5049a31ba04cca5300e3001c18e80708127091c000407181262d3c003809303f601c45b34093800e030c05e809903f601e4049828f09d601d465a807126d631d2061c093048d01c605e809900e21fe43d68dff018501c6049824701aa024c03880f10ace2e02078d1f301e102f605e809300e2091c50a80f180ea295206ac0930132321416d8b40817b03e4003809903f602f463a4093800e01c404c8ec10f3223ec30a809303f601e463a8a4b19d603bc1564093800e02f447d86150f323b0406a80990aee01e40498cad01af03bc1524093a1ae024c1108b7081ab026407f40c38ace324205ec071017a159c0388099192203e452e40bd813228e407c8c60816f422c07e9088816b1594057c2c1069501c60f28070815b03bc26540a38ace33c204ed1d9030d01c60038751069e02741d58df303f607f4038409d800e1d4400781a28133116c0034091800e091c07d86c724e502260448083067202368b3852b203d02264c2821105ed021608093ee80f723f40034077800e4d2c494406d996a2d8c2b38b7680bb037c58f405b89ba32d2023c04701fa025c8aa4047a2a2052c8a6404585c6275c4de81ee804b288c5c58b34803f00040b98b29175602d200ec69302a63bfa004c2dd02f9001e00f81750216001c00e80770011007e004800700fe00740148577000e002400e82b328f2063c43e880306b206bc7b3805b07320bba004c01d003e010c7aa801f03e2001c338801d02a2068408b8717008648bc07988030a1a0074014800712b60d62003c009011a00940228047000e059c0d6807b029203dc2b3815e808f0074004835f00490116004808d016d00260128009003a07c4078804500c2065418b92aa808b15ac0b24009800e0022012c0070049007e0da8164800f007422880d5008e0114003801f015e07c400e8061034206f439487d1013a03cc18182171d0e0e5200fc01d00863d52003c007003e07c2003c01d000e05d402e80610329017600e804300fe063ca3c837100b60bbc7b34007808e00740de87290fa20174003817f05a1017602381bd0eae02bc00e8043056e08849cc405b803a157401486751832131c06b83c11ecd011e04480470d761af40a0805b003a15741a380450cc207040d0896f1d0e017c115405b828207c40364047828207c43908045003a05d4078805b00ba1c5421881c11d0e08bc02380d50086083c04e4065a26203f489c4061862201260218396808b00740148637008a099400e404581e2060c024401fa902007604c801d0216007c02281c300ba435c0b2401f816e026400f814d0e360194513401f816e1c6c00e807900ca1ca43e887d300c2007400f8007016e01e403281cf13a1007e03280b7003a01e403f871b0e521f44088401d810a007c04c8671003a02dc120816507364bb43fc87ad092a024426240858ab2007c3a98099000e02140a680a3016e00740fb866d039e045c9a080c301dd028e04281f102ca001c24a839b25da1fe43d680c301de1322042c0070ea60e6c05e834f010a07b411d805b039e02dc08b826307de1304476408f8e2a125436f873080db03c438a814500b5007e036801f03e201940e192ab0013002405b406d80ca007c04c814d00da045c38b805b043a28b2036c025003e053404c80651026076c516401f803e01160368044803f06b4057801f02aa2e3402d407d847a2bea03dcbf102c60e84051406580f6001c04c81c100ba059407884950cc6045c38e87230cc206d40bb831100fa040c00480b705ea0194692865b03aa097c23e86ac80cb19dc032813d065101ee047813502ca01ec04c810b00ba070c86b408f826a045c332816500b6) (q (ReplayFast.packedGroup 6 0x3c080804f01d203846da91d9023607b414d869701a6034416d81cf029208cc2c782d71b6206241c542db83ea0154148429b8e72065c11b81f182922e1a042c027005600646668183005e068439580850d96060c0d08739013e1cd414d82db03e207d40ca802b003201c4050802f23b22754099810d0086053414842db804e00ac00c8ccd0306028404f802f016647649f78609270a26e214dc6cb0306068439c8735004e00ac00c8ccd00e2028404f802f053647649f78609270a26e412a89748537068439c873723dd01c601780a123b203340be400982de09644eb8ca4800b00240188005025a0ed416f80bd001200c4002812d076a1854a0a817d22d60b6c17185fd14620a6c03842e380120ed4170c6710c690b6e0048005076a0b6c16fc031032605f4007855d020e133403085230d96010c2fe81e101560a5c9e5808d9462025c04642db801200140be82db05be05e46e68fb723260faa16fc00905be05bc170916b229e0824a0a825885c305bc111809722b5088e10480ef044501c604b8a4700e10b7e00280310012003c1da819302fa18d42f8814705be464c7b283b085bf043c16dc0090062012c0cb83b480e300c484d811f21310176038805c801701c4005404580e20112012c0710049007e038801e83d701c41c9400783d6001a11bc071046d004e038801285af01c419141c780e2071a168c07112a10b3e2708006850f0a1c00342cb80e2161a164c483000d0b0e2248006857701c423f42b788be001a159c429000d0abe1b9800682f305e400342ad80e210b20c6c18d000d0aae0388b8a854f01c49c442a5986a001a148c0710521034603880d0807f00fc00342a380e20aea150cbe3000d0a7e0388bf4853b01c4595423380e208ca14dc07105550a5e0389234852701c44de428f80e24c4a0b6c16d000d09f6038878884f701c44fb41b780e206da138c07120a902a603880a884df01c45f6426980e21932132c07115fd098e03892ee84b301c44f0425580e22fa2127c0711c6d014e029800684834b2c003423ba7b6001a117c07120c104fe038813e844701c4583421980e22a62107c07114c108260388936840701c49bd41ff9f76001a0fdc0711e2d07e603892d683eb01c44c641f39572001a0f8c071115507be9f2800683db3bd400341e5a616001a0edcd85000d075603888ea83a32b0c00341cf80e22eaa0e1c82d000d07063868006837b1c2c00341b580e24c420d7c07106a506b628d8006834f146400341a5a36a001a0d0c6b9000d065e3818006832b1d3c00341938dfe001a0c8c6fd000d062e37b800683071ba4003417f80e22faa0bac07112c505ce0388a2a82df01c41bb416b80e207ca0b4c07118090596038837482c701c4607415f80e2302a0aac62b000d054e317800682a301c458f414980e20b8a0a2c631000d047e3838006822b1a2c00340e78d02001a069c67f000d02e60388a96816301c45fe407380e22c8a033c07118290136380800680971c1400340398a16001a01ac071172500ce0388c3a80130024003851b0849002601980050162001c038862f0c6200c438186ff0e0e003c08f8129022a42bc86d8fbd206e48d417180b9034a00d40e4804d009600e473187770ef21e849568009005a034c41484dd05ba4352004c007017200c4381800f00123d940c88193055e019a004c007050218bc01887071e5201cc0b39193001100d603890af05c60a0405c800f01ce051415582a9054e019c794855d006a390473181671c79051603886cb215e0b8c14080b9246a4c4c007804b0072398c3bb87790ebe1f749568149214e05140fc89fb15060c843b493270d360b2c86e414985020a84151829f1e52019c039816702d6402c9df82ea828b432c3658281214e4dc40fc82c9214620f4134900b0c7625d434d917c822b001c317824681b701c4171822d20fd02c600380710c5e02c4605823d163d02c60038033049a184440d862f060a1fdc3ca80b116ea4e3c68940b1800e02c401887030e0e08f47938387038a29cc2cb8fab06562d9a058c0070c5e18c46808081847a2dc2019c251005200ca026c9a9000d00ce00380330a36109431782570097091c8344033800a0b4c0188033025a1092019c007009a00c400787070dfe37543188147289e043408f812921b63ef40b3811509b6036a002c0b11f060544002820324e900160038149010218c40a880b11f0602ec0a28281046200cc0258005104a1e143af8e62816305440a282a9000a052447180b11cc605440a282a9000a0a049984151800e05240408f710c5e09341238f78828b01c40038149010218c41718f8317ea08b41108f708103001c0a48081157205147ce81511eda055467e408180e2057c0a28f9d02c6096c7cf8f83262602040a98f950bba344a0a9d42305b90206003808102923d4426d815282c71a640afc0711f3a48d40af4145800e05240a28515084a05220a2c0710102159c0b18f83028a33ac1108bfd271e2d9a0b1c25b1f39057e12d8f828103001c7ce814904b63e0c0a2808102a23db40aac57d02a7146c7cd415180e2096c9888f82810332b430d8ca50102001a0a6c56b0ac633f20a4c00702923e740cb80971f21052619c8f90828b01c40a285a11f3a0b8c8ed825524563de20a2c0711f3a0b8c3398ec304aa3de20a0c00700e2) (ReplayFast.packedGroup 6 0x644292400d807601e40068011002a006c05e800909d60bb402290d7015a00f2022ccb5008a0d5c06b8cb0808b04d406c8cb4803701e405e838901ae2dc200ac011001a00ec12380010c6a005405e801b071203bc8994015847a32d40d58567044d00460d68008801b00240d6800900760044026800d069a088400a909101e604c453782ab049e0272006c079001213ac05e800d008900460c1803b00f2002427581150c2a054c0088015017a011601e8cad21ae2dc201ecb6126d6328200ac07901ae02f2008c183022a054c00a8009007601e427580bd01de03e40088a1514e2216201dc1a7001100768998365225500260048045003a07040a2822d00b603241238b86803b011400e8009014600ec0a28415045a00f402884d92115014610e83f28077016c064824716510076064803100a201d400e81c1028a00ec01ec009045a052419d829320ed00ee0ca856b00ad007601882b7003a00240a4824700760b744698b86807711e413182470012052401d8145165100ee051800900ea08b4347857b15a90076004822d014605242bd8ad52116033c83b400980ca0114004801d01560a5c08d8b871652051478c401d803a002403280c9007a01741478203023600b416e803b0002341408e821880770324004804500ba0a3c08d802d05ba005c01589d5040638a40328231028a00ea02ec03d003a011403280c900ba0b7434c800121ea034410c403d803a0024714800f008a01941a4833f0d961afc07580e7023604ec0a2828f03922e1a00ec0091c52098c0fa902902de06fc1a14009808a0324032800904c61a6401980011f4e017416e80d1196a09447e14009819200f405086930cde00741018065000201d4551800921ea159c0fd40a1807a03243498203026e07fc0ca80d30d7a01140e0814500ca2e1c78c8f1d1c8100f601e805b851e06d4490403d807a032402d82dd008a019402ecb29170e0514537405b807a011405080ab08e2076c7d580dc807b019400080c900b6017401e40dd82d62482065c195018d00f603a874b0079017603280c9008a01740008075051e0a5c06583d726e21afc073824d028a1a3c15480dc81970a3c065892081bb0a5c14783d726e21afc17c80d305461924118405d800201d402e805b9f9a44a488f805b224900ee03a81a502561cdc65a856b0075017610c823d00b901160648051006250f4022406580ca4e1406e8247030605b406983cb25f9037614782971ba10196123818301a61cd439c827e808b0114032407580ea03260c181bd02a6034c0ca80c880eb344c123807481a3000401e85e51f45032606880c9014650f402240d18146060c06987350e6e0cdc01881cd0089033e26c82928147028c0c181bd01a6054c39a8737019e034401881cd00c903460de815306ce3e9c2fe9138819f028c0de8153039e032602880308147032465a80a31a25007600e8e74819303248a380cf11ee080c7d340cf819e091c21140cf8192451c12380cf04c6318c03ac0751701033e1f682dd028a29bc61240c98192033c8a485dd0bbe44e49618000819f18540d2873506ae091c00e920881930a5c12d90fc816715ac144809f832a1642042c1950a6101c618882ac80ab02c41b08b6680a30cdc1089130808b052c04b912a804f011419b8026808b454c0a5915a804f0d9c8aa401987220cbc63a40078466025c0034005808a021431a8045010a00ac01380191b12001417085d6800b02140028045014200bc1f4817d00a201540178019004e00146da82050056027c778943680ab021402285cf0056006410280271b12044c04280a1005e0fa40be80450b9e0014028810f0192501c03880b300a903263a282e502ed02ce04f819312410156050802f01ba00640028205004e500418381f506890146a3c8019004e00ac6c480a1013e1cd439b8739032a062c2eb940723ca1a64a008277004602ca022c085005e0eca002c085000a028434c83b5019e48b401783e9013e00ac08d824700a20b441b5400781fa0aba002c09f014200bc04283e900e200ac0718045023604cc00480f3000a15fc003404581a2038c06480cf0032009c0158d89005e028404f8165001e02141f48071023604e40998193032e03cc07f8079021a09b40d18189008a0dbc5e880470522082410782d114ce0c0416c827c808b00ac04f811b048e00bc0508165001e0cb407480e114f2139c022805503f503fea3c8887020e06ba071c19500e2123c2cb40d18c6a02160688085041a19b4013802b00323334050802f03bd02160688675010a055411680d10cda19d407f9245010a07e40fa80270056006466682150bfa05f406480e3041e011a07fc08501a207d43a180270056006466680a1005e36d419e820b01fe07b20efc69703d903fe0aa802f004e006407f822d05350346050802f23b20342080cbc303bd03460808085030601c404f802b003205f406780c903ca100439c874506a20d2406989d502ca0344023810d008607ec2c8814c83cb05f406480cf020202140aa81f5008e079410780e3045a0dfa071d3852456038a0f2c1f50d960554013802b00323334050809f005e08b414d81e5270a09541a294510e721d140599437280d0a6e05085f7193a1a5a119d1090296442a003c33706ce001a080c085004e00ac00c8ccd030601c4050809f005e)))) (q (q (ReplayFast.packedGroup 6 0x3e09480008007003c00080190006065c08f806d000200dc018802f0032000c0e281b5049e04a4940803b017a00040a9811f030600f4a0a817d0bfa2ccc01280f9027d00f633a80791782292c84f80f902f61fe40bb87a7089a060415a831100de2a72018c001005e000c0a98155032e185401e8079036a093c01d81f7069200c40bb80bd0e3200fc5289035188900fe07c80d716e233aca0a82788077000c03c815302aa185401d80bd14020b3406b8ae48077000400181550032054c08f80f7000201e40aa8153032e047c30a8715017a014401d814101de396201ec001000600640cb811f00d900ee116814901b60cdc11d40378002000c08f8153003205f42fe8197034605242b081550a46013422781850652023419b89c8805f00bc000401980020064017c1290541006600080cd0006054c0cb8183003211c408c802f03ee003c13a402f8002000c73d815302aa047c0178037045a014404b9080806f000401780031cf60554116803720f6087457240378002000c0aa802f045a39ec110907a805f006400181530bea0a9c0668471023217f4017856b052500be291821305e1006600081290246000c0a98155032e047c00c82ab0ab200bc0fb816f008e0a44111813f041203e44f7402f8002000c0a98197023e185473d80070282026414980ef07220ef48b140198002000c0a9800f019a05540cb811f0c2a079c0d18491039e07f42398263000e011c14882a70446006467c4003800204bc001402d85820a52008d21b0319000e0c181a10e7206540018011036a093c016802f0063219c139932f04c100be0c181a1032a000c006802d0022093c3958697046a183416580cd084a0782016c02d02de060c0d081b5000600345b4402d8002060c0d08011036a04a40018737027e003413580f9017a00a45af4011836a000c045800103b2060c0d08737024604a439c940b00061cd413482b9270a004418d85ab0002060c0d087390e6a000c15e819505724e1439b812904be085c0ce8d45005a01a40e3802f006208245b4403189da099a017c1fb16d100b6000818303421cd40018737024604a4a058195081900460c185a908ad000e00a802d084a11ec0a4802d030606840ca80790e721cdc39a842107ca3f8c4738de903c608b40dd802f270a1804302932f1c7604049e78bd1250602f400180510b8600443a589ce805f060c0d0873511ce08b40a489c0805b060c0d081950e5600b4947847308e20244306402d830606840ca81c5029200b40188099005e5054041821122dd00c60a4802d017a00bca0a825b22fd00be56d80b1066a2d9a016c02d066e0ccc88a402da226020c88b402ba82a130a012cf8504a23dea009c5b320da009450a81510442004c585835b104604f40a1836e802716cc8368025142a1c740a886610e2a004c1a4827300be2d0401f90d318f22d9c169806a804b05440ff8b67029e2c2c2b28070803b29cc836827b1615006e0b08ad1271e06a401b4005805203c404d8005143900560f7801b003a005416c9441043a0cd49c781cb14b9007600e80b100ce012409a401d803a2d9c5c08049169d007e30a819f03060a9200ec01b05b20874078938f19fa00a400e8a0b020500769eb87f70fb20b6410e938f2302344c16480c31a1a025c1d1401b80022b04078855d15ee159c2b58adb013e04a41c7401780020b640048adb034e29cc0e88a01052602cc2b581c502524a341c782cc8013159c1494001800200240d6801b0076009400481ad0036007431a802f032200040078017034e288c4ea811b01d6013c2e68b86803b000400481ad003600ec00b801e8037005c00481a7035a060c00d801d0c1a183c2d48d3b0211007600080090242060c00d81150e6e38a40928739033206b40d3803d0039006e0048001034e06b4714801b023602ac5118031004a148c8ec83b901ca0c7a00dc00f0012005c0d68077000203ac0768f19047e006a012c009035a061a00bc00103aa00240d381ad0002091c0c180170bfa003c07d89d51446061a00bc2470306002400081250242069c0d68e29022a1cdc39c8199002e0094084801d8a4602241944017800200241238183022a1ce439580f1035a00ac00b802d01d603b454d8095009e168400e8223061d00f60008009024222b4016802480770fac1f6802d0156046a017c297039e00f2008ca5d00ce21d46604001801206b4000400d8e721cd49c2922b046d00060068001007601dc00480f118ea01e42758b6719d6016c652400d80220054000800d007601149c28057039e259c03b9265245600bc4568051016d015e022800901e201e42758057009a3eac0a4805120ee0b64539891b1566016c1494057858601fca0d92ce808b01dc022805680b703bc20d8c2a80af01347d581f0809b3eac11640458012073c0078b87045a2ca402681a2802b04d42b38066800300240d6800d0076002400081fd048e0134693801f16520c2414b83e8800300341238561001e002400081a3011601fc33a804d1a4e007c537948a800300040b7814921ea2ca45c38219041e0b84469823d1f82002c87c80fd21ed003600480f1001a01dc123803b001a0044007801502620aac127803d80620fb405240158012464c1f5801f032200f40a381870b96073c00a403d9c82006e5c381cf030d00560048b29170e) (q (ReplayFast.packedGroup 6 0x15940e280268017005c005834d004a07cc00880310162159c09a40318016005c012834d03e60044003943f16cd009630d85b300220e34003815e802f005c2ea801703060a949414017802e0044a238b711a020bb4000807c8047001429f8079034e027a00bc0170046511c0b44023800a005c00580110e2a16cc00c815118560d3430d91f502be07cc03c8757045e09ec1324017801600441b080170b660e340c182a5287e015200bc01106c2511c5b8400b802e00640058195018e002c0a482a50306389200bc00b054a060c00b80331c49005e1528183048e28a2005c017001605440128b711d4201fc0118a731dce00645c64025800a002c00b807900221c54312822516f202a4539400b802e059c0128031007a00442b3800a807b001400b807900221c540b48c4504e202a41324031800a01e400887151d4200c401b849f1e62057c3498245047a0004871403784fa10c405c4031800a005c0b3802500f200441b0815b0cc2159491b85d3050a1b1c35d80b502e205bc5144025802201545b380b105da006c5c6822115b633ac24f8ea111f2101457d4017800a004400b8c7500aa2d9c0588a4b05da03e45c681d3006e2b6c202849f19d5005e00b801d8022008400e8567147100760088567272e2d3a00bc00500f2004438a881b0fe61d6c33085d924d6199c61591d300390046008801716123d1200bc025002e019a012c0110e462e0415281831a1a0afc6894017800a004406a871b0e322e046488cfd1a1a3d145ea8c2b0ff21fcc3d3881b036e00fc36580af14b900460028c91000a009403c801117020bb40338cfd1a1a27cc615822101821fe43f98dcb15ee1e9c40d9075007a00fc52e835107422f541568017006211dc0f1403f800a01e40e5924d01f20e140c082d3003201bc433403d80ce2e04176827b0152006452e81cb0fe900c653786751c2e022c0828d2f022e00cc2004025800a3244152818300222e046608d131a1a12544e240118022009415286bb272500965c08cfd004a00ac66081d714b9009603f8011800a2e040088031004a01e401e81790e6a01ea01ec10b15ee10c412093fe804b2e04164801100620094085403180620b245c0803980ce344c65d8af6806305241538b810022445c0888025a4364fac0ee4011835a00940d38cfd0ce2486c00883eb021600c40a482a71f9644441b3911503d6441c123830d216500c600281ad243619c400883eb007a00c401f8f31044e091411e82b31efa40e4198826f039628f201bc3611dfa074c3f887f3232e1ff440d92c519160e0c1c2800108da0b140d980bf049601045bd868680570014648401980322fdc5624029869a035a013c1570582066a010c005017a04d40a881d702e5005651c8a5506620daa006c0bd000b1574006800503ee0052006c0270042000c0e2800d0aee03c4007838f029a04d465a856516a63cb45d94027801a15dc01081fb01e2003c0a6838e804300a40788005005600dc2ae800d02de133436186cb008600842b181fa80430084826400d801a09642ab8039013e00a40068259004e003c0294027801e000c00a818f0c690036013800d0aae00e400784d4804f00342ab8039013d00366528029001a009c0788005005715740d086bd0999009e0b7802f006e157426686c30d9600861458046801b00340b780f1000600a40308026801b00840b780f1001a15ac67e400d80420ba41c7813d01e60032010c0052739006615d8150801b413406240058052001401d80190769001639a80150e6e00ec0ca8019039a2f64002800d092211cc30681dc801732b4003c22115a200041768c2b04421fc40b0938f08da1ff40d482c5017e479c02082531dee1a1a000c007005600040a28b710cf22de40a8804b0cee08840098b0b002e29cc0a4822d0016008410f40179f2619bc1a48273009235a2009c22123f6419400980168003012c015802f000e19e42ed8677009e05445bc8a0f00020dfc0198149039e35a406f8026809f22c4015404b8bb600ac02586770cf2001c0278634809719dc2ed8679000e00ac02786150e2a10545bc8b710442012c5398015029208b400583df04922d0425e823a80971c547c9804b1682016400985430b85013e0a2828d16f10006017861502a218d45bc85cd24ee097c049820500ae0004114804d85b229ca015c007009a013c1ab805b16822dc40778221014e171456380f9110622145858a150f5a1f4410d82ff032a1aac03c802b16cd016e003867900b5013e0038679009e016e5848b7880af085c1158af10701013e02b861b009d015e0038b70809f076c02680070e2a01e41ef8a7300263112026c015000e19e45bc893d0cee3e4c0788a1c809724f42d640498066434a022c68d26b1001e11e8045000e011402680f50092166c17686790dba19dc09a83310bd6223c3b9804b06290136022859b05da1b7438a804d062a1ffc454802902fe125409a404d809219e433b804b86aa058c05c8d69057501160228049a7ae1fc43fe874b0505011617686790cee01141b08ac90ffe1fec3f9881d26b2095c1c1404582d2058c05c92770486097c15d803511723fcc141400785da0d8436e83150b721ffa000c007000100fe1be8000807b04bc000403b832e000201bc193000100c60968000805f047c0004025824e000200cc04b0001) (ReplayFast.packedGroup 5 0x9c0108072804f087407c83050fee1e7c00486150dba00040a8823d0f2217b435380fd040d008e01180b8804b0e4409a402394e6002430a85db002a00e200fc01f1702008600486150bb600e200fc021003e0134000802102ba008c00e93e917ed008e00f801316e100860a8801f8002004c176823d16b205a400e801f00020bb411e8b590012185401087910b3e00640b1866b021d008600082ed047a2d6405c401f80020bb411e8b5905061ffc3f993d70171004e009800c803b00ec0044013803e03e400e8a15003a002401d81511702004c10d8b0a803f0074110836d0042186c11086110b361c8c0538029060a0f141e487f10ff21eb45c088890dba00042f38023003e12546fe402385e6126c39840218442018a00fc8890002179c2f4846904720b1c1b4401d8b36186c11080450bf2125424c849b047a088430d86e505da166c1e484b925a618443f887d70ffe222412e828326860c642788e01151a02ec3f781b1040211ac4b54015800208f400a40178c6a002200ac361258a2bec46c86a90eb100460a9800880170514004c0050012005c008800b02fe001c5a0400b802a002c00480170b6629bc00e8b67034e0a940c181db07650076004801700221c5400380b1054a04d40c18495138a057a00ac0110012005c38a8015000e04d40108495138a057c00192c921ad0056a1f80108013002c11681490ce2005400482cf059205bc00c8eab16d10026002801f001608b4011807900221c540048b09006d00260058217002200249c74015802a008c00f800b042e00749ac4023803e002c10b801100aa02c419388a6802b00140058ca7017a08b433881490ab20b241858ab71d56005407c826a803f0014005822d0292004438a8151168229cc16c8023142a329c07c854b1f0e05645b3830b003d008e005822d0ce2085c0a8801114e60b648328b0b16120a1a00bc005002e009405e867500160c2410b802302a205cc9ac80f90fe2465c3fe807b000a05440ba800b04523cc4008815f048a000411e8c651d1e00d41aa8349177a06e481e8f7e8047001400b80251e6202f400582170022008c0e28003001e05841228a1501f206d41354023800a005c01280bd00160c2414082170022008c50a802716ce06540d385590592203c24381f703862d3c5ba819f066205bc00c9156804f00140058217017a03e4182801d8fe6206c00e40238e2a1b841768ad126b24e3c4288161035211b416287f123ea02fc01184d70eae19a431e8731011e126c27240258016085c0088b7102d205840e2829d0037069c04240178016085c008816706a201fc0458b7102d20e8400d8161178a))) (q (ReplayFast.packedGroup 4 0x7a00ec01d0059008e00e8086800b001403c4021803a07a200fc01d0345006e0028c88802b00146424013800a2aca006c005001a02f45b88013072232b2009c00514a202f48f987f90f5a03e42a585fb098900360048615001e003407782b1142a001c52e400f82d2003c0048005003a08840bf861502a603bc15881730ac2086c01a90ed0c96058c14a8264801f057c000c013001e05a400d807f003e006c00a800f004200140008009005e002c11e817f0bb6008c12382430d2600948704023800a08f4372817f02e60aec14c4021801e019a00fc013001e05a200ac151001f008400d800f003e005452e4021803601fc00f401580fe002430a8015142900660028c7e801f0014004802f017a03e400d85db003e002c0108b81127a000400c81b9001e032c5b340199702000400c867d1615003e00280bd0396505482e800f1f41008600280bd01f21b9411e91f303a60b543f889f30032170468b8f450b3e1a8c9ba401f803e004c0048615002a2dc200fc0131a19006e00f801b02e6008c00486151976006c00f8a1480370014011821d0012185400980bd01f20c143fb87d900360a7c0408ab480370014011821d017a03e418287f310361fdc3ec854b00121854005802105b246045c0871502b24c8c5b381c5003500860028023017a) (q (ReplayFast.packedGroup 3 0x24680800716e9002600580038002000c004802f02aa00340af80151a262dd40e88a5523e61564011400d800600240aa8001001a33c4001800902aa00041b1400d800600240aa80058002344a001c00d00061c5438c80d5003a3d12001c003001a003c686801312360012009c021029e2f12002cd0d001e01449c78b708007005c004802f00060014007800d0026005c004800300321854014822501e6006c003801f14e5006e70b8af6803300240178019000b14fc04f80048033002430a802920be3112009c02b00320024017801700060034009855b013d004e11087150012185400286250882004c00d801f8e3a) (ReplayFast.packedGroup 0 0x60044002800102be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40197 : (runProg 6 (evenMask 217) (s40197,get4 s40197 0) p40197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h47 h56 h64 h68 h76 h84 h87 h90 h91 h98 h102 h107 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40197 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7320,(R u1 Z4 1)⟩,⟨Z833,(R (R Z4934 u56 56) u120 120),Z833,Z833⟩,⟨Z1829,(R Z5637 u127 127),Z1829,Z1829⟩,⟨Z2655,Z6384,Z2655,Z2655⟩⟩,⟨⟨(R u102 Z288 102),Z3780,Z7518,(R u102 Z288 102)⟩,⟨Z1076,Z5229,Z1076,Z1076⟩,⟨(R (R Z2054 u38 38) u56 56),Z5777,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2840,(R Z6562 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4111 u56 56) u120 120),(R Z7696 u28 28),(R u76 Z470 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5423 u91 91),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2264 u12 12),(R (R Z5854 u56 56) u120 120),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3114,Z6920,Z3114,Z3114⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4579 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1614,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z1614,Z1614⟩,⟨(R Z2480 u64 64),Z6192,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3372,Z7121,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7375 u98 98),(R u65 Z26 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z4976 u56 56) u120 120),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z5669 u56 56) u120 120),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u20 Z2676 20),Z6428,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R Z7568 u28 28),(R u71 Z322 71)⟩,⟨Z1105,Z5254,Z1105,Z1105⟩,⟨(R u57 Z2099 57),(R Z5796 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2940 57),(R Z6602 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4319 u91 91),(R Z7735 u28 28),(R u76 Z576 76)⟩,⟨Z1447,(R Z5441 u91 91),Z1447,Z1447⟩,⟨(R u47 Z2296 47),Z6036,(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6952,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z705,(R (R (R Z4612 u56 56) u107 107) u120 120),Z705,Z705⟩,⟨Z1653,Z5543,Z1653,Z1653⟩,⟨(R u121 Z2535 121),Z6240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3422,Z7169,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,Z7439,(R u1 Z42 1)⟩,⟨(R Z943 u3 3),Z5030,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1923,Z5691,Z1923,Z1923⟩,⟨Z2723,Z6476,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z343 7),Z3866,(R Z7593 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2154,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2154,Z2154⟩,⟨(R u121 Z2958 121),Z6668,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z606,Z4371,(R Z7759 u28 28),Z606⟩,⟨Z1497,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1497,Z1497⟩,⟨(R u62 Z2351 62),Z6074,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3207 126),Z7002,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4656,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u98 98),(R (R Z5569 u56 56) u120 120),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2581 u58 58),Z6300,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3458,(R Z7228 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3732,Z7490,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1027,(R Z5209 u91 91),Z1027,Z1027⟩,⟨(R u7 Z1987 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2772,Z6518,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z415 65),(R Z3939 u107 107),Z7629,(R u65 Z415 65)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5298,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u47 Z2202 47),(R (R Z5835 u56 56) u120 120),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 Z3031 57),Z6887,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z649,(R (R Z4459 u56 56) u120 120),(R Z7798 u98 98),Z649⟩,⟨Z1560,(R Z5488 u91 91),Z1560,Z1560⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6132 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3323,Z7069,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z791 76),(R Z4708 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1792,(R Z5597 u127 127),Z1792,Z1792⟩,⟨Z2623,Z6348,Z2623,Z2623⟩,⟨Z3521,(R Z7268 u98 98),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,Z7326,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z4954 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1834 4),Z5643,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z6398,Z2660,Z2660⟩⟩,⟨⟨(R u102 Z292 102),Z3786,(R (R Z7523 u28 28) u98 98),(R u102 Z292 102)⟩,⟨Z1083,Z5237,Z1083,Z1083⟩,⟨Z2061,(R (R Z5783 u56 56) u120 120),Z2061,Z2061⟩,⟨(R Z2849 u56 56),(R Z6570 u98 98),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4120 u127 127),(R Z7705 u98 98),(R u76 Z481 76)⟩,⟨Z1353,(R Z5427 u91 91),Z1353,Z1353⟩,⟨Z2279,(R Z5859 u127 127),Z2279,Z2279⟩,⟨Z3118,(R Z6924 u98 98),Z3118,Z3118⟩⟩,⟨⟨Z684,(R Z4591 u107 107),Z684,Z684⟩,⟨Z1633,Z5513,Z1633,Z1633⟩,⟨Z2498,(R Z6204 u98 98),Z2498,Z2498⟩,⟨Z3378,(R Z7130 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,Z7398,(R u65 Z30 65)⟩,⟨Z909,Z4985,Z909,Z909⟩,⟨Z1888,(R Z5673 u107 107),Z1888,Z1888⟩,⟨(R u20 Z2686 20),Z6436,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z329 71),Z3835,(R Z7578 u28 28),(R u71 Z329 71)⟩,⟨Z1114,Z5269,Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R (R Z5801 u107 107) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R Z6628 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4334 u91 91) u107 107),(R Z7740 u28 28),(R u76 Z584 76)⟩,⟨(R Z1469 u30 30),(R Z5446 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 Z2308 47),Z6046,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6966,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z4620 u107 107) u127 127),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1657,(R Z5550 u127 127),Z1657,Z1657⟩,⟨(R u121 Z2544 121),(R Z6254 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3428,Z7179,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R Z7451 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5037,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u102 Z1965 102),Z5696,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2735,Z6492,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),Z3875,Z7599,(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5286,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u58 58),(R (R Z5820 u56 56) u120 120),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2962 121),Z6682,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4391,(R Z7765 u28 28),Z621⟩,⟨(R u126 Z1535 126),(R (R Z5474 u91 91) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2364 62),Z6084,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u47 Z3230 47),Z7020,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨Z773,(R (R Z4664 u56 56) u120 120),Z773,Z773⟩,⟨Z1732,(R Z5576 u127 127),Z1732,Z1732⟩,⟨(R Z2586 u58 58),(R Z6310 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3472,Z7244,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3741,Z7496,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z5214 u91 91),Z1046,Z1046⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5764,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6530,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4071,(R Z7643 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5302 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2213,Z5839,Z2213,Z2213⟩,⟨(R u121 Z3046 121),(R Z6891 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z653,(R (R Z4502 u56 56) u120 120),(R Z7806 u98 98),Z653⟩,⟨Z1568,(R Z5492 u91 91),Z1568,Z1568⟩,⟨(R u47 Z2411 47),Z6148,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3327,(R Z7074 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z798,(R (R Z4722 u56 56) u120 120),Z798,Z798⟩,⟨Z1814,Z5611,Z1814,Z1814⟩,⟨Z2635,Z6356,Z2635,Z2635⟩,⟨Z3531,Z7276,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3609,Z7344,(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z854 65),(R Z4959 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1839,(R Z5649 u127 127),Z1839,Z1839⟩,⟨Z2664,Z6408,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z305 7),Z3801,(R Z7529 u28 28),(R u7 Z305 7)⟩,⟨Z1092,Z5241,Z1092,Z1092⟩,⟨(R Z2081 u120 120),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6580,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z512,Z4223,Z7716,Z512⟩,⟨Z1360,(R Z5431 u91 91),Z1360,Z1360⟩,⟨(R u76 Z2283 76),(R (R Z5866 u56 56) u120 120),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3123,Z6934,Z3123,Z3123⟩⟩,⟨⟨Z695,(R Z4596 u107 107),Z695,Z695⟩,⟨Z1639,Z5517,Z1639,Z1639⟩,⟨(R Z2503 u111 111),Z6214,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3385,(R Z7147 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7412,(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4999 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5679 u107 107) u127 127),Z1897,Z1897⟩,⟨Z2706,Z6448,Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3854,Z7584,(R u7 (R u4 Z335 4) 7)⟩,⟨Z1119,Z5273,Z1119,Z1119⟩,⟨Z2136,(R (R Z5806 u107 107) u127 127),Z2136,Z2136⟩,⟨(R u121 Z2950 121),Z6638,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4344 u91 91),(R (R Z7744 u28 28) u98 98),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1475,(R Z5452 u91 91),Z1475,Z1475⟩,⟨Z2330,Z6054,Z2330,Z2330⟩,⟨(R u126 Z3199 126),Z6978,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4635,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6266,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3445,Z7204,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3703,(R Z7461 u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 (R u4 Z976 4) 20),(R (R Z5044 u56 56) u120 120),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u102 (R Z1973 u98 98) 102),(R (R Z5702 u56 56) u120 120),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨Z2745,Z6500,Z2745,Z2745⟩⟩,⟨⟨(R Z386 u68 68),Z3879,Z7604,(R Z386 u68 68)⟩,⟨(R u7 Z1149 7),Z5290,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u98 98),(R (R Z5825 u56 56) u120 120),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6694,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z629,(R (R Z4412 u56 56) u120 120),(R Z7772 u98 98),Z629⟩,⟨(R u126 Z1546 126),(R (R Z5479 u91 91) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),Z6106,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3303 126),Z7048,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z781 u12 12),Z4680,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1765,(R Z5583 u127 127),Z1765,Z1765⟩,⟨(R Z2607 u98 98),(R Z6320 u98 98),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3501,(R Z7250 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z261,Z3754,Z7503,Z261⟩,⟨Z1056,(R Z5218 u91 91),Z1056,Z1056⟩,⟨(R u71 Z2010 71),Z5768,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6538 u28 28) u98 98),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4087 u107 107),(R Z7650 u28 28),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5308,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2245,(R (R Z5844 u56 56) u120 120),Z2245,Z2245⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6895,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z659,(R Z4555 u107 107),(R Z7814 u98 98),Z659⟩,⟨Z1579,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1579,Z1579⟩,⟨(R u47 Z2423 47),Z6164,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3337,Z7090,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1818,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1818,Z1818⟩,⟨Z2642,(R Z6362 u28 28),Z2642,Z2642⟩,⟨Z3563,Z7296,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z7357 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z868 20),Z4966,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1861,(R Z5663 u107 107),Z1861,Z1861⟩,⟨Z2669,(R Z6418 u98 98),Z2669,Z2669⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3808,Z7557,(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1101 u30 30),(R Z5246 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2091 57),(R Z5792 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6588,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4244 u56 56) u120 120),Z7729,(R Z519 u3 3)⟩,⟨(R Z1365 u28 28),(R Z5437 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2287 76),(R Z5871 u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6939,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z701,(R Z4607 u107 107),Z701,Z701⟩,⟨Z1646,Z5524,Z1646,Z1646⟩,⟨Z2507,Z6228,Z2507,Z2507⟩,⟨Z3412,Z7156,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3656,Z7421,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 Z921 20),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u102 Z1903 102),(R Z5686 u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6460,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3861,(R (R Z7589 u28 28) u98 98),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1126,(R Z5277 u107 107),Z1126,Z1126⟩,⟨Z2145,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2145,Z2145⟩,⟨(R u121 Z2954 121),Z6656,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z7750 u28 28),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1487,(R Z5466 u91 91),Z1487,Z1487⟩,⟨(R Z2345 u111 111),(R Z6062 u28 28),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u126 Z3203 126),(R Z6994 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4646 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5562,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,Z6280,Z2570,Z2570⟩,⟨Z3452,(R Z7219 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3715,Z7479,(R u20 (R u4 Z160 4) 20)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z5051 u56 56) u120 120),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1977,(R Z5753 u107 107),Z1977,Z1977⟩,⟨Z2767,Z6508,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z396 1),Z3883,Z7616,(R u1 Z396 1)⟩,⟨(R u20 Z1193 20),Z5294,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u47 Z2194 47),(R Z5831 u127 127),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3021 57),Z6712,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z638,Z4439,Z7781,Z638⟩,⟨Z1556,(R Z5484 u91 91),Z1556,Z1556⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6124,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3319,Z7059,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4699 u56 56) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1787 u3 3),Z5588,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2612 u98 98),Z6330,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3512,(R Z7255 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3763,Z7513,(R Z271 u38 38)⟩,⟨(R Z1072 u87 87),Z5222,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u71 Z2022 71),(R Z5773 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2836,(R Z6550 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u26 Z459 26),Z4096,(R Z7690 u28 28),(R u26 Z459 26)⟩,⟨(R u121 Z1279 121),(R Z5312 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z5849 u127 127),Z2253,Z2253⟩,⟨Z3103,Z6900,Z3103,Z3103⟩⟩,⟨⟨(R Z673 u30 30),Z4567,Z7829,(R Z673 u30 30)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R (R Z5503 u56 56) u91 91) u120 120),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u47 Z2458 47),Z6180,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3352,Z7102,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),Z4927,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z5633,Z1823,Z1823⟩,⟨Z2647,(R Z6372 u98 98),Z2647,Z2647⟩,⟨Z3569,Z7302,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7322 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4936 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z5638,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2656,Z6386,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z289 102),Z3782,Z7520,(R u102 Z289 102)⟩,⟨Z1077,Z5231,Z1077,Z1077⟩,⟨(R Z2055 u56 56),(R Z5778 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2842,(R Z6563 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z473,(R (R Z4112 u56 56) u120 120),Z7699,Z473⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5424 u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2266 u12 12),(R Z5856 u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3115,Z6921,Z3115,Z3115⟩⟩,⟨⟨Z679,(R (R Z4580 u56 56) u120 120),Z679,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5508 u91 91) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2491,(R Z6194 u28 28),Z2491,Z2491⟩,⟨Z3373,Z7123,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z7378,(R u65 Z27 65)⟩,⟨(R u26 Z881 26),(R Z4978 u127 127),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1869 u68 68),Z5670,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2680,Z6430,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),Z3824,Z7569,(R u71 Z324 71)⟩,⟨Z1106,(R (R Z5255 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2105,(R Z5798 u107 107),Z2105,Z2105⟩,⟨(R u57 Z2941 57),(R Z6610 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4330 u91 91),(R Z7736 u28 28),(R u76 Z578 76)⟩,⟨Z1459,(R (R Z5442 u91 91) u127 127),Z1459,Z1459⟩,⟨(R u47 Z2299 47),Z6038,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u62 Z3181 62),Z6955,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4614 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1654,Z5544,Z1654,Z1654⟩,⟨(R u121 Z2538 121),Z6244,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3424,Z7173,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R (R Z7445 u28 28) u98 98),(R u1 Z43 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5033 u56 56) u120 120),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u102 Z1953 102),(R Z5692 u127 127),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2726,Z6480,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z344 7),Z3868,(R Z7595 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z5283 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2157 u58 58),(R (R Z5816 u107 107) u127 127),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2959 121),Z6672,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z609,Z4372,(R Z7761 u28 28),Z609⟩,⟨Z1498,(R Z5471 u91 91),Z1498,Z1498⟩,⟨(R u62 Z2354 62),Z6075,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3208 126),(R Z7009 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z754 u111 111),Z4660,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1714,(R Z5571 u127 127),Z1714,Z1714⟩,⟨(R Z2582 u58 58),Z6304,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3469,(R Z7238 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3733,(R Z7491 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R Z5210 u91 91),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5759 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2777 62),Z6520,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3963 u56 56) u120 120),Z7632,(R u65 Z418 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5299,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u47 Z2206 47),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨(R u57 Z3032 57),Z6888,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z650,(R (R Z4460 u56 56) u120 120),(R Z7799 u98 98),Z650⟩,⟨Z1564,(R Z5489 u91 91),Z1564,Z1564⟩,⟨(R u47 Z2402 47),Z6136,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3324,Z7070,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4711 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1794,(R Z5608 u107 107),Z1794,Z1794⟩,⟨Z2629,Z6350,Z2629,Z2629⟩,⟨Z3522,(R Z7270 u98 98),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,Z7327,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4956 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),(R (R Z5644 u56 56) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z6400,Z2661,Z2661⟩⟩,⟨⟨(R u102 Z293 102),Z3787,(R Z7524 u28 28),(R u102 Z293 102)⟩,⟨Z1086,(R Z5238 u107 107),Z1086,Z1086⟩,⟨(R u102 Z2067 102),Z5784,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2850 u56 56),(R Z6572 u98 98),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z484,(R Z4195 u91 91),(R Z7708 u98 98),Z484⟩,⟨Z1355,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1355,Z1355⟩,⟨Z2280,(R (R Z5860 u56 56) u120 120),Z2280,Z2280⟩,⟨Z3119,Z6925,Z3119,Z3119⟩⟩,⟨⟨Z686,(R Z4592 u107 107),Z686,Z686⟩,⟨Z1634,Z5514,Z1634,Z1634⟩,⟨Z2500,Z6206,Z2500,Z2500⟩,⟨Z3380,(R Z7132 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,Z7399,(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4988 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),(R Z5674 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2694,Z6442,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),Z3837,Z7579,(R u71 Z331 71)⟩,⟨Z1115,Z5270,Z1115,Z1115⟩,⟨(R u121 Z2126 121),(R Z5803 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6632,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4336 u91 91) u107 107),(R (R Z7741 u28 28) u98 98),(R u76 Z585 76)⟩,⟨(R Z1470 u30 30),(R Z5447 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u47 Z2310 47),Z6048,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u126 Z3195 126),Z6967,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4624,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1658,(R Z5551 u107 107),Z1658,Z1658⟩,⟨(R u121 Z2547 121),(R Z6256 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3430,Z7195,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,Z7454,(R u65 Z67 65)⟩,⟨(R u20 Z971 20),(R (R Z5039 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 Z1966 102),(R Z5697 u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2740,(R Z6494 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z368 71),Z3876,Z7600,(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z5287,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u58 58),Z5821,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z2963 121),Z6684,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,Z4392,(R Z7768 u28 28),Z623⟩,⟨(R u126 Z1536 126),(R (R Z5475 u91 91) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2367 62),Z6086,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u47 Z3231 47),Z7032,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z774,Z4666,Z774,Z774⟩,⟨(R Z1734 u38 38),(R (R Z5578 u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2587,(R Z6312 u28 28),Z2587,Z2587⟩,⟨Z3475,Z7246,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3742,Z7497,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R Z5215 u91 91),Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2803 126),Z6532,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4082,(R Z7645 u28 28),(R u65 Z427 65)⟩,⟨Z1235,Z5303,Z1235,Z1235⟩,⟨Z2242,(R (R Z5840 u56 56) u120 120),Z2242,Z2242⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6892,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z654,(R (R Z4503 u56 56) u120 120),(R Z7808 u98 98),Z654⟩,⟨Z1574,(R (R Z5493 u91 91) u127 127),Z1574,Z1574⟩,⟨(R u47 Z2413 47),Z6150,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3328,Z7075,Z3328,Z3328⟩⟩,⟨⟨Z799,(R (R Z4723 u56 56) u120 120),Z799,Z799⟩,⟨(R Z1815 u107 107),(R (R Z5614 u56 56) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2637,Z6358,Z2637,Z2637⟩,⟨Z3533,Z7283,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R Z7353 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4960 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1849,(R (R Z5650 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2665,(R Z6410 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z3803,(R Z7530 u28 28),(R u7 Z306 7)⟩,⟨Z1095,Z5242,Z1095,Z1095⟩,⟨Z2083,(R Z5788 u127 127),Z2083,Z2083⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6582,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4236,Z7723,(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1362 u28 28),(R Z5433 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2284 76),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3124,Z6935,Z3124,Z3124⟩⟩,⟨⟨Z696,(R Z4600 u107 107),Z696,Z696⟩,⟨Z1640,(R (R Z5518 u56 56) u120 120),Z1640,Z1640⟩,⟨(R Z2504 u111 111),Z6216,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3386,(R Z7148 u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7413 u28 28),Z35⟩,⟨(R (R Z916 u84 84) u90 90),Z5015,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),Z5680,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6450,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z3858,Z7586,(R u7 Z336 7)⟩,⟨Z1123,(R (R Z5274 u56 56) u120 120),Z1123,Z1123⟩,⟨Z2140,(R Z5807 u107 107),Z2140,Z2140⟩,⟨(R u121 Z2951 121),Z6646,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4347 u91 91),(R (R Z7746 u28 28) u98 98),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1476,(R (R Z5453 u91 91) u127 127),Z1476,Z1476⟩,⟨Z2339,Z6056,Z2339,Z2339⟩,⟨(R u126 Z3200 126),Z6983,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z4636,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u1 Z1668 1),(R (R Z5558 u107 107) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z6268,Z2560,Z2560⟩,⟨Z3446,Z7216,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R Z7464 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z977 20),(R Z5046 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u102 Z1974 102),(R (R Z5705 u56 56) u120 120),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2761,(R Z6502 u98 98),Z2761,Z2761⟩⟩,⟨⟨Z387,Z3880,(R Z7605 u98 98),Z387⟩,⟨Z1182,(R Z5291 u127 127),Z1182,Z1182⟩,⟨(R Z2187 u98 98),(R Z5827 u127 127),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6698,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z631,(R Z4420 u127 127),Z7777,Z631⟩,⟨(R Z1547 u90 90),(R (R (R Z5480 u91 91) u107 107) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6112,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u126 Z3306 126),Z7055,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z782,(R (R Z4683 u56 56) u120 120),Z782,Z782⟩,⟨Z1767,(R (R Z5584 u56 56) u120 120),Z1767,Z1767⟩,⟨Z2608,Z6322,Z2608,Z2608⟩,⟨Z3503,(R Z7251 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z268,Z3756,Z7505,Z268⟩,⟨Z1058,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1058,Z1058⟩,⟨(R u71 Z2013 71),Z5770,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2816 126),(R Z6542 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,Z4090,Z7668,Z440⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5309 u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2247,(R Z5846 u127 127),Z2247,Z2247⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6896,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z661,(R Z4556 u107 107),Z7823,Z661⟩,⟨Z1582,(R (R Z5498 u91 91) u127 127),Z1582,Z1582⟩,⟨(R u47 Z2425 47),Z6168,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3339,Z7096,Z3339,Z3339⟩⟩,⟨⟨Z808,(R (R (R Z4728 u56 56) u120 120) u127 127),Z808,Z808⟩,⟨Z1819,(R (R Z5629 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2644,(R Z6364 u28 28),Z2644,Z2644⟩,⟨Z3564,Z7298,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7360 u28 28),(R u65 Z23 65)⟩,⟨(R u26 Z873 26),(R Z4970 u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1865 u98 98),Z5665,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u20 Z2670 20),(R Z6420 u98 98),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z318 71),Z3809,Z7559,(R u71 Z318 71)⟩,⟨(R Z1102 u30 30),Z5248,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2093 57),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6594,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4252 u127 127),Z7732,(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1366 u28 28),(R Z5438 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2288 76),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6941,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z702,(R Z4608 u107 107),Z702,Z702⟩,⟨Z1649,(R (R Z5529 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3413,Z7163,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3661,(R Z7424 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 Z922 20),(R Z5027 u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1905 102),Z5687,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2719,(R Z6464 u98 98),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3862,(R Z7590 u28 28),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1127,(R Z5278 u107 107),Z1127,Z1127⟩,⟨Z2147,(R Z5812 u107 107),Z2147,Z2147⟩,⟨(R u121 Z2955 121),Z6658,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z7752 u28 28),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1490,(R Z5467 u91 91),Z1490,Z1490⟩,⟨Z2346,(R Z6064 u28 28),Z2346,Z2346⟩,⟨(R u126 Z3204 126),(R Z6996 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4647 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R (R Z5563 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2573,Z6286,Z2573,Z2573⟩,⟨Z3454,Z7220,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3716,Z7484,(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z5054 u56 56) u120 120),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R u7 Z1981 7),(R Z5754 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2769,Z6512,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z398 1),Z3886,Z7623,(R u1 Z398 1)⟩,⟨(R u20 Z1199 20),(R (R Z5295 u56 56) u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u47 Z2196 47),(R (R Z5832 u56 56) u120 120),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z644,Z4440,Z7787,Z644⟩,⟨Z1557,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1557,Z1557⟩,⟨(R u126 Z2390 126),Z6126,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3320,(R Z7060 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z787,(R (R Z4700 u56 56) u120 120),Z787,Z787⟩,⟨(R Z1788 u3 3),(R Z5589 u107 107),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2613,Z6332,Z2613,Z2613⟩,⟨Z3515,Z7258,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3775,(R Z7514 u98 98),(R Z272 u38 38)⟩,⟨(R Z1073 u87 87),Z5225,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨Z2837,(R Z6552 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u26 Z460 26),Z4100,(R Z7692 u28 28),(R u26 Z460 26)⟩,⟨(R u121 Z1280 121),(R Z5419 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,(R (R Z5850 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3104,Z6901,Z3104,Z3104⟩⟩,⟨⟨(R Z675 u30 30),Z4574,Z7835,(R Z675 u30 30)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z5504 u91 91),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u47 Z2459 47),Z6184,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3353,Z7103,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),Z4929,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1825 4),Z5634,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,Z6374,Z2648,Z2648⟩,⟨Z3570,Z7308,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z7323,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4952 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,(R (R Z5640 u56 56) u120 120),Z1832,Z1832⟩,⟨Z2658,Z6394,Z2658,Z2658⟩⟩,⟨⟨Z290,Z3783,Z7521,Z290⟩,⟨Z1079,(R (R Z5232 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u102 Z2057 102),(R (R Z5780 u56 56) u120 120),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2843,(R Z6566 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z477 76),Z4114,Z7701,(R u76 Z477 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5425 u91 91),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2267 u12 12),(R (R Z5857 u56 56) u120 120),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3116,(R Z6922 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z680,Z4582,Z680,Z680⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5509,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2495,(R Z6196 u28 28),Z2495,Z2495⟩,⟨Z3375,Z7124,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7379,(R u65 Z28 65)⟩,⟨(R u26 Z882 26),Z4981,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z5671 u127 127),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u20 Z2681 20),Z6432,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z326 71),Z3830,Z7572,(R u71 Z326 71)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2944 57),(R Z6614 u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4331 u91 91),(R Z7737 u28 28),(R u76 Z579 76)⟩,⟨Z1461,(R Z5444 u91 91),Z1461,Z1461⟩,⟨Z2300,Z6040,Z2300,Z2300⟩,⟨(R u62 Z3182 62),(R Z6961 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4618 u107 107) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1655,Z5545,Z1655,Z1655⟩,⟨(R u121 Z2541 121),Z6248,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3425,Z7175,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R Z7446 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5035 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u102 Z1954 102),Z5693,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2731,Z6486,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z362 71),Z3873,(R Z7596 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R (R Z5284 u107 107) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2159 u58 58),Z5817,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2960 121),Z6674,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z618,Z4383,(R Z7762 u28 28),Z618⟩,⟨Z1499,(R (R Z5472 u91 91) u127 127),Z1499,Z1499⟩,⟨(R u62 Z2358 62),Z6076,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3209 126),Z7017,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z758,(R (R Z4662 u56 56) u120 120),Z758,Z758⟩,⟨Z1720,(R (R Z5574 u56 56) u120 120),Z1720,Z1720⟩,⟨(R Z2584 u58 58),Z6306,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3470,(R Z7240 u98 98),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3735,Z7492,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,(R Z5212 u91 91),Z1038,Z1038⟩,⟨(R u47 (R u7 Z1992 7) 47),(R (R Z5760 u107 107) u127 127),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u62 Z2781 62),Z6526,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4055,Z7636,(R u65 Z421 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5300 u56 56) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u47 Z2207 47),(R Z5837 u127 127),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3033 57),Z6889,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z651,(R Z4467 u127 127),(R Z7801 u98 98),Z651⟩,⟨Z1565,(R Z5490 u91 91),Z1565,Z1565⟩,⟨(R u47 Z2404 47),Z6142,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3325,Z7071,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z4712 u56 56) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1797,Z5609,Z1797,Z1797⟩,⟨Z2632,Z6352,Z2632,Z2632⟩,⟨Z3524,Z7273,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,Z7332,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4957 u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1837 4),(R Z5646 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,Z6404,Z2662,Z2662⟩⟩,⟨⟨Z294,Z3789,(R Z7526 u28 28),Z294⟩,⟨Z1088,Z5239,Z1088,Z1088⟩,⟨(R u102 Z2069 102),(R Z5785 u127 127),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2851,Z6574,Z2851,Z2851⟩⟩,⟨⟨(R Z491 u90 90),Z4199,Z7713,(R Z491 u90 90)⟩,⟨Z1358,(R Z5429 u91 91),Z1358,Z1358⟩,⟨(R u76 Z2281 76),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3120,Z6927,Z3120,Z3120⟩⟩,⟨⟨Z689,(R Z4594 u107 107),Z689,Z689⟩,⟨Z1637,Z5515,Z1637,Z1637⟩,⟨(R Z2501 u111 111),Z6208,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3382,(R Z7135 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7400,(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4990 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2695,Z6444,Z2695,Z2695⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3839,Z7581,(R (R u71 Z333 71) u87 87)⟩,⟨Z1116,Z5271,Z1116,Z1116⟩,⟨(R u121 Z2128 121),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6634,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4340 u91 91),(R (R Z7742 u28 28) u98 98),(R u76 Z588 76)⟩,⟨(R Z1471 u30 30),(R Z5450 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,Z6050,Z2320,Z2320⟩,⟨(R u126 Z3197 126),(R Z6972 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4627,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5552 u107 107),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6260,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3441,Z7202,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,Z7456,(R u65 Z69 65)⟩,⟨(R u20 (R u4 Z973 4) 20),Z5042,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u102 (R Z1971 u98 98) 102),(R (R Z5699 u56 56) u120 120),(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨Z2741,(R Z6496 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z369 71),Z3877,Z7601,(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),Z5288,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u98 98),(R Z5822 u127 127),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u121 Z2964 121),Z6686,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z625,Z4399,(R Z7769 u98 98),Z625⟩,⟨(R u126 Z1541 126),(R (R Z5477 u91 91) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2370 u38 38),Z6100,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3233 u64 64),Z7037,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4671 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1735 u38 38),(R Z5580 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2590,Z6316,Z2590,Z2590⟩,⟨Z3477,(R Z7248 u28 28),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3750,Z7499,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R Z5216 u91 91),Z1049,Z1049⟩,⟨(R u47 (R u7 Z1997 7) 47),Z5766,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6534 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4084,(R Z7646 u28 28),(R u65 Z428 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5304 u56 56) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2243,Z5841,Z2243,Z2243⟩,⟨Z3071,(R Z6893 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z656,(R (R Z4504 u56 56) u120 120),(R Z7810 u98 98),Z656⟩,⟨Z1577,(R Z5494 u91 91),Z1577,Z1577⟩,⟨(R u47 Z2418 47),Z6152,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3331,Z7077,Z3331,Z3331⟩⟩,⟨⟨Z800,(R (R Z4724 u56 56) u120 120),Z800,Z800⟩,⟨(R Z1816 u107 107),(R Z5616 u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2638,Z6359,Z2638,Z2638⟩,⟨Z3534,Z7294,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R (R Z7354 u28 28) u98 98),(R u65 Z20 65)⟩,⟨Z859,(R (R (R Z4963 u56 56) u91 91) u120 120),Z859,Z859⟩,⟨Z1850,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1850,Z1850⟩,⟨Z2666,(R Z6412 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z309 7),Z3805,Z7537,(R u7 Z309 7)⟩,⟨(R Z1097 u30 30),Z5243,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5789 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2874 u87 87) u120 120),Z6584,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4240,Z7725,(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1363 u28 28),(R Z5435 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,(R (R Z5869 u56 56) u120 120),Z2285,Z2285⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6937,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z699,(R Z4603 u107 107),Z699,Z699⟩,⟨Z1641,Z5519,Z1641,Z1641⟩,⟨(R Z2505 u111 111),Z6218,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3388,Z7153,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,Z7416,(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R (R Z5018 u56 56) u120 120),Z917,Z917⟩,⟨(R u102 Z1900 102),Z5683,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6452,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z3859,Z7587,(R u7 Z337 7)⟩,⟨Z1124,Z5275,Z1124,Z1124⟩,⟨Z2141,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2141,Z2141⟩,⟨(R u121 Z2952 121),Z6648,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4348 u91 91),(R Z7748 u28 28),(R u76 Z595 76)⟩,⟨Z1484,(R (R Z5464 u91 91) u107 107),Z1484,Z1484⟩,⟨(R Z2342 u111 111),Z6058,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u126 Z3201 126),Z6985,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z4639 u56 56) u120 120),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u1 Z1672 1),Z5559,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2564,Z6272,Z2564,Z2564⟩,⟨Z3449,(R Z7217 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,Z7469,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R Z5048 u56 56) u120 120),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2764,(R Z6504 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z389 1),Z3881,Z7613,(R u1 Z389 1)⟩,⟨(R u20 Z1183 20),Z5292,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2188 u98 98),Z5828,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u57 Z3019 57),Z6700,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z632,Z4423,Z7778,Z632⟩,⟨Z1553,(R Z5481 u91 91),Z1553,Z1553⟩,⟨(R u126 Z2384 126),Z6118,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7056,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4684 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1773,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1773,Z1773⟩,⟨(R Z2610 u98 98),Z6324,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3505,(R Z7252 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3759,Z7508,(R Z269 u38 38)⟩,⟨Z1067,(R Z5220 u91 91),Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6544 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u26 Z446 26),Z4092,(R Z7688 u28 28),(R u26 Z446 26)⟩,⟨(R u57 Z1248 57),(R (R Z5310 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R (R Z5847 u56 56) u120 120),Z2248,Z2248⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6897,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,Z4562,Z7825,Z663⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u47 Z2427 47),Z6172,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3341,(R Z7097 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z811,(R Z4922 u91 91),Z811,Z811⟩,⟨Z1820,(R Z5631 u127 127),Z1820,Z1820⟩,⟨Z2645,Z6368,Z2645,Z2645⟩,⟨Z3566,(R Z7299 u98 98),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7370 u98 98),(R u65 Z24 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4971,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5666,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2674,Z6422,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z319 71),Z3811,Z7566,(R u71 Z319 71)⟩,⟨Z1103,(R Z5249 u107 107),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z5794 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2938 57),Z6596,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4315 u91 91),(R (R Z7733 u28 28) u98 98),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),(R Z5439 u91 91),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2289 u107 107),Z6030,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6947,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z703,(R (R (R Z4610 u56 56) u107 107) u120 120),Z703,Z703⟩,⟨Z1650,(R Z5531 u127 127),Z1650,Z1650⟩,⟨(R u57 Z2512 57),Z6234,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3415,Z7165,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7427,(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R (R Z5028 u107 107) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1911,Z5689,Z1911,Z1911⟩,⟨Z2720,Z6468,Z2720,Z2720⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3863,(R Z7591 u28 28),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1128,(R Z5279 u107 107),Z1128,Z1128⟩,⟨Z2149,(R (R Z5813 u107 107) u127 127),Z2149,Z2149⟩,⟨(R u121 Z2956 121),Z6660,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z7753 u28 28),Z599⟩,⟨Z1495,(R Z5468 u91 91),Z1495,Z1495⟩,⟨(R Z2347 u111 111),Z6068,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u126 Z3205 126),(R Z6997 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4648 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5565 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6292,Z2576,Z2576⟩,⟨Z3455,Z7222,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z194,Z3725,Z7485,Z194⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5055 u56 56) u120 120) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1984 7),(R Z5755 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2770,Z6514,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z404 1),Z3899,Z7626,(R u1 Z404 1)⟩,⟨(R Z1206 u56 56),Z5296,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2198,Z5833,Z2198,Z2198⟩,⟨(R u57 Z3029 57),Z6885,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z646,Z4443,Z7792,Z646⟩,⟨Z1558,(R Z5486 u91 91),Z1558,Z1558⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6128,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3321,Z7061,Z3321,Z3321⟩⟩,⟨⟨Z788,(R Z4706 u127 127),Z788,Z788⟩,⟨(R Z1790 u3 3),Z5591,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2619,Z6334,Z2619,Z2619⟩,⟨Z3517,Z7261,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z285,Z3776,Z7515,Z285⟩,⟨Z1074,Z5227,Z1074,Z1074⟩,⟨(R Z2052 u38 38),Z5775,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2838,(R Z6554 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R Z462 u12 12),Z4108,(R Z7693 u28 28),(R Z462 u12 12)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5421 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2256,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2256,Z2256⟩,⟨Z3105,Z6918,Z3105,Z3105⟩⟩,⟨⟨(R Z676 u30 30),Z4576,Z7836,(R Z676 u30 30)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R Z5505 u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u47 Z2461 47),Z6188,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3355,Z7105,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z825 1),Z4931,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1827 4),(R (R Z5635 u56 56) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z6376,Z2649,Z2649⟩,⟨Z3572,Z7309,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7325,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z4953 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R Z5642 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,Z6395,Z2659,Z2659⟩⟩,⟨⟨(R u102 Z291 102),Z3784,(R Z7522 u28 28),(R u102 Z291 102)⟩,⟨Z1082,(R Z5234 u127 127),Z1082,Z1082⟩,⟨(R u102 Z2058 102),(R Z5782 u127 127),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2848 u56 56),(R Z6568 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4119 u127 127),Z7703,(R u76 Z479 76)⟩,⟨Z1352,(R Z5426 u91 91),Z1352,Z1352⟩,⟨(R Z2268 u12 12),Z5858,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3117,Z6923,Z3117,Z3117⟩⟩,⟨⟨Z683,(R Z4587 u127 127),Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5511,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2497,Z6200,Z2497,Z2497⟩,⟨Z3376,Z7126,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7390,(R u65 Z29 65)⟩,⟨Z897,Z4984,Z897,Z897⟩,⟨Z1871,(R Z5672 u107 107),Z1871,Z1871⟩,⟨(R u20 Z2682 20),Z6434,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z327 71),Z3833,Z7573,(R u71 Z327 71)⟩,⟨Z1113,(R Z5268 u107 107),Z1113,Z1113⟩,⟨(R u121 Z2117 121),(R Z5800 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z6622 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4332 u91 91),(R Z7739 u28 28),(R u76 Z582 76)⟩,⟨Z1464,(R (R Z5445 u91 91) u107 107),Z1464,Z1464⟩,⟨Z2302,Z6044,Z2302,Z2302⟩,⟨(R u62 Z3191 62),Z6964,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4619 u107 107) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,(R (R Z5548 u56 56) u120 120),Z1656,Z1656⟩,⟨(R u121 Z2542 121),Z6252,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3427,(R Z7178 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R Z7448 u28 28),(R u1 Z45 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z5036,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u102 Z1960 102),(R (R Z5695 u56 56) u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2732,Z6488,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z363 71),Z3874,Z7598,(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5285,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),Z5819,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2961 121),Z6676,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,(R Z4387 u107 107),(R Z7764 u28 28),Z620⟩,⟨(R u126 Z1530 126),(R (R Z5473 u91 91) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2360 62),Z6080,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3210 126),Z7018,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z772,(R (R Z4663 u56 56) u120 120),Z772,Z772⟩,⟨Z1726,Z5575,Z1726,Z1726⟩,⟨(R Z2585 u58 58),Z6308,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3471,Z7241,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3739,Z7494,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R (R Z5213 u91 91) u107 107),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5762,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),Z6528,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4064 u91 91),Z7639,(R u65 Z422 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5301,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u47 Z2208 47),Z5838,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u57 Z3034 57),Z6890,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,Z4500,(R Z7803 u98 98),Z652⟩,⟨Z1566,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1566,Z1566⟩,⟨(R u47 Z2407 47),Z6144,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3326,Z7073,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z797 76),(R Z4720 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1813 u107 107),Z5610,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2634,Z6354,Z2634,Z2634⟩,⟨Z3528,Z7274,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R Z7333 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4958 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1838 4),(R (R Z5647 u56 56) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,Z6406,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z304 7),Z3792,(R Z7527 u28 28),(R u7 Z304 7)⟩,⟨Z1089,Z5240,Z1089,Z1089⟩,⟨(R u102 Z2071 102),(R (R Z5786 u56 56) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2863,Z6576,Z2863,Z2863⟩⟩,⟨⟨Z493,Z4215,Z7714,Z493⟩,⟨Z1359,(R (R Z5430 u91 91) u127 127),Z1359,Z1359⟩,⟨Z2282,(R (R Z5863 u56 56) u120 120),Z2282,Z2282⟩,⟨Z3121,Z6933,Z3121,Z3121⟩⟩,⟨⟨Z693,(R Z4595 u107 107),Z693,Z693⟩,⟨Z1638,Z5516,Z1638,Z1638⟩,⟨(R Z2502 u111 111),Z6212,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3384,(R Z7145 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7404,(R u65 Z33 65)⟩,⟨(R Z913 u84 84),Z4995,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1895 u38 38),(R Z5678 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2700,Z6446,Z2700,Z2700⟩⟩,⟨⟨Z334,Z3841,Z7583,Z334⟩,⟨Z1118,Z5272,Z1118,Z1118⟩,⟨(R Z2131 u107 107),(R Z5805 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2949 121),Z6636,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4343 u91 91),(R (R Z7743 u28 28) u98 98),(R u76 Z591 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2328,Z6052,Z2328,Z2328⟩,⟨(R u126 Z3198 126),Z6975,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z4628,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u1 Z1663 1),(R Z5555 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R Z6264 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3443,Z7203,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3696,Z7457,(R (R Z87 u68 68) u98 98)⟩,⟨(R u20 Z974 20),Z5043,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z5701 u127 127),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z2744,Z6498,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z370 71),Z3878,Z7603,(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R (R Z5289 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,Z5824,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6688,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z628,(R (R Z4411 u56 56) u120 120),(R Z7771 u98 98),Z628⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2377 126),Z6104,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3302 126),(R Z7045 u98 98),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4672 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1738 u38 38),(R (R Z5581 u56 56) u120 120),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2599,(R Z6318 u98 98),Z2599,Z2599⟩,⟨Z3498,(R (R Z7249 u28 28) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z247,Z3752,Z7501,Z247⟩,⟨Z1054,(R Z5217 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2007 71),(R Z5767 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2807 126),(R Z6536 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4086 u107 107),(R Z7647 u28 28),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5307 u56 56) u120 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2244,(R Z5842 u127 127),Z2244,Z2244⟩,⟨(R (R Z3092 u58 58) u64 64),Z6894,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z657,(R Z4554 u107 107),(R Z7813 u98 98),Z657⟩,⟨Z1578,(R Z5495 u91 91),Z1578,Z1578⟩,⟨(R u47 Z2420 47),Z6162,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3333,Z7082,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1817 u107 107),(R Z5618 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2640,Z6360,Z2640,Z2640⟩,⟨Z3550,Z7295,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7355 u28 28),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4965 u91 91) u127 127),Z864,Z864⟩,⟨Z1852,(R Z5652 u127 127),Z1852,Z1852⟩,⟨Z2668,Z6416,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),Z3806,Z7547,(R u7 Z316 7)⟩,⟨(R Z1098 u30 30),(R (R Z5244 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5790 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z6586,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4243 u56 56) u120 120),Z7728,(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1364 u28 28),(R Z5436 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2286 76),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6938 u98 98),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z700,(R Z4604 u107 107),Z700,Z700⟩,⟨Z1643,(R Z5520 u127 127),Z1643,Z1643⟩,⟨Z2506,Z6226,Z2506,Z2506⟩,⟨Z3390,Z7154,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,Z7418,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 Z919 20),(R Z5023 u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u102 Z1902 102),(R (R Z5684 u56 56) u120 120),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6456 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z3860,(R Z7588 u28 28),(R u7 Z338 7)⟩,⟨Z1125,(R Z5276 u127 127),Z1125,Z1125⟩,⟨Z2143,(R (R Z5810 u107 107) u127 127),Z2143,Z2143⟩,⟨(R u121 Z2953 121),Z6652,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4356 u91 91),(R Z7749 u28 28),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1485,(R Z5465 u91 91),Z1485,Z1485⟩,⟨(R Z2344 u111 111),Z6060,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u126 Z3202 126),Z6988,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4640 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5561,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2567,Z6276,Z2567,Z2567⟩,⟨Z3451,Z7218,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z3713,Z7470,(R u20 (R u4 Z157 4) 20)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z5050 u127 127),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u102 (R Z1976 u98 98) 102),(R Z5707 u127 127),(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨Z2766,Z6506,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z392 1),Z3882,Z7614,(R u1 Z392 1)⟩,⟨(R u20 Z1187 20),Z5293,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2191,(R (R Z5829 u56 56) u120 120),Z2191,Z2191⟩,⟨(R u57 Z3020 57),Z6710,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z635,Z4431,Z7780,Z635⟩,⟨Z1554,(R Z5482 u91 91),Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z6120,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3318,Z7057,Z3318,Z3318⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4698 u56 56) u120 120),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1779,(R Z5586 u127 127),Z1779,Z1779⟩,⟨(R Z2611 u98 98),Z6328,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3509,(R Z7253 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3762,(R Z7512 u28 28),(R Z270 u38 38)⟩,⟨(R Z1070 u87 87),(R (R Z5221 u91 91) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,(R Z6548 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u26 Z450 26),Z4094,(R (R Z7689 u28 28) u98 98),(R u26 Z450 26)⟩,⟨(R u57 Z1251 57),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2250,Z5848,Z2250,Z2250⟩,⟨Z3102,Z6899,Z3102,Z3102⟩⟩,⟨⟨Z665,Z4564,Z7828,Z665⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R Z5502 u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2454,Z6176,Z2454,Z2454⟩,⟨Z3351,Z7100,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4923,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z5632,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,(R Z6370 u98 98),Z2646,Z2646⟩,⟨Z3568,Z7300,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R Z7372 u98 98),(R u65 Z25 65)⟩,⟨(R u20 Z877 20),Z4973,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5668,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u20 Z2675 20),Z6424,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z320 71),Z3822,Z7567,(R u71 Z320 71)⟩,⟨Z1104,Z5251,Z1104,Z1104⟩,⟨(R u57 Z2097 57),(R (R Z5795 u107 107) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2939 57),Z6600,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4316 u91 91),(R Z7734 u28 28),(R u76 Z575 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5440 u56 56) u91 91) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6950,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z704,(R (R (R Z4611 u56 56) u107 107) u120 120),Z704,Z704⟩,⟨Z1652,(R Z5542 u107 107),Z1652,Z1652⟩,⟨(R u57 Z2518 57),Z6236,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3417,Z7166,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7437,(R u1 Z41 1)⟩,⟨Z935,Z5029,Z935,Z935⟩,⟨Z1914,(R (R Z5690 u56 56) u120 120),Z1914,Z1914⟩,⟨Z2722,Z6472,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z342 7),Z3864,(R Z7592 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5281 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2151,Z2151⟩,⟨(R u121 Z2957 121),Z6666,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z605,(R Z4362 u91 91),(R Z7754 u28 28),Z605⟩,⟨Z1496,(R Z5469 u91 91),Z1496,Z1496⟩,⟨Z2348,(R Z6072 u98 98),Z2348,Z2348⟩,⟨(R u126 Z3206 126),(R Z6999 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4652,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5566,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z6296,Z2579,Z2579⟩,⟨Z3456,Z7223,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3729,Z7489,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5208 u91 91),Z1023,Z1023⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z5756 u107 107),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨Z2771,Z6516,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z405 1),(R Z3915 u91 91),Z7628,(R u1 Z405 1)⟩,⟨Z1222,(R Z5297 u127 127),Z1222,Z1222⟩,⟨(R u47 Z2200 47),(R Z5834 u127 127),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z3030 57),Z6886,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z647,(R (R Z4458 u56 56) u120 120),Z7796,Z647⟩,⟨Z1559,(R (R Z5487 u91 91) u127 127),Z1559,Z1559⟩,⟨(R u126 Z2393 126),(R Z6130 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3322,Z7063,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z790 76),(R Z4707 u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1791 u3 3),(R (R Z5595 u56 56) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2620,Z6342,Z2620,Z2620⟩,⟨Z3519,(R Z7267 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z287,Z3778,Z7517,Z287⟩,⟨(R Z1075 u87 87),Z5228,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5776 u56 56) u120 120),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z2839,(R Z6555 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4110 u56 56) u120 120),(R Z7695 u28 28),(R u76 Z467 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5422 u91 91) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2259,(R Z5852 u127 127),Z2259,Z2259⟩,⟨Z3106,Z6919,Z3106,Z3106⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4578 u56 56) u120 120),Z7844,(R Z677 u30 30)⟩,⟨Z1606,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1606,Z1606⟩,⟨(R u47 Z2463 47),Z6190,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3359,Z7106,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z827 1),Z4933,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u4 Z1828 4),Z5636,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2651,Z6380,Z2651,Z2651⟩,⟨Z3574,Z7313,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40197 ok40197)
