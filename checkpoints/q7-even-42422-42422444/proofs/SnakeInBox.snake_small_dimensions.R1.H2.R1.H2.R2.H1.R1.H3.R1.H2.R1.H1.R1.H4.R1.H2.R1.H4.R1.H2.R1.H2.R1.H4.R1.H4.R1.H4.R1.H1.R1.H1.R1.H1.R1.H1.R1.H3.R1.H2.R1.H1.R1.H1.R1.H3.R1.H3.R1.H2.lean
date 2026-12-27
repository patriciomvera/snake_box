import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s26065 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 125351036928011) (lf 548871) (lf 548871)) (node (lf 1035927981531652230) (lf 8486367065097252634678) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 1103503968455868496) (lf 16040714439) (lf 16040714439)) (node (lf 1007723) (lf 107764488405060) (lf 1007723) (lf 1007723))) (node (node (lf 1269899) (lf 125352782102539) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 7822320312737077985344) (lf 12819226791) (lf 12819226791)) (node (lf 14564368585) (lf 1071957875511640072) (lf 14564368585) (lf 14564368585)) (lf 3195179)) (node (node (lf 10182981046450943836164) (lf 9150539909450900865052) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576148527) (lf 126459138850916) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 7010456384819777716246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490135)) (node (node (lf 6375596055) (lf 9150620983040286703660) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 1103466581033435156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040730801) (lf 882795693897973796) (lf 16040730801) (lf 16040730801)) (lf 10470121500))) (node (node (node (lf 1335443) (lf 1008911876090232843) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 8486457137089800208438) (lf 58827831894059) (lf 58827831894059)) (node (lf 679955) (lf 6051207670890045292552) (lf 679955) (lf 679955)) (node (lf 14093884496544902398014) (lf 7305793463174249873470) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187979) (lf 94568469331996) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 954868681233039424) (lf 3959857203) (lf 3959857203)) (node (lf 6510321749) (lf 8781541966586139164680) (lf 6510321749) (lf 6510321749)) (lf 3424567)) (node (node (lf 1237141) (lf 1008900880973856812) (lf 1237141) (lf 1237141)) (node (lf 12953575601) (lf 1026937270387376212) (lf 12953575601) (lf 12953575601)) (node (lf 108203214755541699262988326) (lf 855785094336987158) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383)) (node (node (lf 1843359) (lf 954868679756480564) (lf 1843359) (lf 1843359)) (node (lf 48933166948361) (lf 1103496268250480666) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 936849888703545382) (lf 679987) (lf 679987)) (lf 954857684640038923))) (node (node (node (lf 11074084997) (lf 109960223506504) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292748) (lf 1008911876090232890) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9003002018649834406084) (lf 6272631650169745866760) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326217) (lf 936857581124190278) (lf 3326217) (lf 3326217))) (node (node (lf 3288473613) (lf 8412535038512355262492) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944728738600517712) (lf 8191102043237306908684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 1777801) (lf 1116987273641410604) (lf 1777801) (lf 1777801)) (node (lf 15235342531) (lf 1035953267077333092) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 8781623039076013375510) (lf 7047274569) (lf 7047274569)) (lf 3375481)) (node (node (lf 6644097059) (lf 868404) (lf 6644097059) (lf 6644097059)) (node (lf 114912455598217) (lf 1103489671985922086) (lf 114912455598217) (lf 114912455598217)) (node (lf 958549) (lf 972868785957175334) (lf 958549) (lf 958549)) (lf 136348502523956))) (node (node (node (lf 1368199) (lf 1138814) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 16643981370) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104422856315682838) (lf 6494019600652427411464) (lf 12618104422856315682838) (lf 12618104422856315682838)) (lf 3211543)) (node (node (lf 1543675923) (lf 8265006121918684200988) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1026930674659786824) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 972854492306014220) (lf 7181492323) (lf 7181492323)) (lf 3260747)) (node (node (lf 10478164980977407000588) (lf 126455380754476) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 134699302060040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693613) (lf 747687705076613156) (lf 7315693613) (lf 7315693613)) (lf 3359103)) (node (node (lf 125905692565667) (lf 136347495776308) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 122058139721822) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 7969885249331675054128) (lf 16712130791) (lf 16712130791)) (lf 1035927978913873974)))) (node (node (node (node (lf 1106053) (lf 7114014731) (lf 1106053) (lf 1106053)) (node (lf 7046750245) (lf 8265042165009354391606) (lf 7046750245) (lf 7046750245)) (node (lf 1513254010252492816) (lf 5534653800828964536328) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1711434936395595868) (lf 108864000032838) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 80999653353768227677749252) (lf 1117019160485757030) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477613) (lf 9150485886046581620800) (lf 4362477613) (lf 4362477613)) (node (lf 16711950553) (lf 8191210127429340741640) (lf 16711950553) (lf 16711950553)) (lf 3326251)) (node (node (lf 14295474325) (lf 1008892086894460956) (lf 14295474325) (lf 14295474325)) (node (lf 106115691372703) (lf 15435907174) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099008066820260004) (lf 6493992586751244533782) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440993)) (node (node (lf 1564831) (lf 1116987274044571692) (lf 1564831) (lf 1564831)) (node (lf 57729259987013) (lf 134702523645972) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857723101360) (lf 8781623046772594769956) (lf 130857723101360) (lf 130857723101360)) (lf 1116978478555529244))) (node (node (node (lf 872488965) (lf 1116998269764829248) (lf 872488965) (lf 872488965)) (node (lf 95669055742090) (lf 8486511180285328752694) (lf 95669055742090) (lf 95669055742090)) (node (lf 1728707) (lf 7010438362724686807048) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 8191246185913173721150) (lf 3219847) (lf 3219847))) (node (node (lf 1695889) (lf 85765799706652) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 8486511185782886891584) (lf 12282388627) (lf 12282388627)) (node (lf 1810645) (lf 8191327221019652587528) (lf 1810645) (lf 1810645)) (lf 3391803)) (node (node (lf 1515671) (lf 94566456131628) (lf 1515671) (lf 1515671)) (node (lf 869299194305118384) (lf 1117009263874359380) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805726941351) (lf 101165136936982) (lf 135805726941351) (lf 135805726941351)) (lf 3441003)) (node (node (lf 12953297041) (lf 1116998268757737524) (lf 12953297041) (lf 12953297041)) (node (lf 57729796874249) (lf 134702523777060) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007251) (lf 1071957877524906022) (lf 2007251) (lf 2007251)) (lf 94566456066059))) (node (node (node (lf 13221601413) (lf 15033524320) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1116998268757737530) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834291348) (lf 7305649318299359805448) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326221) (lf 8781650087062056714310) (lf 3326221) (lf 3326221))) (node (node (lf 5436219409) (lf 864776894657544220) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 136352864600136) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025212121) (lf 7453250294686092181516) (lf 123710025212121) (lf 123710025212121)) (lf 3162439)) (node (node (lf 1269787) (lf 8486367059599694495788) (lf 1269787) (lf 1269787)) (node (lf 11953868501719538221060) (lf 1103458883646619656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121032777) (lf 828755800259641370) (lf 8121032777) (lf 8121032777)) (lf 3473785)) (node (node (lf 15235063971) (lf 1026937269984591924) (lf 15235063971) (lf 15235063971)) (node (lf 7969930299079227113608) (lf 1103512761730449446) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007253) (lf 909828291207708714) (lf 2007253) (lf 2007253)) (lf 8456142859))) (node (node (node (lf 4899086345) (lf 1117009265149542484) (lf 4899086345) (lf 4899086345)) (node (lf 4228243499) (lf 1117009263874179130) (lf 4228243499) (lf 4228243499)) (node (lf 5973385289) (lf 828759097586614280) (lf 5973385289) (lf 5973385289)) (lf 3195163)) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 1117002667207360584) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007363) (lf 828753600833699860) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 121506572230797) (lf 8265096202707324796972) (lf 121506572230797) (lf 121506572230797)) (node (lf 6912811079) (lf 1103472078054785036) (lf 6912811079) (lf 6912811079)) (node (lf 1957999) (lf 7305703376888051138596) (lf 1957999) (lf 1957999)) (lf 3473791)) (node (node (lf 125355399856260) (lf 12214288438) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 1103490773510832196) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 882809992917844030) (lf 2039929) (lf 2039929)) (lf 1116992772475125814)))) (node (node (node (node (lf 1597573) (lf 9060728890) (lf 1597573) (lf 1597573)) (node (lf 3288637449) (lf 123157516910646) (lf 3288637449) (lf 3288637449)) (node (lf 15101206735) (lf 828743704423596040) (lf 15101206735) (lf 15101206735)) (node (lf 1941725) (lf 972891881070067792) (lf 1941725) (lf 1941725))) (node (node (lf 6346382602072256233604) (lf 136347495776267) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460911) (lf 125357211287616) (lf 12953460911) (lf 12953460911)) (node (lf 14966939803) (lf 7969876220142187741192) (lf 14966939803) (lf 14966939803)) (lf 3375413)) (node (node (lf 1237015) (lf 1035913684658733084) (lf 1237015) (lf 1237015)) (node (lf 105565935485086) (lf 1032298) (lf 105565935485086) (lf 105565935485086)) (node (lf 1892455) (lf 7305658333195195957270) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 14966579355) (lf 1116992771199516724) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 134700107366420) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 828759099599880230) (lf 974947) (lf 974947)) (lf 85771236130844))) (node (node (node (lf 1409392645) (lf 13422878792) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1026920777712959542) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995625029) (lf 8191029983444245594120) (lf 51132995625029) (lf 51132995625029)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163))) (node (node (lf 1302663) (lf 1008892084880834588) (lf 1302663) (lf 1302663)) (node (lf 11363716796102272647188) (lf 8486529200181396406336) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832803997) (lf 675616916899020812) (lf 14832803997) (lf 14832803997)) (lf 3522875)) (node (node (lf 14564139159) (lf 8486322023603420708908) (lf 14564139159) (lf 14564139159)) (node (lf 5570601027) (lf 1026943867457142880) (lf 5570601027) (lf 5570601027)) (node (lf 1071983720075411622) (lf 855766399552307222) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309935)) (node (node (lf 1843345) (lf 1008916274136809524) (lf 1843345) (lf 1843345)) (node (lf 99135754527527676485877768) (lf 1103490771363348516) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2023603) (lf 855775195645329446) (lf 2023603) (lf 2023603)) (lf 9328607284))) (node (node (node (lf 7231862348606289805445) (lf 15436177510) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 1035937872303685690) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376071191) (lf 6494001586253917896712) (lf 6376071191) (lf 6376071191)) (node (lf 3260687) (lf 1071975465952804952) (lf 3260687) (lf 3260687))) (node (node (lf 14026940557) (lf 1008892084880883740) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 8486457146985404858440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321425) (lf 909828289194442764) (lf 15101321425) (lf 15101321425)) (lf 3293511)) (node (node (lf 10404224882845061103626) (lf 109962706092076) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125908377182403) (lf 1103475376321282056) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133265261609034) (lf 101165405372442) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3219847)) (node (node (lf 12013887651) (lf 1026943867054456884) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211803272) (lf 134702523875376) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 991351) (lf 909820590197129258) (lf 991351) (lf 991351)) (lf 864791188308672523))) (node (node (node (lf 13490069641) (lf 1026943867054456843) (lf 13490069641) (lf 13490069641)) (node (lf 7449600047) (lf 1117018059967332410) (lf 7449600047) (lf 7449600047)) (node (lf 8120901705) (lf 792708308187611144) (lf 8120901705) (lf 8120901705)) (lf 3440925)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (node (lf 105565801250972) (lf 14227947604) (lf 105565801250972) (lf 105565801250972)) (node (lf 57731139264581) (lf 7674737328758622568468) (lf 57731139264581) (lf 57731139264581)) (lf 3391829)) (node (node (lf 12684861581) (lf 954857687458938924) (lf 12684861581) (lf 12684861581)) (node (lf 113812943986883) (lf 1103490769752735756) (lf 113812943986883) (lf 113812943986883)) (node (lf 69826438324271) (lf 882806693040783396) (lf 69826438324271) (lf 69826438324271)) (lf 9060171787)) (node (node (lf 6912663591) (lf 1035927976698921014) (lf 6912663591) (lf 6912663591)) (node (lf 14027448523) (lf 1103496271203270726) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583256) (lf 972881985465417790) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 105562444922938)))) (node (node (node (node (lf 1597575) (lf 12886007872) (lf 1597575) (lf 1597575)) (node (lf 1333122667527847972) (lf 136351656640566) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1008921229322158224) (lf 7969660047360073564168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826975227999) (lf 999917876880851032) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 253969) (lf 136348502573176) (lf 253969) (lf 253969)) (node (lf 12953460881) (lf 12885934144) (lf 12953460881) (lf 12953460881)) (node (lf 122060556288154) (lf 7674737322161552801800) (lf 122060556288154) (lf 122060556288154)) (lf 3506485)) (node (node (lf 12282159251) (lf 94561892728876) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028272) (lf 1008922871877861460) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 7010555464011580047382) (lf 57731273252903) (lf 57731273252903)) (lf 3539301)) (node (node (lf 1302685) (lf 125351036928052) (lf 1302685) (lf 1302685)) (node (lf 48933703852101) (lf 1103500666028621846) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007699) (lf 855785095410728998) (lf 1007699) (lf 1007699)) (lf 864785690750451723))) (node (node (node (lf 4630683653) (lf 1026930675263766600) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 1116992771602710582) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632852) (lf 7010456377123196321800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3383707) (lf 936856481612562500) (lf 3383707) (lf 3383707))) (node (node (lf 1695903) (lf 85770363109404) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 1035933475868033088) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269275294) (lf 7453178237092054122508) (lf 123160269275294) (lf 123160269275294)) (lf 3440961)) (node (node (lf 12416360585) (lf 11543199788) (lf 12416360585) (lf 12416360585)) (node (lf 14161584323) (lf 1117015860944126048) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 909809595080851478) (lf 57731273498697) (lf 57731273498697)) (lf 3391859)) (node (node (lf 2617548835) (lf 14227767348) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013063) (lf 1103503965503078436) (lf 119311039013063) (lf 119311039013063)) (node (lf 1108019663920054450) (lf 8191246172719034187814) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 425995))) (node (node (node (lf 319495) (lf 16644104312) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 15033172026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375923735) (lf 7453232278088559411208) (lf 6375923735) (lf 6375923735)) (lf 3195157)) (node (node (lf 1450129) (lf 1116978477548388380) (lf 1450129) (lf 1450129)) (node (lf 136902151184567) (lf 9150593976835685220424) (lf 136902151184567) (lf 136902151184567)) (node (lf 1013431976714764496) (lf 7305766414088694906892) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490121)) (node (node (lf 711654513434574986) (lf 9150485875051465343020) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182341) (lf 1103492968507588616) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288176132714901618730) (lf 6494001601647080685604) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3441021)) (node (node (lf 3557138469) (lf 1117018059967332404) (lf 3557138469) (lf 3557138469)) (node (lf 113263322349706) (lf 134703463465030) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800631) (lf 101166881767472) (lf 8523800631) (lf 8523800631)) (lf 12214951990))) (node (node (node (lf 221195) (lf 125351439925259) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 136347495776314) (lf 16040468655) (lf 16040468655)) (node (lf 123709622493385) (lf 936849886690279432) (lf 123709622493385) (lf 123709622493385)) (lf 3260711)) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 35738356211759) (lf 126458870415456) (lf 35738356211759) (lf 35738356211759)) (node (lf 59930162274341) (lf 936830093333495828) (lf 59930162274341) (lf 59930162274341)) (lf 3539285)) (node (node (lf 2080595991) (lf 1008900882987483180) (lf 2080595991) (lf 2080595991)) (node (lf 927851487757353094) (lf 1103503963892465676) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911023) (lf 101166076461092) (lf 16040911023) (lf 16040911023)) (lf 85765799510027)) (node (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 1103512763877933126) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 891820490707484740) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1138746))))) (node (node (node (node (node (lf 286739) (lf 125353654517818) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 9150449851752004452406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 134704133898320) (lf 16040845519) (lf 16040845519)) (node (lf 1007675) (lf 936857586492899398) (lf 1007675) (lf 1007675))) (node (node (lf 1400971) (lf 125353654730852) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 8265042170506912530496) (lf 16040452263) (lf 16040452263)) (node (lf 16711885013) (lf 7305766411889671651336) (lf 16711885013) (lf 16711885013)) (lf 3244331)) (node (node (lf 10537312403) (lf 8412724189696705167388) (lf 10537312403) (lf 10537312403)) (node (lf 69823216705591) (lf 15301689444) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304034852) (lf 8191048005539336503318) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3318163)) (node (node (lf 6375858207) (lf 1035922480751755308) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 1103472078591655956) (lf 1646665) (lf 1646665)) (node (lf 15906513073) (lf 891802893152731172) (lf 15906513073) (lf 15906513073)) (lf 1008892084880637963))) (node (node (node (lf 1597587) (lf 1026926277485690944) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 954863183674900534) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1745107) (lf 6124994647185017716744) (lf 1745107) (lf 1745107)) (node (lf 14093884496544365527102) (lf 7969876249829001691198) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1187975) (lf 8412490002516081475612) (lf 1187975) (lf 1187975)) (node (lf 3557187603) (lf 9150539929242110165056) (lf 3557187603) (lf 3557187603)) (node (lf 6510321693) (lf 8191264170624869285896) (lf 6510321693) (lf 6510321693)) (lf 3473719)) (node (node (lf 12416376981) (lf 1026915279751774252) (lf 12416376981) (lf 12416376981)) (node (lf 106115557171377) (lf 9150611997831264501844) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118569510) (lf 936849887629803542) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539303)) (node (node (lf 1286289) (lf 1026926274868150324) (lf 1286289) (lf 1286289)) (node (lf 57729259970569) (lf 1103500666297057306) (lf 57729259970569) (lf 57729259970569)) (node (lf 111830139851395718072385586) (lf 972878685722574886) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1008900880973791243))) (node (node (node (lf 13221568645) (lf 109959619084299) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 1026926274868150330) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406036) (lf 6493992579054663139336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 8191327255104513048646) (lf 3178765) (lf 3178765))) (node (node (lf 5435957261) (lf 8486322014807327686684) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 125357748158536) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457348696) (lf 828755799320117260) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195205)) (node (node (lf 1777849) (lf 94566456180780) (lf 1777849) (lf 1777849)) (node (lf 15235375299) (lf 1117018059967381604) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 999881587628425238) (lf 66527500738633) (lf 66527500738633)) (lf 3408249)) (node (node (lf 11208532131) (lf 16643981364) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 1103490771497566246) (lf 119310502109321) (lf 119310502109321)) (node (lf 958517) (lf 999890383721447462) (lf 958517) (lf 958517)) (lf 136347495333899))) (node (node (node (lf 1630343) (lf 1008922873824018516) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1032250) (lf 1433647) (lf 1433647)) (node (lf 12618104422855913029654) (lf 7010528434717234380808) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 3277079)) (node (node (lf 1812111379) (lf 8412580074508629049372) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 1035937872572366920) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504023779) (lf 8781650055176219508748) (lf 15504023779) (lf 15504023779)) (lf 3293515)) (node (node (lf 1279072873654419468) (lf 11543593004) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1026937276495052932) (lf 1103512759717183496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941733) (lf 6494019616045590200356) (lf 1941733) (lf 1941733)) (lf 3383707)) (node (node (lf 125905692565637) (lf 8456585268) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 16443179112) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 8191246178216592326704) (lf 16712130743) (lf 16712130743)) (lf 1035927979182309430)))) (node (node (node (node (lf 1138821) (lf 9329000506) (lf 1138821) (lf 1138821)) (node (lf 3288653833) (lf 8486403093894271664182) (lf 3288653833) (lf 3288653833)) (node (lf 1513262256791076880) (lf 7010393326728413020168) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007277) (lf 1071965575314260038) (lf 2007277) (lf 2007277))) (node (node (lf 9887580933094851559428) (lf 1117019160754192486) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362477585) (lf 900825487046672448) (lf 4362477585) (lf 4362477585)) (node (lf 16711885001) (lf 8781505937789120135176) (lf 16711885001) (lf 16711885001)) (lf 3375405)) (node (node (lf 14295408773) (lf 8486529180390187106332) (lf 14295408773) (lf 14295408773)) (node (lf 864796144030826654) (lf 136354877866086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1099004218327990436) (lf 6494001593950499291158) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145)) (node (node (lf 1826975) (lf 12214255668) (lf 1826975) (lf 1826975)) (node (lf 40136939708425) (lf 1103486372243030036) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973613744) (lf 999889284209819684) (lf 15973613744) (lf 15973613744)) (lf 1116978478823964700))) (node (node (node (lf 1409359877) (lf 1116998270033264704) (lf 1409359877) (lf 1409359877)) (node (lf 94569476931722) (lf 1008906379203444790) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728659) (lf 7305586267904576503816) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 891817186803892286) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 864776894657495068) (lf 1302667) (lf 1302667)) (node (lf 100067571941522) (lf 1008911876761583680) (lf 100067571941522) (lf 100067571941522)) (node (lf 1810589) (lf 972852293282758664) (lf 1810589) (lf 1810589)) (lf 3440955)) (node (node (lf 1777815) (lf 7379517379178834346028) (lf 1777815) (lf 1777815)) (node (lf 1597507) (lf 116556689129556) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 7305766419586253045782) (lf 131407143297191) (lf 131407143297191)) (lf 3457387)) (node (node (lf 15100780689) (lf 105561572507700) (lf 15100780689) (lf 15100780689)) (node (lf 57730333745161) (lf 101166076616740) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007219) (lf 7305766428382346068006) (lf 2007219) (lf 2007219)) (lf 100059182432267))) (node (node (node (lf 11074183301) (lf 15301640203) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 13422362682) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973368903) (lf 7969732104954111623176) (lf 5973368903) (lf 5973368903)) (node (lf 3162383) (lf 972888577166475338) (lf 3162383) (lf 3162383))) (node (node (lf 9731940489) (lf 900805692213379100) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 13422805064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321437) (lf 7969759128750899150860) (lf 15101321437) (lf 15101321437)) (lf 3211591)) (node (node (lf 85231410240267290920763402) (lf 864785693569187884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953940559313576148996) (lf 1103464381204840456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030211084387) (lf 7010528444612839030810) (lf 61030211084387) (lf 61030211084387)) (lf 3506553)) (node (node (lf 11476983971) (lf 1035944469373550644) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 134702523826218) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023543) (lf 999900283755282474) (lf 2023543) (lf 2023543)) (lf 100059450884107))) (node (node (node (lf 9740205138888510980100) (lf 116557293273172) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 116556688949306) (lf 7449468971) (lf 7449468971)) (node (lf 8120901717) (lf 7010555456314998652936) (lf 8120901717) (lf 8120901717)) (lf 3277083)) (node (node (lf 10403094675) (lf 8412616103305648078876) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 123159530176596) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 936849887495585812) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 10537312397) (lf 8412670155297269645356) (lf 10537312397) (lf 10537312397)) (node (lf 6912794691) (lf 1103475376589717516) (lf 6912794691) (lf 6912794691)) (node (lf 69826438324327) (lf 7969786163542802956324) (lf 69826438324327) (lf 69826438324327)) (lf 3506559)) (node (node (lf 125355869642884) (lf 954863182198292534) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 1103496271069052996) (lf 6375989319) (lf 6375989319)) (node (lf 66528440295513) (lf 891817192172601406) (lf 66528440295513) (lf 66528440295513)) (lf 100064618856502)))) (node (node (node (node (lf 1138823) (lf 8456192011) (lf 1138823) (lf 1138823)) (node (lf 7046832165) (lf 125356540198966) (lf 7046832165) (lf 7046832165)) (node (lf 15101206729) (lf 7231790284410349322248) (lf 15101206729) (lf 15101206729)) (node (lf 1941693) (lf 999913478834339920) (lf 1941693) (lf 1941693))) (node (node (lf 702640716170477700) (lf 136348770959466) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 106114751766673) (lf 126456722931776) (lf 106114751766673) (lf 106114751766673)) (node (lf 14161633435) (lf 8191237149027105013768) (lf 14161633435) (lf 14161633435)) (lf 3391797)) (node (node (lf 3691241495) (lf 85770363551772) (lf 3691241495) (lf 3691241495)) (node (lf 864796144030826654) (lf 16644030584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029942616163) (lf 7969741119849947774998) (lf 61029942616163) (lf 61029942616163)) (lf 3424613)) (node (node (lf 12819095703) (lf 100064014286900) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745223) (lf 1103472078725873686) (lf 57730333745223) (lf 57730333745223)) (node (lf 974931) (lf 7305703377987562766374) (lf 974931) (lf 974931)) (lf 94561490010123))) (node (node (node (lf 2483134469) (lf 13422911560) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1026920779055136822) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 675614717875765256) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 7969885260326791331908) (lf 3326211) (lf 3326211))) (node (node (lf 1433735) (lf 1026906483658752028) (lf 1433735) (lf 1433735)) (node (lf 1387172460461588500) (lf 1026926275271098432) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826911) (lf 8781325796003048243212) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 1220745) (lf 9150404810258172526636) (lf 1220745) (lf 1220745)) (node (lf 5033746499) (lf 9150612004428334268512) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 882787997316579350) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342703)) (node (node (lf 1843393) (lf 1026930672914726964) (lf 1843393) (lf 1843393)) (node (lf 114912455614661) (lf 1103492970386636836) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859795) (lf 7305793449980110340134) (lf 1859795) (lf 1859795)) (lf 105557411659787))) (node (node (node (lf 1105927) (lf 868363) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 1117002666804314170) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973270551) (lf 828753600028393480) (lf 5973270551) (lf 5973270551)) (node (lf 3293455) (lf 1071978764487688286) (lf 3293455) (lf 3293455))) (node (node (lf 1187977) (lf 1026906483658801180) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651826838) (lf 9150539933640156676168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305049) (lf 936849886958714892) (lf 15101305049) (lf 15101305049)) (lf 3342663)) (node (node (lf 10671595675) (lf 7822320301741961707564) (lf 10671595675) (lf 10671595675)) (node (lf 125908377215173) (lf 134702523547656) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261609002) (lf 7453340374375221149722) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375485)) (node (node (lf 15235113123) (lf 1035951066443415604) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1103500667773452336) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 972870984980430890) (lf 8121147447) (lf 8121147447)) (lf 900819990092513334))) (node (node (node (lf 900799099506311300) (lf 123152416636939) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 125352782102586) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 855785093397463048) (lf 53332287332425) (lf 53332287332425)) (lf 3490077)) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 7969885233938512265236) (lf 55531981545509) (lf 55531981545509)) (lf 3424597)) (node (node (lf 14832345229) (lf 8412724198492798189612) (lf 14832345229) (lf 14832345229)) (node (lf 127007083520195) (lf 1103492968776024076) (lf 127007083520195) (lf 127007083520195)) (node (lf 13503516619794991923246) (lf 891813892295540772) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 136348502523915)) (node (node (lf 56628540203047) (lf 100062672142390) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448519) (lf 1103500669249847366) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988130267224) (lf 999903583229689918) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 109960223064122)))) (node (node (node (node (lf 1204363) (lf 12885426187) (lf 1204363) (lf 1204363)) (node (lf 1333122667527831560) (lf 12214845494) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1728595) (lf 8191020976244990836744) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 118759604682840) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385041) (lf 136348771008632) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 8265096213702441074752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120960373571738) (lf 7969885227341442498568) (lf 120960373571738) (lf 120960373571738)) (lf 3522869)) (node (node (lf 12282224791) (lf 864785690750517292) (lf 12282224791) (lf 12282224791)) (node (lf 21475369022) (lf 9150593983432754987092) (lf 21475369022) (lf 21475369022)) (node (lf 61029808136231) (lf 7305703369191469744150) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 12953313437) (lf 136347495383092) (lf 12953313437) (lf 12953313437)) (node (lf 57729796874309) (lf 134700241584150) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007667) (lf 882806693175001126) (lf 1007667) (lf 1007667)) (lf 900814492534374444))) (node (node (node (lf 4630814725) (lf 1026930675532202056) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 900825483422728250) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726246480931749908) (lf 7305604282303086018568) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3178761) (lf 972885278631592004) (lf 3178761) (lf 3178761))) (node (node (lf 1695919) (lf 100066027552796) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 1116998268758081600) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 6272640659568023879692) (lf 1843297) (lf 1843297)) (lf 3473729)) (node (node (lf 14563844233) (lf 1026915279751823404) (lf 14563844233) (lf 14563844233)) (node (lf 15235326147) (lf 123153758896224) (lf 15235326147) (lf 15235326147)) (node (lf 7047274597) (lf 936831192845123606) (lf 7047274597) (lf 7047274597)) (lf 3424627)) (node (node (lf 2885984291) (lf 15033172020) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614601) (lf 134701181108260) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007157) (lf 891803992664358950) (lf 2007157) (lf 2007157)) (lf 1138740))) (node (node (node (lf 581639) (lf 16643981323) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 15301640250) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104422856315781190) (lf 7969741112153366380552) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3227925)) (node (node (lf 1712273) (lf 7379562406379015110684) (lf 1712273) (lf 1712273)) (node (lf 16711622839) (lf 1008916276150272072) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 7453340366678639755276) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (node (lf 1026937276696404162) (lf 1103496267042521096) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 828753601907441700) (lf 1941613) (lf 1941613)) (lf 3473789)) (node (node (lf 6778363941) (lf 125352782102580) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 134704134553680) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 7305766433879904206896) (lf 974951) (lf 974951)) (lf 954863185621057590))) (node (node (node (lf 352267) (lf 1117018059967332363) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 8456585274) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 972878683709308936) (lf 136904298930389) (lf 136904298930389)) (lf 3309863)) (node (node (lf 29139004465171) (lf 10470015004) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356211743) (lf 15033253984) (lf 35738356211743) (lf 35738356211743)) (node (lf 107598678076773038304280644) (lf 8191327227616722354196) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359063)) (node (node (lf 4228112411) (lf 8486529189186280128556) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 134699570495500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 1071957877390688292) (lf 131407076245678) (lf 131407076245678)) (lf 85771235573788)) (node (node (lf 819750800901554310) (lf 7822284278442500816950) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 1103500669518282826) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521802424) (lf 936856486981271620) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116557292929082))))) (node (node (node (node (node (lf 548883) (lf 126452897726522) (lf 548883) (lf 548883)) (node (lf 3288653861) (lf 109963377180726) (lf 3288653861) (lf 3288653861)) (node (lf 1712209) (lf 134704670769240) (lf 1712209) (lf 1712209)) (node (lf 1007725) (lf 972886383511928902) (lf 1007725) (lf 1007725))) (node (node (lf 1663115) (lf 126452897759334) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 8412616123096857378880) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930377) (lf 7453340364479616499720) (lf 136904298930377) (lf 136904298930377)) (lf 3260715)) (node (node (lf 14295408787) (lf 8486511165991677591580) (lf 14295408787) (lf 14295408787)) (node (lf 69823216705567) (lf 136354743648356) (lf 69823216705567) (lf 69823216705567)) (node (lf 130307497435301) (lf 693636812966674454) (lf 130307497435301) (lf 130307497435301)) (lf 3375457)) (node (node (lf 1302683) (lf 1116987273641803820) (lf 1302683) (lf 1302683)) (node (lf 44535120453701) (lf 1103473178103300116) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973843152) (lf 8191327236412815376420) (lf 15973843152) (lf 15973843152)) (lf 1026906483658555403))) (node (node (node (lf 1597603) (lf 1035933476740448320) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 954863185017077814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 6272568599774962565128) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 882809987549134910) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 774704904928591900) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 954868682575216704) (lf 3959873587) (lf 3959873587)) (node (lf 6241820701) (lf 7969930263337716285448) (lf 6241820701) (lf 6241820701)) (lf 3522871)) (node (node (lf 14563860629) (lf 1035922479140732972) (lf 14563860629) (lf 14563860629)) (node (lf 12953559217) (lf 1026937271729553492) (lf 12953559217) (lf 12953559217)) (node (lf 131407143526567) (lf 972878684648833046) (lf 131407143526567) (lf 131407143526567)) (lf 3359083)) (node (node (lf 1581213) (lf 1035933474257109044) (lf 1581213) (lf 1581213)) (node (lf 57730333810761) (lf 1103473179177041956) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023669) (lf 999900283486847014) (lf 2023669) (lf 2023669)) (lf 1026915279751708683))) (node (node (node (lf 10000375941) (lf 14228217940) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1035933474257109050) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 828752500516749320) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 972886378143219782) (lf 3195149) (lf 3195149))) (node (node (lf 3288473609) (lf 819740901202378780) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 126457259802696) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457315920) (lf 7010528436916257636364) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227973)) (node (node (lf 14564139145) (lf 105564659515436) (lf 14564139145) (lf 14564139145)) (node (lf 1613893) (lf 125352782151780) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 7453223280784909303834) (lf 8121032805) (lf 8121032805)) (lf 3424633)) (node (node (lf 11476967587) (lf 1032244) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013001) (lf 1103500667102363686) (lf 119311039013001) (lf 119311039013001)) (node (lf 2040053) (lf 8781650069469870669862) (lf 2040053) (lf 2040053)) (lf 136348770959412))) (node (node (node (lf 1122313) (lf 1026937269984591883) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 1008922871206674490) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 7305676339897124077576) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 5570207763) (lf 8486367050803601473564) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909018) (lf 9150620998433449492552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789635) (lf 8191029990041315360788) (lf 15369789635) (lf 15369789635)) (lf 3342667)) (node (node (lf 10537361549) (lf 136350985551916) (lf 10537361549) (lf 10537361549)) (node (lf 1026937276696404100) (lf 1103464381473275916) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941677) (lf 765702103586127908) (lf 1941677) (lf 1941677)) (lf 3408255)) (node (node (lf 94569074278532) (lf 136347898544180) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 134706147819630) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 891809490222497840) (lf 16577781943) (lf 16577781943)) (lf 100064887128118)))) (node (node (node (node (lf 1204357) (lf 136347495383051) (lf 1204357) (lf 1204357)) (node (lf 7046832167) (lf 900819989488533558) (lf 7046832167) (lf 7046832167)) (node (lf 12396644407632502259728) (lf 8190984947447971807240) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007261) (lf 936859785516154954) (lf 2007261) (lf 2007261))) (node (node (lf 9887652990688889487364) (lf 126452897923174) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867454554312) (lf 7305793433487435923464) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3457325)) (node (node (lf 117108525670533) (lf 1026906484061798428) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935550638) (lf 15436071014) (lf 105565935550638) (lf 105565935550638)) (node (lf 9003074083391570215076) (lf 828753600967917590) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)) (node (node (lf 10671579287) (lf 954863182198259764) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 1103496267847827476) (lf 48933703852103) (lf 48933703852103)) (node (lf 15839396016) (lf 828755801064947750) (lf 15839396016) (lf 15839396016)) (lf 85770967695388))) (node (node (node (lf 2483101701) (lf 105562176995392) (lf 2483101701) (lf 2483101701)) (node (lf 95668988559498) (lf 1008906380545622070) (lf 95668988559498) (lf 95668988559498)) (node (lf 1744981) (lf 7453160220494521352200) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 8191327250706466537534) (lf 3260675) (lf 3260675))) (node (node (lf 1433739) (lf 10469408796) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 9150593972437638709312) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305045) (lf 8781623031379431981064) (lf 15101305045) (lf 15101305045)) (lf 3473723)) (node (node (lf 12416376969) (lf 100067101294636) (lf 12416376969) (lf 12416376969)) (node (lf 4765294659) (lf 1117009264277127252) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 7969849206241004863510) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539307)) (node (node (lf 15101075613) (lf 13422362676) (lf 15101075613) (lf 15101075613)) (node (lf 99135754527527676485877828) (lf 1103486373316771876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2023651) (lf 7969849215037097885734) (lf 2023651) (lf 2023651)) (lf 9060171828))) (node (node (node (lf 13221666949) (lf 15301959780) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 954873077803057210) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973368855) (lf 738665112659066888) (lf 5973368855) (lf 5973368855)) (node (lf 3211535) (lf 972891875701358672) (lf 3211535) (lf 3211535))) (node (node (lf 1187981) (lf 10469457948) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651925158) (lf 8265096218100487585864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025179345) (lf 8191120057635816423436) (lf 123710025179345) (lf 123710025179345)) (lf 3227975)) (node (node (lf 10404098780955983101962) (lf 9150449846254446313516) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 117111478853827) (lf 1103472077786349576) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030211084331) (lf 7453250302382673575962) (lf 61030211084331) (lf 61030211084331)) (lf 3539321)) (node (node (lf 12013854883) (lf 1117009263874179124) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 1103489672254357546) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523817079) (lf 101166479114282) (lf 8523817079) (lf 8523817079)) (lf 100064886734902))) (node (node (node (lf 9731907717) (lf 116556688949259) (lf 9731907717) (lf 9731907717)) (node (lf 4228243495) (lf 1026943867054456890) (lf 4228243495) (lf 4228243495)) (node (lf 6510288969) (lf 7305703361494888349704) (lf 6510288969) (lf 6510288969)) (lf 3375389)) (node (node (lf 12013707411) (lf 9150485866255372320796) (lf 12013707411) (lf 12013707411)) (node (lf 12953559197) (lf 125358553464916) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 7305793440084505690132) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 12684861589) (lf 8486457131592242069548) (lf 12684861589) (lf 12684861589)) (node (lf 6912860231) (lf 134702523580428) (lf 6912860231) (lf 6912860231)) (node (lf 61030076833839) (lf 792723701350400036) (lf 61030076833839) (lf 61030076833839)) (lf 3539327)) (node (node (lf 1368103) (lf 1008906378532044854) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1103500669115629636) (lf 7449731143) (lf 7449731143)) (node (lf 13872496543863466164312) (lf 909831590682116158) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 100064014286859)))) (node (node (node (node (lf 1204359) (lf 9329164346) (lf 1204359) (lf 1204359)) (node (lf 7046733833) (lf 126456051843126) (lf 7046733833) (lf 7046733833)) (node (lf 14027399313) (lf 7305577260705321746440) (lf 14027399313) (lf 14027399313)) (node (lf 1810621) (lf 114361558171728) (lf 1810621) (lf 1810621))) (node (node (lf 774698310208405636) (lf 8456585227) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460909) (lf 12885770304) (lf 12953460909) (lf 12953460909)) (node (lf 122060556353738) (lf 882780300735184904) (lf 122060556353738) (lf 122060556353738)) (lf 3424565)) (node (node (lf 10256632915856606773254) (lf 1116978477951549468) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015575691422) (lf 8412724220483030745172) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029942616135) (lf 8191102048734865047574) (lf 61029942616135) (lf 61029942616135)) (lf 3457381)) (node (node (lf 14966579351) (lf 109955995090996) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 134702523662358) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 7969786164642314584102) (lf 974899) (lf 974899)) (lf 819749693805658123))) (node (node (node (lf 4630618117) (lf 954873081225707592) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1035927978309894198) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 6051225685288554807304) (lf 51132995510293) (lf 51132995510293)) (node (lf 3449251) (lf 891820485338775620) (lf 3449251) (lf 3449251))) (node (node (lf 1695879) (lf 1035913683047710748) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 1026926276613275712) (lf 1499191) (lf 1499191)) (node (lf 8523620447) (lf 6272586616372495335436) (lf 8523620447) (lf 8523620447)) (lf 3375425)) (node (node (lf 1515669) (lf 864785690750566444) (lf 1515669) (lf 1515669)) (node (lf 13356277955) (lf 1026943868799320160) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 891795196571336726) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3482023)) (node (node (lf 1008911880251736208) (lf 1035937872303685684) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 119310502125765) (lf 1103496268921569316) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859763) (lf 7453376409769309945894) (lf 1859763) (lf 1859763)) (lf 109960223064116))) (node (node (node (lf 73735) (lf 1138794) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 109959619084346) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376022039) (lf 7010510420318724866056) (lf 6376022039) (lf 6376022039)) (lf 3326223)) (node (node (lf 11879456905) (lf 1035913683047759900) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 954873080621727816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305041) (lf 972878683977744396) (lf 15101305041) (lf 15101305041)) (lf 3424585)) (node (node (lf 10537361555) (lf 8265042159511796252716) (lf 10537361555) (lf 10537361555)) (node (lf 117111478853765) (lf 1103489669972656136) (lf 117111478853765) (lf 117111478853765)) (node (lf 109412288176133265261412394) (lf 8191210137324945391642) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391869)) (node (node (lf 1351717) (lf 1117015860944044084) (lf 1351717) (lf 1351717)) (node (lf 1486230763019452426) (lf 134702926594110) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8523800679) (lf 855785096081817648) (lf 8523800679) (lf 8523800679)) (lf 12214255623))) (node (node (node (lf 1138699) (lf 1117015861950873696) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1117019159478976570) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 882806691161735176) (lf 66526963769429) (lf 66526963769429)) (lf 3522845)) (node (node (lf 14161240211) (lf 126454307012636) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 14228111444) (lf 35738356244535) (lf 35738356244535)) (node (lf 59930430971973) (lf 8191246162823429537812) (lf 59930430971973) (lf 59930430971973)) (lf 3473749)) (node (node (lf 8117414155484147122316) (lf 8486511174787770613804) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007486189767) (lf 1103496267310956556) (lf 127007486189767) (lf 127007486189767)) (node (lf 13503584176538181550126) (lf 936849888569327652) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 774704900767711243)) (node (node (lf 88859811120685952352403462) (lf 1116992771199549494) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 108859503738950) (lf 14966989007) (lf 14966989007)) (node (lf 136905708437720) (lf 104465953521726) (lf 136905708437720) (lf 136905708437720)) (lf 1105978)))) (node (node (node (node (lf 1335435) (lf 12886040640) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8265096208204882935862) (lf 1400875) (lf 1400875)) (node (lf 696403) (lf 666607518621007880) (lf 696403) (lf 696403)) (node (lf 14093884496544902529118) (lf 122058139566174) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 647185) (lf 774704901304713244) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 8412670166292385923136) (lf 1466419) (lf 1466419)) (node (lf 122059885199514) (lf 8191246156226359771144) (lf 122059885199514) (lf 122059885199514)) (lf 3359031)) (node (node (lf 100615985488019) (lf 900814488306352172) (lf 100615985488019) (lf 100615985488019)) (node (lf 21475369008) (lf 1008922873220038740) (lf 21475369008) (lf 21475369008)) (node (lf 108203214782563847118798918) (lf 8191147084731138834454) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408231)) (node (node (lf 15100797085) (lf 900825483422728244) (lf 15100797085) (lf 15100797085)) (node (lf 44535120437257) (lf 1103472078994309146) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091)) (lf 11543085067))) (node (node (node (lf 9463472261) (lf 1035937874518523976) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 12885426234) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400518164) (lf 8191047997842755108872) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3211529) (lf 8781560015069509140550) (lf 3211529) (lf 3211529))) (node (node (lf 7600842271574581133446) (lf 7822239228152575868956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 1116998269160849472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690051161) (lf 828753600296828940) (lf 53332690051161) (lf 53332690051161)) (lf 3506497)) (node (node (lf 14564139157) (lf 1035922479140782124) (lf 14564139157) (lf 14564139157)) (node (lf 13624729795) (lf 1117015861346893920) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 8191327228716233981974) (lf 66527500755017) (lf 66527500755017)) (lf 3506547)) (node (node (lf 2886000675) (lf 15301640244) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 1103512761596231716) (lf 119310502125705) (lf 119310502125705)) (node (lf 991349) (lf 8781559997477323096102) (lf 991349) (lf 991349)) (lf 116557292929076))) (node (node (node (lf 1122439) (lf 16644137080) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 15435874362) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104422856315781142) (lf 747672311913824264) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3277077)) (node (node (lf 14027202705) (lf 105563585773596) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 8486529204579442917448) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 8191246158425383026700) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 15944730714125) (lf 123156845821996) (lf 15944730714125) (lf 15944730714125)) (node (lf 954873085387358340) (lf 1103500665089097736) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742821) (lf 7305658340891777351716) (lf 7315742821) (lf 7315742821)) (lf 3506557)) (node (node (lf 6778429477) (lf 1117019159478976564) (lf 6778429477) (lf 6778429477)) (node (lf 5436465227) (lf 134704671424600) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 7969849220534656024624) (lf 7986798647) (lf 7986798647)) (lf 1008906381149601846))) (node (node (node (lf 614411) (lf 1117018061242564708) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 136347898544186) (lf 12819226795) (lf 12819226795)) (node (lf 15101272277) (lf 999900281473581064) (lf 15101272277) (lf 15101272277)) (lf 3408169)) (node (node (lf 29139004465157) (lf 8265096193911231774748) (lf 29139004465157) (lf 29139004465157)) (node (lf 69823350956087) (lf 136354475212896) (lf 69823350956087) (lf 69823350956087)) (node (lf 107598678076773038304280612) (lf 972858890352525332) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408215)) (node (node (lf 6375596059) (lf 9150611975841031946284) (lf 6375596059) (lf 6375596059)) (node (lf 1035937878814244998) (lf 1103512759985618956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960209) (lf 7969849213937586257956) (lf 16040960209) (lf 16040960209)) (lf 864776894657298443)) (node (node (lf 1035923583015338118) (lf 8265006136212335362102) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 134703731245130) (lf 16040714443) (lf 16040714443)) (node (lf 136905573990584) (lf 972885284000301124) (lf 136905573990584) (lf 136905573990584)) (lf 116557561364538))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161978) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 7822320307239519846454) (lf 2617548809) (lf 2617548809)) (node (lf 12396644407632502259728) (lf 134706147213416) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 893021) (lf 999907981276201030) (lf 893021) (lf 893021))) (node (node (lf 24740957921293) (lf 126453166194790) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450033) (lf 8486403099391829803072) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 7969849198544423469064) (lf 15101272265) (lf 15101272265)) (lf 3309867)) (node (node (lf 117108525670547) (lf 9150593952646429409308) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372719) (lf 15301853284) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099008066820260036) (lf 6125057705276382412822) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408225)) (node (node (lf 1302679) (lf 94566456573996) (lf 1302679) (lf 1302679)) (node (lf 48933166964805) (lf 1103475377126588436) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973843120) (lf 972867686445547556) (lf 15973843120) (lf 15973843120)) (lf 85769020735499))) (node (node (node (lf 7158066364012550996100) (lf 105560230330379) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 8412724203990356328502) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 6493929528659879837704) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7969885257028256448574) (lf 3195139) (lf 3195139))) (node (node (lf 1433745) (lf 9150359765465805717532) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 8412724209487914467392) (lf 12282388643) (lf 12282388643)) (node (lf 1843421) (lf 936823496263729160) (lf 1843421) (lf 1843421)) (lf 3359035)) (node (node (lf 1237129) (lf 1116987273641361452) (lf 1237129) (lf 1237129)) (node (lf 12953526449) (lf 1035944470984310868) (lf 12953526449) (lf 12953526449)) (node (lf 127008828350631) (lf 999900282413105174) (lf 127008828350631) (lf 127008828350631)) (lf 3391851)) (node (node (lf 1843357) (lf 105560230330420) (lf 1843357) (lf 1843357)) (node (lf 48933703852041) (lf 1103475378200330276) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007267) (lf 101166210678822) (lf 2007267) (lf 2007267)) (lf 94567060717612))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 105560230330426) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002017000365523092) (lf 7010501413119470108680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 999907975907491910) (lf 3244301) (lf 3244301))) (node (node (lf 5435957257) (lf 819740902544556060) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 13422641224) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401323098192) (lf 7305676342096147333132) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3342661)) (node (node (lf 972878684649324680) (lf 8412580083304722071596) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 55531042054213) (lf 136347898544234) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258185) (lf 828753601236353050) (lf 7047258185) (lf 7047258185)) (lf 3449251)) (node (node (lf 12013838499) (lf 1008922871206674484) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211819716) (lf 134701315325990) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007269) (lf 855785095679164458) (lf 2007269) (lf 2007269)) (lf 9060728884))) (node (node (node (lf 4899020805) (lf 1117009264881107028) (lf 4899020805) (lf 4899020805)) (node (lf 3154468903) (lf 1026937269984591930) (lf 3154468903) (lf 3154468903)) (node (lf 6510288981) (lf 8191120055436793167880) (lf 6510288981) (lf 6510288981)) (lf 3162395)) (node (node (lf 1812127763) (lf 864776898818342940) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 1035937873914544200) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789603) (lf 675621314945531924) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 103914386186381) (lf 11543756844) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 1103466580496564236) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 828759099465662500) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 125355869642914) (lf 900819985864540214) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 1103500668712976446) (lf 6375989323) (lf 6375989323)) (node (lf 136356019617974) (lf 972874283515314224) (lf 136356019617974) (lf 136356019617974)) (lf 1116992772206690358)))) (node (node (node (node (lf 1335429) (lf 136348770959418) (lf 1335429) (lf 1335429)) (node (lf 7046750217) (lf 116560447045686) (lf 7046750217) (lf 7046750217)) (node (lf 14027448521) (lf 5534689829625983565832) (lf 14027448521) (lf 14027448521)) (node (lf 2007229) (lf 111063023288394) (lf 2007229) (lf 2007229))) (node (node (lf 95118293049477) (lf 126453166358630) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 123158187999296) (lf 11879702701) (lf 11879702701)) (node (lf 14967005387) (lf 7674728314962298044424) (lf 14967005387) (lf 14967005387)) (lf 3522861)) (node (node (lf 954848892909928580) (lf 1026906485403975708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935550622) (lf 16643981418) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099008066820014244) (lf 7010510428015306260502) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375461)) (node (node (lf 12819095707) (lf 1026920777309929524) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 1103500665894404116) (lf 57729796874311) (lf 57729796874311)) (node (lf 1007735) (lf 765703203097755686) (lf 1007735) (lf 1007735)) (lf 85770362912779))) (node (node (node (lf 4630585349) (lf 105561572507659) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 8486529194683838267446) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 7969669054559328321544) (lf 48933972369429) (lf 48933972369429)) (node (lf 3285391) (lf 972881980096708670) (lf 3285391) (lf 3285391))) (node (node (lf 1695883) (lf 954848888547082268) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 1008911878103760960) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101304989) (lf 999873891047030792) (lf 15101304989) (lf 15101304989)) (lf 3506491)) (node (node (lf 14563860617) (lf 8412535047308448284716) (lf 14563860617) (lf 14563860617)) (node (lf 5033730115) (lf 8486529217773582450784) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 8191210135125922136086) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3285391)) (node (node (lf 1581201) (lf 954873077803057204) (lf 1581201) (lf 1581201)) (node (lf 99135754527523827993837576) (lf 1103489671851704356) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2023635) (lf 8191210143922015158310) (lf 2023635) (lf 2023635)) (lf 3892740107))) (node (node (node (lf 13221798021) (lf 15435874315) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 1008916274136809530) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376071239) (lf 6272640657369000624136) (lf 6376071239) (lf 6376071239)) (node (lf 3244303) (lf 999917871512141912) (lf 3244303) (lf 3244303))) (node (node (lf 11879456909) (lf 954848888547131420) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 8412670170690432434248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321433) (lf 855785093665898508) (lf 15101321433) (lf 15101321433)) (lf 3260743)) (node (node (lf 10404224882845128286218) (lf 864785694911365164) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 125907571876035) (lf 1103473177297993736) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 909828290133966874) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)) (node (node (lf 15235080355) (lf 116556688949300) (lf 15235080355) (lf 15235080355)) (node (lf 972891882211819656) (lf 1103500667370799146) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121147495) (lf 8191210146121038413866) (lf 8121147495) (lf 8121147495)) (lf 864791193073483830))) (node (node (node (lf 13490004101) (lf 116557561708628) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 1117015860944044090) (lf 7449468967) (lf 7449468967)) (node (lf 8120967257) (lf 7969786148149640167432) (lf 8120967257) (lf 8120967257)) (lf 3391773)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 126458065109076) (lf 12684992669) (lf 12684992669)) (node (lf 59930430972003) (lf 882786897804951572) (lf 59930430972003) (lf 59930430972003)) (lf 3375445)) (node (node (lf 14832345237) (lf 9150539918246993887276) (lf 14832345237) (lf 14832345237)) (node (lf 98531217785703672605851654) (lf 1103489670241091596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324303) (lf 855785095276511268) (lf 69826438324303) (lf 69826438324303)) (lf 100064618266635)) (node (node (lf 6912532515) (lf 1026920777309962294) (lf 6912532515) (lf 6912532515)) (node (lf 7449862223) (lf 134703328591940) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583272) (lf 936853188446388286) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 105557411708939)))) (node (node (node (node (lf 1335431) (lf 900825487650652224) (lf 1335431) (lf 1335431)) (node (lf 7046832137) (lf 12214681654) (lf 7046832137) (lf 7046832137)) (node (lf 15101206673) (lf 7674512142180183867400) (lf 15101206673) (lf 15101206673)) (node (lf 134156258083004) (lf 1071971072872398928) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 774704907479523466) (lf 9329164394) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879686289) (lf 136352327729216) (lf 11879686289) (lf 11879686289)) (node (lf 122060556353690) (lf 7453376393276635529224) (lf 122060556353690) (lf 122060556353690)) (lf 3473717)) (node (node (lf 10671546515) (lf 819749693805723692) (lf 10671546515) (lf 10671546515)) (node (lf 1581121) (lf 8486511196778003169364) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 765694407004733462) (lf 61029942616103) (lf 61029942616103)) (lf 3506533)) (node (node (lf 14966841503) (lf 475188) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 1103496267982045206) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007715) (lf 792724800862027814) (lf 1007715) (lf 1007715)) (lf 94561892663307))) (node (node (node (lf 2483200005) (lf 1008916276754251848) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 100064014712886) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 6125012661583527231496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3547567) (lf 7969930296323065118788) (lf 3547567) (lf 3547567))) (node (node (lf 1433759) (lf 1116978477548339228) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 9150620994035402981440) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321423) (lf 7010456379322219577356) (lf 15101321423) (lf 15101321423)) (lf 3408193)) (node (node (lf 1777813) (lf 900814488306401324) (lf 1777813) (lf 1777813)) (node (lf 13624713411) (lf 1035951068054077536) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 8781541974282720559126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091)) (node (node (lf 1335331) (lf 1117002666804314164) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 1103500666968145956) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 7969885243834116915238) (lf 1728691) (lf 1728691)) (lf 1105972))) (node (node (node (lf 188423) (lf 16643981319) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 14227767354) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5570617367) (lf 7305658325498614562824) (lf 5570617367) (lf 5570617367)) (lf 3178773)) (node (node (lf 14026940553) (lf 85769020981276) (lf 14026940553) (lf 14026940553)) (node (lf 12953526455) (lf 8412724213885960978504) (lf 12953526455) (lf 12953526455)) (node (lf 15101272273) (lf 101164465848332) (lf 15101272273) (lf 15101272273)) (lf 3457353)) (node (node (lf 10671579283) (lf 8486403088396713525292) (lf 10671579283) (lf 10671579283)) (node (lf 125907571875973) (lf 1103490769484300296) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288167125515646877738) (lf 6272640672762163413028) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3416479)) (node (node (lf 55528894275619) (lf 1035953265466703924) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175328513094792527882) (lf 134703329247300) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1040503) (lf 936849889374634032) (lf 1040503) (lf 1040503)) (lf 12214255627))) (node (node (node (lf 106507) (lf 123153758814219) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 126452293746746) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 891813890416492552) (lf 66526963769417) (lf 66526963769417)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 10469851164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 125359358771296) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139018789) (lf 891794097059708948) (lf 57731139018789) (lf 57731139018789)) (lf 3490133)) (node (node (lf 1302559) (lf 9150593961442522431532) (lf 1302559) (lf 1302559)) (node (lf 127007486173379) (lf 1103500665357533196) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911055) (lf 972878685588357156) (lf 16040911055) (lf 16040911055)) (lf 85765396856843)) (node (node (lf 127005875298467) (lf 7379562420672666271798) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 134703462809670) (lf 16040730831) (lf 16040730831)) (node (lf 136905708437688) (lf 1071961177267748926) (lf 136905708437688) (lf 136905708437688)) (lf 475147)))) (node (node (node (node (lf 1597579) (lf 954868683447631936) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 8412670160794827784246) (lf 58827831877675) (lf 58827831877675)) (node (lf 680003) (lf 5682272789415183171592) (lf 680003) (lf 680003)) (node (lf 14093884496544902529086) (lf 130854232637544) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81605370723245044590002182) (lf 774704901707366428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 8486457142587358347328) (lf 3691421747) (lf 3691421747)) (node (lf 1810525) (lf 891787499989942280) (lf 1810525) (lf 1810525)) (lf 3408183)) (node (node (lf 819742003734659206) (lf 11543150636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 8486529211176512684116) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798886) (lf 792716004769005590) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615)) (node (node (lf 1581215) (lf 12885426228) (lf 1581215) (lf 1581215)) (node (lf 57730333745221) (lf 134702523695130) (lf 57730333745221) (lf 57730333745221)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059)) (lf 11543863340))) (node (node (node (lf 10000343173) (lf 1117002667811340360) (lf 10000343173) (lf 10000343173)) (node (lf 11068532859376786292772) (lf 954868679756480570) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307415701) (lf 6125057697579801018376) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 7969930297422576746566) (lf 3227913) (lf 3227913))) (node (node (lf 1140957193) (lf 8264961085922410414108) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 116561655005256) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018385) (lf 7010510422517748121612) (lf 53332690018385) (lf 53332690018385)) (lf 3522881)) (node (node (lf 1515657) (lf 94565114003500) (lf 1515657) (lf 1515657)) (node (lf 14161600707) (lf 9150621013826612281444) (lf 14161600707) (lf 14161600707)) (node (lf 8121032807) (lf 972859989864153110) (lf 8121032807) (lf 8121032807)) (lf 3252619)) (node (node (lf 3422871587) (lf 15435874356) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013061) (lf 134702523793446) (lf 119311039013061) (lf 119311039013061)) (node (lf 958565) (lf 8191327237512327004198) (lf 958565) (lf 958565)) (lf 125351036878859))) (node (node (node (lf 1237127) (lf 1032203) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 868410) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104419557378146326) (lf 8781397851398063046664) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3162391)) (node (node (lf 1204243) (lf 7822284264148849655836) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 9150611991234194735176) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 8781541968785162420236) (lf 7181475939) (lf 7181475939)) (lf 3244363)) (node (node (lf 1279072873654468620) (lf 125355869110316) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1026930679425286276) (lf 1103503963624030216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742765) (lf 7969741127546529169444) (lf 7315742765) (lf 7315742765)) (lf 3539325)) (node (node (lf 55528894341157) (lf 126452293746740) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 134705074077790) (lf 5436465223) (lf 5436465223)) (node (lf 974903) (lf 7305793455477668479024) (lf 974903) (lf 974903)) (lf 1026920777309929483))) (node (node (node (lf 1155211) (lf 125353386295396) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 109964048269376) (lf 16040452267) (lf 16040452267)) (node (lf 136903762026697) (lf 101164197412872) (lf 136903762026697) (lf 136903762026697)) (lf 3522857)) (node (node (lf 46732801187861) (lf 8412670146501176623132) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956063) (lf 15033417824) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678058756990325784612) (lf 999880488116797460) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424599)) (node (node (lf 4228112407) (lf 1026915281496997932) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177416278150) (lf 1103464382010146836) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040960177) (lf 855774096133701668) (lf 16040960177) (lf 16040960177)) (lf 10469212171)) (node (node (lf 1035927981061849222) (lf 8412580088802280210486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 1103500669920936016) (lf 14966972615) (lf 14966972615)) (node (lf 1040507) (lf 999906881764573252) (lf 1040507) (lf 1040507)) (lf 123154362794042))))))
set_option maxRecDepth 524288 in
private def p26065 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18222d1c73d0b4518ce39b85a2800f18cc003462d8c5a001a315c62b000d189e31380069ef309f41164f7781ce3bde02b8ef69e33018478c4f0d8b863c32310c5ff0c413dd62f085f49d53020c75445fb8b8a17ea739c0631ce514262e3850883f701840fd43d9810a0f62101c061040507fe03081fe83fb01840fe420180c20802116c0830459089e04182268453020c114422b810608aa221c5c908850dee031837a823f017c08f409780fe025a283c5c70a0d143e2e3850e8a17171c285450d8b8e1432224c5c9089111162e484448883172422044478b92111a039c05d00e517de2e285f68bf317142fc4159810205621bec06306f90dfe031837e9ee717847584e89867a3a227b8c0411cf93dbe1218f6d8d2e1a3639a868c8dcf0bac12c409380fe0334049440b8dce102a1c0c06307011a160c584b88cd71a1433546e58d661b92333c74f0ccd07ae0f581f49ed7008c1b14f69804600341e083609ecf061c05e4f65804a0d8a7b1c1c303d13d062008f409cdb020c7364f6184fe15ea7afc05d008201ca7aec12d05a93d6e06e83f301793bee1fa80bc8e5f3bec046465d8e5e1972364c6c90c753d6609482d48dbb1d4436e4f57810609cc05e4f55852e02f27a9c0cf1e993d4652f8a631e9f15ac52e4f4d80c209d405e4f4b873a101a7a0c2831e81194e014808c8c970b5409482cc813f027c32987030e6215d2312c09f0c4a192a7a4c4d70831195632a809e8dd718fc3754f478c96027a39cc7570e72168a7a2c4bb08193d0e19a843f06b93d06295857a9e7f015401783a300d518a6003809f0c52189a343c7030d0d3bd60418ef49e7b09e42bd4f35838a3cd2362c73f0d893cee0e2825c8da71acc3694efb9df6027a125c047049607140f2464d85c2027c326814a9e7309e42c24f1b81063c6a79bcf1d06393cd6041824504553cce02a80bf011201ac798c63f0c8d088e17082229dcf01847734f2f831e3cb613b83109e5701ec1114f138b7a3c4a794c28906393c9e17b83189e4b1d94354c7570d511a1639786849e47063c14083109e431bb4359864886f3018c1f9833506f13c7e06782510535024603f80cf04a2024278ec7450d713c6e0e5827b04593c6613a81fa9e2f17bc78ac6090e861d5c3aa4ee784ea3b9a752cea509853c4e2e685ee9d8f174c2f782bb041a0c62353cec70d4d1d163a387449e23194c04f46f18eae1bc2787c5c305420aba310c5d7096a1882786c2a105593c2e152830305c91d863b187611dad196632c87510c793c261fb80bc9e0f170c1508f068d03027c31486808c7f1cfc31f4f07855a3af41724f058ec61a9a781c5c3055a3b542f7409580fe0252322c7510c8939be2d186091cde1cda31cc6390c413c062de86391dad1c9e2d187270e1d024602380909dff1d443404efd813e022c77dc64b0e9e190a327c64f013d1b3639f86cc8ca302141f880bc8c5f027c31786508cbf1d3c32f4eed813e3bb431d46638e5e19aa317c62f0cc6045277cc07f01253bde0bc81148cef1d3c33b46698ea219a277ac1c504591b263a786c88c9b19a4314c7510c9900060a686690cd618a4317864d0dc2027c00083d49de70c841884ef1814a0a6a33cc6630e5e19e2777c65f0e9e18ea393c7630e6d19ee3b286318eae1c9a0f5c67b013e18c432941e783ce003c0f54eed8e9e192a775c0b101660c52774c0a5014e0c52773c1c303f53b962e6861f1dc739942f64ee180c60cd41be4e778022399e01281e48ea7010c73b46398ec218e4352c7530c110c3e2e68e66861b0c3c05b830c8c6f18dc3524ebd9d7a1a9a76fc1cd039e16e276ec1f11a253b6e2418ed98b8a0b742fc45f58b8a11fc2fa4ed78b9a3b0275aceb50d4d3b563a186938eae1a4a31ac7450c6a1ae418c46258c4a1b9c2044ed38bb60da422d4ed18bc63b3e2e282db0bf13b360cb8311017612e2765c1c7004d3b262ec86209d8f18e435a831a9d8b1ad434ec7630d393b0e2458eb09d8317fc31046958d2a0c6c31a86b89d7f1d8475ec7630d213aee15781c98c12072434a4eb9880a16122f8c5bd0be13ade14f81f105751cee39d85a28de71d1c3794eb58ec61d02759c0d905353ac62e285f49d5f116c37786fb8ec61bea756c7470d293aae14c829101793aa613d82269d4f1304752c7450e8e1c22751c5c70a0e18442204ea18bb20bf415d4e9f8b8211a420e84369d3b0034011835c9d370bac49c4e9995e615145764e979d2e32941c78c9a9d2f3a54653839319313a561d2838d193d3a4e03183789d231b3c747c72f0cc53a3605780b5004d3a2e304871303931d1c3ac41c7838e07242dc4e8980c60fe41bc4e8780c617d42f083809d0b16142c6827919f7100c05e4ce599f633942298cf48bf717842fd4e838046043a740c0a3016206d22fec5c50bf939fe05b81b49cfb017406a80729cf7135430b4e7987e6018c1d9833506f539de02e80d7078201ca73ac05d07e60eec1bd4e7387e60eec1bc4e718c120c643aa87570d6d39be3b187529cdb09fc1144e6b8b7a17bc27e8e698e861c463ab87109ccf17bc30f8e658e82398e3b187609cc316cc2d785330a5a0a0c0fd4e5f8b7a174c2f84e5d884a109c0134e5b8c060a9417a82e2950711bc2388a829cb311bc2388a089caf2ab42368a889cab07c410c45ed8b7a17b21d6c3690759) (q (ReplayFast.packedGroup 6 0x16f4181830e98c3081c1028c60a127072478650918e861a4c786508f843e2152846c4df09f9422e2af8854a107021404084a92105422621c9087855e421634d86f8a107108c24d5081801600740f2507f8156006c08f507d8d92097a83dc56504b941e639586aca0ef097c83ac00b003a07a2837c6030e193cc634d906e9d770a8475d4653805201ac7988652a0e7212423a88448f6303fc3d85071a02e10da837c74d0bdd3cfe13d81cb03f93bbe79f8eef022941b613a906a847b170c349870d047a0aca0e8c1d103a616e2835c1c303f941a606c83270535419e10b8da6a0cb063c0ac50638baa187a830c0d920bf062405e505d81b2416e0c580bca0b310041bf505784e6089a3b0c7610e81415673485ee8a03137c2804d379a6a34dc28b8d1081cf05e4073814aa0a709dc18550518dd61022827c70b0eb13e0e01c8f82a09b020c13e80bca0970a040fd5049895605d232cc3a1086601ac32c8100a08f159404a5045809e009a821c5e50b7141061f6851506dd40fe75686b8a07b12242fe503b89ba13f281cc41d08ce10e281bc4b50c4240d626190338e161daa818c5e30bed40be0758158a05b16cc283502b88461102814c47b2029409e2cf8500a04b158c2c650238ac6185a810c5c506cb0bbc2b2861686b70d6c0088364a03f013c1b2501d866e0d7280dceb10b5a142280cc29f0d360ab280bc6f70eb1405625484230885404e2ae8fe0a023108c223500f85ee0b9a806c3530891402e06c84d903163a12804c29f05fa0af2803c73d0e56155a19cc5b30a12141c027833906b91a2e392868aa00b1aac7568f0ea00711ac80084389d470d4c75150018dee1d2c2f84fff8b9a17c27fec27d06213fee1a586c30dd13fe63a185f09fef139c27280269fbb128c7ee4ff5884612527aac28f1ea906ae78e831a833b06ac0ce80bc9fe70424221416181fe05827f8c68f04853fbe23585f09fdb11ac7ef4feb8c12163c2f84fe98d4a0a8478282e89fcf3c542f64fe585420ba27f1c1c5044d3f8603e807b1fb13f7e78a85f09fbb01e403b815e9fb71d142f84fd989be155a7ebc07d07d21b6a7eac07f019a02f27e9c00d03c9355619a83b51d25340e0248ef89a0334040bc8fd29a03340c68081811aa9340e0bf817b0306340a7e9c17d02f634ba77dc18b01b63bea364c5c703d10636017838b06de1b2403540f1831a03c40ac4fd182fe0ae408a4fcf818600d40464fcd82b203d424a4fcb809202522bfc57f0c2d3f261fa84b89f8f184c2c24fc58962185a1a0c341067e16e2326c07b04d219327e1c1731df13f0619d835c9f7f0c9430b4fbd87e60dea12ac25501293eee13b80d906420a6a7dccf6d047d3ede02f819301790c8e19186169f5f00a41ce8fae9f6b0e9c7d9c06b081b1904376840c9f6309e414d4f6780be3d9a7d7cf9b00d53eb614d8fab817610622c1c0d90832160c73d4fa5808a3be2067c0cf008e3e927d4c2e102f6052a7d3c2ef0aca097a7d2c251012933ee0cb8cfa9f47013c1ae4cfb850a33ea7d0c3ff06fd3e7e19a8f9d87fe3a4a7cdc63d0c8a022a7ccc2a105c53e5e7868ebd05c53d0e0268f429f2b0fcc7494f93855a1a4c35b83188cf319e40fa4f919d1e18b27c7c3f308313e3619a8e929f170cd41ae4f89804a0d7a7c3c5c50c2d3e16309858c9f0710cc0804f818202197632e862c9eff0cd41c04f7d802e07927bdc0471df13d6e1f983809e9700f477c425b8826163212bc25b0c26095a7a3ce8b0a013cce38085a29e17011c0688ef89e0f034404a4f01866a0d82772c6091d931afc18d417182e205cc30b433b86760ce42dc4e9582fa1b6a743c3e308113a0e34e86909caf1d6438584c085a7036c20c4093808a05ac04942cb859616c4169400180fa0002397c0770e5d18e62ff86388ec70134741422380f6088a3afc0c71e951d762ff8f008eb701dc799430f8bfe0c3a3abc5c51d0d1d565418e568ea3018c7ad465380ee194a3a7c6031e0d1d1e3018f0a8e7f012c0f2473b8bfe3b9239ac5ff1d911cce1d38e9480d7015403545598c0215622aac6010aa9155e30085568aa718042a945518c02154227fc5bf09fd14062df8500829701e40a5408d80ee0232112c07b0449053603c814c82a301e40a8436f80b60dba044c07701110f5e03e83d6829f01e40a741f580b207d208ac05702290f5603e83d4811701dc04542b18b860ac2157c5c3055d0ace2e182b2887b170421e443b8b8210ea21cc5c108710ab62e182ac8bdf16f42f7461d8bfe1872171c60305c50ba630182e885cf180c17342e58c060b922f9c5bd0be510de2e084368c3f17fc30f46238bfe188a281c5bf0a0513ee2df84fa89fb16fc27e47318e8e1cea38fc7470e3d1bfe3a386fe8dab1d1c36a46a18e8e1a82389c7470e251c363ab87548cdf1d5c337462b8e7e18aa32dc73f0cb51b6e3a78f468d831d3c36d46bf8d821afa358c6c10d611a6e360869a8d1f1b04347467f8d8219fa33ac6c10ce91c2e386870a8e031c3438046f78e1a1bda36cc70d0db119ce38686728e571cd439547218e6a1c8236bc7350dad1c5639a87148c671d8c31947258ec61c9238dc7630e351ace35987328ddb1acc37646c78d661b1a381c7030e61189e3a886268d871d4436146098ebe18223acc75d0c111d563aa86088e7b1d6c30447378eb2) (ReplayFast.packedGroup 6 0xe0c86d4ed78f360e0c031813d21b643a2724c2071ae933ae29a8e49072e33aa724c0b5016212e47244535a1f2305c76b853500c604f487450f9982e3b5c878c06300ba04f463b4ed780c6017476b90f919353b5e29a8383016a028c03190f91c660e7487845358a6a1e6c43a8ed7182d43ee2ca82aea1f314d4879c79b08e221d276bc471070602d40518419003200241ae843f00c6017464d8cf599ea0e9c1d48e4499eb38fc1d58e40982f018c02e8c17182a33d46788cff875233da67acc1700ba018c60a8cf5016a02c467b83ab19e6133425c4c17870602d40518c1707220e5c1ca8cfd19f233fc266841883830064004847d06b906fe0e081bf0c65305e02e805f181e30440a18453183114d61c180b50146017425d8ed70a6a43cc20c8c16a1e712ec87950f78712323a87ac4df0aba13f2638c4e30a1131766388c5ca1e70e0c05a80a30a6a106487946d98db21d2a879ced700ba43cc2368ca4a1e7017476b90ef827a31e2870c4dd09f533ae1ca88051c9d14d629a8ceb1dae0e0c05a80a300c643bc87083ab027a43c620c8e3ea1c311b487050ef872a0e5c29a8ceb1dae0e0c05a80a3027a106472645359dae0e0c05a80a30a6a0e5c20c8cf8a1d71a4c1594535816a02c403184b919e914c629a85ad0a6133ae76b8383016a028c875841919d543ae09b8ed7070602d4051846d21d543b687683ab072a3822876ce05072e386a875c4191c2143a687483a307163822874cdf9072e3802873ce0321cb0e2c6fd50db887e123276bd0db00c63b5c02e90e398ee0ea40318e08a1b73b5c86d814307520e9c0318e44a1c3018c09e8e44a047171c81150dd8b9a187286dc46d1dae017403190cd8286326a76bc391071e017476b8c7e9f270064004856306bd3b5e02e838f07220e340a18caa9b270bdc76b483d86660f5241cc743106f1a4c156483583ba3c3240bd0cf18ed1f76031805d18ee0e3c63f47db8de21c1c3e9c4a109851e6e3ed879b100a3e4a3cdc83d1b2602d405980b10f3640c418987d31082438486d88168fa7122c6c9479b9b261194245848305b620dc41a87d30f6a128414f90cd0f360ab434c870b09851e6e0ea81dd03b220e43ee879aa19b20d420e84a108ca0d1421b86f10e0e130a41ec2dd1b261f6c2fb85e1100a3e4c41e90cd21b9438624587d2a19b01848668da4907b122c41e50df8ac6141a281c5610a05433e1c8839d1bf1433628c8e1c85b3178c16c85f69f27018c02e8f931c8e0ea464e4f9387220e3c6574ed18ace185a6c9c8051b25394e20e84369b27394c76887db080a018c02e83cf1b253bae14f8f929b27364c3ed806300ba006400490cd1dd60e341d3839906be3232866c06300ba1ccc3e981f1107a17848664d938fb6364c202806300ba0f3c8674d0788a6341a0c6c32d0319364e3ed840500c601741e790de9abb35741088d92a1bf1f6c86f806300c220d487190e11b39438e030805f08a63434870c1352029437e031806100ba0e341d38c56a19f119c23488368fb720143ed4c6f840a081c6374d159b1e0ab23edc7db1a2a394e0308dbf1c92083c7274d158fb6394c68a4eeb8fa63dcc8674d1580be018468a8e49041e350a361c6c30691394e22987db1c9201840318db9041e391a724c06300be01746548c3108a632726d7c2fd1b5d37166df84531a29201605a80b109711fce3f98dc31b7214546e247f38fe6391c28b8e488fe7146428d8e528fb7050c241848b08ca40c485387f30fb61f823f9c0b1016a12e486e90310bee17847758df30fe60da4446830310091fce05880b5097237cc245884106061fca86ec0631c0d436e17e84b91be5436617e873521af0c6486ac6bf0ed931c61028c709887083462150d38956185a868c20b040e359a867c1f11079432e0a185f68fbb159c28747db8fa61f7486587daa19b018c0308f3389c614ca769c5db1e663b4a865c4a1083a3b4c26086fb0e09432605a80a3083141f6307907ca18f0f741ea83490d8b1b1436f4f119dbe07ea359c05703023c420fac26703e91a260658072844b089434486b30ae543160d585f2a1870ff41a183d8a1831c943484f5b879a3d6c1e850bf89be13ea844c5930b2a422285ec189209942ee2e685eca173138c283501d8a12141c027901ca16f0d3c1ab80269ed700347b550b585fa0c6a859c47d2029424e2e19092a163314c6cd838b1b39086638c867f043142be6c68d9f0a9e36a2856c1f11b4d42ae6b28854a1471cdc75682ac8bf3120c2fc509f8c02202a630c5bd08ee128c7ef48558ff2428c42a8c61094e0214040909e90ab215442e50a390aa428c42e450383b6140a854c085010212ac24c50a78bc217da852c01d03f5428e63085f7214302bc0558085010216bc25c849ca09f413c261509f893616bc7f7c4890bf121563ec90830f3e06943c08855108a157c25285bd0c061c343a185d31fdd42762d1909b8dee10da84bc70d0e8611bc2f84c6198c2425a84cc2af0d361d342f850979aca1e7a847c479088141ee27e8d8f8e2a1a5a6b2c2eb00fe020c14a907a9ac70a7c1574c6198c21fe26abc07f010212c4084817498c3423c00e822f0016079463080ad003a07ec11780831aae363c6b1820d1ac9363e056906898c302b400e81fb045e020c09f8c61189e08546c74c61815a020c8348c60a12b))) (q (q (ReplayFast.packedGroup 6 0x14722acc4e10ad6156288ac62120661f4a889c0ff1f25400e07f85d12005444637c869b1ac5443e0d58e5ea21b078c286510b8e8a3c4a884cead055d441e2de85c1139944160c280bca2071c343a18f12a1f3146461950bb8bfe1c343a190ba8f6b028c3da447388e611d456f50f781fe10f484282b2a00f16fc80350f3877214c2877c1850369401e300855d200d43b62e38616a1d310e486dc5a1055d3fa63018fe8a00f137c80350cd8bfe17347ef50c99e2a17ca863c2df17b9278e2ff860113c519360bd864ca0fb182c83e50ad865e431a6fcc53f215933e606c8df899db174467c4033806633b2609c397182531f663e90daa13f05f40a8504781a2411a847c0c30115418613b90609f5f030c7d7422384d2088a3adc0290eb50c3e2de830ea07312b48474c2f87ba30ba280c55d0a013f0e17e87349f27128481c425581a209523cec0cd1f851a26301909e849b00f43444227849a089a3bac07700f61e1c3ba879d0f09089e7c98095001e00441138ff181760f627f0c07900f63f927c9c0a70152089c7bec02507b11a2e34587b89aab0ffc6aa4f4b8bfe1cf27a4c1df04853b8e0e181fa8d17158c345884a8f3b3f840ef8ff10e591a2e2b2855b00ee01ec3ce81df10a6090c3458fe09d5314ec0ed856120753a5e13a82009bff008400681e89bf30c9c0da4de5838607fa0fac5b50a6506f60de81f49abb012c0874cff9c1e387c2a78dcc99f311ac20e845e99eb12b42214cf18bca138c29649b399e23a5a399ccf1194e1ccc65548eb93662b3c07f88ea99e343bc67a4cef81963d2a64fc423092d327606183e30e5d32662dc833b191b13ac0134c338b9a3b8c30e4c2f865e0f5260cc1cb1d5122ce6ae820b18312276459889d03ba228a459c1d903b622ca431c56505350d96257836489ab09d40fe41c188d611bc43140a38382028c26a805f185e0e541cb8d3e985f017c02e8c2f072630ca60bc61d1cca17c260ac1e50a191f762e485c50919028e05181c18286070229ac6f1086d028e26a8c170146134426a853508b213541cb83951c9d028e1c180b50146106460b84d48a6b14d422984d48b0716bc758453589aa305c26a8383016a028c20c805d09a2116465441c18a6a01740e087dd18f114d626a839707220e0c05a80a300c643b47a48e1483830e0c05a80a31e9201740e080f900be051a26ac5830a6a018c26a8383016a028c70483a91e92380a2c1c1c100be135402e80f9028d135629a81c100c613540a185831bc20eac6f24583828614d403180610b060eac1058dba8b07018c030820b1b6d13562c18c8d09a9160e1c180630b0643247c98c15073a0e8c7204c159c620ea471a45838706018c7c990da89ab018c07c8383016a028c00c8009028633d486d84190b060d741af84d5088616cc284824f182932361c180631bfe2fdc615c3a317d1307632280889833081c6b446c980c6002400b86c9176130560048f7c8a6b01740318c15193214d43998c9a982340541ae45359822305423e8383003200241ae8534982b304402e806300be30ac26884d7193a114464d4c1180ba018c63b805f1856304486643af8bda1b641d74c1188a211b4879453580c6017429a8c8d19320e6c64f4535982632541c28ca6838314d40e0806300ba304487c8c76982314d460c806300ba304409e8c1498270e3c87b4c11838214d460c8c1300ba0e246084c1380ba04f460e4c11827a304a29acc11074614d4677910300c633da677c1c100c643a2676c2370119304629a81c11832018c6fc813d19d9303e2b190b88a6b0e5c1c581c11832018c874813d19dd070660c8535070602d40518019001207041ae843f181e0e441cb8cf908fa1062607c05d07060064004835d087e017c22c8c0e8383018c0e08c1119e2018c02e8cff182930466089103827a306287ec21f1cb5070660c8383038243f2871c69b0565304660883831832432626b90c8982301748718c1118f20e5c70a4c11a1c6017460c8391026e3042871c0631c06017403190e2a20317442f850ff8bde3b5415750fd87064322679c393073e323260cc06300ba43f46798c1518320e4c60e4cf3a1fa33cc1cb839519f933ce0318cf3075633da87ec06321fa04d487650fd826a018c02e8c7718f60e4c63f4c1780c601748778e97182e0e3465350dba1b638cc1d58e34a1b70e841d18e4499d731f45f983a117d131f61c58397072a38ea60bc06300ba3a5c655453598fa436c1ca8391182e33ac29a81351c2114d660b853519d631f486d839509a243c609a8e18a1df0e541cb83911c99436e60b8ceb18fa018c86d90ef074e04d470150ef80c604d470250db982e14d42688063026a381a63ecceb182e31f409a90daa1cf1d8478950db80c6017463b8c7b071a31e263ecc170a6a134463e4ed7993e0e1c64a4dff803200242e485c706c131f602e813518f933ae29a8c1700ba37fc67584cd027a31f2675cc170a6a37fc76b90db027a11f41c2805d18ea0e0c675440b8db6102a86dcc171bfe01748774ed79bfe43c460b4dff8a6a305c6ff838b073a0d1403190db099a3b5a86dc063027a439a6ffc535182e0e0c0318dff099a04f423e8ceb219e37ea76bc13d1c0d37fe1c1847d19d604f46ff4ceb803200241ae4535982e14d46758ed70f36017486d813d21f331fc1c48c74a1b7) (ReplayFast.packedGroup 6 0x140668a8500a11b157484651bb8a8a46ea398c29f0bb21cc2933c5610aba2612932c1df243539a673485f29ff3174c7fc526387d20f52930c46b22ad42362f68e699cd2423292fd0850875168e2ef829f0b4549760ee8928a4b717849204ec99d92188292ccfc31d7f3afc8cd52578212120c22149498ad6252292ac4df0aa53a2e3008e8aa4a7077c68a908ca4a307c428f518f868e26b28c6d18d231d456e2df915aa49f013c0f2524d8be2399430f524b81721062866c5bd219949263868e6f8e0e1d942eb84b51cdd491e24591e8a48b42dc28352438a12141c733c04f1cce0d72920c2db0bed48fe14490d8a47b12844dc523b815212e291cc70d0eca187291bc5ff0c022d1a91ac3fb07b148ce1a290dea463103c2c2522f850607ea916c46715f948ae271850a9fdb17447f652298ac631c2913c5630a1d48961a28c0ea447157c49651978ac6465a910cea70be1487e578855f12b546568ca89c0a43b003c012835ca087171c2719042a4373fac34d82ad0b3616547ef521995f6157c4ae4ad18a7e2b42418c0a310612b462a48ad0a42f174c2e78a20a427139c0f25211853e174c15d4b1b85120c62566cacd08ce11bc9084acd959a11ac9094acd963611c456652159d2614c2909c46915b148462368ad2a41f17342e985cf146943262de90c882eb020403f81749fd71d347f5520d866e0f62905cb110abe259a904cb0f0abe2592903c4b102121204224513f8836168489f5205853a0ab2901c5631f0d435e86b861ea403076415651ff8a6614bc8fec4011d2547ee89b82fd21ad44fe89f8446838f071c0f251f983b2466a8fbc70d23eb1adc18e46758cea058a84cc0ff21311f6e23387da86870d0c2835109846e0aca51bc5cd0ba628da84cd1090b1e166c84c51f38b9e3f9a8f8cf1323df39ac3a1859f106d47b62ca8d14a1d743ac2f951eb890647a616e85fc8ceb170c33886751d5a18242cd82ae8cf7158433d48a5921a1584452440b8306102a8f3c2fd0c41479613a85868cf7077c33d51e38bca13ac2dc45378b6616bc29b51098b7a44228f0c6110b09477e2de8fdea3bb36841058c788a6f07dc29b4fe78b7a3f9a718c3a5073e0e4c71851db9d4a17c28ecce690bd9462e2b1918aa213459439b85952211475e2e78b36a3ab17342e78b0c92ab11c44aa48a38aba157c45151ad817646b28e9c8f909462bf28e8caf7094623ca8e7c0f92029418e54784a311b932662f28c98a03326ec25188ac982b158c60a467b8b8640622a8c56b0aa219ec83151cd8ac616128e5c55d15d947260ec823ea38f18d42f751c588de2c5a8e1c58510c6162a8e0c579033946fe17e8eeaa0ab157482a90bea13715843864717a17e426c38b4eb98aca1612745ce8b217d39be30e8eb9098113c62788e6ea3731a6c8dc47138e261ae28dec56b0baa18727fcc29f0e723fe28ddc1db1cd546e62ca82aca36f16942d3852ca147170c85151b5891617f2843d087087946ce0078f18a363178416e85f6a35f12d430e51ad81520fc414d858a917f128445f51ab853e1774319451d89c215ac28e4f3d88de2c5279ccf390b1926ce79e858c8e031c2c38086f70bae26ca31cc4b50c7126ce20e84b5136546a62f282d0a22344447c951a7883a449e8938d62a22b12d488a503185b640c2838c5c120e1455e8ab8e5e93bb27942b589dca2fb45f44d5518b982a462a8d2c5690b09468e2428eb0a34315a48cfc2870b1546760ef919b853e0ab2871d0e30c11466663885310b1633c4773519783aa31c28c5d18b07b146362ae918c982b00940088c14a31702ec054918a8aa313842b58550a32b157c48f519381ba0a6a8c8c4130b09406680c8608a31f2c0c2b08962a31b157c4af518b8536445a60ac343066e3052478c47501fe44a2477c8f111de46262518aea91e3128425288f0a30f0a1c12c518587e213628c1c55d152144a68449128a303096412e80471df203442c6517f840a0c628bec56b134945ee2ae8af6a2f315745824eb98ad23ae28bbc55d11e545d676a85eca2e70f641f883fd0b0945c607f908922a545be89783d8a22f0fc488b516d83ba40ea8b5c3f107b145a634c869b0dee18242cc843aa1b7436c21d516788ea2bda8b2c5c31fbd1f6e25a87db1f25458e25a904ea2c30cf41fc83d8a2bf0f1c02183ce9d933b243b6515d8aba1c328adc60109be15748acce8b09f9455e14f8838a2ab401c3df5153a1d617c28a8d0330981453e05c8312a29b1aac7edc5cd1fb5452e1758f86a29316f42df89d8a21f0bd48875147814620fa8a2c2fd221d450e2de85c30f81425e2e8909684fb09f48a0c18f062144fe07c82aea27b0a1c18e513b9e6e17c27ecc55d1fb144e62d082aca26f176417e861ea26b066405e51338ed61872898c60109c2173c39c91229d7b3af47cc4ebb8c06170c75d512f86860cdc28341d383a60714284510ba2161d9a896cebf0c3d44ae1a28506a25317c4874c7430d261bc48745127a10a10e2892c8390be5440e2ff9102a2471d0c2f750fb8e1a1cdc3a18ead21f617ba890c4e32241405e80b843aa2431784296511f8d220ab2875d0eb0e8526ce21b845b070a1302399c9b30e65447602781e89e3b0c7478e85eea0071074801511b8aba2a9a88cc01103d1445e1fe85889fcb3f9475e8f0c8ec31d842f8451d86d2)) (q (ReplayFast.packedGroup 6 0x16e26c2c5e50a6535f66be8d851b113d3e7a7825ca183139c0f085089f733c6c7a7852e83a7074c1164f4f8af208b251cca3915793cd679a822d014e02ec13f8f4e802f005c17784ab20453d3e20c858a9caf395c6fa4e6789ce4b1a72bcd9915a3083c6394aa39b0e32ac1038dc094f7097c130828f0459269e25a8e568d1f0bdc8968f0c847f087c11f46239e2606ae17b81aa802f069c00b44af88d649f200bc4af002e14f62328109202912be56680178a7a303c2b18c711cce0d4402781e50386171c00b801d095e4a04311841123824852311cfc70aee269a29ec6232416069429e8abd1312279453e9287051207647dc92a28a7b259c5868acb0a7a4492311c1a50d1e188a4a1d0c10aa51a3e0d2868f12863ffc53cc74d14eb1afc794468f9ffe1d3435f8939256a2512311c6230d1d277615091d6934f158c79c819c930303e48594623952e270c53082f703b24aca257c623095e158c4c08423088e141c287810d242526060d28623095e26024cdc6030c0229ea212c351084a111a4c0c98108464a9424d819114ea4b1425c49858abe297a4c0d20d07fa46b24acc2311f3125362af8a9492873ffc3a18a3d0d264a8c4cf474f843a3e62347c959128225344938981130a0bdc2ea84e10ad6187c3b287670eda1a4c38f86bf1e1a45fc28f462395a248dc0d28a49241247cc304868f0c462af44f28989250e0a248e4462395a248dc0d29209149247cc39b8ead0e1a1d947d6856323160ce43a7850f03aa4a34259862313ba29e23a7c5630672462c0d28ad1246e3eb425783450e9e4a344ac84b325a2482452491f30e1a1c1c1438aa309864aea3a7c943246e482452491f30d4a3c143868765251a126c25981490c46269c53c900f05ee266c7a7874e95472924304868f0e6e3ab4551823f20e244e44cd51f395e6128457e518b834a462a4a1d1f312854a6e94d8afea57f021495f4ad19f5a2b442b192d0a3af0bdc1724d858c36361288bc563222e30528bec4a115193fae05080ad05353cde2468e1a95a30a1c2de8fad15a23cdc905831d0d721afc3a28feb0be24a6c8eb4f379e6e3ffa568c1a51f5a4b1460a84af0ac62a647ff874b0e160ce4946849b0966052460b89a722fa1f4c568528582aa4a12969c4b90931305660a83d8a58b02ec9624fad8ac64b4a257c4b1095e3eb42b192d125a7303c7338c709f5b12bc0d285631f5a3ce4759524b814a492a968d24d259f44c42c352cda2624932965c28904353bc605b8ef09f5b03747d652c9a2623ec2963c5630a114b16054829aa11f00d48474589814e02ec2c452c3843e3f927e9c0211fa54b060278506a57f0cdc01350bb8b7a42ea95ec29504c14aee4bb81d913a94ae61769022a20f16cc2864abb8d2a0ab2524c5c3220d291e166813105a90a0614081fc93530a142bd49a7928626a44d38abb043e29224d3cc17148e269a95bc2d505bd4a1e943898895472a8c4b750098bb2402251cca7d05ea28e295ac2f706354ace58d903f1e194ac61c48c9aa55f12ac215815525564ab691a849aa55712ac946849707b2055474649e182a6125a4eecf0d13ba2782551caa314d22ca44e68ebd843e3af2954c5af23fd280e2f28c330b7127d64fa8a02a54f0bdc4f3473b85ee1cea868c1d91fc91ffe3ff8c4521a2356a952c423251944964e281d922494a8e0ec8f0ca5430b4407985b8a217029c05283109e9f07644cdc99b043e27824d3cf1322163d3c3a189a70d264802943cb47043e29f263bc38f075231da4acc9590a8226028f9c4b512ed3f7e2de920f1fbd30ce15392a092f301840599286929301247834943928625e44a48f4f130a15ac4c049499292252a4bccc3312c9250e4a189791312260c9058603253647ca898c0a7015215ea51fc5bd22611ffe3ff8a3e94eb108c53a52a18552009a94fc3f508314936926858ca53b0a0c0fe524d88320fdc2c34ab78b9a493253ac4ab0936054c25c840307ea162a311c61d0c46175453a82f7156d305e2e68c16940729241818a0298f7368c6bb820718f545f6555856b155126a68be8a47221626a41508a48948f269c1508a46a1cf0bdc7608f2505cd3d3e61990e705ee3d3a2c4c4190b1145f654b8f1318661d0c35482e9148f291c2b58a44934f45f44d34f4f9e9e297a53cca790ad629d294dc4a115e91ffe108820518a51fee3fd84670ffd4a66233886aa52f31fc6ec820b1b4d44964e28a6316260a84892529594d63c344e752938b6e0b327f4c5c31fd144d623a89ea98d30bdc1714a3f9b22434463449fb947e0c0c4fd49f585fa0bdc4fa40ef8d421d9a076c0ed01de16e20d1c1a322694a460c48310a5074a0c6c8820f18d14a3e655875b19c14a362558494a5170b6c1664ebd9e1a0bdc75e5289a1223c4a75fcebf226d4a1e02f80b106220b2a942c42b092d3bae17a8eeaa507083410b8c52a50312bc30b510ba21643721e6c009003201740318363079949fe1ff83ce92a711ac2388952a4fb11c454051f183be47c2595c5ff0c022caa93dc2fd063118d631a8e5ea4f31224758527789123dca93ac3a9169949ce24383d0a4e3435430f526f8bc2468a76cc4891db149b61a38ac8a4d7128457650978b7a425a934c47515e147b68f684fc991b13a464652658b7e49928ddc4df0aba46ea3b0c5cd0ec13f6e3108fdb0ecd) (ReplayFast.packedGroup 6 0x258476189511f5a151c4af47698a823b0c4a84709923e0a7c28985ad0bc2258429d81f112be158c28481d505ba25147508e83233517d6384847f1ee617d44b085af0b5a14ec751895e8e13254424185411ee62582383c04f23fe1c060fb81e48a2717f4289848312b5144e2fe851309122572289c5f7083a247c2f1892d053e17844b085fd08ca172c4b385ff0b8612d4250848b12a23b4c380851322651c162378fda8cf3104c939461d8b9e15ac30e46598e421da2291c69b1e19131623592a51ffd130e28d85171c1113060c2815887930ccc1f2805b00fa05e432a86e507a90bfe0c48ef283d70534892806a838300ac32c41bf8952327a05ac1f10a4502ce2558f8681633c3c051d0851f25014e42381c10166014c3e384b50f6a174424091db0f79017e1a985672171014e0e080b30286119442391010e82398c3a186f1014602d405884b900a6017c1e481be80bf1194029884722021d0c37880a3016a02c425c805f037f4bb4420405fa2021d04731806300c2017c25a8621182e381c6d282f30ad243e416585310fc1014e42391010e8217442de80b5016212e4031806100be014c4bc84c125ae1dbc3f587cf17c2305c3b08d271c0e3694262827107da0bfc22b90f9037e07aa260c84722021d0473187430d261744030805d079220b48cd81d522760a1c3ff43c980c212d43db8620816707040a181c108ca02d405884b9108e0f248a192d90f8202cc3c48866816722642eb877300c2017c02984a1083a130c38387090e0a1bc437f8e631ca63e4c22e845b0c4200e441f851f05e620a426082cb01650f260e088470f36122c97141c1838202d405884b9108e018c030805f079217fc3b585bd0b9a1e347ff87411cc612d43108e431b7e34f467292f904da115c87c80e102fe04540df86788f1b4bc43b5c847079212d43c644c188ae175c25a85ff0942130c38387050de2398c0df8e530c420cb47c88fd087930704260876b01462104423806300ba11bc88087430e961bc43859015079221aa0e0c13503811dae758889883831dac0e084c1108e1e9c23788991db6042474047a7816a02c425c87ad0f4d1dae0e087c701f2211c4358f930df21a6c7878810838302d405884b9108e1dac25a879b038243c23dbd2e71b491e9e031805f1a4e38642298e068ed702d405884b90ed51e363cd88588ed7108c2548497016200547f98158898316bc3b587a724aa1dac3cd85af100a1e9c25584970292211c2f192d709824bdc2f4878d25321fec3a386a90d6e4ad23d3d2f71d011dae97b8e81098216bc3b54771a1aa4ad23b5c4651fe60702260c7710f4e1e6c42385cb09821dac43384a1083a116c37f870909851e26240914689831dc43d384c10f36451c24087a70f361dc497b878d016a02c425c87890166018402f84c11132211c433911505e6050c16540b3913202cc05880610fce0c4c6d747898f4e1e6c3b8889925ee1e34423876b10ce1e243f382fd22291e2625085cb0bca222428d90350c391dae3b887a70f36451c24084c1816a02c425c879b1132211c2d7806300c2017c2608e431b7e34f443392e50ed61c2c8e48ff30f111e9e3d3877125b2211a3d6c06300be381422c8d248f4f211c25a85e30bc21fac05192df091612d4446806100be4b8476e478d908e20a43c6879a8ee34bdc3b887a7108e1e3625a882c8793128472983c9098d1dc63d388470f6e1dc425188470f4e1edc25a85cb0f1a17c23b8c5cb108e17c43a686bf063a1d2c38584c70192014c18d826503060f843a186a90ee2028c31247a7908e4bdc40c87ad0fea172c2f8874b0e1647243c6c78d0e861a4c2d284ab10223c3495181dd0f4e21fc1778ed08feb1d8417b87f48f5b1f1c3b082f70f5913163a686bf0e961c2c26280c90639147e070842108b907ce0f9851e9fe712c47f952f980c2017c6df82b91a794bde97b80b1002a06940ac52f7816a02c425c85af00324bd61ec849ca5e746348ef52f188de211a977c0ff1ac51dc67f08770a5db1204423886b1f2603fc0d2878ca5d70a9415d52e9883a116a87cc51b21f14b9e02f82b91a4d20fe07f81a50f11130620e84a100c6018402f805d1b7e34f472192e50eca1dac378870b0e0210dc260883f07930d1420283c8a5cb172c760861d0572146c3f385e511114b8e05192dea5c3018c03084b508b2114444681f11b6d4b7e25a8840a5bb12046d152db86a6437a96cc4b511314b5e25a87eaa3b7128423a91daa5ab129421e52d1a26e03bc75052bb80c601846ce84591b494ace30182a10c654ac62b282950b0d4a963a192878de2394a942c5e51b0a16d416a52818ac621d61a990b883830704433846710e9495e295929ca4ab12c492b51f58aba49528c4c4a5231142fe2ae90be80670304019514989564a12860c5672181266e2ff899aa05712a481551098b8645227f7c5e305b63fba763c5bd1d8d18be02b862ea1370e74017806a847b426c11dc605047608f48fa509b8e1a1cdc35b8ead22120c72819c5bf21350a4e26090331d810a36149828d017949f607f8f0ea42b036c784521388fa33d28ebc27920b9472625184c2936726cc2c251c198fa32449588caaa35b0464168518b85ea0c628bfc5790b15032e2d785b101ed02560658094a27313941a88506a25b16d42d682cea24b19a431e4d898a52)))) (q (q (q (ReplayFast.packedGroup 6 0x2b41858e611ee6126c26484b886171f8c44790d9104902b6288853b0a820c5405780ad015612e42bd91a31d6220ec26691cc8443004c042801d01020c5424e84991cc2184425380a1015e26cc761841884070b648554087841e085c10a8d5880eb02fc3294003800640c442e4003800601d405780ad0156004c05087eb1e66178442e40758006088410180af015a01d42bd8087192d0b868658eb084070b842b380af0142002c00e80731aca080c2458ec31366406c2d687530f59080e16f820285c302b405090ab0535080e05680ab0616007410187e91056203c44582f510fd088611080ad015642ac18542218006021403f80830102198c17085330fd2224c415907f101e195417a8c3918c6302c6428c6b1852088406083c88a67000c05780ad0a6615ec2b18586810f02b4057857b003a080c0438ca08a6702b42b185328cab020c0408c65190630ea043c519010d14ce27185e10a663b8c63842e18caa0b82334c2a115750b8633182e11055198e03f808310aa159c175825c85c31fa440782f5062e004c05580af014202b43f5866311160b7c43f400380060b8432a887d0a76222c331c0af015a02ac00980a10fd614c42b4866283eb16c40fa46638fd2226c2ec880f21560a8c41546558142002c039848b07d704fc2fe4315810a02042d790a1094e126a170c00310ba178c050800b00e6122c76740e790c61612001c0e7000602b405582e11116223c40382d90622209417b80ad001600740fe81e918aa082462342e181ce000c76f85190a7602b4055801d10fa220c40182d90622208c17b81fd18a9053e6218c3e81cf000c76f80870a322142043c0ad003a080c05580830102313c61b831518aa42ac17087f10f9a0bf440a4075815a007410180ab062a01d43f28887112e202c28c830318a901d683f80ad003a080c05780830af601d404380e70a321f8c4478303100d039e627854f18bd021e631854f191501d6056801d040602146428c2d18b2206415c87e2800702b4055800300ea179418a4075800602b4055831524822172001cedf00b6021403f80750106020461a925b20fe304c4198d0101ce307c6048c25186230b41f5833307aa09a417086e30dc21b9434386630caa427c0a780870006088a073d25b214e41fc609851100fe020c0408459181a30f463382e119121b2c33480e702ba04d460d4c89810a328c19983e5003e002c1b7838307120d7c6494c13906630a422c8c889067178400f800b188249bc23d8eb106c213346098832988302bc05584b8986b1f1443e800b01060074040880f03d207746238c3505c2310276fcef31dbe2172641c2e119053b7e2f085f705b602b400e81fb18ae002c76f4ca19942145c62b4ef3815a002c00e81fd18ae3b7e10481e91891325e0418c65010a325c650854f1126448444342ab804a008c15548d18aca3e1a467cedf11a212844674edf894612945324edd9536128c46f4edba3b242fa769c6071403151450048ff8946128447f4eaf8ace0d6488642a385ee49c495a40fb854603ec1574ea389461c3241bd1e109b1167e5b08c0307222fda193c8370b3e13fa0bac60d0c1e33e406c81750b4a16ac2e29061064e3d3495b4e8b9e9a14ba741c6c30c793a060ee8b229c87174c798919a9c7b0b7c5f14e07818e3eca490c9d103b624826ecc1dd03b225ca6dfc59f055936f62e3804103d207140f3860f0c1609347b8825c97c3171c2e48b1503ba271a393c56117c113ee39384fa936f031c84d48ed8b8a172456989b701fe23b256bc55d1d1511ce56b8473159d36d60218f009b5f171c2e48f009b2f18343058d669adb25e42c24d678826402c12d4d3d882a1632693c5790b0d34962f282d485d30a8410f82e899cb07749444cb58bba494264fc76f1d2e161a64cc2f51cb60c6410e918698bb17241778fc4989b076c87a4be183be1daa522c00f1f1128060ee876a93b3159c28449798806475a49dcc33193124be0f892ea922f245c62e8c4c922f245c10582071ad9245e6b082111b2d1b162e6856123e10d2e2e484a90c2d025619783d70d8a0d2a01ec03d0129226649d81dd12312236729841d1d5d0b8e18182a505c52226258844690ff37ac28c8d9890d716bc9494867957229141818a0090b309fc116484787e60dfa420c83f1af237641028da6907f20fc10982091b2120fe6b3820d1ab520b686a90b490531704252870c88f711ec7584819903236d428a8dbc9033146428b8e3c8f631ec43fe48119f2a201600880728ff707640ed89d88feb1fd44c781d9125d1fd60ee81db122d071e02081c68fd7429405e47e7805a01aa162c20103fa0b1476f47e1805202223e7c3b306f11f1e19983e506dd1f06014806a8f7b0fc490647b582b200343da42e5854a0b923dbc07b00f232d23dac02306bd192636386488f5b01040f481e504f7159c28341cb839609ec0fd47a7965e2c7c23a8b3e8f370fe419e83808f1b03741dd80728f130cdc91a477380ae016415f46e78aca1b9a3b7c283040112de25b918509291dae3b5859123d91dae8f785ee8ed303fc25291288e13170c7fc45138e12144c4b2891f0a7e15144b0895f245207544b38fff0e861a4c78689388e13144c4b2847108d625444ad853f0a8a2584940895e8beb0f7420445138a2617d416d892c8beb259c38485f50ed2) (ReplayFast.packedGroup 6 0xde403588498c821bb47a2848c908b045c01683db10770e0c419d05100d5209607b801500363d5440782970aca2e5c4198bf108b22094600483388021612415c0c702862f6a407c5c50b92103c208848c81ef03dc08b85c71bfe2edc10a8c04900f05fc1038be705862f120dcc5c5218d03de08b801500360a5c147829501ee06e405e85ab0b52208a0dcc5c50b92103c2088acc81ef11942e38dff002a006c306822f01ee12ec26c905d07fe0f6c0dc81290cca2e0c5c6802d0c311996015861917e2114c5cb4619818e3ed20dcc46500ca171c6ff8021028e04640fd8ba9031f081c5df40f78b8a172456683830b8e37fc2d585a9031e03dc094812f1751063e877815b02ca1d6c5b4812f8b8a1724097818f08ce11bc4e6418f825e17144158be0825f171c2e2812f17c211ac0ee8b32825f171c2e285c908ce11bc7404117852e003430c8073052a171c6ff8015003617141478565037216140978577017a045c3328807031e0b7c5d48209177d201e2c281170aee00842d285ab1e32201c09f82ce900f005400d90608ccb05dc288838301be300c4078b9b056a045433286d3031e14ac5fb83df06de114c1968c0507862fba0c7c5a50b5616a469282d1031e04e407b412f851e159414a82970c3206e42c28023025e18b62008380825f0a3c14a82970c3206e42b2862d028a04bc09d882517be2e5422c8bd88c5b0a3c14a8297001a18640dc80730b8e17247b583c68373003403985c71bfe005400d80210b4e16942e4858107763da4209840f078a14b405e81fd02ee045c0dc8bef175e08245e041b98b8e37fc06f81b917262edc2298bb08373169c2d2852d0076201c4078c0717362fdc5e382b500ae045419681b90a363a3c427862c900f13dc403882d905a145c28c8bf8905b2f2428a8bc2900f171c2e285c90f4e08245e24619852a0a5c147883316b60de42c08b6316c220b42e38dff169a00340118015003617142e482871df62d7c403836116aa13dc5708a8515be2b3c30c846b2275201e08c8015003616942d5840f20c2068c1678135100d20ce2e485c71ed6101414a882d02322d2c02b82b50b8e37fc5a680df002a006c0108565045e2d5401d8b610b0a25e45af8181022a19843228fcf169209245a8807b0376189c196820916ae495c5a7482d8b8a0b7c5a9482b88d62752412c015003616ac2d48e85032a064407b4807802a006c2d585a9100e208e0c3818501ed20467908408900f06d42438d968fd716942d5811b05a90de614b83830fd620441bc880718062fac5f883970c5e2d6a403c2950fd620441bc88070706169c2d285ab0c1e15942c0852d10462fbc5f48393072e2fb45aa8145049a04bc40c82d090470e0c3f448199e7e41b412f48078b8a0b7c4078bd917ae2f6c1cb875316a50de61bc88110fd60e0c2e385c906b62faa1bcc819100e20441c1837904a21fc45d7821516a90de640388110706208c1bc8b5490470fcc1c18e931016091440c88110706171c2e4835b042a2eba40cc8110706171c2e4881586b62fba408c81107420e8c602814310220e8c5f148118fd60e0c2d385a50b56183c14a85651022300c5b0880f0b0236f412688070a5a097c5fb8f3f070e30140a2812f05a120462e282950712204416f8bd9100e2d4a408c39f07121fac1c185a70b4a16ac307856510222fc45ab8bf30b0205146de824d025e14b41688f3f04bd20463f58383051e201c5ad858107e620447498025045a202a408cb630b8e1714124825116a22d3427b916116b2153c2a48b42901f171471e480b804a004483e48078fd60e0c14b80730022010c4038f9517d5201e1c187eb052e01cc0088807073e20445ff814517b5201e7ca8c028fd71fac1cd8399073a30145b08803828a2f8a3f8c0491b5d1fae1c185c70b920d6c5f783a9074a2d545f6814517ad1fa62e385c906b51f963f18d791b4e081c63f47e38fc6083c1048c448fc7356c10a8c528f9b4a0c94b414f85ee0bf44f64087922e053c043479185fa4a9a3c0ca2514d60bd4552414f922e084c10a820918a1021e043814e8dcb0fd492584b88dc70b6c165466381aa18be02180728a670e6c71f43c9801e00941b0416f894a2bba0b6c3b30a0d02862de8e70800702840018533034e05bc084816d0c5e42a425990730d120f2437180028c5f159426490ed20e914ce050801b0016420c08740a18006420c29980a10dca41cc42483c90f76420c331878121321a2431784b510dd1e0684186890c5e12d43c846e58a6602841e49083000642a425990730d121b8e424862f8b7a413c2508844814302ac0508d65036a0bbc3714533800602bc04280810366069c2538499093613442d485330ab60f242c686171366093c914862e8a670204042849909661a243dd881d2106198c2de870d0e6e14cc3b28ead050e162c2b490dd102a1e4493e886e8dc701fc04090488dc3107423584388d0f397c75a8e5a8cc71e0425288448cab0d4c816903888f312b423c900c8c5f000c2a2884c8a6716f48fb44c980fe020c7d343c9a116144a18ac82d1f85000e001885c844302bc055808501024b4a001c003015e007c1108380861709a43174221815e007c0018e930407178476140ad8b6216d429640138826121c1e740038006217481882030156085c00980af010a007404082210966)) (q (ReplayFast.packedGroup 6 0xb0e02e80d5017909a603d82690c9d099e19d9044844b3a4c0548072844746cc03941eb84d608920e7c3b70c5d06ee58d903f240106e62218ff3205d063e2b08966830b219c53b82f5146905d65198ab505ea29ca0b5c16b13fe0c0c521416b85fa0bdc4f7414f90ce0bf417b89f0829727d451c412f93ea040e08182f7029e0bf489a410393f611d44fe8303148103a65528aaf08ea2af2044c4ab13c1011601281cf258e0d8a00dc0c307ba2044044400980120114074814302522d745a5845308a22d5c5af8063003503a60048b53008b0a5402280e9028206e2074c2950b8a011416f8127172a0174229845117b22f7c00dc18b0035011609f804502822f72022c05d024e16942d58b95059e114c228818917b22f7c00dc3ff003500b61969040803339cc008878c802b171c7b14009852a171402282df056a0024124807f0032005430685a50b560a5c147822f026a050c094802d097606840d380e905fe0b547a683db082213641ff86651732201c5f38bff01c2031c5e7807b061503a65c38b7f01d213045c040e983760ad47bb86611dfe088c074402d808a050c09a8019005a04bc5c740e997160b0c1038b84805b01142e282950252050c16f82b50012092400c802d00aa0a5c117812f179e2e6403d81bb01c2201c08a86611dfe189c0748cf921de06245d1822317cd03a619585c70b92023c1b18bed065a0cbc5f9916117f501162e48015001201141248019051e0a541178bcb03762e24074815b02ca06645cf80e306222f54111866b1f5103a6004807f003200b414b828f052a03a40958f67030e2f741ed880f036903a62e48015001201141248bcb00fe00640328297051e0a540a380e909ae06d40c4836101ef003c77c40e9972a01940a381bb00f601541178bdb105603a40da90ef02ee062c0c48b9f17be2f541f082690d02088a074c055099e2f7c1f080f70c7603a207bcbdf030201ec36d845904d2099c13592bb17b22f545f2840120c101160b5804481d3171c2e487e721360e0c1ad8bd68013006401681d5002a183c14b82950aca097c1bc8009018e01ac31d865f01ee2db40a18b77025e069c2e282df056a04a40748b651eee2d9a07bc009018e0de40a540e9810641940c280e921dd00261bc85650c1e00640ea825f002a0a5c14a822f01ee04dc09a812102ea00240ad81a70eb604bc5bb40098b92043c004810282eb16942d582cf0396063a081c189209a06d4208807516e903de00c80f7042a2e4207bc3790aca183c00c81d504be005414b8295045e03dc0f582950b8a0b7c2c080830b4e1694307828f0aca050c09483d70ea214b440c817502062e6c602845317ed05d62e385c90826103c1e6817487af062478d87ea83d708545f140f781062dd43ad815b02ba2e84832818521de2f6c074c60d0b4a16ac2e285a905be050c09482d5096e3d3200cc37901ee031c00c80e90b8e41d414781eb07ae2dbc84d86410dda10241ed83e107be2de4364905c87af006441280e883d703dc11780c70ca503de1bc80f6829708bc32940f7803203a4122880b01ee2dd40a5916b16e5052e2c08b7d048a169c5bd8b6b0b8e41d42d2828f0a9e052c3a88b710a5a145483688850206103c00d414b8c1a16a40c2818b092d03de117807481d300641178b69017e0de4329409d87c2026e25f86188033094404e801901360e0c1ce87f1175d026e00c809d013609441248ba700f60a5c147856501d2056c0b2816b173a2e0c01580e300c6101403f80550b0a10044bc806b1faa3d9c8308bb90c7605dc5c98bad07c2197c33386db02960c0408a40e98032018c04e809b04a209245d3807b00fe015400a85c9051e01145c1802b01ee003c0248baf01d210044bc92571faa2ee45d2806b02ee0f841338eec81d32e9c5de916107c62ecc19780e881ef0a5c77c4019813a101404d825100ca00542e4829717620e4407b8bbb00320f2c0f583d717060116022810e87af171c2e488ed0a8a23aa0f5c25117620a3c04d809d07be09245d3805502b605940b58b9d1706038c326884480330e44128807f0b8e172402483631a0600640ad816502d625e45ce8b831772038c015817d03d503de04e84051d7103a62fa854f0dd21b741eb409d84a209245d3807f051e2ed42c080e906f22ef4135809d17620fb407b409d80fe18342d485748137094403f860d0b520a5c147809b013a031c5da8379107603dc2bac06322c23bec24a40f7975e16045de8bbb17620cb4820851501ee1b4403087031df615d45dc861b108b0bfc5d6483b80fe171c2e480491df20d6c1b1840f0032068a412c2451016171c2e48823809e0d8a08bc04d021d040e2e385c5105a2b942a28adc81d316042e385a70b4a1724147835b076614b407481fd223a03de5dd820f174903a62e385c9001e3d9200dc5c70c1e0a5c2b28f551eae01fc83b401581ee04d407b8117052a0a5c2e38dff175200b4074801500363d541ed8103026e06d45ee880f8976104430c8bda81d302e407b80e90b8e37fc5d48117002a006c010828f20c20d862d285ab059e07ec0c740f78b5616a441180f70256171c6ff811701ee005400d8f55101e20ac1ed8023001a20945da8b83005620ec1ed85c70b8a17241b08baf073a212484d4825822e03dc00a801b1eaa203c41583db0b8a17240168825108a) (ReplayFast.packedGroup 6 0x38b21b7cb9108890c2e78d825c84a316e4064c42b0852009a00ac0150386006e02081e909c61eb200ac7530386005426a929d0b1500566098c0b00ba005400180710036179402083b700c20d3c619813f059e2d642604061838633c40f4401b802a000c3a981c30082017460681e9023242da00ac753185a005469d8753025a385200ac041038607a478d81c304a24a74288801b002a0e0c1db8133185a30c41ef8061010201fc1b78ce71a72347c68b8d0519620c2c06480310466057460e86ca86df070c94e8511025a383c1ef825386161b2c36e883c80c3141412882831dc6070c020805d17360d3c141806084a3006c3a9858a802b070c00a825103f602ec9064251866e070c6048c28802b0cdc020805d03864afc042801505063b8c619836e8037070c020805d1dce09d425b81e904a60d3c6128041185a3b9c09981c303d212dc117906d1812149412880150035307e839885c80370e0c02e812719ce32c469c8c1f006234140ae801a986334d40968e08985b0f0c1db8c2d027e3822616c453027e386a614cff103f930960428b9b00c1307e1a78081216e03d45014c1b88a2391a604c5e502660f0c1db804119e2302429686110b6613a4221836298271d4c0e18c0d9dce07ec141858a98133024605c0411ec5302667883b72171301e0c584d8822f357408b850c8bf30b6c2f185f89803011c0f44bff8b86129407f90e280c3018401381fd03f610ac821436fa53a10ac1b74bfb80f23a525fccac515de0d1c5804bf3a12217b25f3ce5f1cca44da5f2cd710412366a204c40900e52f860ed925c97bf2bcc25288f897b711ac4e74bcf80f601dc6634bad8ace2eb486090b69797113c2288d2a8b6316c42da852e9687499c4be855f16852f262b08512978f0bbc47c4bc58c2648a4127858c9787185430984871acd2f060ea8f0c912f225c18d4ad78b7e2b5a5dec5bd21f529563c88a549773034c7af4bb78b9e14fc2f74bb3970a095a5d8c2131e192eb65d68506821f008c008810e975b3fdc0f1850e974f43049224ba39d3a045a5d0ca59094623325cfc2f505c92bfe3098afe9163128445848e19dba129425088e0973b295c23a8a58973716d4154924495ff3d542c34aa18aba2c42538ca9f0ad62a82536caff11f62dac57a4a67951a267c3b488dc93bb45344ee42b1a2362aaa0bad085056105ae0b5817491a726645338a6d11a62dac5384b998b6a16c42db81d11f7120ae415849a972f0c0c3104b9586061cd25c9c4811d263a241ff8b869723041408580269277046449d49f5895227d2381c0db0e052e3e2eb91ae847f157c11f4b758a8a3392010c02116e92dce2d98b728e6317fc3984161894a05825c6c4a302bd2e2e1059066907b0f9441e4b6787722d9a2efc4810bbd088e06a8222971301fc7a947c1817e1f02373c2950dcd2db62b28b6c970f12a47fa47b780ee1eda5c2c0d11a0507160e28f34970717047f64b818b8242725bfc2a9254129ee2b28a7a96fb170c90d4b798b8245a238bc55d0e2d2dde252917096eb00349574b7388524aa25b8c55f24a51cc62e1873096df15847a44b6d85d64af25b5c4a511e10cfe19a833f088d2d9e1f98340819b03346814b6587663e3a5b1c04b1d951f8611987e086bf012419b835e96b709fc7f1402d871200b204fc1830c36027a5acc40f0ac615dc1ba9198902f205c7014b51821a041c6464b4f8a8a2c825a4c48120192cd68ca870c9667106c2d99233086d0a4e25a8292816b150405a4ae18d420aea567c4b506292af60f88520925f17744974aaf8b0e161477387cf0a612a2e14c8a858ac634f253bcea5220129ae2b2829510924af2520c5e122423ccc63882831dc528e61e88f7f079d177e0858355088902d62ef8369016927fe2de910293eb40ac3de8ff493e3137465a49ef8b8e3b42381c3f7098115ce381857293db15040f88dba8da30bac36849e181fe4b5248bc55d0ac2252a12bc85904ad23b66b6858c8683135c16942ab85560d02475c30d1be1225e76282ba911f174c39ec5bd1e2d19260ee84fc806b00d41a48649011513f62e1873d0c121c5434d84fc911715840ef87110d2613f66df84fc910f06ac7ff48858d7e4ad2441d0911ffd21f608c82d490cf15d4297485188de44020cac1950971213617b86209093079c0f485651e7513de1cd84f6908b00948ff483b8b6a0aa415390b721bd20ae0ac8191092920961a08e9289ef13dc5614819819a025a407c4a521ed202e17a83031515201e07181c08c9b0bac32648058a8a2b8227fc1dd09fe0aca3f5c4751fcd1f9e2e18e708f1b159414a858c8b2f165c73544ff9b1e13fa3adc5650b191ba604283fb20b51b6e30983288da30a5419446c9995232b430d8c8684cf0184133465b86a611142d990de8203196c080468188ca3fca0e4c1c923f119ae15e84510e69199610f82e28cc315a48cf83188cbf12c422183bf1111194e177864d8aca0d2a313c5451669183e0cb84b88aeb16d42d682cc8a6f0f840c186da89830a1482f44b7838641b40f3924f181d104602492be8813029c0fd42678386099a1ebc3831d1107ae2a781ea879b072c773825e85ff035c17f433381ba0cca1bcc0a91d250dbe2928d8886c317940fb852e86770a9c29b91e2866709e4784432b87723a22185c33306dd0bfe1dd88051ce9))) (q (q (ReplayFast.packedGroup 6 0x446243811088b7347c209840f012e07e40018415017a07d4202819911de17442f8874b0e16116c263862688b7347c0fa8413081e025c0fc8003082a02f415a819902ee17fc47785d109ea116c25a90cd169e45ec6808b3089eb2adc65c88d3219a0bdc158445b8be21d0437d87430de223bc2f48e99022b1b8420e8e530a3e116c22e81151d2200b20fac4651ada104c088c1b10aee20da04bcd1f0ba2179423081b1012e35b44cd85f10e861d3434986f10d7e044417981f50b1615a46bb84c1198e189c20e84a1212e10dc27a89db176229ca22fc4f5160d07d6179828704ee331c6648d0a8223347c2f28003022201bc6c78f5d0599044604b8d1f0bca04440fa8a47079d044622f82870c9616dc14e8d1f08c206c44cd8d6d0ba216f48b08495251a127c6c48d6d0be21d3435f811111a6477c79382b08c971794325445f9a3e174423081b11ada17c43a086fb1336025c22f875b22c24bcc24f84949b1f07d41b98c329b13130420e84ef160d35f62f2852f0b623d642ba4d779ada2ada685c52f0b66478468544c18a8a2c9204bcd1f08c2000c20a80970982179404b852f0a6216cc8b085aa998f0c646a04b998aca161a2d5c495093a3cbc52a40979a3e105423085e50006025c29881f50af2331c16a40979a3e0eec8b080970b6e16ac15385b1173215f42c084950c2a30046bb4d059a0a2c762378b1c9aef079c04340979a3e17948b083b3077610542308003059a0b5408c811b024602f42bc852f0b66320c6b88c5503ce014494680969ae3295424a4d6d8bd23a64682c54522cd06c60018413090e06c441b81a11a09359e30985869abb182c2c64d599e8234926a0c545156934f62a289a28a8747442a18c969a7313ac69c4d3b8972064424d4d398b6613a45c8844298030964600825c9a5f01446414d2d834202f2469c5e911a520162a4880491a715144694d2b80123bc268fc5450a922b0a364c6c9042a35f25a7d1cb169d30fe61f8ac288e717a42a4854508e5345e8c6870c96c72d8c2234d0ba282125a682c579017911862bb83750a6104467ff87410df6398c2e68705171e12d417985690b6214c41b38d2502221182412c3f3104922c625288b09a0317448ef84f509892dce2538b73105533ee252900288bf179420d85b30b6e361416a83670222117a154c2a9235933e6786903f1e4d33960fb8d848dbb041c36e4cc98ad22ada21cc5ff0c022d120bac41d01fe05d421c4cc7823602f265cc4b508de305a53bc4b514ed32b66568b1e996323fc2528902995b275c5b5890a89e313c455f4ca98d3a484252ac6110b0d28362358ad493ef0c0c7318f050e6a12cc172880b829206fa3c8c79113ee1e444058a3a8f23295417a8791141907460e8822a994720c484b89b095bb14fc56e4a4f836202f2465c8cb0946293a650c21f1fb1325e47484a31581324e0538e7e991b216412e4c8b868a322689f870892ab11bc4aa4c8788de26c2642ce69138130a676986488cff174439e440983b63aa414487190cfe30a2009c01308111b7600986dc80db004c036425180260942064c01301910dbe009836e96c7004c5b14aff80262bfa5c8c01317212eb60098bac9787004c5e1493b802624ea5d3c013174d2e6e0098b9a96a3004c5a8470380261c0a476c01311d920ee009883a8dd3004c3744c8380263232328c0130ca1104600984108667004c19944c180261302501c013140531ae0098ff698cf004c6cb428d80260a32632c013242925e600989788347004c0d14c6380264afa619c0131865317e00990b698bb004c85e4c5b80263d5a62cc01320c131560098f54833b004c0ce4c51802633ea627c0131d55311e0098e84817b004c05e40278026009a622c0131cb9148e2b081df17fd1266291871888531264214916a988703fc0584c3f8aba2b1a278c4a511d113be27884ef09ea2e0261ec2f50635164e838859323bd30ee0ee84dd053e46ac88f4adf86721252569cad324da2b7a418c6031495004e0098830987310149104c3781fe444261ac4a92021018e1038d0a80bb159c62e405385de0962009c06300ba004c029442b885634ba53bc46f14ed13c62789070986311646a04c2d8422316a59fc42b1a592b966168b3f0a8e2b92616c5410a762b7a157cb79055e166c2d09016985314ec72a4c2581a605043178448983b158c241901a9827120432d496989ce070c284492185421a4c786873903aa136c96344f788de11ac4b44061807e01ca00dc52b1d2639cc1ff801b028220da00dc0611ce63a4c1ff801a86f33764490401b8a56162c111925b002a3a2400d922b170e2b342468dfd1c36384427b8d76844b182c2c2406d81024412030c225001e0184112800f00da0934295801503f20b5c1bc8a7b05363e542c543799f2a3f1a030c1fb01763a4a00dc043076e01cc19a83b706f1005602081c3002a01cc05380a920d601847c6801a8a670e242994c0d9c7639141c28e4c80c301040e1801500e6029c83580611ee2035c0f4801b0a0a07941268bc51e9d1026164825080c3010400a8073014e41ac0e180610811135603b807d197100560e18015253a01040f484d503ca159c2c34c0b80f601dc03e8cc89813159412d47ad895a112236ece5d088d1b2e6ee84531bb512de22984511bc510ae215845908a2389a215ce2908a6) (ReplayFast.packedGroup 6 0xc1e8008436811f000c140811918d501c632f8a8b000620ec2b185c70a0e489c2d985ad09ce0a040e3808f00e20c1c7db858508020f2a074c01300a2138c4358b590006068c07448d388de2992435c5e50af207e42974837876e005479945eb88de11ac54d40e980a2004c2b190b9000620ec2f285c709c60d5c07490c104a1046e076814681d30144009811b250248a40ea856321720d5c27185e5000620ec0f2896906c23ccc2b483b701d204a42f54819a43211d490f480588d623f229acfff219a1d0c29a921e8bd717941668fbb0f9903a647785e90b7a349417988050bd613dc40c80e917b6482c55d859b1dc920662ff861f0eca1db438686bf06362532402c8ef0b7a2adc402920b14da278c772411b8ac642e41ab8b592452000c41d82d71516197c22e81e50612046c4b48d24900b2a944738b7713551ed657c860718c223d23d3c56321be3e8c28441b5992644c40da857a8ec73dec12e475d992607f21b7d1390006141c2d984e706dd0a062da82808027004c381c5490a7e2b1236dc0030a1e14241ac8c6a811f0b340fe929d0522023a140c5ad05011b265dc81468cbf000c168d2b10f1a1c0c368428185a20a041674651896a4722140c9690501004e2f48051002e158c6079229009e138c2f28003002644e48ff81f704bd004e02784e30bca171c001921d06ba0ce424683351e660054821876300260b040a345df815206d605c81b48a873ffc3a686bf0e861aa417b888312b23c9a296c4a115dd149e2378aa889eb12d442691c911a913be253861689d314fc3d344738a7e2ac219dc54506750dde2a280db23a2425a028c05103eb15140fa433f837e0fec075433b8a7e2d020fac53f1601036e29f8b2e815b15142a48adc811f1b6c2c3405180a206cc047805100060ca402892b1231a0694028808f015a0c1c18480db0bca14b42d9800300e2201417981f5035e0c843288d7083eb12cc19f40db80060fcc06d40ad80a2023c0fa805125620694056808f081e2014239918d11de4332056c05106760c24183808f000602b406dc0db01790cfe2a1875c8677023c0288003015a07d4194c579033e31920fac2d305ae07d40fc8003033e0452056c051034a17242f2808f000602e42bb83f5081e0fcc296833b09d22e4427a408f80a2023c1838309067d023e02881b3015a01446b685d106ee0b5c0018329189e046c2f282cf053a1e340d2899b0b7a463447790cd09821074277808e86ef01443c685e503ce069416b85e9000615dc0fa88190a4e2014239835b091a0ddc296912d0242177a1bbc3ff06ee006c36445dfa25a04640938d2e8a4f17941ba852d225a049c09583ce815b01440cf8051015a0c1c19fc33f0aee0c842c5433f800606bc05e40ad80a20b5c2f280030652313c2bb81f503ee0cfc0908b91059e0ddc056433f8006014416b8329189e15dc2c28611202a179409582cf015a0cfc5c944f5986a1ed40df43299f0a0ca2075c423095220ac075849a88bb000c6278d270179116e052923a858709dc30d8c81042a35ea13bcc73042a35ba0c8c2eb14d501c61848307022901be2e484230b71014602881891a3e01bc02880710af20c42038c18909020c442f2800303f209dc2978a551a71014668f806f000601c4028857708b901460018d7d03f207dc0c8858b09ea000c0fc81f70322162c24085e500a1064624081150322108c254849b205640542ef810518c501c668f806f0902000c161852700e2046c22d915f078e4a141a681f70a4a097a038cd1f00de0b0c29385770af212042e48003017a01c41e783d106e63d0422d8355127604a44354527890227d222dc3731e8234942db85df18650b0e68f806f11a607e416180a52386347c03782c3014a234c0fb84810bca000c22d852d0b6613a469c865f0bbe0dbc30a8a551a0607a441b445b9a3e01bc24083b320550b0e46984810bca000c22d858b00a3014429684a91a7101460fb81f906e60dd42938b9118aa2e24161825f03ce0d5402848d38bca000c29785b10b660b542ef81191905116e2f28003022a07e429785310b6207d42d982d50246116a433c01107b11f4e0018c550eb5197e2d98b510cbd116e87983b30889097e2e48c45140507d62f2886680df07d40fb81f900de12cc68f800308b615a42bb8f4104be1b844698d6d0ba217c460b874b0982189c38587d291a702940018bc3090e069c60383c7079e1844681801504b620de53d8ef08dc3174420284131ada305c313929b2441116e68f81f503f201bc001845b015202e4207858b0c97218c62344f5814a039a22dc06f000607d40fc845a83eb01bc68f800308c213d40cb81f50af2097a0fac4f503ea347c23080030a3f31642c544f59a3e118403780031afa11762bc845b8316097e52784b883eb347c230806f08261a1208ac40f082a02f204bd2870ec9023e4ed8769121d01be4cd8d1f0ba207d422d81110be21d0437d87430b7a0ad403788ef1a2e1d6c143809704be13d408a841d011e1d840bf845c84bf174432541158ba217c43a1899b11de025c3a086fb0de213d40478114812f16f45a7870c811f17c43a686bf0c3612d48ef8319056101be04b8f1b08b607e468f85e50006452428f80a90aee0dd47e3858b0a5a4b144318c8300de023c1e5804f04bd192e89d8d408a3f025c0fc80030345)) (q (ReplayFast.packedGroup 6 0x171c2b19281181e48a41a281d511fa004c4f788ef232215a412d8a51093e2bd44dc8ebf0c2e0c945464a51894a498445649ef941e129445d48fd8a2623f42e889ef138213d4527c46b137127be2de91f922ae1a6c235921f1656182247ec01313de26348ca89e308d623f24f7c8bb141e03fc1598b790abe285a4e8c9d113de15144af49ef8a8a27bc4de91d123f21a4c35b8f2903662a4247fc8ff19622c524f7c013142527468c685130bd2004c4e882df03ce16f44d7854513de270469e86010512028417e89da93df47e40ec869b175618224d4d1df0ba626a24e8c9ef135e16f42a284390e6e3ab48fc81b308de2742503c46b139127be4d785d30a8a10e48ef49af8026151450949a9802615143fa8b7d131d256600988bb002615143b4898e92af151451947558a8a10e22a4c0130a8a287a278c4f114a113d62de85f109ea1d0a1acc53f0a920d64562465f8ec60962278cae312ae2a1c10f8e5b05ea1a9a1acc3591a3e138c27890c100063abc62285672272197c2a4895900260d6468f84e313b207545028791135a17a414f919b22ae1a4434d86930eaa1a743a686b71d8d256600184f106b2347c2b390c109c644e47578c450cbe0d6468f84e30ace276417582950f1a071444fc89f249924f6075901486b3004c68f84f1181e48a42b185e9002e24f45578577182a0d640f28fd303862dca49ec5e91a3e005c2a4894d245207540098c97127a28124a6c9510abe2b1a49ec8310b7a182434d919b194522fe17e8ee4913f034412e459998ee31e41cb8e028b2716642c944f19a3e004c91481d5113e13c42a48a8115aa281c4d788bf053e46fc10686910d3a3a82278cd1f181e0d142f480170a9213c42628aca9213273c8ab8a249073287432888bc8b33166421b45359072168429a48fd883a41c2458c8b1094a128448448b18ba20c1a41cd0cd1ffe20e48ca489f9162227a45fca07233626ba458cd1f181e17a400b856305d60a54958878d0af22e140e9825c915f129445f489f9f5a347a343c30d02d637c2194c21f0d0d07de00192b106521e32028c4e3000644e428391ff03ee01420cbcf3f032d0b3e07982ce90fb138c799833523fd1e9e45888af0946271a383c94d0a2501461a880508db7136c89544178ace2e9a164c0bb0701097e2d6887c832f07f413a825882230b04164814680a3138c1ac825e802704440288013082e158c8c88413090e14b4201811d894e1362088c0510ac6004c20b86db0826000c5d69191107642e42f2922916b220dc3e9811d0826044424381971ab20f3a381c53f12211b6e02885630026105c2098f3904b63acc0d980128a5b158c4d94417802601442b18003082e12b489c85ab0a5a4304622865f9722484a2d5c00d06b216ac36d452d80a2105c29687028b5744e42e380030a0e16cc2d68b628a5b158c89c85e5181e48a4271870689eb1804386855f0a25105e00984f50bd2014400b84170e05143e8608bb30a1d105e02885630672000c60784e3174621ac3d3833519e215dc2969025082e34b2296c051181e0cd491485e51e66005412785e51e66410c4f782c10592134c0a344f580a23eb438142d5820e2222074c00318be31ac2834071a416477a009c07100260144074811986a6481a074c11903aa01c407480510026000c16a836f975a0086011802085ab023c8ea82c51336477c8ca920b1106261429f893c858b0b1429f852c858b14fc57c41c78a7e2cda08cc051002601c42b1850f069e008408c41b583fa4a748f241198ac6000c2878e6718bd01c600980510ac601c4065c35309020dba038c0e900e2023e235846f11f901c6477807101d20464047834523aa17c43a5870b0e82398c3a1869303aa0c1c47e9295171e29c429f84f4811f01c407480510026023c08c80bb20d602e4001883b0ac6171c28385b30b5a13940da80cb175906d620792c5038e162c31683ca8233023c05c80bb00a2004c03880e9000620ec2b1850f0a12399c1ab85ad18d607f4065c11906220b52047c0510ac6004c074889f21820b142d581d500e2000c41d8bad12b247542f887411cc60d1408c88ef135203e40da865f01960b5404782f311fa188453689ce8cbf008c1ec800302ae315425c8fcd14aa26cc7b08b8504b906d612781b51acd16ae8358f3f253a41b40538d670ec50b160288013000620ec074889f175a197c08c8023218201c42b185c70a1216cc2d683d9058a0b542b185090b6616aa162c2c51e7e4a7413a8d6704b11d7620284c68cbf004c0018051113e2eb408c807101d20144860875d1926197a4d4c5f10e861bc421e915313712566009800300a2227c5d6811900460034860807101d220ec2b185c70a0e489c2d985ad05020f644ac85ab05a925661628959014e3be22d5c9a91d9a16aa4acc003058a3cfc94e906d016e2bfc12e493b827a04e47ad489f91de03a444f834523aa17c43a186f11336477c8ca921f13c214fc47a489f80a223bc0749227133607548ea85f123be1d0c8ca921f0d262ddc7868985113d23f629f8b168cbf4a44165408f91de0c1a038c0e90026014416b807106a60144074801305ae01c41ab8563011e4b1c0ea865f11de23f44cd881908d6234c29f9093139523f6028801311de03a416b80710cbe0d148ea899b060e487c8ef4307883a0c1a473c53f164d) (ReplayFast.packedGroup 6 0x35b2081c07102e60a1c06d856900461e345328ab7020618d46a0417380e2008c3ad416d839607ec0e1825881b7008c75c80708113162c038828f0a221e341178013039607ec01281b707b229941868def1bda37dc6e383e303d5008e0068023011201c417790230b0243042b2885902e60972044c07106b20034001840f011202960cc8c54804700340d2802303e902265cc8070804717a400982df06b2104c01185811ada022477390f305a902262f4801305be0d64532830d030a0b52011c07106b2003400180230ad215e4255808909661b82050c8591801023e009830d14ca1d542f482df06b20b5455b83bf020637a42e9816c8047159417780130bd20b7c047802314ca0c346ea821718e5023e0098259039620fa011c3bb002a14c2006c07106b2003405280a9082a1f4a006c013004602e405d80710aca0d64207878d062617a400180f705be0034232808f2322311c20083cf024e09dc6f98deb08b23482006c35900e2000c0508bad001a3be40098023017603dc10080b90aca103c3c6831307b617a416f80db097646446238401090e33547088e051b4638646f880770186016c136840a81b7008c0388359081e1e342ef40a1802601c42b28359004603dc207878d0eaa0ddc19d847301b611940cd8c0923220a1c20083c7068a13142a48b4f05fa028206dc07106b2008c00980f70676103c3c6847300e215941ac80db232215a45f382b081ef103c05d85650aee11842c58fc703f603dc1e641b1a2f62cc20b6c45f23bd04be17585650ec61b9a011c07106b204bc0fb816d06b201c42b283ef011e004c2e885f10e9a1afc0118703038e0c1c0d8831a860f128c4d588f11549008e2e8835900e217c43a08e6300062eb401190c1001a09dc55b8ec10ad212cc06483070b1629548b58494860f000c5d6800d218203240118c5502ae4bd213bc013036314fc0a7416d86b201c400181b1025e0d640388003175a003477c801303ee48a40ea8c0f068a05b41438277060e0c2e2358b1c860f22c4484416d8aca0c1c2bc816d1ace0c2a183c5e905be303c860856503a607ec12e8bc50ea61f3213bc8ef04ee17ac23588d319f226e213bc5d11ffe0c1c3a5874d0e161afc41c915724f626820fbc003175a0034860856505d60a549588ef9191904be038856506b204bc1f780da825f01c41ac8003025e06c660481b103163152097c1f706b201c413b812e856325642a4412f9ada17a400982df00e215941ac8a6505aa229455b8569025e0a1c2c590f3039609640e18c00825f29946b688a50ec2004c2e885f10e9a1afc097831914d612d415841f783ee01c213bc0130bd2000c1758bc305be299418688a51ada2adc6f885691ace3f1c1278185878a09da0a7c14f03090fbe20989b281b714fc06d854519590b560098a6511d50b165368aec835b459c79e412f915e23848c588ce80e301c41ac812f0a6a158c0d68359025e14d416a82c524164a6c4cd807100260fbc7ef42d58ac6000c25892db06a616ac2d982d518d50b1629a812f0ac601c41ac82c5035b464412d81ad25910b16313845d0a6a04bc0098071241e0d641628429081e305420285f10e861bc4866921f24322ccc91084b32519189e0d2812e8a6b01c40fa44c1a4d62bda097c35900e204bc4e88413204a158c8c881b325910dde2f48a70825f13041ac83770a6a1194097437786ee01c419d4377898201c41ac812f08ca14d41bb44738a8a11ca29ad2db06a6196c273873f244d0dde2ff918d06ed04be29a835909820d4c91392db09ce004c038920f0c4e127c09746278ac616ac0f2453580e229ec009920f025d13d63008b2b08ea2cea274cb2708ea2cda260c45d002601c490788ef025f14fc097445d80e2023a214c071002643343838a2d0a7e28521f7c1c708ea239a0cdc5450bd213a2097c4f51611036e2a280da80e323f40d3835900e204bc940819b00260c342f481e714ca0b7c6b7815388de0de2097c35900e24a0409781530a8a2c1a0a9c9af0ba617c44fb8740825f151452d407191fa0d6400181530ac62d6403884131e720672038c1532452075447e8071093e004c2f4929b022a0b0c8ab829f09ee4ae409781bb0bd50b0e91e89ba82a723f40d38d6d02a506a654c82f514c5054e47e81a7035104561618a10811304540a9842901110b0e2508a0e835301c41ac801303360c3453281a907de004c2f481e705be2adc3b08df10ad20f1416143ef80e206a40cd8a65156e3ffc3a1874d0d521afc330801314861c1452889fd0cca2aaa0d4c627094213020cdc1a511f901c647e81a700e1040e009895680e3066c4cd80711032004c2de81a9245207542f584f705121824050869b02060fbc8cd8bda835329ac682407180e2266c8c689a883370d64557856311fa06a45ac819b08b901c69148c0f0ba207541a2899b0a6a01c256ac58b1dce14c2557d18d133635b44d44a9b9176128c5084a8791f6129457a48bd951a129446e48af915e287425188bc94e315145384a7b8a8a4742538ce9914db1294479416d8ac6138c298816d0b1528b672f874d0d7e2f9c8d0927a87df040c3c084751459027e1f7809e94d735b48664a6580262992521c545148529962a2816a914b004c6a08627098211d4452910f12ad22962a28a729147228c4524a518a8a25ca47ec35913a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1da48bb41858ba617bc3a1803b23120d620a9c153137a054c2e980e5001a17bc3a686bf0e861aa472181d5030a0ca42ad82ef1932296a0c2c1530142174c30084c122c9054e0ad80a10ba60034300855d00760b0c39e403b8ba6423476d803b0bde1d0c318901309be1d0434e86930c020a7c6b181d70e1209b43b9841f08423e02089c2fb02260af2050c5d301ca00342f787430d2607ec0c280a108520c1c85940a18ba600342f7874d0d7e054c79480a082a7174c2ae84df02a639aa194c33112460ca44cc43318ba617bc3a0869d0e861a4c721833105ea0cfa198d1f9113107ee2f482df0ba6039400685ef0e9a1afc3a18693030a07ec1988361060f03e41834361828e44f46044331895a11942e9842683f700340c2853d066106162f482df001a061423e86870ba60d8476d418581ca06144de85d3001a17bc3a0869d0e861a4c19f82f514b5061600680e5030a174c2f787430d2618042ae8edb03f60fba0c2c185228a2c1a0c2c109030910a6256847d0ba60034213d055000e0d1422483cd081f11c44d643318662001c1f7d01904ed0cc62378af684ef18042ae888e830b174c76d83451869051e2568c25028d03960c2800d066203942f482df0ba617bc1f78a8d0e8618042de841d08d6102c13b84a511562484464440b890e386a1f7c5630caa29fc238847d1c3503960728185001a174c2f787430d260fbc4d188e325de2a721f7c55d0c0222f4447414788fa33d40a384270342047a072c0e506610f36099867881cb003423e89810ba617bc3a1869301ca0dde82a8361868a40aa198c331030a0d8213bc5d30bda1d0437d87490e421d0c3788377133a268413b8e9e86ef174c2f687410df61d2439087430d26466c0ea922906ee4bbc540836f153d0dde46d88df042623921b0c361133e00342e98a830bda1d2439087430d26466c0ea922914fe2a4c1b7c4e106d22af21b0c00d0ba62a0c2f687430b7a418c30091830e190cc60c2800d06620d842e985eb0bda1d0c2b1899f20c617ac30085d30b7a0a7c1748a8c86c3158c240835318264a0402091391276379470d8da703e2149a1acc6010b7a4572198c185001a418c30085d31522157439e42e98de2107472986db0e7109de1a28213181e26920c2c1a7030a0ba40e3c5e9002d061654782e9001a174c0c28601151a071c13b881d06dd0ba654781850ba6003454886010aba071c54641858ba600340c28a830662448a0c2c185021212c4212800d21060d240a485d30bda1d0c35485e9133e28f418982e912890d2621192ad037d06160068a9109620612198d207068a1c4485f8119152103966b189a2800f174c2f787430d26358c72180370e821a7414f87730c6218042de855d09be404c82a81d701ca20a439c80fb0662001c36384710691039601b85ef0e8618c430085bd09be404c82a81d70e720394198865d1f050d560ee919a867f174c8cd91c7040a4842086c3690a41041e086810718d50cee74b82010ede1622189c4b1002e01045d683532182078c36e43079ac626f216ac60121910ade0ee81db12350ac610f856b23e909de2af894484db157472f87410c02174c14f816d22c9091680c870c847b0e2c63f4213883a174c2708a3f06d2148415b8cec830b06144cf41fb911e127c0fd41f389c215b40f941fba2ae0d142798c8883ef170c95940ad815a2b920e1c0bf0fc106de2c781b6808b070c02241f589d60d820f5c07909a907a62eb866a839b170c11e41c789421faa0dcc8a30ee906de3028596808b003c022419d884606e20cdc5c323550666301909283230a7c5b841858be61d0c34987110c02137c64590be82e711bc40240eb81d60f6405c902f067d05be1a38a0e82db16f426f9055086218ca081c471141903de4cd90c881b70d9c97440a588de11ac50e40a188de25ca047c16f11e9022645684a5137101c647b84a515e1008e5b5890c801b01c41ac800d0aca032c01181f480830d4c913402380e2008c3c6800d0aca0d6443a85c9002617a416f804105de12c4047857914ca0c342bf80a0808301c4011878d0bd2004c16f800d0aca0d6443a8a65061a010404485790142093c1a540a18aca3e146ea816d01b502266f7878d0706000c2c58ad51bee0a3c14b8f1f048a3b9c1ba83e3017a333c6e38d9902ee01dc061826b00b21892020c01300e2008c3c6830d001a15941ac887514ca17a416f8d6f0082004c00680890af207ec2928529039a01ba044c01300e2008c3c6830d001a15941ac887514ca17a416f8d6f002601c4011878d061a17a416f800d0aca0d6443a8a650b160a5c07b80890081023e03885650b0a008e038800d0ca60d6420a800d00e2159443a802305d60a5495880a1001e3be40c8402386b20034038856510ea144411780130bd20b7c532830d00460a3c2c08df7011e366429883bb15a1023e0e581fb1b8e00940db916b1bda0fa40f5404184123662011c01300e20c34006856506b221d453285e905be104c53d84151baa008c02086151ace15a40478465014a07a40e180db841a3662052c35500961122020cf7b0aca197c42481cb00821f32011c01300e20c34006856506b221d453285e905be37541098d6e801b0034038835900060dbc0fa8071004600341ac800301b62d64052875b00e1036e006800301b615dc2bc8103033a) (q (ReplayFast.packedGroup 6 0x14a60ec8e428a4f4b248c84525954a3ca44b844e78ac6139c0da8aa289ef181c27ac437243d13ce2b0892c89e3261449c44e998d6094226dc133079d096e2b1825a89ab22cc62b820518d91326537846714d1131e250895a898b25bc2338976895b11ac58c44979672119c594447981ba1062239c36913d9118648384671201117e05c815888bb49fc51c443b86b22b4a218c5bf1e8d063e0c78b0686631644198442fa2f22c3a214ce210726388a213d059108e1612212c3891bd1107e71783891c4d103e207830305fa28f2207c9e905ee27e2205c0bb229d0fbe28b85151b550f362ec861f15c21d9a1e1c5ff24710e6e1d886d90bd90d861cd8e3106c238e41c68e3487370e6c60643ad95da15844ad439b8a6638dc1c78e3286c30e641c38e4086b30d641b08b2286ef1e044fd82f705fa27aa1b7d08b0f3d0d861a38b0486b30d1c579433f892e12743089172866316fc8ac432988d621ba189c4b516710c1e2ff84f485f70d1c575421b9c96086c6e942a585f60a941d5839f074a323a109d1c118fa33cc10942fb854a0bec1d08399194d0bee64a83a71c710a9615282fb07360e7465542fb994a0e8c72642f98ac6139c28642d185a2314a174c2e90a2e146470542e99b3a14546d442d19b3a0e446d0416f82de284a152ce3b1c6e0ea4648428b851631bc625820b1ad50a2e6ca8c2d1abd09de295905884db3594168421b8a9e3942109cc7d1dad06460c8821307520e6c63a421398fe0e7470041fb8b3207ea0f9c81703e6439463c41fb98fe38541c88e0883ef1c6c37741f3a19e0e1463a41d79c1636a428c8e1e8323385463c83a31bf5061633e821a823329fc28e8a9281fb173c2e684e8800f001c50b80fd034e046400388bb131633ec507411981fa04640d3847d205642cc1a880ea8307003433f4149944a129446341198232001c5094119830a03f4003800d0232069c4f7411988fa17441bb40fd800e064407e849f022a2a6c08c8109084a0d240a48e5913f2262c4f489dd143503f607e8183000e02920c1c00d000e064407e8a0f131617cc3a186f10e82174420e8e53068a303c50a84e103ee27a207ec00d000e064430080fd2446060c07c90c9182639620c1cbbd131503f600380fd08de284207ec22f001a001c0c881d70be622ec3a1874b0e9a27e450887d70faa262c337870b0d7e472418d831d098e12cc1f0818304ca0a2c29b864303e603f4397880b171907ce2f987430cde43ac019816283af18042f481191cb243242af87d9062624b20c8c007001a061408a8a9b0212174480a8c3508ca0d1476d8a12830b001c085800d0b7a180439b81538e8a044e2e885ee8217157450940e595e2128457d400781ca003400389c11c8607542e985e902163c747339229050e0b7c0ff8840821b14342d984448217001c4e085d3001a17bc3a1869306aa2c0a082c59d087503960038a94807742542a682e2806f2eb400b4007807600dc00380e5149e103c1a983cd08f1039623280fb08e2321c32d92db020a042c3dd8c6a814311c4526403b807600340728007006e02840898153001a390c0ea92290ba617bc3a186930e921c8408692ef0321054e2b185d30bde1d3435f913d04b500ee0068007006e028408985d30bde1d0c3498d6301f217a401d41138ba617bc3a186931ac603e472181d5022605cc977814788de2baa089c46502260d4c5a484450c22441a089c47108de2b02050c5d301ca00342f787430d26358c72181d5053e00dc00387410c0202840d3800d1c86075491485d30bde1d0c3498d6301f21aa408984f721fa2e72089c29f08ca00347f9865b083628fc23884f0814317a417784c90626399c0d392290ac6174c2f485bd258e136c16f81970c6637e421791c4806f028401b8007001a06140a385e902260b7c2054113937202242e985ef0e861bc40a98112828f00340c280a1006e001c72181d5245217a416f840b028e1da40c8c5d30bde1d0437d87490e4223a410988f4828f174c2f787490e4204365778abf028e13840864185834e02820a9d2251ca5051e0f88aee8227174c2f787410df61d2439089b9135a084c4df40a1800e028401b82c30ac6174c00685ef0e8618042de89b905d20a944cb40a1800e00dc00685e91c86044c24680a08227075473392290bd2489c0ea82df03fe386c1e187e4814317a416f8e1a806f00dc072910f132d00de00385d3001a17bc3a186930bd2358c07c8037007711e416f8146806f00ec2e9800d000e390c0ea8601008248a401b8c970f6a174c2f787490e420dba01bc5d301ca003472181d5000e48a4020803b0bde1d0c3498d6301f212a461a8425068a0d240a485d30bde1d0c3548b9f0e821a7414f81130c0245942af8e430d26358c01b87730e921c8436b866f119a292c52e815f09c207cc65a8c9d075900ee0038119038d001e00680a10076001c503855d0c02054c044888e82a7069c07dc46b08de271a003c00708d62bb201dc0a101ca00340a9803b137a022413b403b83f6003401d85d30c020b148b2403b8ba617bc3a186931ac6390c01b87410d3a0a7c3b9874d0d7e18c430084df202600ec0c881d70e1203ec20f8c3d218a18ac17c86830dbe3cac8fa92631fb1054e0d380a1001a054c0c287a704ee26f20c2c153014200340c286010ba623fc8b281fba396) (ReplayFast.packedGroup 6 0x296a148ce630d3a07a212dc25b052228044cb90191376180c84b42918aba2c4412d823b0046004c789874d0d7e181c14892b514ee2a3a148c60714ee296212dc0f704b62a1c12d829111f628042ae8cfb15e10a464dc89c10c0215745c1425b8476004c12d80898c0e2804044425b9e261d0c378869313fe15744e08af111ee03fc15984f921b508ee0118006844314ec4f841cb89520d22028c87500a1071e2df84fa836f159c287409f84e2027a0d8c607047504be14a812e82eb12940ba418f8b8630ea0a3c5d70525040e1538b9a80470034011814700e22c1c5508a00804706940118f130e861a4c0a3810316ea09b41aa82d713d1008e08181b3028e01c48e889ff0c9a06c401191cb16d645da011c0231641051e4e2800d0206051c373821d1e261d0c354898b05c6265a0a3c2d704d9040e0388147020606dc0c78a00836f040c4e241b5836e0cc439e41038206051c0da80130d8a2dd449c41b5923e004c78987430e2231344e0414780e22c1c038810312be01c40098f130e861a4c4de92a314b5040e0068071028e06d403881470b9a040c36291bb1381040e03881471e261d0c34981030bfe30a448f4147828e276c519852912fd06d64b38727138906be8c789b8828f3c4c3a1869312be26f48fc8a1282331d4c09c8448820f130476982c2820715842798355123d03f617d8af6816b003c0ff4093a106108c5014071a452489c04980b506ae01c49638e670b6a16b42e380210956088427440b5838e01c2049c1a700e3024c0388041016a11c456540b580e201048ea8093016a003478987490e9a1c8435f810302324ad42b6409380e201042b180b5001a03f408383450a1a0be427288610125041e8ea85ed0e921c845888b0d15322b2c27083691e3a148410583ae81fb00348ea85ed0e9a1afc3a08e630e921c840388041016a03f40818119256a29647a88b8e82072a5495a8a5e81fb01c407bc47d01d5024e5c88c3480e3024c03880a188d6051a049d1d50126159c05a800d00e217bc3a686bf01fa171c27780f702064ad405087fd1785040e257881f178503f6235807081ef0ca45e1810280e3489c00680b500e203dc45e8a87110e295a07bc34523aa00342f687430de202d45338535110e2bd2038d1d501ee22f4038808f150e12942b5873b119903de1a292a50bd9024e9138345016a024c477800d01fa041a049c093016a158c293825a812700340da88ef01fa03dc04940fd81fa20640d740f7816a23bc179800d01ee17cc3a686bf11de487c8ca853f14ce2c6c45041b5816a171c2b182f109dd06be183873c8127024c91341078be61d0c3a686930de21afc083921f232a13dc4f085a12402228208bc94d0e79024e96385b50b8e16b47e080430126158c90e80b5001a06d408b8a4709cd045e2578953020629e4789410791de42ec2c98524819b16cc0838888816b06940d980b5019a48ac1a988ef18e2156c4cd84e313b20b540068116819b024c06680b5035e0c7c0d983090ac64b1c9138e67036a072c2d985ad09ca0d5c15480f11d1a12e419f41af816a158c9138e670b1a06d41e08086822f23bc185881913fd0336914809305ae158c9638e67036a15d205ac0cd052a02d2075c93d202a40ac19b80ea816b03342e385631f7e02d40d98291035e003424f89fe819b17a400b8093019a02d408b8465222e24f2148c46f08e22b6a0d7c4772431045e2f480b503662b3205ad229016903b60768116816b06bc05a82818ac60c941a540b5a44e02d490e81af01260a64148862f03fa0c84165812b18f5033616b856705d6096436880cd05f23de20d7c563036606bc92641cb85021422066c2eb019a098205ac2d70127024c25592b9000d024e04980b5141e024c05a80070a962db40e585490a65152e2a59229012602d490b800d0b22256a2a4c471157d14ce003853316da33bc9148e6703fe1522299c54b001a024c05a85328a97024c05a89b88a6714cc4ad41cb9516340c91340b58396024c05a80070366029229fc0ff0a7d072e0e58093016a27bc006853f01fe22ea29fd08921d217b20e5c98b016b48a473381ff000e072c05a846b232a0a545b68cef0a7d0b5600690c8816b072c006809308d6022405a41cba452399c0ff8007001a174c2f787430d260a7c87f80ff23f2228414a8b6d19de021a086c0ff24be4bba049c041012502d616a89c0812702d42b3800716da072c23280cd012604320e5c007016a1b9c0e58b6d049a152614a853f8ffe050c14545338ba645d48fc40b58a9a003491480b50a6614fc2c4854b0b1e173c2e98a9b0a91152e2f787430d2647e49008a9b0b361cf229fc54d0a6602d4914800d0a7e173c80c873d08e220c2299c0070ac602d4299800d0b7a17cc3a1854b1142128c8378e9b0695152e2a6895c8a6702d42a6800d0a6617cc76a85788a67153405a800d0be61d0c80c85bd20de265a05ad2290a9a02d44aa85330a9611de23b894c8a97284457c91f91daa2eda05ac94d001a17cc3a18693232a165c3a487212452258449685cf03e202d41b485210a96258a2cbd1f9254627a22c8cf3123f116264ae84771062325c447892a8af307648fc8a9b16f915b62388a4a8a9b06cc0034549911e28a423b8a0a8a7f26d423b89d28a6711bc29945378f220da40a745359ca6295a299c4711361))) (q (q (ReplayFast.packedGroup 6 0xcd40148da31b4200cc674803102fa369425f83e10c32314c02183b7182105f609b83d705aa070c09dc0850f821244030c0611a8d04de0148da31b4200cc67480311b3a0e341ef808a8267049c6864029828200a2092c3b51d1101860198ce902ba038c03040bf806633a46a3815d18a602fc0718d9b1f5e201c6d08da3065642c43e080618c7618f43338645029a00cc674815d05aa05f40bd8da51b320fec62e8c59024901364db86eb09a900ce1198137009a0b5409d8da509a236840998c530066018209dc13b08a2368a019c13b1b460e9c3e086410dda18f432280bf009a12ec20383e307ba36a46cf8085006612646c8413b85a2100c09d8f431b3504ee026831f08060b4409d8c5307520f7430f42d18276314c6ce84db1b420b441ef83a91b36031c09b804d09760b546818cbd081a1f0226dc4d70099100e243804c8753013425d84028387073c62941259b1a070c6c8402998a636846d380290752049218fc4d71b4104de0d3804c824b1f0405f8f9a824303ec18f404d824204dc6d18d0d009a11441968da48123314c3e087cd0fca024465e404d826e049426d804c824b04946d283ff0d09049609b8124880726dc32086ed0ebd01867d28cbc809b04dc0268d9b05aa100c1968da100c2314c4db863b0d8230bc6cf83fb0d09100e6d281259b4604842288d0c809b04dc6d1804d024a3672196c3f50d0902762b191cd0806429c4d9404d813a01347c5409d865a027432c8d9d0cb63a245c3465b9f3e40aa32cc32d1b4604962298232813b0cb409284db065a049404e813307a102760848383065a04946d082d5069a340c1db8cbd18a6030c3e086410dda02743168e871b51027662980291b460dd4342809d1b49187e7448d9e865b120421f8d9b024a3684216832d1b3a04ec7448c531b3e0e740178419936e0cbc741432d887e366c0928da1085a0e14196813b18a600bc74189b6824b0b5420c8f8f253e36746d2861f08b2049230fcda51b3a113c6d145459b3a114c6864419a5ba1064232902a88330b545b28419078210fc2a285810f99106616a8b65087e10641fb85459b4e17f429882e9001a2c2a045c0c31022022a260c12b1a1912661f183e11b5225e46d243138bea367a16ac0d301b2314c5c58d9084670484686408d845e023203ac3971b4d00ce03a8033045e08cc6ad8b5b1b1904960928d0c858725a491741158e263aa2083c1df093240ea072c107022a1974072865b0b9e0b0a08ac115020e23bc24f92b909820b5400987270585045608a82c2843308647544115893e23bc95c84c123e60b6408a829f0cb60c4c181929a8627039408381df043e3e5a083c1070626127c477902123e6151400986650e861a4c32d82c30c3e3c322a2c8ef093e0b5495c84c0820f196c32c85450cca041c3a14665a3e602842f941078d2647cc1618f0d03aa01c40834545a3e6197400981150a8a130403882c303aa196c8cd8eeb05ea1a441068ca88cc3178c945465da2fa2a3a32dca590942295a32cc31311de087624f902080a7170c30186090d6206640ea87e71f320a1c10e8052855f170415741058dee041232ac5c320dd0a2e4a68f1480c7018c145442b88562cfa329c9c303b22592326c4b522a22e3a029c56500a511de2df847688931124493463583ce2eec318c6310ff6077449346318ff625f2315c60923721cf2077c5d9057603bc39a428389c617848ff8ee301760a0c74991208c4f42e46aa8a408c4b1dc4426461f83aa008a2f6c303125d17ae2af821f12863c3a2e7c2890b9d176e00986c48b9f07642dac23f1eda4a8a2d9c44f08b234fa2d5c4831ee511865748a8905ee294a013c1e303c2009a21bc43714ad05ce0b984608b3b158c2ce858521860ff490690de8b3b158c1a14599a45a2bca105c20b1bc1165e6db84511a210d0e8b587bd0685164e2fa832f1ff50ade15b89a303b2251a2c8c837217116264b581d91391160e00685758212194c2ba857988ca40522bac4ed231a15d450081db123d15d63b58c848adb13e471d454d85aa001a109c2a51f7a084a2a5c5c321c515260ef82a10a01143e29d84dd0a4113561ee875e896f1b04617420b896e34742278d1a80c7018c105850f040a13542298c228a1f31242298c20841722cc108820b1a0d018e28784531a12018c61345358d963462215cbcb085514ce6c58caf040e370a294c5830889149e92581591f921272292c0a71f5514768e692c92049143e26a8d6889f73cc4159430f80260c3a27bc08319fe224a279cffd1e5a0972066c353019a141a277c2eb06424602274c5b31d5e3112256c4b509590b3e16785b889cf3f4c63544e18b8e3efa0bac1d902e9131e2b5855f078512be2f28c0f245221f40278700895b175c8de86590a3911de2e085c3139111c63b68620889325bc07f88a6875f07740ed891c869307748ad433f8bfe458a198c1dd12490ca62ff89a6812f025c5c74325883a176c5c0431f93aa119c4e64313898e2572184c4ed17f10c1e1898b4685f702dc05c857a85f349a425642f183ba2702171c02522310b560d2825a859713b4154c1e700450a9e715851b1b61066e26e819a84b7003412d823b03aa1dac2ae8e43142d096e2a2898b0ba608ec0ea85ef0e861c4487a89c08477096c0388b0704b601c411d801300462a4478982938356) (ReplayFast.packedGroup 6 0x11e2ec804683af164463841cf89d633920e4d08301c905b6300816c80a317940284119828a0462049c5c901250436252810c8387128c11b82390ce9070604d8ac2831b16f4315417b8ac605ea0c4d2cd14a9061e0098f1282f7303c9148a41066a0a0a097c295150a04ba0aed2b10f1a0fdc169412f834a1e3495883f71aca04bc13f819f017903362b180cd002d00e60ef84df0abe0a8410f8f0d1fca140434b869100721a343958f0516de08fc2a985571f3203040ae827107d205ec77e418581fe2baa0c0c1d5047505f60ee8289111606120bccf7302ef158c6078a41076a0cd41418c7082a30bac14a889f0f1905365fb813b87162fba09bc5651cdd04ce4428608824b108c19c410181fe0aba071c563018b16b492140c38f621dea05fd2c10a1102e68c98584814f28844e591f912d9026e04d85630b8e029c26b84d30b1a3ce405c8eb3049e185a05cc563014e135c2c684d309c1029e04d85630b8e029c26884cb11da16342c28fbf0afe093c7f540a7823a029c2b185c71cf5029e2b1861509b2104c053409b8ac6026c244901a814f27d405340af89ca1432053c34315bd026e038922916262c3c0d98b0b152e15ac2ea82a314c1026646a88b525122442048cbe112fe07644ed408b8c622ea2042c4a50a7d01d623385ff0b82458a036c0b9015202bc623406b817202a405d80af0c9501860f8800480bb0be424b404fa17231c4520804f1f15015e17b830e8093170c0e4404785120bf486b4043a54a214201acaad167225dc53785cf13a900ce5018f1080572c2c0a5802a805b00d426181d6805721fc6fa4029814e09e47454005806a314c0248383006633a401580430052366c1d98da1018e01ac32086ed000a0c4a014c0291b4601241c1803319d200d4629802b000a367c5df8433083236846d382151ab6015c31e87c1012232f43e680470059015e0198ce90052368c219803518a600146cf832f009200ac1c186c2805301241c1803518a6010c0028d9f07720ed46d080291b35012602b8da1009201746d2818b09a23f22024c0571b42010c0248d9b006a314c1d08b671b45017602b8da1008601747498011006a314c5df80610f8232f48238171012101860028d9f07ce01246cd832f0c761b041ea4057800a367c0248d9b006a015c629405d8092366c01a8c53008600146cf83f31b42015e4db84b70c7501260198ce9006a314c0158043066a1f3c7498da107b60ffc6d280490136368a024c043066a3a4c8fe8ee10256010c1ff8da5006a1f3c6d083db0a22343402b80490f99015e01a8c53018e36a40028d9f00fa3634857826b0ae61aca024cda900860ffc6d2803518a6031c2888055000a367c03e82d50092027c6cc4049817202ec1908fbb10c6091c12484f2806b010c04581411b4600d46d080051b3e00cc6748d9b00720e6421990ac806b05040998da300860eec16a8451006a3692021c043030e36740248da3089e369402b805d1f92368202ecd9d0092368c021812718a60e540198ce90056031c035863b0d823674002883d1b3d015e6ce80491b46113c6d28043000a367c1f284bb09a236841c68137006633a40158e06809304ac021cd9d1a1a010c22981411b45010e6298d0d1b3a11642298da51b4601d40198ce9005600146cf8d9d07ca010c6d080c7106500a64db80c70051010e267832c806b134494f402d84aa05c2014c6410dda17d2002c0351b3600a416a8bbf000a32f402183f116ce0d046ce83c500b6314c6d3804904c601746d490f305d200b41f6884f031a026402b405d87e215f40b8806080af314c366864f018a364406787e2809300a402183f116ce367404282d50dd23d9c6d284591a19010e01a8d9b0052021416a8da10086314c02a80c7136e18ec333804900ae36741fc8da70256343402e80bd0dd201b40bb81891b4a351c7778d9907c22fec180815080bb02140148da10086015c6ce83f90f3604ac68680351b36314c4db863f016e368462980c700aa0b5402e8d9902fe45fc24c8c5b04d2363202ec2850a3d015e01484c107be00d46cd804318a626dc31f80c700aa0b5422c8da509221ba46a3826300f205e43274049806633a407084c0808705040144005805200d40028141010a02fa002c029025634342488da5000a010c22c8d9c80870cac0144005805204ac68684911b4a060402b807705aa368400280c302b611641f08d9d07f23a240368383077a098c7768090806b00a40198ce9006a32f40928d9d008600140ae8d470256343422c8100808700a41f883bf068100d619b8029009200d4021848106c5010e16a8fcb21821044906804905aa3be41fd9148806b012416a8ef91f960cdc1ae805d06bd00a601a80291b4900d601a8011246900d63c48d9b006633a401a8d4701c6010c65e8da305aa3be40ad8f830cae199c0a6809902f207046868137824e314a030c8671df1010e6d180850086314c09b8d9d072a1f04030803587a600d4080413787a6010c01a8da518a60f5c09d404380860cf47398da3006633a4002815d1a8e049c6868451020312446d2408b85aa073a021cda3024e151201acd9f0053368c22791611b3900166d080c3006633a401880291b46010c6cd83990866423c01a8647000a0402021c0291b4636840198ce90062010c6cf83dd01160e946d34043826e)) (q (ReplayFast.packedGroup 6 0x5a42b286ad0e56404c2ac8785109e31c40ea8fe50eed05a60aa81b700f201ec3bc900f0ef9059e2338e6e82cb06dc40d4021804200da0aac85b036e069c114816702aa06d40b282db00f201f403b807b19a2353c6e4816904fa37b417b822a82cb059c0aa81b500fa01dc3cb817105b60594668417180f201f403d81eb1a9a092c3d781d91a89059e3fb815502e20c3403c807d00ee06543f682f505ca354c66d86ad02ce05a439590231102404c44a419582aa05c4186807900fa01dc17b8d5302ca336a0b8c0790fde20bc41087d10e8e1ac43b68b9682ab01e40aa84b3032a07440b887ef0fa21d1c7928b9482e307440ca8155096601e403d81710f5e0b443d54171836a0554259819503a2090c18681710922096c03c807700f6439c17b8fe50baa176465b81d503be213c1138c710fbd090e03c807b05a61e5a114c1b50f321fbc03c807b062507460da817102aa178c2e2848f03a106560da8171183205541fd882f0f52204c121822905e60654371422980f201ec11482e68487204c3d4882f00f21fb417a82e504531aa435b8b1a82e306d416a81b500f201ec0b8879906261fba0b8c155092201e403d817104520c343e582fd1a9508a603c807b061d05c6259807900f6090a0aac07b02aa08a40b88077199a05a40da822b00f60554114830b0fde0c7c18687cb05fa373a18fc2db1b950c2e0da822900f60c2c03c85d721ce0c4e86887b2861701e403d87990f2e1ea4121c5d721cd08a60da830b062608a425a87a284530c2c1898229096a2962114c30b0452213c03c807700f60b9c356868d0e560c7c439855f2026090c8cb8870863f0c2c25a831380f201ec41788130d4e0b9a185c1b506160b52115c16704550c2e25a861b06250b563d4881300f201ec86887c8845314440aa8171036a01dc03d879b04520c4c25a8165179e113c1b48ccb0916210a115c07900f61ea440987c91fca077c9018880845305540b885110f36059403b807b179e146c65d82291e463312114c30b064105560b881b50b8a01dc60c8e6d04fa08a405b8155092607442f185e1023e1e6c427822b05aa0c7c1908cbf0a363362190c61b105e204c17a87ec863f337c22c8cb2845712ac11381671f0d05c60da8171045208ac05d8f7c82e31edc2e2868b02e10c4e03c807d00f6208443b8a590f4621cc807855f20f21552187c2db1a910c2e03b807b05b6330a0dcc1b90f910c067f087f685f33f843e442ed8d6211c216accc119c6146c66e42d38f2a0b462ec90e684b71fbc3e5923f102506de0db825b04bb12248f4425b836e097444890130e5a1ac412d880c84bb026c43d425b9fc21f0a0dcd0051fc106de42d825b00f201f403b807b036e26ec43b8a5910e61e0c7f086ad0d5e1cac339855920260584427887115d63dd416c817a836f01f403d81b70ef21ebc40988090946170c803880105b21f2c2ec82dd248e05ec136884f096a131c3cb41b7836e0974168849f09460a0c0dc877685a301f403d82d122aa2702168c07900f63fa212ec1b723d201e403b82d10f921e3c7f086af0ce6120c12e42d185a20b6403c807d00f63fa44e087ab0606491c2a8817b109d0b46251877e84bb058443641b784ba06dc42f425d8ab6463414a914b05d64ac43c6825d10b2003c3ce826084bb0a5417586e71e1609720dbc55b05a20a54958878d21820d0c0db88591e16302a168c6070ab647a423282d30abe0b444e042d38c0e156c8f484650f260b467f086a91cdd096e2e282ed0d16434a0dac4ab2041042652e8a93256a2c32052c109036a029412d80130e4e22e2052c583014904260848023045e13b40f34109821228f4052810908460b444cf81df0d02220a084c56102124334169846f14b10b4e2de85ff0ac204ca084c0a505a6004c16a9015014a042416842d588ca3ffc16a874114b2398c207862085ab3ffc3a08e630a8604844dd42d38b9a17bc3a08e630ac217fc39e86c5137604844cb42d18b9a17fc0da856104b6004c2ed81870e7a1d0473188ab137622a4090c887097a364a052c0e50ac202941859265138a029607285610bd2029409090cc814b17fc07285610bb619ec05290cc836b06d40ea815b047506d60ad825b00261c9c2b081b5094626ea162cfdd0eed098679d826084ab09544dd42af9c8a36dc1078c9a85470ffc3ab40b183b207746ec8899016225aa149c7331dc20a92141c2eb11a109fe24f844101c909e651a8b2712222b9c20e84a508d2449a138c3d9105509ae48880ff164d06160c2890484d3263c07f88c0830306040d9808984d20224232826b0ba200340c1859b13c6473c87f426b8ba2060400685ef04d6157404d8a9105262c1a135ca95162206ac52f426988d62bc4134846b165602242ae818284d311ac595826901122c848e5818284d3026c0c0c0a101d700342bc80f90212060423785d109f626ea044c089034e09a2044c46501d609a4044809b058909a6134846501d60392134c53d01c9098e7248c7881df0a7c92c82fd21b2081407742598c1210c434d8dbe84ab3c3452c424988da0ca2123c9c1001a43d211cc4dd06aa077429d907a843314ec14481db0431045608a8b1a846f03fc082c1dd056613fc08286988467170c3f381990c120a1c0ea86b10e9e09620aec09b02b9085638881dd064d03162fb826d0189) (ReplayFast.packedGroup 6 0x1b4860812f0136159c00382df004e3c6c0ff82c31e32412c607858b02961ef46f98dc71bee37b42a78306804f06dc0f1812f05be001c03690c10136159c2e3830d029637d40018021019200ac60780f1004e03b45ac859d093a12540ab861518aa049c542865e81db138c09782df021e03b472b410f85be37d40028297041a3752078d139225e0d3c087849d091a03c4364402b861a00ac2f382ab031506de09782df000e430491489d903fe13940c5c00516160c340a5802b1bea18b428b8df680db062c04d856709723f24036415f82be34ea0bbc7c510d2203c3c5410982ee277a02bc9c1132e04244e2899f0ad6015a0dacafd161e2b242568b12832b07c44c8419395122b647648ae882bb197c42c800f1df20982097c12f02b906360ef82db0bf22eac072811a830f004c063406b80d614b20bbc26b04f105c62d682e082a70fbc153411b83be054a089c53b069103ee14f81ba81eb00342a08b0a81e726ec59c89770b6a2962076cf5f0c5e142a05cc0b90b0d02be1a880ae81871c4444581af0a05024e07a8092810b295c04288cc8127465c079922903c2138c076805f012603a43a186931e1a171c2f282ad05660a74061825080bf017c257809301d21d0c34984e300e2075478687f90b8e17940f084e9240a16e207ac5e900be005a079c4af00bf024c079805f01ea039424385e50ace075c11780e90e861a4c03881d505660ab414e8f0d0706004c0c080fb00fe1ec494740fb8bca138c03881e101da171c12840f589c603cc13d8345012601c402f80e90e861a4c0ea82ad0b423c343788181086d03ce079809301d21d0c349807103aa0ab42ca85a10b361bc40c0809b181e03941a284f522c903ce07487430d2601c40ea8093056603e443a86111691024e27180f30ac644e405f809281e7026c07280e90e8a16f4079855b13c61cda079c013013603ec4dd89c5181e138c05f886b138232e42b4859d19e207d47c583b5045a086a076c1e300e103a6009811281bf079c11d40cf81ca3c3430380130ed6026c52d40c7831a163c2cd8f02813f171c076407780ee027a04ac0770c5100ce5878965043e2982017c4e321be00cc1ab81cf245207941a7802f00060d5c61985e50b8e138c01981cf245236140fc850501d20b3c0e99291034a13ba019c375005e000c2f285c709c60ed49148837069e0d5c6199043012a317c0fa8267059a0a148d48193017a2a2c885402f89c64b1c271802f1b0a382401983830a22005463f80cf07ee303c9068e0f0f8e1b4c32080c700fe1f0466b40c7805e38241c185110066033c1fb8c0f241a383c3e386cf1d1e0d5c1a784e3039e171c62f80c71405033e271802f1b0a00547048033079e037c1e5402f89c600bc1da90de805f00bc01985e509c6171c2958b7f0bf6033c42e8416819f303c28883b718fe0e0c019852b000a0ad41038d7909c621ac7f187cd1b9a033c0de8cd70cee18ec3e04033805e138c2f2852f19e207d40fc80330766437a019c37309c614bc8b080f3076a0edc01940f389c609ec60c8cff214e2c3a019c4e30a5e171c2fd83d106ae13dc0198c5f012b03cc08d402f812a00bc27180711c12060470d90df01bf0efc2828e1501be383c1fe916e81bf0f7c1c1851104a5031e15a80df01e603d46948ef71aa100be1ba837302e238540c0838309da386c1da83bd1c0231fc1ec802f018e164c707409589c601c41c184ed0bca387c2978cf1002a0dd41b9817118fe38541f181811c360ed413d8e0118320f640178cff012a383a0b8c3b90302386a0b4ce01047a38220b2c1d925850586205860e818b158c062415f8f7a26ca0aac2ed1f31054e2b084fc824f43042b181d310b20a3c2c340d381a6054c70e81411c36049c2288d2882a701cc0088141024e386c6948f9d08a63822051cafd11f22bcc6218a6080fb39dc7e9827080f703fc05182b2807301dc01c40798a7645b203bc85300f201dc0068153202501e603b8155062e001c03e807900f622540c387430d52403c404407d80ee003403e815382a61ca203ec15f109e212c03b8155062e001c271922910d601dc006807d00f63bd42ce8dd082bf01f403d855910bd05560aa881b00ee008c0ea807900f61f247f2881282ab01dc0aa800d1e2505563fb87430d523f843dc407782ca055403b879302e2055403b815f0f463f7433886f310b605843ca85f922261e820b0c15500ee05c40af87a31fba19c4756885b23364bbc1aa81d50f4230743d2415f80ee055442d809b0f4a3fbc24487951ee60a7c42783550a7607c42ee84dd0d2e1a4438a87210d3a45b429082bf0c0a115c0c7407782e201e403b807b05120584120860702be19cc35e8f2882c31a3435d8f2882ab05540b4881282ab05a40aa878f02d2216c0bb816110ee40a407c81b882c305a403c807710da0654357867302c21f220cac16905f105de0b48fdd0cda3c1417c417182aa1dfa0b4c1b700f201ec0b481711012209c80786ab0d5e3ab43398fdd10e6026c43c8835138105c60db817102ee01e403d87af201e1eca0bbc30102e305a442d807d00f61ab4357872b0ce6404c2ac884f032a05c44008f73206205da0cac155058a1efc04d89ba82e3216c2f0807900ee05840b888651fba11ec438417180f201ec2b38c7103aa3f920b4c15500f201f403d87790f0e)))) (q (q (q (ReplayFast.packedGroup 6 0xa402182870b8e171400481b3034a2d0c318808500ba03ca014c04300521714695808900124b147d88f4d236e20b4585408980120262021c043002601ec5f181430111010e0148043090e319a021c5c90ba2171c2a681ad0be21d0c34980431376289c8fc800912e5010e02183450b9217442e3854d035a17c43a5870b01ca1d741e583c7028a00345f140438b9217442e3854d035a17c43a186f101ca028c0218b25015612d461c40438b92171c2a681ad0ba217c43a186f10146039402140ab8b92171c2a6860b164a469465c40a38b9203947298aea81430b5c045819f051901ee16b8be2805300a40c0800d17c6050c60240298b8e1714014800903662d0c0d28085014201762e380090b8a18c402e807a8143171457e405d8b9203942e285c700122d0c14385bb0c163d2c02b868d00ba1314233823f14d101ee2e285c913ca2cb403d8b3c810b172407285c50b76182c0b9890700ae2452014c02901aa03742e385c5001208940f3863101323d040504029810a34ac2d385a5017a3d3401485c707020b8c2e2860b001226cc318809905fe02865d2820f1699021669580bb01090226044800d1809022e2e385c503ce022a04fcb4d07462eba04ecd2b0b8a0b7c2e381e717520adc3fa905301220bf45ea40998b8e171431a40858ea210041124079873a2fba013c079004e49dc013808505b6009c8538078810b009c03c91b114fe2b2c03c80271062026404e80851376170c45f85ab01c9027650480858132009c0278ac30b7e01e47b98465010a120c07280568133026461f4079958a26b404e80790132044c561409d804e027403c89c1106213b429d8c3f0c910266027802680f32b2c4d68607004e01e40278239158501e604c8027013e01e44f380a11fde232a050c21d004d01e6013804f15860a84303807903ba345204fc027009e2b0c303893705420ebc68a80788133026404f8027009e2b0c754870f0e4a009c0278ac3132a0ac44e0409f804e013c5618ea90e321a6c29d822f2546079c4f385e3013e28ec76c818c813f3aa438c869b24020a74013811504320bcc0f686608133009c04c809d809e2b0a04cc6071d5208e4387869d0bda2652042c9ad0c26184401380851596027453f809912a2077c5638ebd1495027604e809f158a184c30880270a76021204fd1b1004d0276013804f1586184414183af03ce0b746bc40998c26009c30888d0810b480c56140279592009c04281c10b7a20c4276854d01d21d0c61f870c810b2b2401380851586153407487430e22026412381d5034e08ea04ccac9010a3b4c5614093854205b2042c09b004f02145618027002e325a013cac9004e16f44188093051603a2049cac9001a20c450285d3022d009e56480851586009c07487430d2601c45258bc113590216564854d01d21d0c276800d0b7a20c461f870d01ca15d464b4081894a0402028c5bd0e1a1814028407d828a034a03bc18f0c0a08e2037c0a10b3101ae75385f280bf0de412a40558952108c73b8fd300fa117c0e5404fa062017c9238179009e015404d856300d5017e02780550136017c03785e10dca1472037c05f00aa013c04d85631d62189c035c51d1f9202dc17d80b880bf0b7402a809b0ac617dc853809d0b5e16b41fa8507018a12a40af405580aa47ac027924705ba038c2fb40578bfe492202ad0310136013c02a81790ac6015c96284791365015e2b18179193e01540278ef120a64b142458ec3203616b473b8fd30a0e4b244d98757023e0f04215814f0fe6015c02f844f1861017e28a85b280af34dc22882ae80ab40c40bc805500ae3b0c2ce85af0929015e2b1858d0b0e0fdc04d805680ab015402f809b0ac6062202fc04f0ac6161c2458ec30b3a406c2d7849d1fa6017a02ac6150ac602ca027c17100aa159c284804f049e40c42c6858707ee026c0bd80578a4a15ea02ac5670a12013c127858d04f60bbc30a812f01360efc5428eb10b5e43bc2ce849a809f40c404d805700aa04bc2b3827b009e3b0c2f0806b0bbe26ca035c567025e09ec02a8057009e3b0c2ce85af01361054877806d0939013e04d8125203a3a740278527239a4094035849d00bf0bec0ac40578ace0d2a02ac567016501460c389e2805f1a4c3018f0d048900ae2f48015802a026c097807103aa009c07487430d2609543a5870b0e82398c006802b00be03ac8ea802f17e6298c028865101310146028865111ad014625a861c805f03a43a686bf00ad0056097809b152e298458989c305ee00bc00a8b0b00a20754020819301ea06d2028c2f70cd100be04d80a28057003407480710e8607543498255005627144cb8623133d00ae0068f0d14ae11d40424015804e01b4860809b0ace171c2718c0f2452024c2f280bf068a075400a8d850a5e21f41db83b50aee45bc017802b0b6e20ec040849c805f159c43a838309c621ac04d822f02b6068c03f8003183e4a3a00ac12f0ace43040368027002a0b0401790a9004100be0138093013648a40ea8c0f068a159c27180bf0bca43042e3802b84a201bc60f8176802b138c05f85e510d6024c9148c0f0a22026c2e3802f10fa005c00a802b00a237d4163831101560942028cc7f00aa3874230806900ee387c7a081fb1c121ef41ca8b871e6d00ae01785e509c6171c0018051091a027c0888250804f) (ReplayFast.packedGroup 6 0x1560038a6880a3001c4f2404b800e24ca01dc00711b100be00389148057001c4934021800e22da00fc539004d0076003842e8033001c5874013804e04f403e81911f7a05a2005c58901fe2272003c00b000e004c00c84b1257100660038013025e004c0388055001500361a990df0096139a005c013000e04bc009800b0032007451b807103020754072800d13822fcc27880c6803b1804005801901ca003400e8f1313fe1d0c35484f10076488a00ec019241603940c1400b8016004c003801901ca04bc07487430d2616f403881d51e1a266c278870c8017001c009812f01d21d0c00c80e50b7a278c59a4007802600bc005800701d21d0c349802b0039002e00985e9005e001c07487430d26002c00f82ef014201c452b81d51e1a26e200fc36f019a487a005c013005e001c07487430d26002c00ec07109e22f048ca400b80260064017800b0bd20082005c42d0bd2181c00380e90e861bc400e800b003e307c1b78b3300da4aaa017c0070bd20064009802f00a2024a050cd570199024e07487430d2600342f485bd0e1a27fc34480210125014607281c9019900be00380e90e86006400985bd00e207540178ba101d201443a140938b3618044c3920113c5013610980268033026c009c013009a08ec0ea800d1e2600643a1405f968a25fc5398093156901360d3804c8027004c58340198e220062026c089009900660068013137a00649448a5a809b01341548006809b0aa407487430d26017c3a08e630099024e2e789da809b004c21c85bd231a1c345838a5b02422a42009c54d0026013411d808985de0222009c1d5002603a43a1871121ea1a4c1238f0d14bd013616580a10146153400980e90e82160c0528093009a15744c381ab127d013605289390b06028c05285bd13361c342a6801301d21d0404986930e2202ac0268f0f130e25c421a90be8127266c2de8917129e24d448d894b151a1c342e68092815724640558928814b069c05240ab8a9a013448d40a38e8603a42a640a189da037a04fc2b5081e06a204ec469004d026604c81cd0ce9026630381b102c619c43398ead0d7a0acc0e1831c81131594044408b9252264c4d5840913bd0026004882481130024869408580120d92041c009064501fe4f282a114f900e601c85ea80f70a6496740799e4e08c4634406f83e6009a035c29f05fa2aea02ec2f704650136009862280870bf434a4029868e009a00dc1db2595006658390f516210026004813f0031002600c8009003600a404183c51ab900a65f1801b0b8a009c2e4802917b20e4c02140298036171401385c900522f5c1cf8043891a2f72014c0190b8e17246da401b8b8e17142e480290826009c5f1835b17ae00341ac401980520064209832d00b9006600c8043004e006c1d0804c8033010c00d80190051006e0218465004e1fa45aa801b16c1010e0218b5d00ba00243ee84cd1ab9010e014805d008601e41ff860d0b523a242668d3a8087009c02e84b30b8e17142e4835b008633ac026839d07160d645f884cd01ca01ac07e404d804e171c2e4835b19d601742e2804d099a123202ec5c70b920174037802700f601fc1ad8cea80f3171c2e4835b00f2009a03fc07b00de009c02e808500f301fc03c40858f9e00a203dc14300f501be03d81430052104c2e285c9010a01bc60240858052104c00485c50b9202140378bd2810b085c02e40838b922f742e2806e80f701740048bd1042e2f8a02ecb5f00ba2d2c03d845116b901ee5af805d169600a403d83b908b22d5a03dc5c50b92123403d85c90b8a171c1ad8b550876009c232840506ce1744006839a80f7171c2e48413004e0d6c0218b6080bb04a45a9404d97d22fac1c88b54805300246ae402384d2287a00dc39f07462d7200cc3f3004e3e3403f40098012006404240098052002400d8277009a008c5b08bf7044601ec02e8d2b0665006e02680290b4e169400d91ff16c2004473e401b801200a482c8bf70b020172004c04d0052009c2e385c5001202b45b080d50cc601cc5f7801106fa2fdc1c388031809002602680290b8e169c2d285c50a5e46dc00d8b61001a00240f386311699006e06a80730022006a026c083004600a42e385a70b4a01347ca884707e6009400485810a5e09d478c919305520282026c02901063a240328019004e171c2e285c906b60a9424684bb009a02160048512809b2ff4601804d17dd020e01480270b8e17241ad80650086053200cc5c7045e079c00c407f87560e845f7407997da0e8c6024043808630ac5ab404387120e5c5aa4019808608bc00c8029004e01fc6018b7b049a167c5b087f100f101fe01480270b8e1714006863116d22ed412692748033010c1178029004e171c2e2807f0106160400691b70c621f3c00c809e810708bc0148043004e2dec126894916c22fbc1c58bf71f2a0044783407f8052009c2e385c5108e02b45fb8b7b049a252409d8b60808708bc021807f04e641a45f1407f8052171c2d385a50b8a02b482b8c191089017601385c70b92300c1c28814808700a42e385c906b6010c01485c70b8a172421d8181045e463400682a9013a03a43a18693018610e486489bd03b2033a021cbaf046a2f32014c029004701fc0058083003a41f47f5885505ae002c041801d00fe41f47f585c720ea008c045402981b2)) (q (ReplayFast.packedGroup 6 0x45403c80a2806b00ac00a803500a900be015801501b200bc01ac0a5007e2962017c015018e00ac07280f50aca0a8401782ef006a0374090823303aa0bcc07580e32182005c96392290206065c12f8bac806b0bdc029402f81b201b4063402b81b203240108a49002a00ac34d80930136001c3018609001e02140678549003100ae04d8007106a031c04d800700420054015808500e2077c53a82ad0e32409a015c021002a020401d4021818e03640648021002a00ac2b282ef034e039407a80ab00ba024a015c021002a00ac01781a7002a039408b402f813600d2015c0f509420d1401590a3007e01fa015c1d5244e043a010c34514920054007803701b202f405a8021013200ac01781d90a9500be2ff859b005e119c0ba402b802a03dc2ff802a813302b408987da8057003c04c803f005d00860288021005617fc75180d6817b00dc064809b021e003c05f801501ea152a05ac9bb014617fc05e80b3002a148c5ff800703aa489a01bc00f1492005407a8037014204cc02a403781ea2924064800f002a00dc39b86f300da04b47c9406d802a003c0648ebb01ea03242b2800f002a01b201bc0f5149203242b2800f002a00dc07d806d81ee03fc17b80ed046500de07a800f002a04b452c873701363ab400381dd056500760f883cc802b03a400e80df00da00548a48036813303fc04c40a7a54607647b74097814e025c05a8c78814f029c63f40bf817e036207bc0f70141050e14f85d9112d04be03a888c825b00ec07f80548233032404980e3033103ee0078eba81ef014407f802e81e716fc12c40e3800e077406440e1812a022c51740a7814e385206bc6b71e51009e1d88026819b0e1401340b5871e009a053c391004d019e033802680d301a40134097872e009a04ac541004d022e2a3802680eb0da401340658b86168a02dc5dd1d6d00f6233803c808f013c066403f894201d201ec4a1012d00c6233864c805b03fc3ed400f81e603dc0714003807e40c43a9801b0b021dbc001802d1d6217f42d78139088a00c4072800e8063013c818812f007e053400d85690006035c2c0876f005a3ac42fe81390ea616bc22284131ebe25840458ab1145e011c5a0402d81ae00b2001c03f2062006c3b7858101ae000c016c3c5028a3d7c4204003a062035c2fe812d007e006c3b7803100060da40138413005a3104628803d0a32343c2298dac807b38bc2298d30805b016c28c85b31a86114c727400381ae013c3a99031007e0bfc0a6801b0ede17f409681391d6216bc22280310b0200b401e8003014e314429a820d1b5500f67158e451a6a058460d4031809e1d4c818803f05fe1dbc2fe81391d6216bc222802d025a16040a6812f007a019405a803080b7371422c844f1a2500c61b5836d00b616bc22280fb1bce34fc6e08cfd19c209940bf81ef01c200c4060809481f7114c6998ce708660dda032c5af04fe11142e5856900ca02d45fa8e4519ee34d42198451075a0f0c57a40b58a7605aa053c20b041a165c6dc40659c6a36cc1068dde805b104c013836908e615040b78e34803700fc818801b07d60bfc06b83c5028a01cc05a802c807f3dcc0a290a680370bfc0a6812f20621d4c02780d70036104c01380731ebe122401f87ad12c20c34032808b156228bc17e8b408117009c2a3830903b63602032c1431c5e38ac1c38e248037003c24f80e5090604642fe400f829a04bc8188753009e1014032800f004e0f1476191b50b5e04e4222847701f6006c5e48b0d0bfe182434d80a7011626ec4ba919d1451022e23383288037079c0a8808b096a006c54682b708ce361a00dc5ff003624c4492833124b1006e00d90330cf9022e045898302fa2ae2007c2ff029a04bc8188753009e035c2028065070601cc7af800f007e07fc0a581450a5211dc07d854702a211b40a780911b0d05464dd897502fa2aa20a7c46d049215b46c340fb809e2ac45178b4105fa03ea0a5c3830296034a0a6d0310ea6035c8f483c5028a009c0398f5f214e003c17f81ff00fa052e0028be504120e246b9412f825e09b40a291e8827706144dd412f825e0f141f5412fa0621d4c06b80731ebe093400780111ce604bc2c0822307d614c4186807d028a04ec174814e828710a41cf841e8277009c03e8145084a37aa097c56504ae161a083c0930192041c06741298192013c4de4127818e013c54840fb945e25ec55880fb13ad04961e38361004d045e4dd8a5906f2066200ac04f002901861498026809b3d6c026404b8096045c002404b83b201840254121a146014208fc53b022103460d982950aca163408f82950aca054492681c501a22db205fc0ff017d047e9588565052a163417582950aca10540d2815c800f001c582407f800e01fa08bc0070329045600384c48067001c0194035800e00d2089c007089104460038b0a821f001c3184101800e194a07ec007099103d6003923681e7001c5ef40f1800e2d0a076c007178d03ae003814a81d3001c90440e3800e474a06fc00710b90376003889a81b3001c57940d5800e2862067c00712c9032600389c2818f001c54b40c5800e2bf2061c00710ad02fe00388f8817b001c48340b9800e273205bc00712dd02ce0038976815b001c4c440ab800e2c4a052c00714f9028e0038b3c8143001c5964093800e2982038c0071281) (ReplayFast.packedGroup 6 0x170c02b8015060601c2021c41d00da020c80a8043004601ac722844d1a6901ae22b844b1a7d00562ea85ff05761a7c35186370e721c843b685210c42115c20e844b002a01b469f80232029015e29d802e80ab1074036402f8ad607c4015800700f500b635086b9063500ae17e8142802f005c80a40038262000a011c1230005006e09f8002803305140014017826a000a00ac08d01062baa008c06700d622b2006c8ad03ba23ca002c029160d000e01a8019001a011c0028007000602240f34003814e000c00387e5040207fc05d8525004a29140154003801a0104023800706b6000c00a801b00e600441be805b002d006e00a80a91dd20dfc00bc01b015d00160068041000e029c0728019016e00140118013001a119400b829f222200bc05a4017801a11944dd802d0bae0154014843d0dde398c37d800d08ca479c25a801700ad01565678054805b277c4ed81f10bba01d47c981f70a1d008e072800d08ca004c070802313761f6c0584023806628cc01980b3005a02d2002c0b70032029c0518005001a027c009802301c200a403e8e01203e1f9204fc1f10276042425a809f159e015a04fc0ef013d028e05380a3040102de023800c816b469c51340b39182444448140b18026264c5198149006502be6f480cd1bd502b60ff8201004a0b22052ce891f42125204fc06d01fe01e200dc09f014a286a005c00b024d000600d8000813f002c04f405f8016017a055c00b0a6d029e81e8000814b002c20740a38016324a050c00b02d5026e93c80008133002c15b409780164b1204acec30001024e00588bc81231d5c000408d890a0002042c5e10001020e23f800080ff002c54c407b80162aca03cc00b11c901c60058a3c80df002c4fc406d80162a32034c00b1529019e00588dc80c7002c4cf406180162a4a02ec00b1521016e005830c80b3002c55340578016269202ac00b1345014e0058aaa80a3002c4a2404f8016252a025c00100161d5c05d80a90802039a024c2030001011e2458000802b00048da80012062002c023800500b2005402580bb01523d7c63c804f1c063a242008e0d1c2e09bc2058def0092477403480671bae3f5c78f829b0c860234669404f802a012c0548f5f012d012e000804f000200540068483203e0b8c749814100dd0126006817f0256348a023c001002a429c00090311bc90056000804f0002002c6ba8015009231e4006848906f2098c10880051bae09d414d845b008e0242024c141001900566ba800d002a375c108814118f10056000800d214e0a3c0a08001001a120c131800503fa00941e48014808f12d47094043800212a42118441069a3dcc151879b170d01062418000807712240004013806a004c01b8aeb00162a34567862513d500de000800b151a00d451289cf053e013c57681dd06ee2aea009c00b006a004c4e783770002289401b805b24ee2c9a01bc0010d3e1a4c1aa804f15d9004e00989b8804f49dc0004013800200dc01d804f0016000454680ef094e12cc14f82fd0bae122426c8043080a466c85a889700261ae435a81f1040e1a8436a8291163e40249378459004d00ee01b800b151a00e60218354806f283c01ad0310001008651183491319002e00082dd0015005e03a92e880170004027800104ba491c00c81a50042005c01b82d904da002c01a809501c2242c58f8c37165d002e000802104ba005c0588021002e002a01bc001248e008404581dd006b09b40f38d78806700a4082400380060002017c029210d00ae1bd806e804300049238001009e005c4dc800105ba429c019801704ba26ec07291e908ca00bc000825d1376005c07282dd23d2119472986f50e2a00ac4e28021123d00ce00b81af137900be4eb89db0bae12d4097402b8116140a010c00123d2119436882f3206d00668538000802f47ac000401586fa01ba009c5d9053e0bf40358209112d003e7b98000801b17f40004007809e000600080c7012602ac00a888505ee1db42eb884d1d82031425484b308fa06fc0d0819c800306cc00680010056003c08c400181a2003408780070032137c07a815b221200ac00980c90156030c0628093006600e42eb92a3054216d40b280a702aa15c42b786970d2218cc06083050e5610840008ca0801b003400a80d1250212bc00b800f01ea0084015c0d101d1004e06880ce801b03440158015005e00d401b8e772102003401d843f002500ee0158015006e420401a800d005e00ec030813901a500ee015809b002a00dc8408035001a011c9258fc9205e06fa01bc02b002a01042b180af06fa044401b807502020b5c6b94037802a00ac020809b0ac60cec057837d022200dc02580751ae500de00a802b0082026c2b1833b006a02bc1be8139024604f425485630106018a010c021019100d601580150ac600d41a9809b00f649341408014806b30d400a402f822200542b180cb012900ae0688111000e03c408f800701a2041a010c0cf0092035200ac02100a200ac4dd80b9002a00fa010c02b005e076401080d1016602b4087856301ca292400a811500ad00be01580e5149200540cc80a514b203f419f402b8366008606480c7005600d401780211492005407286030d4a3c1432a86b70542066401b80a100f202da01bc0e5002a066452486030eb21bdc3528f050caa1adc1508e5308ce))) (q (q (ReplayFast.packedGroup 5 0x96011841d00ed008e09489c5006a13b400480630046262c89b87670e3e08844df4023810a0254042809b002a039404589c1035e2b5a010c0150025007e0ef80f2802f022c01940158082005a004c0150bb215a400f8085001e009c04a8465008211dc072802100460bf400489c11376157431c402381ca01b4014841d1ca61be437b86f10d36008c4e0808b0e2d008e2ff8065233a137c027813700a5008600f8027001e0104072847708ca021404a80150ad20084050903700b10086007846505fa00244dd84b5028e48fc2028eb91245002617e80850bfe0a7c45f855b0b0e161414383190d721a8475081ed0a6216c4004401f803e0004580401f8002018400a8001007226fa00ac001002a28bc00cca31004e289c0078041143e042c01f401580022854001c00f004e010400189c1137600544c64003804e003c0208085012a000a00ac55d007d000e07285ff03ba022c27e802122b6156c0148a2b042a059a000c035000615ac00080070a7628c2000c007000615ac2888569002a011c00c800103ce0b8c2b292310121000600f80ad008e008c3088585232200045118a2b08ce2a8a011c01b015a1e6c04a85af008e021c011804d0cf20dc469d8533096a28aa011c3351cf2012a00fc047002d006602380170ad2001c288801f0032008c1788a308033011c00382e31046006200fc04703fe009402280198032013200ac007000614442b4801f00b600540f387f51b0602ac6bf401580b615a4288801f002a000c2b58565193e054c17b89f28033006400081248047358428d8d82803f211c1bf84270b16159404b4015806a01bc001c0030ad62702001c02f002a145c28d801f0006181c24f802b00aa106c2888023068a438438c869b1ac603e402084428047106c89f844708821a4401180831cc6029469a82b908aa1cd2015c60709ba0a7c2ea85ff0336071c34883451ac603e421a8c3500d9000e00f80150a36145c01784dd053e170c2ea85110bfe00ac30d82b900061ce437e84628007015420d80430952029469a802300064052015c29f0baa00b434f8765057a00ac22a8ec08057007c017802d0eca175414f869f09ba170c2ff819b0e621a446b182ad01f200ac27c8736805717fc0f48b81005601b2016c02f003e175414f85ff0b86137439c86931ac603e402a802b8082405200fc02f09ba0a7c2e185d50bfe0bf40169009062a0c6c35b84550e710056015802f053e17542ff801500ae01b4014801f09ba027420e83250c0e071a02bc02f002a007c26e829f0b86175428885ff00ea148438e87230e7218dc20d82bf0952113405280411c89005601784dd053e) (ReplayFast.packedGroup 4 0x3e597803914510036001800f0826117408e40058006175c25a803d00622e3c1a284050ece0f2c37f80da8007001c0018017006a017c0118019053e002c0048010800700140448015001a002c00e80350005007601c8022802b0034007899b0046007401d8014803b022c08d8349130d005e0448004801b000458680350046002c004800d00320a7c008d1fb1d7e0814968400d806a008c005803900022852002c0230016000400280350042004400b800d0002008c46180391221005600a80e4802f00540474013802a2882008c00500160214011809b0039003607f8016800b0054009800b004600d4006801925de004434880051cc6002489b4019800228bc00c8a328023008c20e810c801b00d4460890f001a004200ec0150052039404582370692244c01a80391189002e005800100920182005c00b002a017400f80930039007e00a835b00ba01b4014808903ce02640458d80803b009c00a806d005200040118079011608da005c01500ba01b4014802301ca01fc2ff80690aba02040338089003e0142000c001004a002a000c007006a008c012802b00020074509402b804a2c1a00ec29f05fa0072012c015004a01b40158001004617540ee868f14ad00ae0128015006d009601a8025143600042ea802303ba0094037868f13d1)) (q (ReplayFast.packedGroup 1 0xc024800d000e00d4011800b000e00440048001001e12d400280ef0025003e003800e800b12842338004801b0034001401180022c32006c08d0019) (ReplayFast.packedGroup 0 0x36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26065 : (runProg 6 (evenMask 217) (s26065,get4 s26065 0) p26065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h64 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26065 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4399 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z968 u84 84),Z5438,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z6678,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7746 u28 28) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4691 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),Z5588,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2283 76),(R Z6847 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3519⟩,⟨⟨(R Z462 u12 12),Z5019,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1564,(R (R Z5738 u38 38) u102 102),Z1564,Z1564⟩,⟨Z2585,Z7179,Z2585,Z2585⟩,Z3722⟩,⟨⟨(R u7 Z723 7),Z5305,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),Z6106,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2914 120),(R Z7544 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4080 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z5468,Z1038,Z1038⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6750,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R Z3234 u64 64),Z7769,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4926 u38 38) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5613 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2360 62),Z6868,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3575⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5201 u90 90),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u80 Z1640 80),(R Z5775 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2637,(R Z7248 u28 28),Z2637,Z2637⟩,Z3789⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5342 u90 90),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1833,Z6274,Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R Z7592 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4510 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1100 u30 30),(R Z5514 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2183,Z6794,Z2183,Z2183⟩,⟨Z3359,(R Z7825 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z337 7),Z4960,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R (R Z5656 u38 38) u102 102),Z1369,Z1369⟩,⟨(R Z2475 u64 64),Z6968,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3620⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5233 u93 93),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1701 65),(R Z5856 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2676 20),Z7289,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3858⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1857,Z6418,Z1857,Z1857⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7628 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4552 u38 38) u102 102) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1128,Z1128⟩,⟨(R u43 Z2214 43),Z6818,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3424⟩,⟨⟨(R u1 Z389 1),Z4984,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5697 u127 127),Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z7032 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3666⟩,⟨⟨(R Z677 u30 30),(R (R Z5263 u38 38) u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1762,(R Z6022 u116 116),Z1762,Z1762⟩,⟨(R u62 Z2790 62),(R Z7499 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3880⟩,⟨⟨Z897,(R (R Z5413 u90 90) u117 117),Z897,Z897⟩,⟨(R u7 Z1986 7),(R Z6559 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z7714,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4407 u93 93) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z974 20),Z5447,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6714,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7752 u28 28) u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z268,Z4702,Z268,Z268⟩,⟨(R u20 Z1193 20),Z5596,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u76 Z2287 76),Z6853,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3525⟩,⟨⟨(R u76 Z479 76),(R Z5041 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1585,(R (R (R Z5743 u38 38) u102 102) u117 117),Z1585,Z1585⟩,⟨(R Z2608 u116 116),Z7204,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3760⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5312 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1821,(R Z6130 u28 28),Z1821,Z1821⟩,⟨(R (R u120 Z2928 120) u128 128),Z7563,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5489,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6755,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3320,Z7779,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4938 u90 90) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),Z5633,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6878,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5207 u90 90) u127 127),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1654 u128 128),(R Z5784 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2657,(R (R Z7255 u28 28) u116 116),Z2657,Z2657⟩,Z3805⟩,⟨⟨(R u80 Z798 80),(R Z5350 u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1837,(R Z6362 u28 28),Z1837,Z1837⟩,⟨(R u121 Z2952 121),(R Z7596 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4528 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5519 u93 93),Z1105,Z1105⟩,⟨Z2188,Z6799,Z2188,Z2188⟩,⟨Z3380,Z7831,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z344 7),(R Z4966 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,(R (R Z5661 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2481,Z6976,Z2481,Z2481⟩,Z3642⟩,⟨⟨Z599,Z5242,Z599,Z599⟩,⟨(R Z1734 u38 38),Z5954,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u20 Z2686 20),(R Z7333 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3862⟩,⟨⟨(R u65 Z847 65),(R Z5376 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1866,Z6446,Z1866,Z1866⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7646 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4584,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1143 7),(R Z5549 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2244 43),(R Z6829 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3443⟩,⟨⟨(R u65 Z415 65),(R (R Z4991 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R Z5707 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2547 121),(R Z7097 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨Z687,Z5270,Z687,Z687⟩,⟨(R u43 Z1773 43),Z6046,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2825,Z7515,Z2825,Z2825⟩,Z3884⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6602,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7733 u28 28),Z3071,Z3071⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4418 u93 93) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z982 20),(R (R Z5457 u38 38) u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 Z2064 120),(R Z6738 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3207 126),(R Z7759 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z294,(R Z4715 u117 117),Z294,Z294⟩,⟨(R u120 Z1217 120),(R (R Z5602 u38 38) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u109 Z2336 109),Z6859,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3563⟩,⟨⟨Z493,(R Z5050 u127 127),Z493,Z493⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2613,Z7220,Z2613,Z2613⟩,Z3776⟩,⟨⟨(R u71 Z746 71),(R Z5325 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z6162 u116 116),Z1825,Z1825⟩,⟨(R u57 Z2939 57),(R Z7578 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4470 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5495 u117 117),Z1077,Z1077⟩,⟨Z2141,Z6761,Z2141,Z2141⟩,⟨Z3326,Z7798,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z327 71),(R Z4945 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),Z5638,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2393 126),(R Z6915 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3596⟩,⟨⟨(R u76 Z582 76),Z5217,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1668 1),(R Z5839 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2662 u116 116),(R Z7263 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3824⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5356 u90 90),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1843,Z6374,Z1843,Z1843⟩,⟨(R u121 Z2957 121),(R Z7603 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨Z87,(R (R Z4536 u38 38) u102 102),Z87,Z87⟩,⟨Z1114,(R Z5527 u93 93),Z1114,Z1114⟩,⟨(R u43 Z2196 43),Z6807,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3386,(R Z7851 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z364 71),(R Z4972 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,Z5667,Z1391,Z1391⟩,⟨(R u80 Z2489 80),(R Z6995 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3649⟩,⟨⟨(R Z625 u45 45),(R (R Z5247 u38 38) u102 102),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1746,Z5982,Z1746,Z1746⟩,⟨Z2740,(R (R Z7360 u28 28) u116 116),Z2740,Z2740⟩,Z3868⟩,⟨⟨(R u65 Z854 65),(R Z5397 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u116 116),(R Z6494 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7676 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,Z4319⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4651,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1149 7),(R Z5575 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2250 43),(R Z6837 u116 116),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3454⟩,⟨⟨(R u65 Z424 65),(R (R Z5005 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5713 u38 38) u102 102) u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2563,Z7153,Z2563,Z2563⟩,Z3708⟩,⟨⟨(R u80 Z692 80),(R Z5276 u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1792,Z6074,Z1792,Z1792⟩,⟨Z2840,(R Z7523 u28 28),Z2840,Z2840⟩,(R Z3919 u93 93)⟩,⟨⟨(R u20 Z926 20),(R Z5426 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2007 71),Z6634,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7737 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4426 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5462 u38 38) u102 102),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z2078 u102 102),Z6744,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3228,(R Z7763 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z304 7),(R Z4730 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1228 120),(R (R (R Z5607 u38 38) u102 102) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6864,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3569⟩,⟨⟨(R u76 Z522 76),(R (R Z5194 u90 90) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5770 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z7239,Z2623,Z2623⟩,Z3783⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5334 u90 90) u93 93),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1829,Z6218,Z1829,Z1829⟩,⟨(R u57 Z2943 57),(R Z7588 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4490,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,(R Z5508 u127 127),Z1089,Z1089⟩,⟨Z2159,Z6770,Z2159,Z2159⟩,⟨Z3341,(R Z7810 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4951 u90 90) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R Z5646 u127 127),Z1358,Z1358⟩,⟨(R (R Z2452 u107 107) u127 127),Z6926,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3616⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1694 65),(R Z5848 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,(R Z7281 u116 116),Z2669,Z2669⟩,Z3835⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1849,Z6390,Z1849,Z1849⟩,⟨(R (R u121 Z2964 121) u125 125),Z7615,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R (R Z4271 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4546 u38 38) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1124,Z1124⟩,⟨(R u43 Z2207 43),Z6812,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3413⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4977 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1427,Z5691,Z1427,Z1427⟩,⟨(R Z2501 u128 128),Z7002,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3658⟩,⟨⟨(R Z646 u93 93),Z5256,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1758,Z6006,Z1758,Z1758⟩,⟨Z2745,Z7490,Z2745,Z2745⟩,Z3876⟩,⟨⟨(R u20 Z875 20),(R Z5406 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6542 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z3031 57),(R (R Z7695 u28 28) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4328 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5582 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2279,(R Z6843 u28 28),Z2279,Z2279⟩,Z3503⟩,⟨⟨Z440,(R (R Z5010 u38 38) u102 102),Z440,Z440⟩,⟨Z1558,(R (R Z5733 u38 38) u102 102),Z1558,Z1558⟩,⟨Z2579,(R Z7165 u116 116),Z2579,Z2579⟩,Z3715⟩,⟨⟨(R u7 Z716 7),(R Z5297 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),Z6090,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2858 120),(R (R Z7529 u28 28) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4067 u93 93)⟩,⟨⟨Z961,(R (R Z5432 u38 38) u102 102),Z961,Z961⟩,⟨(R u71 Z2016 71),Z6650,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),(R Z7741 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R (R Z4380 u38 38) u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4400 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5441,Z969,Z969⟩,⟨(R u71 Z2023 71),(R Z6682 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7749 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4692 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z5591,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2284 76),Z6849,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3521⟩,⟨⟨(R u76 Z467 76),Z5036,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1566,(R (R (R Z5739 u38 38) u102 102) u117 117),Z1566,Z1566⟩,⟨Z2586,Z7185,Z2586,Z2586⟩,Z3756⟩,⟨⟨(R u7 Z725 7),(R Z5306 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z6114,Z1818,Z1818⟩,⟨(R u120 Z2920 120),(R Z7550 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5469 u117 117),Z1044,Z1044⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6751,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z3235 u64 64),Z7772,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4931,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),Z5615,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2364 62),Z6871,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3577⟩,⟨⟨(R u76 Z575 76),(R Z5202 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1643,Z5777,Z1643,Z1643⟩,⟨Z2638,(R Z7252 u28 28),Z2638,Z2638⟩,Z3792⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5346 u90 90),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1834,Z6278,Z1834,Z1834⟩,⟨(R u57 Z2948 57),(R Z7593 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4511 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),(R Z5515 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2185,Z6795,Z2185,Z2185⟩,⟨Z3372,Z7827,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z338 7),Z4961,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R (R Z5657 u38 38) u102 102),Z1372,Z1372⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6972 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3633⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5234 u93 93) u127 127),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u65 Z1704 65),(R Z5858 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,(R Z7290 u116 116),Z2680,Z2680⟩,Z3859⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,Z6422,Z1859,Z1859⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7630 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4562,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),Z1129,Z1129⟩,⟨(R u43 Z2215 43),Z6820,(R u43 Z2215 43),(R u43 Z2215 43)⟩,Z3427⟩,⟨⟨(R u1 Z392 1),Z4985,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),(R Z5698 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2535 121),Z7035,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3668⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z5264 u38 38) u102 102) u117 117),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z1763 u102 102),Z6026,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7501,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3881⟩,⟨⟨Z909,(R (R (R Z5414 u90 90) u117 117) u127 127),Z909,Z909⟩,⟨(R u7 Z1987 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z7715,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4408 u93 93) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z976 20),Z5449,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6722,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 Z3204 126),(R Z7753 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z269 u38 38),Z4704,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u20 Z1199 20),(R Z5597 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u76 Z2288 76),Z6855,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3527⟩,⟨⟨(R u76 Z481 76),Z5042,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1600 u93 93),(R (R Z5745 u38 38) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2610 u116 116),Z7216,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3762⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5316 u38 38) u90 90) u102 102),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1822,Z6134,Z1822,Z1822⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7564 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5490 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6757,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3321,(R Z7780 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),(R Z4939 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5634 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6879 u116 116),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3593⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5210,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1659,(R (R Z5785 u117 117) u127 127),Z1659,Z1659⟩,⟨Z2658,Z7258,Z2658,Z2658⟩,Z3806⟩,⟨⟨(R u80 Z799 80),(R (R Z5351 u90 90) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1838,(R Z6363 u28 28),Z1838,Z1838⟩,⟨(R u121 Z2953 121),Z7598,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4531 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1108,Z1108⟩,⟨(R u43 Z2191 43),Z6802,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3382,(R Z7838 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z361 71),(R Z4967 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,(R (R (R Z5662 u38 38) u102 102) u127 127),Z1388,Z1388⟩,⟨(R u80 Z2484 80),Z6978,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3644⟩,⟨⟨Z620,(R Z5243 u117 117),Z620,Z620⟩,⟨(R Z1735 u38 38),Z5962,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2720,Z7334,Z2720,Z2720⟩,Z3863⟩,⟨⟨(R u65 Z849 65),(R Z5377 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u116 116),(R Z6454 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3018,(R Z7649 u28 28),Z3018,Z3018⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4586 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R (R Z5550 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2245 43),Z6830,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3446⟩,⟨⟨(R u65 Z418 65),Z4996,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),(R (R Z5710 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),(R Z7132 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R u80 Z689 80),Z5271,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u43 Z1779 43),Z6054,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2836,Z7518,Z2836,Z2836⟩,Z3885⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5421 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6610,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3079,(R Z7734 u28 28),Z3079,Z3079⟩,(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4419 u93 93) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z983 20),(R (R Z5458 u38 38) u102 102),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u120 Z2073 120),Z6740,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3208 126),(R Z7760 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4716 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1222,(R (R Z5603 u38 38) u102 102),Z1222,Z1222⟩,⟨(R u109 Z2339 109),Z6860,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3564⟩,⟨⟨(R u43 Z512 43),(R (R Z5053 u117 117) u127 127),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R Z1604 u127 127),(R (R (R Z5752 u38 38) u102 102) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2614,Z7223,Z2614,Z2614⟩,Z3778⟩,⟨⟨(R u71 Z748 71),(R (R Z5326 u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1826,Z6178,Z1826,Z1826⟩,⟨(R u57 Z2940 57),Z7581,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4472 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z5498 u127 127),Z1079,Z1079⟩,⟨Z2151,(R Z6762 u116 116),Z2151,Z2151⟩,⟨Z3327,Z7799,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z328 71),(R Z4946 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5639 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2401,Z6916,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5220,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u1 Z1672 1),Z5841,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),(R Z7270 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3825⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5357 u90 90),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1845,Z6378,Z1845,Z1845⟩,⟨(R u121 Z2961 121),Z7605,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4539 u38 38) u102 102) u117 117),Z88,Z88⟩,⟨Z1115,(R Z5530 u93 93),Z1115,Z1115⟩,⟨(R u43 Z2198 43),(R Z6808 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3388,(R Z7852 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4973 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1392,Z5670,Z1392,Z1392⟩,⟨(R u80 Z2493 80),(R Z6996 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3651⟩,⟨⟨(R u109 Z629 109),Z5248,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1752,(R Z5990 u28 28),Z1752,Z1752⟩,⟨Z2741,Z7364,Z2741,Z2741⟩,Z3873⟩,⟨⟨(R u65 Z856 65),(R Z5398 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6518,Z1871,Z1871⟩,⟨(R u57 Z3022 57),(R Z7683 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4322⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4659 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5576 u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z6839 u28 28),Z2253,Z2253⟩,Z3456⟩,⟨⟨(R u65 Z428 65),(R (R Z5006 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R (R Z5715 u38 38) u102 102),Z1553,Z1553⟩,⟨Z2570,Z7154,Z2570,Z2570⟩,Z3710⟩,⟨⟨(R u80 Z693 80),Z5292,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1794,Z6078,Z1794,Z1794⟩,⟨(R Z2848 u56 56),(R Z7524 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3967⟩,⟨⟨Z935,(R (R Z5427 u93 93) u117 117),Z935,Z935⟩,⟨(R u71 Z2010 71),Z6638,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7738 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4427 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5463 u38 38) u102 102) u127 127),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨Z3231,(R (R Z7764 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z305 7),(R Z4732 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),Z5610,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6865,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3570⟩,⟨⟨(R u76 Z525 76),(R Z5195 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5772,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7241,Z2632,Z2632⟩,Z3784⟩,⟨⟨(R u80 Z787 80),(R (R Z5338 u90 90) u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1830,(R Z6226 u116 116),Z1830,Z1830⟩,⟨(R u57 Z2944 57),(R Z7589 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1092,(R Z5509 u93 93),Z1092,Z1092⟩,⟨Z2161,Z6772,Z2161,Z2161⟩,⟨Z3351,(R Z7813 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4955 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R Z5648 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,Z6959,Z2454,Z2454⟩,Z3617⟩,⟨⟨(R u76 Z587 76),(R Z5229 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1695 65),(R (R Z5849 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2670 20),(R Z7285 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3837⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1851,(R Z6394 u116 116),Z1851,Z1851⟩,⟨Z2965,(R Z7616 u116 116),Z2965,Z2965⟩,(R (R (R Z4272 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4547 u38 38) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1125,Z1125⟩,⟨(R u43 Z2210 43),Z6814,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3415⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4979,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u76 Z1430 76),(R Z5692 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,Z7003,Z2507,Z2507⟩,Z3661⟩,⟨⟨Z652,(R (R Z5258 u38 38) u102 102),Z652,Z652⟩,⟨(R Z1759 u102 102),Z6010,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2772,(R Z7491 u28 28),Z2772,Z2772⟩,Z3877⟩,⟨⟨(R u20 Z877 20),(R (R Z5407 u90 90) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1977,(R Z6550 u28 28),Z1977,Z1977⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7698,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4687,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,(R Z6844 u28 28),Z2280,Z2280⟩,Z3505⟩,⟨⟨Z446,(R (R (R Z5011 u38 38) u102 102) u127 127),Z446,Z446⟩,⟨Z1559,(R (R (R Z5734 u38 38) u102 102) u117 117),Z1559,Z1559⟩,⟨Z2581,Z7167,Z2581,Z2581⟩,Z3716⟩,⟨⟨(R u7 Z719 7),Z5298,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,(R Z6094 u116 116),Z1814,Z1814⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7530 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4068 u93 93)⟩,⟨⟨(R Z964 u84 84),Z5433,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),Z6658,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3121 u116 116),(R Z7743 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4382 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4402 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z971 20),(R (R Z5443 u38 38) u102 102),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2030,(R Z6694 u116 116),Z2030,Z2030⟩,⟨(R u62 Z3181 62),(R Z7750 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4694 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),Z5592,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2285,Z6850,Z2285,Z2285⟩,Z3522⟩,⟨⟨(R u76 Z470 76),Z5037,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1569,(R (R Z5741 u38 38) u102 102),Z1569,Z1569⟩,⟨Z2605,(R Z7186 u116 116),Z2605,Z2605⟩,Z3758⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5308 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1819,Z6118,Z1819,Z1819⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7561,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4452,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z5472 u127 127),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z6752,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z7774 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),(R Z4933 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R Z5616 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2367 62),Z6874,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3579⟩,⟨⟨(R u76 Z576 76),(R Z5203 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u80 Z1646 80),(R Z5778 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2652,(R Z7253 u28 28),Z2652,Z2652⟩,Z3801⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5347 u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1835,Z6350,Z1835,Z1835⟩,⟨(R u121 Z2949 121),(R Z7594 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4516 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R Z5516 u93 93),Z1103,Z1103⟩,⟨Z2186,(R Z6796 u28 28),Z2186,Z2186⟩,⟨Z3373,(R Z7828 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z340 7),(R Z4962 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,(R (R Z5658 u38 38) u102 102),Z1376,Z1376⟩,⟨(R (R Z2479 u16 16) u64 64),Z6973,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3635⟩,⟨⟨(R u76 Z592 76),(R (R Z5236 u38 38) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1712,(R (R Z5859 u117 117) u127 127),Z1712,Z1712⟩,⟨(R u20 Z2681 20),Z7314,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3860⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5372 u38 38) u90 90) u102 102) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1862,Z6434,Z1862,Z1862⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7631,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z141,Z4567,Z141,Z141⟩,⟨(R u7 Z1137 7),(R Z5544 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z6822,Z2242,Z2242⟩,Z3430⟩,⟨⟨(R u1 Z396 1),Z4986,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1470 u30 30),Z5700,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2541 121),Z7050,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩,⟨⟨(R u80 Z680 80),(R (R Z5266 u38 38) u102 102),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1764 u102 102),Z6034,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7510 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3882⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5417 u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z6566 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z7716 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4415 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z977 20),(R Z5453 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2055 u56 56),Z6728,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3205 126),(R Z7754 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4706 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1210,(R (R Z5598 u38 38) u102 102),Z1210,Z1210⟩,⟨(R Z2289 u107 107),Z6856,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3531⟩,⟨⟨Z484,(R Z5043 u117 117),Z484,Z484⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5746 u38 38) u102 102) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2611,(R Z7217 u28 28),Z2611,Z2611⟩,Z3763⟩,⟨⟨(R u71 Z742 71),(R Z5317 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,Z6150,Z1823,Z1823⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7568 u28 28),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4466 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5493 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2136,Z6758,Z2136,Z2136⟩,⟨Z3323,Z7791,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4941 u38 38) u90 90) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5636,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),Z6880,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3594⟩,⟨⟨(R u76 Z580 76),(R (R Z5211 u38 38) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1663 1),(R Z5788 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z7261,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3809⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1839,Z6366,Z1839,Z1839⟩,⟨(R u121 Z2955 121),Z7601,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4532 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R Z5522 u93 93),Z1112,Z1112⟩,⟨(R u43 Z2193 43),(R Z6804 u116 116),(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3384,(R Z7844 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1389,Z5665,Z1389,Z1389⟩,⟨Z2485,Z6979,Z2485,Z2485⟩,Z3645⟩,⟨⟨(R Z621 u45 45),Z5245,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1740,Z5974,Z1740,Z1740⟩,⟨Z2723,Z7337,Z2723,Z2723⟩,Z3864⟩,⟨⟨(R u65 Z851 65),(R Z5380 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u116 116),Z6462,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3019 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4587 u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1146 7),(R Z5566 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2247 43),Z6832,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3451⟩,⟨⟨(R u65 Z421 65),Z5000,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1542 126),(R (R Z5711 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,Z7145,Z2560,Z2560⟩,Z3696⟩,⟨⟨(R u80 Z690 80),Z5272,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u43 Z1782 43),(R Z6062 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2838,(R Z7520 u116 116),Z2838,Z2838⟩,Z3886⟩,⟨⟨Z917,(R Z5424 u93 93),Z917,Z917⟩,⟨(R u7 Z1996 7),Z6614,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3092 u64 64),(R Z7735 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4420 u93 93) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z986 20),(R (R Z5459 u38 38) u102 102),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u120 Z2075 120),Z6741,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3209 126),(R (R Z7761 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4719 u117 117) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 Z1223 120),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6861 u116 116),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3566⟩,⟨⟨(R Z514 u12 12),(R Z5056 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5768,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2619,Z7224,Z2619,Z2619⟩,Z3780⟩,⟨⟨(R u71 Z749 71),(R (R Z5328 u90 90) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,(R Z6194 u28 28),Z1827,Z1827⟩,⟨(R u57 Z2941 57),Z7584,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4474,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z5502 u127 127),Z1082,Z1082⟩,⟨Z2154,Z6765,Z2154,Z2154⟩,⟨Z3333,(R Z7801 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z329 71),(R Z4947 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z5642 u127 127),Z1341,Z1341⟩,⟨(R u43 Z2407 43),Z6920,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5222 u93 93),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u65 Z1689 65),(R Z5842 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2664 u116 116),(R Z7276 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3830⟩,⟨⟨(R u80 Z808 80),(R Z5358 u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1846,Z6382,Z1846,Z1846⟩,⟨(R u121 Z2962 121),Z7612,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R Z5531 u93 93) u127 127),Z1118,Z1118⟩,⟨(R u43 Z2202 43),Z6809,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3390⟩,⟨⟨(R u71 Z366 71),(R Z4974 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,(R Z5671 u127 127),Z1393,Z1393⟩,⟨(R u80 Z2495 80),(R Z6997 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3654⟩,⟨⟨(R u109 Z632 109),Z5251,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1753,Z5998,Z1753,Z1753⟩,⟨Z2743,Z7367,Z2743,Z2743⟩,Z3874⟩,⟨⟨Z864,(R Z5401 u90 90),Z864,Z864⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6534 u28 28),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u57 Z3029 57),(R Z7688 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4325 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,Z4666,Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z5579 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R Z6840 u28 28),Z2254,Z2254⟩,Z3458⟩,⟨⟨(R u65 Z431 65),(R (R Z5007 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,(R (R (R Z5716 u38 38) u102 102) u127 127),Z1554,Z1554⟩,⟨Z2572,Z7155,Z2572,Z2572⟩,Z3712⟩,⟨⟨Z703,Z5293,Z703,Z703⟩,⟨Z1797,Z6082,Z1797,Z1797⟩,⟨(R Z2850 u56 56),(R Z7526 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4055⟩,⟨⟨Z943,(R Z5429 u93 93),Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z6645 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7739 u28 28) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R (R Z4378 u38 38) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4428 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5466,Z1023,Z1023⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6746 u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R Z3232 u64 64),(R (R Z7766 u28 28) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4921 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,Z5611,Z1235,Z1235⟩,⟨(R (R u109 Z2347 109) u125 125),Z6866,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3572⟩,⟨⟨Z531,(R Z5196 u90 90),Z531,Z531⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5773 u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2634,Z7245,Z2634,Z2634⟩,Z3786⟩,⟨⟨(R u80 Z788 80),(R Z5340 u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1831,Z6238,Z1831,Z1831⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4494,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1095,Z1095⟩,⟨Z2162,Z6776,Z2162,Z2162⟩,⟨Z3352,Z7822,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z333 71),Z4956,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R Z5652 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2455,(R Z6961 u28 28),Z2455,Z2455⟩,Z3618⟩,⟨⟨(R u76 Z588 76),(R Z5230 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1698 65),(R Z5852 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z7287,Z2674,Z2674⟩,Z3840⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5367 u38 38) u90 90) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,Z6398,Z1853,Z1853⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7622,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4548 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1126,Z1126⟩,⟨(R u43 Z2212 43),(R Z6816 u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3417⟩,⟨⟨(R u71 Z370 71),(R (R Z4980 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u76 Z1439 76),Z5693,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2509 57),Z7019,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨Z657,(R (R Z5261 u38 38) u102 102),Z657,Z657⟩,⟨(R Z1760 u102 102),Z6014,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 Z2777 62),Z7494,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3878⟩,⟨⟨(R u20 Z879 20),(R Z5410 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1981 7),(R Z6554 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z7701,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4688,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5586 u93 93) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2281 76),(R Z6845 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3509⟩,⟨⟨Z457,Z5014,Z457,Z457⟩,⟨Z1560,(R (R Z5736 u38 38) u102 102),Z1560,Z1560⟩,⟨Z2582,(R Z7168 u116 116),Z2582,Z2582⟩,Z3718⟩,⟨⟨(R u7 Z720 7),Z5301,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1815 u107 107),Z6098,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2907 120),Z7535,(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z4071⟩,⟨⟨(R Z966 u84 84),Z5436,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6666 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7744 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4384 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4404 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),Z5444,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2052 u38 38),(R Z6710 u116 116),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u62 Z3191 62),(R Z7751 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z261,(R Z4696 u117 117),Z261,Z261⟩,⟨Z1182,Z5593,Z1182,Z1182⟩,⟨(R u76 Z2286 76),Z6852,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3524⟩,⟨⟨Z473,Z5040,Z473,Z473⟩,⟨Z1584,(R (R (R Z5742 u38 38) u102 102) u127 127),Z1584,Z1584⟩,⟨(R Z2607 u116 116),Z7202,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3759⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5309 u117 117) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1820,Z6122,Z1820,Z1820⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7562 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4455 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),Z5488,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),Z6753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7778,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z321 71),Z4935,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z5632,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6876 u116 116),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5206 u90 90),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u80 Z1649 80),(R Z5782 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2655,(R Z7254 u28 28),Z2655,Z2655⟩,Z3803⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5348 u90 90) u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1836,Z6354,Z1836,Z1836⟩,⟨(R u121 Z2951 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4526 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,(R (R Z5517 u93 93) u117 117),Z1104,Z1104⟩,⟨Z2187,Z6797,Z2187,Z2187⟩,⟨Z3375,(R Z7830 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z341 7),(R Z4965 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1378,Z1378⟩,⟨(R (R Z2480 u16 16) u64 64),Z6975,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3641⟩,⟨⟨(R u76 Z596 76),Z5241,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1726,(R (R Z5871 u117 117) u127 127),Z1726,Z1726⟩,⟨(R u20 Z2682 20),(R Z7322 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3861⟩,⟨⟨(R u65 Z845 65),(R Z5375 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1865 u116 116),(R Z6442 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7643 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4582,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u7 Z1141 7),(R Z5545 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2243 43),Z6826,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3441⟩,⟨⟨(R u1 Z398 1),(R Z4990 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),(R Z5701 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2542 121),(R Z7051 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨Z686,(R (R (R Z5267 u38 38) u102 102) u127 127),Z686,Z686⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z7512 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5419 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6586,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7728 u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4416 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z980 20),(R (R Z5454 u38 38) u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u120 Z2062 120),Z6731,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3206 126),(R (R Z7757 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z290,(R Z4708 u127 127),Z290,Z290⟩,⟨(R u120 Z1212 120),(R (R Z5601 u38 38) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u109 Z2332 109),Z6858,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3534⟩,⟨⟨(R Z491 u90 90),(R Z5046 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5748 u38 38) u102 102) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2612 u116 116),Z7218,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3775⟩,⟨⟨(R u71 Z745 71),(R Z5321 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,Z6154,Z1824,Z1824⟩,⟨(R u57 Z2938 57),(R Z7576 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4467 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5494,Z1076,Z1076⟩,⟨Z2140,Z6760,Z2140,Z2140⟩,⟨Z3324,(R Z7792 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z326 71),(R Z4942 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5637 u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),(R Z6881 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3595⟩,⟨⟨(R u76 Z581 76),Z5216,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1666 1),Z5838,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),Z7262,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3823⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5353 u90 90),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1842,Z6370,Z1842,Z1842⟩,⟨(R u121 Z2956 121),Z7602,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4535 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,(R Z5525 u93 93),Z1113,Z1113⟩,⟨(R u43 Z2194 43),Z6806,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3385,(R Z7849 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z363 71),(R Z4969 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z5666,Z1390,Z1390⟩,⟨(R u80 Z2487 80),(R Z6992 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3647⟩,⟨⟨(R Z623 u45 45),(R Z5246 u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1741,Z5978,Z1741,Z1741⟩,⟨Z2735,(R Z7356 u28 28),Z2735,Z2735⟩,Z3866⟩,⟨⟨(R u65 Z853 65),(R (R Z5381 u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u116 116),Z6478,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z3020 57),Z7657,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4318⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4588 u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1148 7),(R Z5570 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2248 43),Z6835,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3452⟩,⟨⟨(R u65 Z422 65),(R (R Z5002 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1546 126),(R (R Z5712 u38 38) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2561,(R Z7150 u116 116),Z2561,Z2561⟩,Z3707⟩,⟨⟨(R u80 Z691 80),Z5275,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1788,Z6070,Z1788,Z1788⟩,⟨Z2839,(R Z7522 u28 28),Z2839,Z2839⟩,Z3915⟩,⟨⟨(R u20 Z921 20),(R Z5425 u93 93),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1997 7),(R Z6622 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7736 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z989 20),(R (R (R Z5460 u38 38) u102 102) u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u120 Z2076 120),Z6743,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7762 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4720 u117 117) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u120 Z1224 120),(R (R Z5606 u38 38) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6863,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3568⟩,⟨⟨(R u76 Z520 76),(R Z5193 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1606,Z5769,Z1606,Z1606⟩,⟨Z2620,(R Z7236 u116 116),Z2620,Z2620⟩,Z3782⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,Z6214,Z1828,Z1828⟩,⟨(R u57 Z2942 57),(R Z7586 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4486,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R (R Z5505 u117 117) u127 127),Z1088,Z1088⟩,⟨Z2157,Z6766,Z2157,Z2157⟩,⟨Z3339,Z7808,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z330 71),(R Z4950 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,Z5645,Z1355,Z1355⟩,⟨(R u109 Z2429 109),Z6923,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5223 u93 93),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5846 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7277,Z2665,Z2665⟩,Z3833⟩,⟨⟨Z811,(R Z5361 u90 90),Z811,Z811⟩,⟨Z1848,Z6386,Z1848,Z1848⟩,⟨(R u121 Z2963 121),Z7614,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4270 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4545 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1123,Z1123⟩,⟨(R u43 Z2204 43),Z6811,(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3412⟩,⟨⟨(R u71 Z367 71),(R (R Z4975 u93 93) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u76 Z1426 76),Z5687,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u80 Z2498 80),(R (R Z6999 u28 28) u116 116),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3656⟩,⟨⟨(R u109 Z638 109),Z5253,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1754,Z6002,Z1754,Z1754⟩,⟨Z2744,Z7489,Z2744,Z2744⟩,Z3875⟩,⟨⟨Z873,(R Z5403 u90 90),Z873,Z873⟩,⟨(R Z1894 u38 38),(R Z6538 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7692 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R (R Z4327 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5580 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,(R Z6841 u28 28),Z2259,Z2259⟩,Z3498⟩,⟨⟨Z436,(R (R (R Z5008 u38 38) u102 102) u117 117),Z436,Z436⟩,⟨Z1557,(R (R Z5732 u38 38) u102 102),Z1557,Z1557⟩,⟨Z2576,(R Z7156 u116 116),Z2576,Z2576⟩,Z3713⟩,⟨⟨Z705,Z5296,Z705,Z705⟩,⟨Z1803,Z6086,Z1803,Z1803⟩,⟨(R u120 Z2857 120),(R Z7527 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4059 u90 90)⟩,⟨⟨Z958,Z5431,Z958,Z958⟩,⟨(R u71 Z2013 71),(R Z6646 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7740 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4432,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z5467,Z1032,Z1032⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6748,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R Z3233 u64 64),(R (R Z7768 u28 28) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4923 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),Z5612,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2348,(R Z6867 u116 116),Z2348,Z2348⟩,Z3574⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5197 u38 38) u90 90) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1637,Z5774,Z1637,Z1637⟩,⟨Z2635,(R Z7246 u116 116),Z2635,Z2635⟩,Z3787⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1832,(R Z6254 u28 28),Z1832,Z1832⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4212 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1098 u30 30),(R Z5511 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2177,Z6793,Z2177,Z2177⟩,⟨Z3353,Z7823,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z335 7),Z4959,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R Z5653 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2459,Z6962,Z2459,Z2459⟩,Z3619⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5231 u93 93) u117 117),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u65 Z1700 65),Z5855,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2675 20),(R Z7288 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3854⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1855,(R Z6410 u28 28),Z1855,Z1855⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7627,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4551 u38 38) u102 102) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z1127,Z1127⟩,⟨(R u43 Z2213 43),Z6817,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3422⟩,⟨⟨Z387,Z4981,Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),Z5696,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z7021,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3665⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5262 u38 38) u102 102),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1761 u102 102),Z6018,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2781 62),Z7497,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩,⟨⟨Z882,(R (R Z5411 u90 90) u127 127),Z882,Z882⟩,⟨(R u7 Z1984 7),(R Z6558 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7705,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4690 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5587 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2282,(R (R Z6846 u28 28) u116 116),Z2282,Z2282⟩,Z3515⟩,⟨⟨Z459,Z5015,Z459,Z459⟩,⟨Z1563,(R (R (R Z5737 u38 38) u102 102) u127 127),Z1563,Z1563⟩,⟨Z2584,(R Z7170 u116 116),Z2584,Z2584⟩,Z3719⟩,⟨⟨(R u7 Z722 7),(R Z5302 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1816 u107 107),Z6102,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2908 120),(R Z7537 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R Z967 u84 84),Z5437,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),Z6674,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7745 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4394 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26065 ok26065)
