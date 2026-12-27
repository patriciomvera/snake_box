import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s39099 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959400) (lf 882786896731209748) (lf 90117)) (node (lf 1035927981531652258) (lf 1035947767908483112) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14966989007) (lf 136347495776320) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 138001058676774) (lf 1728691) (lf 1728691))) (node (node (lf 106507) (lf 126453166161984) (lf 909811793030365210) (lf 106507)) (node (lf 4228243495) (lf 1116987273641803820) (lf 4228243495) (lf 4228243495)) (node (lf 66526426767385) (lf 8486529214475047567450) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 1130525565414785092) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 83567984410648) (lf 7010555472807673069606) (lf 14161240211)) (node (lf 34638576050203) (lf 136347495776308) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212113) (lf 1130496974353940492) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 765686709349597192) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 1035922479140667432) (lf 999913478834339920) (lf 6375596059)) (node (lf 1646787) (lf 981894675969933370) (lf 1646787) (lf 1646787)) (node (lf 13282128667113555558440) (lf 1130493676758532122) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342687) (lf 765688908372852748) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335435) (lf 9328754740) (lf 90165859352598) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 94563100688428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448521) (lf 9150566955237920948296) (lf 14027448521) (lf 14027448521)) (node (lf 7986798647) (lf 1103492970789290026) (lf 7986798647) (lf 7986798647))) (node (node (lf 94567463469188) (lf 136348770959436) (lf 91270203375654) (lf 94567463469188)) (node (lf 35737416605713) (lf 119852807700532) (lf 35737416605713) (lf 35737416605713)) (node (lf 12765561280206010400794) (lf 16845635701) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 138002668781648) (lf 3260681) (lf 3260681))) (node (node (lf 116558232961156) (lf 900803493190123544) (lf 8191264187117543702566) (lf 116558232961156)) (node (lf 4228341791) (lf 1026920777310011446) (lf 4228341791) (lf 4228341791)) (node (lf 6778806339) (lf 1103512759985618956) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 909801897425715208) (lf 3359035) (lf 3359035))) (node (node (lf 123156108132496) (lf 100060658843688) (lf 909834883848290372) (lf 123156108132496)) (node (lf 57729796874249) (lf 116555346772026) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 134701181567012) (lf 7315742765) (lf 7315742765)) (node (lf 3457387) (lf 909804097522712588) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 100064886882358) (lf 111056580591638) (lf 4630814725)) (node (lf 26941055082509) (lf 954857684640202796) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794259) (lf 1008926169741606988) (lf 1794259) (lf 1794259)) (node (lf 140754200461496) (lf 134701986283568) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1433759) (lf 1035951066443415563) (lf 909834887606386756) (lf 1433759)) (node (lf 100067571941522) (lf 981894675969933364) (lf 100067571941522) (lf 100067571941522)) (node (lf 794717) (lf 1130494775062216712) (lf 794717) (lf 794717)) (node (lf 3227927) (lf 7010429355525432049672) (lf 3227927) (lf 3227927))) (node (node (lf 88520954912905) (lf 8412616101106624823320) (lf 7674755355251759988778) (lf 88520954912905)) (node (lf 5570650179) (lf 1035927976699068470) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304034852) (lf 1103492969312894996) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195205) (lf 828743704692031500) (lf 3195205) (lf 3195205))) (node (node (lf 12013887651) (lf 136347495383080) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 109956263641152) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040730801) (lf 138002669240400) (lf 16040730801) (lf 16040730801)) (node (lf 3539321) (lf 7453178241490100633620) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40133852274697) (lf 7114014731) (lf 747682206444732442) (lf 40133852274697)) (node (lf 130304007577741) (lf 1116987273641558060) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 981901274113589332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007229) (lf 16443179112) (lf 2007229) (lf 2007229))) (node (node (lf 11879456905) (lf 83566373699608) (lf 792723701350400036) (lf 11879456905)) (node (lf 105015777091751) (lf 116555346772020) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393756454942) (lf 1130525561388253192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 87970057748488) (lf 3522845) (lf 3522845))) (node (node (lf 120407194820755) (lf 8412724187497681911832) (lf 999895880608448560) (lf 120407194820755)) (node (lf 55531042086981) (lf 9150593966940080570422) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 134701985955862) (lf 16040911075) (lf 16040911075)) (node (lf 3473749) (lf 765699906978791436) (lf 3473749) (lf 3473749))) (node (node (lf 1026915284114751620) (lf 109958276907048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162573) (lf 1026937269984591936) (lf 59928820162573) (lf 59928820162573)) (node (lf 679987) (lf 1130507971080994852) (lf 679987) (lf 679987)) (node (lf 83572212269080) (lf 765693306419363860) (lf 83572212269080) (lf 83572212269080))))) (node (node (node (node (lf 286727) (lf 900814492802809900) (lf 936830093333495828) (lf 286727)) (node (lf 26940786663433) (lf 1035951066443415592) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 1035937872303718472) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 1130514568285077542) (lf 958565) (lf 958565))) (node (node (lf 1155211) (lf 981894679258415176) (lf 936833390794637338) (lf 1155211)) (node (lf 11879702695) (lf 100060658843700) (lf 11879702695) (lf 11879702695)) (node (lf 12691900407449987383320) (lf 1117012562409242714) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3252619) (lf 1103496271471706186) (lf 3252619) (lf 3252619))) (node (node (lf 3556974613) (lf 1026904284635496472) (lf 882806693175001126) (lf 3556974613)) (node (lf 1414164371814563866) (lf 954863182198292534) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345490593) (lf 1103486371706159116) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244337) (lf 792708308187611144) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 3892740136) (lf 130854232637528) (lf 10805829787)) (node (lf 1892547) (lf 1117002666804314170) (lf 1892547) (lf 1892547)) (node (lf 59930565173291) (lf 134702523695130) (lf 59930565173291) (lf 59930565173291)) (node (lf 3514795) (lf 855785093665898508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 126450682724363) (lf 93464394285078) (lf 1597603)) (node (lf 96218878664867) (lf 94565113954348) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027399313) (lf 8486529204579442917448) (lf 14027399313) (lf 14027399313)) (node (lf 2023655) (lf 138000118513706) (lf 2023655) (lf 2023655))) (node (node (lf 647185) (lf 1035944469373550603) (lf 909823892490108976) (lf 647185)) (node (lf 11215908654132681310224) (lf 7114014772) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224371956933029675210) (lf 138003608412254) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 138004682096728) (lf 3195149) (lf 3195149))) (node (node (lf 10256524826167014998022) (lf 1026904284635545624) (lf 1071947978162110502) (lf 10256524826167014998022)) (node (lf 12819284126) (lf 900819986133090358) (lf 12819284126) (lf 12819284126)) (node (lf 15369789603) (lf 1130488178797658132) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 936823496263729160) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 1026920777309929512) (lf 107759119564868) (lf 2617548835)) (node (lf 14027399305) (lf 119853881704506) (lf 14027399305) (lf 14027399305)) (node (lf 1941733) (lf 134701584220202) (lf 1941733) (lf 1941733)) (node (lf 3342703) (lf 76972793987084) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 4295442443) (lf 114355115524118) (lf 13221568645)) (node (lf 11068532859376786292748) (lf 1116987273641459756) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 1026943867054456908) (lf 14698569875) (lf 14698569875)) (node (lf 893021) (lf 138000521297968) (lf 893021) (lf 893021))) (node (node (lf 1187857) (lf 1117015862219309152) (lf 111061412675658) (lf 1187857)) (node (lf 1387172460461588500) (lf 109958276907060) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305051) (lf 1130500272620437512) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 87970057207816) (lf 3408153) (lf 3408153))) (node (node (lf 828750302635262088) (lf 954846689524023320) (lf 999892582073565226) (lf 828750302635262088)) (node (lf 14161584323) (lf 8265096208204882935862) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 1103503964429336596) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195211) (lf 7674512144379207122956) (lf 3195211) (lf 3195211))) (node (node (lf 55528894275619) (lf 119852807749672) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263322349706) (lf 1026930672914726976) (lf 113263322349706) (lf 113263322349706)) (node (lf 140753462198448) (lf 16442982504) (lf 140753462198448) (lf 140753462198448)) (node (lf 3391869) (lf 101165808386068) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959418) (lf 792718202718519322) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 9150539918246993887276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1827027) (lf 1008922871877861460) (lf 1827027) (lf 1827027)) (node (lf 9445858999802391134396) (lf 1130511271360757822) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14027202705) (lf 954846689523728408) (lf 855774095059959844) (lf 14027202705)) (node (lf 1107989974287311026) (lf 1035947767908483124) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101321375) (lf 1130534357481406472) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 828752500516749320) (lf 3162407) (lf 3162407))) (node (node (lf 119857170497674) (lf 8486529178191163850776) (lf 104465953390654) (lf 119857170497674)) (node (lf 125907571876035) (lf 1116992771199942710) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577781927) (lf 138001460477974) (lf 16577781927) (lf 16577781927)) (node (lf 3211609) (lf 87970326183948) (lf 3211609) (lf 3211609))) (node (node (lf 1368103) (lf 123151745384488) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 1008926169741606976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007267) (lf 1103496268921569316) (lf 2007267) (lf 2007267)) (node (lf 9328558120) (lf 855785094202769428) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 548883) (lf 1026915282369413164) (lf 855768595756695574) (lf 548883)) (node (lf 57727649128485) (lf 125351439925288) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 8265096218100487585864) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1130525563401519142) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 116557561364556) (lf 1071941381092212762) (lf 1155085)) (node (lf 12819226795) (lf 1026920777309929524) (lf 12819226795) (lf 12819226795)) (node (lf 51133398212635) (lf 9150621011627589025888) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 1130525565817438282) (lf 3326211) (lf 3326211))) (node (node (lf 5704425477) (lf 819738698957897752) (lf 999900283486847014) (lf 5704425477)) (node (lf 35738356244535) (lf 1035927976698921014) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714698912) (lf 1130514566540247052) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 101164197412872) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 123151745187880) (lf 882809986475393086) (lf 14966579355)) (node (lf 48933703852101) (lf 125351037075514) (lf 48933703852101) (lf 48933703852101)) (node (lf 58830516477995) (lf 1130514567479771162) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 101164465717260) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 136348770959412) (lf 111063023042582) (lf 1409359877)) (node (lf 94569476931722) (lf 8264961094718503436332) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 9150620998433449492552) (lf 6107603027) (lf 6107603027)) (node (lf 66528440295513) (lf 1130534359763107882) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 81605370723245044590002182) (lf 1117009265149542484) (lf 111063023747146) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 116553870213172) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 134699301388296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 5460866824533992112136) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 900803493190172696) (lf 855785095679164458) (lf 1253401)) (node (lf 175926223028272) (lf 8412616117599299239990) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1103473178103300116) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1071931485487693832) (lf 3350935) (lf 3350935))) (node (node (lf 6644129827) (lf 4295442472) (lf 936859780147445834) (lf 6644129827)) (node (lf 50033081294923) (lf 123152416636986) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960551) (lf 16443179168) (lf 7449960551) (lf 7449960551)) (node (lf 3424627) (lf 101165002047508) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 9328754746) (lf 765699907918315546) (lf 11074183301)) (node (lf 103915728511147) (lf 8486403088396713525292) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933972254741) (lf 125351439925324) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 138001461477438) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 125353654567012) (lf 828753601907441700) (lf 3288473609)) (node (lf 34638307581975) (lf 123151745384500) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1130507969201946632) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 7010456377123196321800) (lf 3195163) (lf 3195163))) (node (node (lf 101165808427144) (lf 8043735262827291246616) (lf 909828291610361904) (lf 101165808427144)) (node (lf 1859779) (lf 9150539923744552026166) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8781316788803793485836) (lf 3178833) (lf 3178833))) (node (node (lf 55528894308389) (lf 7114063912) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 116553870311488) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753327751344) (lf 1103473179177041956) (lf 140753327751344) (lf 140753327751344)) (node (lf 3506557) (lf 1071944682177413140) (lf 3506557) (lf 3506557)))) (node (node (node (lf 110511187370117) (lf 9328754752) (lf 101165405241370) (lf 110511187370117)) (node (lf 1433647) (lf 8412724198492798189612) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 9150611997831264501844) (lf 66526963769429) (lf 66526963769429)) (node (lf 7449862207) (lf 138001460691006) (lf 7449862207) (lf 7449862207))) (node (node (lf 1812111379) (lf 83569997578264) (lf 936838888352776228) (lf 1812111379)) (node (lf 136901614297241) (lf 1035951066443415604) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 137998104707084) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8781388844198808289288) (lf 3309863) (lf 3309863))) (node (node (lf 156132396138508) (lf 94561892663336) (lf 909834889216999492) (lf 156132396138508)) (node (lf 125907571875973) (lf 119852807749690) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498665) (lf 16442392598) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391835) (lf 738667310608580620) (lf 3391835) (lf 3391835))) (node (node (lf 88859811120685952419553286) (lf 981901273039798312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 1026943867054456896) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 134701181108260) (lf 2023651) (lf 2023651)) (node (lf 9328754728) (lf 999900282278887444) (lf 9328754728) (lf 9328754728))))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 12349341718) (lf 1204357)) (node (lf 58826892337187) (lf 136347495776296) (lf 58826892337187) (lf 58826892337187)) (node (lf 101553310987325458780586000) (lf 9150539933640156676168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 1130500274902138922) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 126453166161996) (lf 90170691747876) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 4295442484) (lf 16040583343) (lf 16040583343)) (node (lf 50033349713947) (lf 1117018059967381604) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 1130534361910591562) (lf 3383707) (lf 3383707))) (node (node (lf 117108257235077) (lf 7822239225953552613400) (lf 855775194571587622) (lf 117108257235077)) (node (lf 4362592303) (lf 100060658925622) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214430625952) (lf 1103503963892465676) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3359031) (lf 7674728314962298044424) (lf 3359031) (lf 3359031))) (node (node (lf 123705863905425) (lf 136347495333928) (lf 909831585313407038) (lf 123705863905425)) (node (lf 48933166948361) (lf 981901273039798330) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164155175485482) (lf 137999044771866) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3539303) (lf 855760900920426508) (lf 3539303) (lf 3539303)))) (node (node (node (lf 2483134469) (lf 900819985864507399) (lf 104459510726678) (lf 2483134469)) (node (lf 26941055131661) (lf 981879282807029804) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 1026937269984591948) (lf 1745107) (lf 1745107)) (node (lf 1693419988130267224) (lf 1130507971886301232) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695889) (lf 1035947770391609434) (lf 130854233047150) (lf 1695889)) (node (lf 3557187603) (lf 7114063924) (lf 3557187603) (lf 3557187603)) (node (lf 6241869901) (lf 137999447818248) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 630578721601978376) (lf 3293455) (lf 3293455))) (node (node (lf 48929945329673) (lf 83569997774872) (lf 7674701312056231444522) (lf 48929945329673)) (node (lf 21475369008) (lf 954863182198439990) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304280644) (lf 134702523645972) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506497) (lf 6051198665889813790732) (lf 3506497) (lf 3506497))) (node (node (lf 15235063971) (lf 123151745237032) (lf 999910174930747466) (lf 15235063971)) (node (lf 58829979623499) (lf 1117018059967332410) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 134703329050692) (lf 16040911023) (lf 16040911023)) (node (lf 3424633) (lf 6125012668180596998164) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 125351036928011) (lf 87971265708058) (lf 188423)) (node (lf 103915728511141) (lf 1008900880974053420) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400518164) (lf 136347495776332) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105565) (lf 134704134553680) (lf 2105565) (lf 2105565))) (node (node (lf 10805715085) (lf 1117019159478976523) (lf 7453250307880231714852) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 981901273039798324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338127) (lf 1103496267042521096) (lf 6510338127) (lf 6510338127)) (node (lf 3375389) (lf 738678308946083848) (lf 3375389) (lf 3375389))) (node (node (lf 6107127827) (lf 954846691000483864) (lf 855780693203468336) (lf 6107127827)) (node (lf 55530236715075) (lf 9150566945342316298294) (lf 55530236715075) (lf 55530236715075)) (node (lf 61029808365607) (lf 134701180551190) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342675) (lf 6272586616372495335436) (lf 3342675) (lf 3342675))) (node (node (lf 125905692565667) (lf 981894675969933352) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 7114162240) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 1103478676735262756) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 828753600833699860) (lf 3408255) (lf 3408255)))) (node (node (node (lf 109960827576452) (lf 119856096297024) (lf 7674701303260138422298) (lf 109960827576452)) (node (lf 7449485359) (lf 1026915280154820652) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865689) (lf 8412724223781565628506) (lf 66526426865689) (lf 66526426865689)) (node (lf 210014103650366) (lf 1130514570298343492) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10403094675) (lf 9150359763266782461976) (lf 828755801064947750) (lf 10403094675)) (node (lf 136351858475160) (lf 125351439925300) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401457348696) (lf 1103472078054785036) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244331) (lf 7453232278088559411208) (lf 3244331) (lf 3244331))) (node (node (lf 156136825323532) (lf 954857684640038952) (lf 1071964475802632260) (lf 156136825323532)) (node (lf 1026930679425286276) (lf 7114063930) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 138004682096662) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162463) (lf 7674593209172499939340) (lf 3162463) (lf 3162463))) (node (node (lf 100067236438178) (lf 116555346772008) (lf 100067236438178) (lf 100067236438178)) (node (lf 7449731147) (lf 1035953265466703936) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 1130496976098770982) (lf 2056403) (lf 2056403)) (node (lf 126450682626059) (lf 7674701299961603538964) (lf 126450682626059) (lf 126450682626059)))))) (node (node (node (node (node (lf 155653) (lf 94561892663303) (lf 7674755343157132083220) (lf 155653)) (node (lf 26940786663461) (lf 119853881704488) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 981894675969966152) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 1130507971215212582) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 221195) (lf 9329000512) (lf 8191264180520473935898) (lf 221195)) (node (lf 7449468967) (lf 100059450884148) (lf 7449468967) (lf 7449468967)) (node (lf 12691792317210304249880) (lf 1026940568922259546) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195139) (lf 134703328591940) (lf 3195139) (lf 3195139))) (node (node (lf 945853788618653843) (lf 954846689523826712) (lf 7453277330577507614758) (lf 945853788618653843)) (node (lf 32439015923739) (lf 100059853570102) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025212065) (lf 1130500272888872972) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522861) (lf 828759097586614280) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 94565113888808) (lf 1071971072872398928) (lf 4228112407)) (node (lf 1695945) (lf 1008916274136809530) (lf 1695945) (lf 1695945)) (node (lf 13282196222757233557544) (lf 1130494776270176282) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408225) (lf 765688909446594572) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 119856096297012) (lf 101166210138134) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 981879282806980652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 8412724213885960978504) (lf 15101206735) (lf 15101206735)) (node (lf 16712130791) (lf 1130514568553513002) (lf 16712130791) (lf 16712130791))) (node (node (lf 139275) (lf 981901276328181844) (lf 909820593955225642) (lf 139275)) (node (lf 35737416572945) (lf 123151745237044) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610379350171) (lf 137999716098084) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 1130534362313244752) (lf 3293449) (lf 3293449))) (node (node (lf 116558434312324) (lf 83567984459800) (lf 909818391173873702) (lf 116558434312324)) (node (lf 96111964126363120197550110) (lf 1035927976698970166) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 1130534357749841932) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 8191264170624869285896) (lf 3391803) (lf 3391803))) (node (node (lf 1008894837821472912) (lf 954863182198259752) (lf 936856480538820676) (lf 1008894837821472912)) (node (lf 57730333745161) (lf 1117009263874179130) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693645) (lf 137999716450340) (lf 7315693645) (lf 7315693645)) (node (lf 3539307) (lf 936825694213242892) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9463472261) (lf 981884783653765174) (lf 999910174259494934) (lf 9463472261)) (node (lf 59926672416805) (lf 981879282807078956) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728707) (lf 1026940568519524428) (lf 1728707) (lf 1728707)) (node (lf 2056411) (lf 138000521166896) (lf 2056411) (lf 2056411))) (node (node (lf 1695903) (lf 123152416636939) (lf 107762877661252) (lf 1695903)) (node (lf 1387172460461703204) (lf 1008916274136809524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241820749) (lf 1103475376321282056) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 7453151213295266594824) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349909) (lf 8486403077401597247512) (lf 909820589123387434) (lf 101715631349909)) (node (lf 6644392003) (lf 100062672289846) (lf 6644392003) (lf 6644392003)) (node (lf 125909316706469) (lf 1130514567077117972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260741) (lf 7010429357724455305228) (lf 3260741) (lf 3260741))) (node (node (lf 15235113123) (lf 109955995140136) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 954873077803057216) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906513073) (lf 16442982488) (lf 15906513073) (lf 15906513073)) (node (lf 3187075) (lf 693635712381304852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 9329000506) (lf 7453250302382673575962) (lf 40134926082057)) (node (lf 103915460010125) (lf 8043735273822407524396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098995421161226388) (lf 9150566961834990714964) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1941725) (lf 16845832296) (lf 1941725) (lf 1941725))) (node (node (lf 14026940553) (lf 83566776352792) (lf 909828290805055524) (lf 14026940553)) (node (lf 135802102669479) (lf 1117009263874179124) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321435) (lf 134699302060040) (lf 15101321435) (lf 15101321435)) (node (lf 3178789) (lf 87970057879560) (lf 3178789) (lf 3178789))) (node (node (lf 86871821664394) (lf 8486511163792654336024) (lf 882809992917844030) (lf 86871821664394)) (node (lf 97926090784102505085681668) (lf 1026920777712959542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007335) (lf 138000520839190) (lf 15504007335) (lf 15504007335)) (node (lf 3490133) (lf 101165808320524) (lf 3490133) (lf 3490133))) (node (node (lf 125355399856260) (lf 1117002666804314152) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458639373) (lf 1035944469373550656) (lf 51132458639373) (lf 51132458639373)) (node (lf 13651122103079349665842) (lf 1103489671851704356) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 94560953106439) (lf 828759098391920660) (lf 94560953106439) (lf 94560953106439))))) (node (node (node (node (lf 155659) (lf 94567328743468) (lf 999880487445659668) (lf 155659)) (node (lf 57727649128487) (lf 123152416636968) (lf 57727649128487) (lf 57727649128487)) (node (lf 1827023) (lf 109958276939848) (lf 1827023) (lf 1827023)) (node (lf 958549) (lf 1130517866820010022) (lf 958549) (lf 958549))) (node (node (lf 1269899) (lf 1035937872303685643) (lf 936833391868379162) (lf 1269899)) (node (lf 12819243183) (lf 954863182198259764) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 8486529217773582450784) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 1130517869235929162) (lf 3260675) (lf 3260675))) (node (node (lf 5704458261) (lf 1035911484024455192) (lf 909828290939273254) (lf 5704458261)) (node (lf 1414162721943142426) (lf 981884780365168694) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709890896033) (lf 1130507969470382092) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 855785093397463048) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 4295393320) (lf 122058139566174) (lf 12819112095)) (node (lf 1892559) (lf 116553870311482) (lf 1892559) (lf 1892559)) (node (lf 59930564976683) (lf 138001058578458) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539297) (lf 882806691430170636) (lf 3539297) (lf 3539297)))) (node (node (node (lf 873787397950750852) (lf 9329000500) (lf 909823886718533654) (lf 873787397950750852)) (node (lf 783720904639398026) (lf 1116987273641361452) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101206673) (lf 1026930673317609544) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 1130525563669954602) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 1035944471856726100) (lf 96767761383472) (lf 385055)) (node (lf 11879702701) (lf 136347495383092) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029675162) (lf 1103458883646619656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 138003608305758) (lf 3244301) (lf 3244301))) (node (node (lf 10256632912558071889926) (lf 1035911484024504344) (lf 7453277332776530870314) (lf 10256632912558071889926)) (node (lf 12819218590) (lf 7822320307239519846454) (lf 12819218590) (lf 12819218590)) (node (lf 15504007363) (lf 134700913033236) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 999873890375893000) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 1035927976698888232) (lf 1071964470836396100) (lf 2885984291)) (node (lf 114912455598217) (lf 1117012562409111610) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941677) (lf 138000119103530) (lf 1941677) (lf 1941677)) (node (lf 3482023) (lf 1071933684510818316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 9328656442) (lf 122052099637270) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 900814488574951468) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 123152416637004) (lf 1744981) (lf 1744981)) (node (lf 208914994790492) (lf 1130534360165761072) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1140957193) (lf 1035953265466703883) (lf 10738270296) (lf 1140957193)) (node (lf 1499191) (lf 1117002666804314164) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 134702523547656) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 101164196741128) (lf 3424537) (lf 3424537))) (node (node (lf 87971199090824) (lf 1008889885857775640) (lf 93465468403754) (lf 87971199090824)) (node (lf 15235326147) (lf 8412670160794827784246) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 134700107366420) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391821) (lf 666609716570521612) (lf 3391821) (lf 3391821))) (node (node (lf 29140078370853) (lf 123151745286184) (lf 29140078370853) (lf 29140078370853)) (node (lf 119860593516682) (lf 1035937872303685696) (lf 119860593516682) (lf 119860593516682)) (node (lf 130857723101360) (lf 16845635688) (lf 130857723101360) (lf 130857723101360)) (node (lf 3416479) (lf 855771900063236116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869319544422404) (lf 109955995140107) (lf 855785094605422618) (lf 79791760605869319544422404)) (node (lf 8707709976289488486540) (lf 8412697176895033917484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2023647) (lf 9150593983432754987092) (lf 2023647) (lf 2023647)) (node (lf 7986864223) (lf 1130514569895690302) (lf 7986864223) (lf 7986864223))) (node (node (lf 7674638256168252833928) (lf 1008889885857480728) (lf 882795693897973796) (lf 7674638256168252833928)) (node (lf 1107986675685277862) (lf 119853881704500) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14967070927) (lf 666609718516678668) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 7453223270889304653832) (lf 3211559) (lf 3211559))) (node (node (lf 981871590588432522) (lf 9150611964845915668504) (lf 999903583229689918) (lf 981871590588432522)) (node (lf 125908377182403) (lf 109955995140154) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 134703328296982) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277145) (lf 828752500785184780) (lf 3277145) (lf 3277145))) (node (node (lf 56628540153895) (lf 125351037075496) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939107644646129676) (lf 1026940568519524416) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 134701180977188) (lf 2007251) (lf 2007251)) (node (lf 100059182333963) (lf 909828289731313684) (lf 100059182333963) (lf 100059182333963))))) (node (node (node (node (lf 548899) (lf 1035922481624170540) (lf 909811792090447894) (lf 548899)) (node (lf 57727112224777) (lf 1117018059967332392) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523156041) (lf 8412670170690432434248) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007253) (lf 134701315325990) (lf 2007253) (lf 2007253))) (node (node (lf 24740152582149) (lf 119856096297036) (lf 747687708834709540) (lf 24740152582149)) (node (lf 16040452267) (lf 1035927976698888244) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905995) (lf 1117015860944126048) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 134703731245130) (lf 3449251) (lf 3449251))) (node (node (lf 5704687637) (lf 819738699360550936) (lf 101166210678822) (lf 5704687637)) (node (lf 35738356244511) (lf 100062672142390) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564941984) (lf 1103496267310956556) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473717) (lf 7453340364479616499720) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 125351036878888) (lf 7674755366246876266558) (lf 14966841503)) (node (lf 57729796874309) (lf 126450682921018) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164705535475786) (lf 1103496268250480666) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506533) (lf 101164465848332) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 100059450884103) (lf 12348751894) (lf 2483101701)) (node (lf 95668988559498) (lf 8412535047308448284716) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107586627) (lf 1117002666804592712) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 101166881873968) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187979) (lf 1008926172627337306) (lf 114361558630480) (lf 1187979)) (node (lf 3691421747) (lf 119852807749684) (lf 3691421747) (lf 3691421747)) (node (lf 1810525) (lf 137997836271624) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 7453115184498247565320) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 954846689523925016) (lf 909828291207708714) (lf 13745439023113)) (node (lf 175926223028272) (lf 8486403093894271664182) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930430971941) (lf 1103475377126588436) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375425) (lf 666609712141336588) (lf 3375425) (lf 3375425))) (node (node (lf 11208532131) (lf 109955995090984) (lf 999910174259609674) (lf 11208532131)) (node (lf 58829174317131) (lf 1117015860944044090) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960527) (lf 16845832352) (lf 7449960527) (lf 7449960527)) (node (lf 3252619) (lf 855765297221779476) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 116557561364538) (lf 101165808435226) (lf 13221666949)) (node (lf 97318390292621) (lf 900814490588217388) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632900) (lf 1117018059967332428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056381) (lf 134703329247300) (lf 2056381) (lf 2056381))) (node (node (lf 5435957257) (lf 1117018059967332363) (lf 7453232293481722200100) (lf 5435957257)) (node (lf 65425170161703) (lf 125351037075508) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332690034767) (lf 1103489669972656136) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244315) (lf 7453178234893030866952) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 8265096191712208519192) (lf 101166881767472) (lf 1269787)) (node (lf 14161633475) (lf 8265123229802647207990) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482279) (lf 137999044263958) (lf 57731273482279) (lf 57731273482279)) (node (lf 3211601) (lf 909804095509020684) (lf 3211601) (lf 3211601))) (node (node (lf 55528894341157) (lf 136347495432232) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140427) (lf 119852807848000) (lf 51132727140427) (lf 51132727140427)) (node (lf 974965) (lf 1130494776941264932) (lf 974965) (lf 974965)) (node (lf 3539325) (lf 828752501322055700) (lf 3539325) (lf 3539325)))) (node (node (node (lf 110511187435657) (lf 116553870213127) (lf 101165405372442) (lf 110511187435657)) (node (lf 3288719403) (lf 8486511174787770613804) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332377) (lf 1035944469642133588) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640652382) (lf 1130525565012131902) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1812127763) (lf 1116976278524985368) (lf 999889283538681892) (lf 1812127763)) (node (lf 12416630936) (lf 123152416636980) (lf 12416630936) (lf 12416630936)) (node (lf 53332690018385) (lf 1130488178260787212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 6494001586253917896712) (lf 3326247) (lf 3326247))) (node (node (lf 156136825372692) (lf 94562295316520) (lf 936856486981271620) (lf 156136825372692)) (node (lf 125908377182341) (lf 123151745286202) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 138003608223766) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 738667311682322444) (lf 3440987) (lf 3440987))) (node (node (lf 88859811120685952352403462) (lf 1008922871206674472) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1035951066443415616) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 137999715991588) (lf 2023635) (lf 2023635)) (node (lf 116557561364520) (lf 101165002719252) (lf 116557561364520) (lf 116557561364520))))) (node (node (node (node (lf 1335429) (lf 9328607284) (lf 111061412429846) (lf 1335429)) (node (lf 58827831877675) (lf 819749693805723692) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396576851988690042896) (lf 8265123239698251857992) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 138001058709546) (lf 8121147447) (lf 8121147447))) (node (node (lf 774698310208405636) (lf 7114162187) (lf 101166211137574) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 109955995090996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765570287955625001034) (lf 1117019159479009382) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178761) (lf 134704133767248) (lf 3178761) (lf 3178761))) (node (node (lf 83572884127876) (lf 8264961083723387158552) (lf 855775195645329446) (lf 83572884127876)) (node (lf 4362592287) (lf 954863182198341686) (lf 4362592287) (lf 4362592287)) (node (lf 1859683) (lf 1130525561656688652) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 882780299661443080) (lf 3408183) (lf 3408183))) (node (node (lf 88521290481808) (lf 100059450884136) (lf 936853182003937342) (lf 88521290481808)) (node (lf 57729259970569) (lf 1008922871206674490) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1130525562596212762) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 7453367388276404027404) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630618117) (lf 900819985864507403) (lf 999903577189629974) (lf 4630618117)) (node (lf 59926672416811) (lf 94565114003500) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698586323) (lf 1035944469373550668) (lf 14698586323) (lf 14698586323)) (node (lf 140754200477940) (lf 1103489672657010736) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1302667) (lf 119853881704459) (lf 909831589071503422) (lf 1302667)) (node (lf 3959873587) (lf 136347495432244) (lf 3959873587) (lf 3959873587)) (node (lf 761947) (lf 1103472077786349576) (lf 761947) (lf 761947)) (node (lf 3195157) (lf 5682263782215928414216) (lf 3195157) (lf 3195157))) (node (node (lf 1261056275853262868) (lf 1116976278525181976) (lf 855777393594843178) (lf 1261056275853262868)) (node (lf 1597507) (lf 981884780365316150) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1103486372243030036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522881) (lf 6124985642184786214924) (lf 3522881) (lf 3522881))) (node (node (lf 11476983971) (lf 125351036928040) (lf 114356189331536) (lf 11476983971)) (node (lf 58829979639883) (lf 126450951569466) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 134703731703882) (lf 131407076245678) (lf 131407076245678)) (node (lf 3449251) (lf 6493947549655459119124) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 125353654517818) (lf 7453223280784909303834) (lf 319495)) (node (lf 97318390243469) (lf 1026915279751970860) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 8265123246295321624660) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105533) (lf 138002669437008) (lf 2105533) (lf 2105533))) (node (node (lf 11879456909) (lf 1117019160754192486) (lf 765702103586127908) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 1008922871206674484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338079) (lf 1130517864806744072) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 747685508200841224) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 9150539907251877609496) (lf 7453367408067613327408) (lf 6107389979)) (node (lf 46734412161093) (lf 8412724203990356328502) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780391) (lf 137999715434518) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375445) (lf 7010456379322219577356) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565637) (lf 1008916274136809512) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551710733) (lf 136347495530560) (lf 59928551710733) (lf 59928551710733)) (node (lf 974899) (lf 1130500274499485732) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 7453232284685629177876) (lf 3441023) (lf 3441023)))) (node (node (node (lf 109961364447364) (lf 123151745286155) (lf 855768597501820954) (lf 109961364447364)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 8486511200076538052698) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105593) (lf 1103496271069052996) (lf 2105593) (lf 2105593))) (node (node (lf 12013707411) (lf 83566776451096) (lf 7453250308979743342630) (lf 12013707411)) (node (lf 136351858475160) (lf 1117018059967332404) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401457348688) (lf 1130493675819008012) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260715) (lf 747672311913824264) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 981879282806915112) (lf 936859785516154954) (lf 1302559)) (node (lf 8412670170696942895236) (lf 136347495432250) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738601) (lf 134700913082394) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244383) (lf 747674509863337996) (lf 3244383) (lf 3244383))) (node (node (lf 126455515504802) (lf 1117009263874179112) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449862223) (lf 125351439925312) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 1103478676869480486) (lf 2056371) (lf 2056371)) (node (lf 126453166161960) (lf 855765298966937620) (lf 126453166161960) (lf 126453166161960)))))) (node (node (node (node (node (lf 286725) (lf 94567328596012) (lf 909808494495481876) (lf 286725)) (node (lf 22542605918217) (lf 1117012562409111592) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695947) (lf 1008916274136842312) (lf 1695947) (lf 1695947)) (node (lf 2007157) (lf 1103489671985922086) (lf 2007157) (lf 2007157))) (node (node (lf 352267) (lf 136348770959424) (lf 909811794104107034) (lf 352267)) (node (lf 7449600047) (lf 100059853537332) (lf 7449600047) (lf 7449600047)) (node (lf 12691900407449987481624) (lf 9150612001129799385178) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3219847) (lf 1103512763743715396) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 981868287690702872) (lf 792724800862027814) (lf 1220629)) (node (lf 1414164371814629418) (lf 900819985864540214) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345490641) (lf 134702523580428) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178801) (lf 7010555456314998652936) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 1116987273641295912) (lf 122058139484248) (lf 6375596055)) (node (lf 15503843529) (lf 1026930672914726970) (lf 15503843529) (lf 15503843529)) (node (lf 61030211084363) (lf 1130496975293464602) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 7453277316283856453644) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 123154631229492) (lf 909818389160312854) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 1008900880973856812) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101206729) (lf 1008916274808094792) (lf 15101206729) (lf 15101206729)) (node (lf 2040055) (lf 1130517867088445482) (lf 2040055) (lf 2040055))) (node (node (lf 253969) (lf 1008922874092453972) (lf 93469226500138) (lf 253969)) (node (lf 91880723694654925561987088) (lf 125351036928052) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066955) (lf 138001460928574) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 138003608223832) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 954846689523875864) (lf 8781559997477323096102) (lf 30238650343447)) (node (lf 105015575691422) (lf 100062672191542) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504023779) (lf 134700106694676) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 909801898499457032) (lf 3440955) (lf 3440955))) (node (node (lf 123156108083344) (lf 981884780365135912) (lf 936856481612562500) (lf 123156108083344)) (node (lf 14027399365) (lf 1008926169741606970) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 134701315784742) (lf 7315693613) (lf 7315693613)) (node (lf 3285391) (lf 936825695286984716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 100064887128118) (lf 111057654333462) (lf 10000343173)) (node (lf 59926672416781) (lf 1026915279751872556) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728659) (lf 1035947767908483148) (lf 1728659) (lf 1728659)) (node (lf 958573) (lf 1130525564072607792) (lf 958573) (lf 958573))) (node (node (lf 1695919) (lf 123154631311456) (lf 936859783905542218) (lf 1695919)) (node (lf 1387172460461703188) (lf 1026930672914726964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 761941) (lf 1130496974085505032) (lf 761941) (lf 761941)) (node (lf 3293463) (lf 666607517547266056) (lf 3293463) (lf 3293463))) (node (node (lf 101715094446217) (lf 900803495471939608) (lf 909820590197129258) (lf 101715094446217)) (node (lf 1614019) (lf 1116992771199696950) (lf 1614019) (lf 1614019)) (node (lf 130307497435301) (lf 1103496267847827476) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342661) (lf 7231790286609372577804) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 5100797992) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 981894675969933376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248690353) (lf 16845635672) (lf 17248690353) (lf 17248690353)) (node (lf 3219847) (lf 693635713455046676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 136347495383047) (lf 765696604954247194) (lf 79790579942186610048679940)) (node (lf 6936768500368374268044) (lf 8412670155297269645356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002017000365523092) (lf 8412724220483030745172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941693) (lf 138004682702958) (lf 1941693) (lf 1941693))) (node (node (lf 11879587985) (lf 900803493189976088) (lf 101166076461092) (lf 11879587985)) (node (lf 855785096552530086) (lf 1008926169741606964) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 123710025195727) (lf 137997836943368) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 6125057697579801018376) (lf 3195173) (lf 3195173))) (node (node (lf 981871590588432522) (lf 1008889886529028120) (lf 909831590682116158) (lf 981871590588432522)) (node (lf 97926681115941660810297348) (lf 9150611981338590085174) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 16443179030) (lf 16577847527) (lf 16577847527)) (node (lf 3539285) (lf 855771899526365196) (lf 3539285) (lf 3539285))) (node (node (lf 1026915284114751620) (lf 116553870311464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 116555346772032) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023669) (lf 1103492970386636836) (lf 2023669) (lf 2023669)) (node (lf 94560953106443) (lf 7453277320681902964756) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 286731) (lf 954857688331354156) (lf 81370840498196) (lf 286731)) (node (lf 57727112241161) (lf 1117015860944044072) (lf 57727112241161) (lf 57727112241161)) (node (lf 1958095) (lf 1117002666804346952) (lf 1958095) (lf 1958095)) (node (lf 958517) (lf 134701315194918) (lf 958517) (lf 958517))) (node (node (lf 1400971) (lf 109960491778120) (lf 999883785980543002) (lf 1400971)) (node (lf 16040468655) (lf 981884780365135924) (lf 16040468655) (lf 16040468655)) (node (lf 52233044189259) (lf 1026943867457142880) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293443) (lf 138002265997386) (lf 3293443) (lf 3293443))) (node (node (lf 46732801155093) (lf 83569997676568) (lf 936849888703545382) (lf 46732801155093)) (node (lf 1548460) (lf 1008906378532044854) (lf 1548460) (lf 1548460)) (node (lf 141302345375905) (lf 1103489670241091596) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375413) (lf 909828288926007304) (lf 3375413) (lf 3375413))) (node (node (lf 14966595743) (lf 109955995041832) (lf 130854232637544) (lf 14966595743)) (node (lf 126457663258818) (lf 119852807847994) (lf 126457663258818) (lf 126457663258818)) (node (lf 61030076801099) (lf 1130507970409906202) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391845) (lf 909828289194442764) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 136347495333895) (lf 96762929217558) (lf 1089541)) (node (lf 783720904639398026) (lf 7379517379178834346028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322158224) (lf 9150611991234194735176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023607) (lf 134701583761450) (lf 2023607) (lf 2023607))) (node (node (lf 647199) (lf 116555346771979) (lf 104465953980478) (lf 647199)) (node (lf 11879686289) (lf 109955995140148) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029609626) (lf 1130480481410842632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 1130534363252768862) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856673923078) (lf 83569997725720) (lf 792726998811541546) (lf 10256632915856673923078)) (node (lf 105015575691422) (lf 8043681236124437119030) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007331) (lf 137999447916564) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 74773770731528) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 100062672109608) (lf 1071964470836527172) (lf 2886000675)) (node (lf 114362699776136) (lf 1026943867054456890) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906676909) (lf 134701986873392) (lf 15906676909) (lf 15906676909)) (node (lf 3359091) (lf 693635708220522516) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 109960491499578) (lf 6980042774) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 7822320301741961707564) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972369429) (lf 1117015860944044108) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105595) (lf 104465953628222) (lf 2105595) (lf 2105595))) (node (node (lf 3288473613) (lf 1035953267949748324) (lf 130852622024792) (lf 3288473613)) (node (lf 34638307680295) (lf 116553870311476) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305045) (lf 138001058430984) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 909801896485765128) (lf 3490073) (lf 3490073))) (node (node (lf 101165808427156) (lf 1026904284635693080) (lf 1071950177185234986) (lf 101165808427156)) (node (lf 1663171) (lf 8486457137089800208438) (lf 1663171) (lf 1663171)) (node (lf 9003074083391570215076) (lf 137998642249748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 8191020978444014092300) (lf 3457357) (lf 3457357))) (node (node (lf 55528357437477) (lf 125351036977192) (lf 55528357437477) (lf 55528357437477)) (node (lf 119860392116362) (lf 109958276907072) (lf 119860392116362) (lf 119860392116362)) (node (lf 1153052362329948336) (lf 134706147623022) (lf 1153052362329948336) (lf 1153052362329948336)) (node (lf 3441021) (lf 909815095591780372) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79791760605869320014209030) (lf 109960491499584) (lf 909828290133966874) (lf 79791760605869320014209030)) (node (lf 8707709974640019669132) (lf 981879283881033772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16510599378) (lf 8486529211176512684116) (lf 16510599378) (lf 16510599378)) (node (lf 7986864191) (lf 1130517868430622782) (lf 7986864191) (lf 7986864191))) (node (node (lf 1204243) (lf 1026904284635398168) (lf 909817290588504100) (lf 1204243)) (node (lf 1107989974287311014) (lf 1117012562409111604) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967070879) (lf 1103463281961631756) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 738665111585325064) (lf 3227943) (lf 3227943))) (node (node (lf 1812111373) (lf 1116976278525526040) (lf 104465953521726) (lf 1812111373)) (node (lf 125908377215173) (lf 5100798010) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 138002265882646) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342681) (lf 7453223273088327909388) (lf 3342681) (lf 3342681))) (node (node (lf 88858040197222780681601030) (lf 126450682921000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 119853881704512) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007219) (lf 1103503965503078436) (lf 2007219) (lf 2007219)) (node (lf 9328607272) (lf 936849887495585812) (lf 9328607272) (lf 9328607272))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94565113888779) (lf 84668301131798) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 126450951569448) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412365) (lf 8486457146985404858440) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 137999850209318) (lf 2023543) (lf 2023543))) (node (node (lf 5167521805) (lf 125353654517836) (lf 909817295420342308) (lf 5167521805)) (node (lf 12819226791) (lf 100062672109620) (lf 12819226791) (lf 12819226791)) (node (lf 52232909905947) (lf 1035953265735155812) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 138002266128458) (lf 3514795) (lf 3514795))) (node (node (lf 83418980840614172431630340) (lf 7379517368183718068248) (lf 1071957877524906022) (lf 83418980840614172431630340)) (node (lf 4362592315) (lf 1116992771199549494) (lf 4362592315) (lf 4362592315)) (node (lf 9445746397716005126304) (lf 1130517865075179532) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506485) (lf 855758701897170952) (lf 3506485) (lf 3506485))) (node (node (lf 999903581619609754) (lf 126450682724392) (lf 909831584239665214) (lf 999903581619609754)) (node (lf 44535120437257) (lf 7114162234) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164705535475754) (lf 1130517866014703642) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539301) (lf 7453340366678639755276) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 100064886734902) (lf 12348882966) (lf 4630585349)) (node (lf 1417261) (lf 900814488306401324) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 981901273039798348) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583272) (lf 138001058758704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302673) (lf 1026940571136852058) (lf 12349341784) (lf 1302673)) (node (lf 3959857203) (lf 123151745286196) (lf 3959857203) (lf 3959857203)) (node (lf 6510321755) (lf 1130488177992351752) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 7674476113383164837896) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 981868287690801176) (lf 101166479114282) (lf 48929945346069)) (node (lf 21475369022) (lf 900819988146356278) (lf 21475369022) (lf 21475369022)) (node (lf 57731139018789) (lf 1130496974890811412) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 5682263784414951669772) (lf 3408193) (lf 3408193))) (node (node (lf 11476967587) (lf 116553870164008) (lf 111057654448202) (lf 11476967587)) (node (lf 50032947060803) (lf 1035953265466703930) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 104464343015486) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 909808493555531796) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 119856096297018) (lf 855771900465889306) (lf 13221798021)) (node (lf 95119232770189) (lf 954857684640301100) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 126450951569484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105589) (lf 134703731900490) (lf 2105589) (lf 2105589))) (node (node (lf 5436219409) (lf 1117018061242564708) (lf 747687705076613156) (lf 5436219409)) (node (lf 65424633159703) (lf 7114162228) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338139) (lf 1103492968507588616) (lf 6510338139) (lf 6510338139)) (node (lf 3277083) (lf 7674539163777948139528) (lf 3277083) (lf 3277083))) (node (node (lf 3959676955) (lf 8412670144302153367576) (lf 7453340386469849055280) (lf 3959676955)) (node (lf 15235375299) (lf 8486484158687564480566) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 16442982422) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 76971719704588) (lf 3244369) (lf 3244369))) (node (node (lf 55528894275589) (lf 109956263641128) (lf 55528894275589) (lf 55528894275589)) (node (lf 59928820162635) (lf 123151745384512) (lf 59928820162635) (lf 59928820162635)) (node (lf 958515) (lf 1103475378200330276) (lf 958515) (lf 958515)) (node (lf 3359103) (lf 7453223277486374420500) (lf 3359103) (lf 3359103)))) (node (node (node (lf 83572548509828) (lf 116553870213131) (lf 7231979445490303877146) (lf 83572548509828)) (node (lf 3288719399) (lf 1008900881645305900) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 9150621005030519259220) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640652350) (lf 138001460822078) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3422773267) (lf 774702702281457688) (lf 1071946878650351652) (lf 3422773267)) (node (lf 16644513974) (lf 1117015860944044084) (lf 16644513974) (lf 16644513974)) (node (lf 53332555800657) (lf 134700912967692) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162411) (lf 828753600028393480) (lf 3162411) (lf 3162411))) (node (node (lf 156136825372684) (lf 900814488306286632) (lf 107764488273988) (lf 156136825372684)) (node (lf 1026937276696404162) (lf 125351036977210) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500754985) (lf 16442523670) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490139) (lf 828753600296828940) (lf 3490139) (lf 3490139))) (node (node (lf 127005875298467) (lf 1026937269984591912) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 123152416636992) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 1103512761596231716) (lf 2023603) (lf 2023603)) (node (lf 119856096297000) (lf 1071957876316946452) (lf 119856096297000) (lf 119856096297000))))) (node (node (node (node (lf 1597573) (lf 4295393291) (lf 10738139158) (lf 1597573)) (node (lf 58827831894059) (lf 94562295382060) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502292496) (lf 8412697192288196706376) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974951) (lf 1130507971483648042) (lf 974951) (lf 974951))) (node (node (lf 79174300680324) (lf 9329000524) (lf 909818394931970086) (lf 79174300680324)) (node (lf 1450033) (lf 5100748852) (lf 1450033) (lf 1450033)) (node (lf 12765570287955625000986) (lf 137997837049864) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211529) (lf 1130525566220091472) (lf 3211529) (lf 3211529))) (node (node (lf 116558434312338) (lf 819738702179123224) (lf 7674755353052736733222) (lf 116558434312338)) (node (lf 34638576148511) (lf 981884780365217846) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913040483) (lf 134699570495500) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 882780300735184904) (lf 3424567) (lf 3424567))) (node (node (lf 1008894837821472912) (lf 100059853537320) (lf 999903577189843006) (lf 1008894837821472912)) (node (lf 57730333810761) (lf 1026937269984591930) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742821) (lf 137999044902938) (lf 7315742821) (lf 7315742821)) (node (lf 3391851) (lf 7674755338759085572108) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 100060658843655) (lf 909834881834975254) (lf 2483200005)) (node (lf 24741897609229) (lf 1116987273641410604) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 116555346772044) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 1130514568956166192) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1433739) (lf 119856096428122) (lf 104464342777918) (lf 1433739)) (node (lf 12282388643) (lf 109956263641140) (lf 12282388643) (lf 12282388643)) (node (lf 6510321749) (lf 1130493675550572552) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 720657313366704136) (lf 3162391) (lf 3162391))) (node (node (lf 1261056275853262856) (lf 7822320290746845429784) (lf 8781505956480817807402) (lf 1261056275853262856)) (node (lf 5033730115) (lf 1008906378532192310) (lf 5033730115) (lf 5033730115)) (node (lf 107598678058756990325784612) (lf 1130507970007253012) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3547567) (lf 6272559594774731063308) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 126450682773544) (lf 122052770775128) (lf 12013854883)) (node (lf 58829979607107) (lf 1117019159478976570) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040960177) (lf 138002266587210) (lf 16040960177) (lf 16040960177)) (node (lf 3473785) (lf 828747003763834900) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 126450682773515) (lf 828753601236353050) (lf 1122313)) (node (lf 130304007577765) (lf 1035922479140929580) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 8412697198885266473044) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007277) (lf 16443179096) (lf 2007277) (lf 2007277))) (node (node (lf 14026940557) (lf 136348770959466) (lf 828759099465662500) (lf 14026940557)) (node (lf 105015777091763) (lf 1026937269984591924) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087631) (lf 134699301928968) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 101165808287752) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 981868288764755992) (lf 909823887658270768) (lf 50031738740763)) (node (lf 55530505183301) (lf 8486511180285328752694) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012188368994) (lf 137999849668630) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3391829) (lf 7453178237092054122508) (lf 3391829) (lf 3391829))) (node (node (lf 94569074278532) (lf 1026930672914726952) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 981901273039798336) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 134702523777060) (lf 811091) (lf 811091)) (node (lf 3506559) (lf 747678907909849108) (lf 3506559) (lf 3506559)))) (node (node (node (lf 109961364504713) (lf 125351036977163) (lf 8191210137324945391642) (lf 109961364504713)) (node (lf 4228243499) (lf 1035922479409578028) (lf 4228243499) (lf 4228243499)) (node (lf 53332287234073) (lf 1008926170412744794) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018081) (lf 134703328460868) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 83567179104280) (lf 765703202024013862) (lf 14161191059)) (node (lf 16644513944) (lf 126450951569460) (lf 16644513944) (lf 16644513944)) (node (lf 1585320401457315920) (lf 1130494775330652172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309867) (lf 8781397851398063046664) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1008900880973791272) (lf 111063023157322) (lf 2080595991)) (node (lf 1026937276495052932) (lf 109956263641146) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731139051561) (lf 137999447965722) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277151) (lf 7453250294686092181516) (lf 3277151) (lf 3277151))) (node (node (lf 126456052375714) (lf 1008926169741606952) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027448523) (lf 1117018059967332416) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 1130500274633703462) (lf 1859795) (lf 1859795)) (node (lf 9329000488) (lf 7453367392674450538516) (lf 9329000488) (lf 9329000488)))))) (node (node (node (node (node (lf 548869) (lf 94562295316491) (lf 936830092259754004) (lf 548869)) (node (lf 57727112241189) (lf 1026943867054456872) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972619) (lf 1026930672914759752) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 1103492970520854566) (lf 991349) (lf 991349))) (node (node (lf 614411) (lf 109960491532360) (lf 8781559990880253329434) (lf 614411)) (node (lf 11879702699) (lf 900819985864507444) (lf 11879702699) (lf 11879702699)) (node (lf 12691900403601361141784) (lf 9150621008329054142554) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3227907) (lf 1130534361507938372) (lf 3227907) (lf 3227907))) (node (node (lf 3556941843) (lf 1008889885857579032) (lf 855785095410728998) (lf 3556941843)) (node (lf 1414164371814629402) (lf 100060658876470) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025113761) (lf 138001058463756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 7453277314084833198088) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 100059182432296) (lf 12348883032) (lf 6375858207)) (node (lf 1892553) (lf 109958276907066) (lf 1892553) (lf 1892553)) (node (lf 61030211084331) (lf 1130500273828397082) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 792710507210866700) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597587) (lf 125353654517812) (lf 909820588183601174) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1026915279751774252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085524113) (lf 9150593976835685220424) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 134701583630378) (lf 16712130743) (lf 16712130743))) (node (node (lf 385041) (lf 1026937272601968724) (lf 101166882226224) (lf 385041)) (node (lf 11215841098488869093392) (lf 126450682773556) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245001371) (lf 138002266234954) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 16442523736) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 1008889885857628184) (lf 999890383050309670) (lf 84022336846697872777953286)) (node (lf 12819284142) (lf 1116992771199598646) (lf 12819284142) (lf 12819284142)) (node (lf 15369789635) (lf 1103466581033435156) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 936823495189987336) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 1008906378532012072) (lf 999906875724726340) (lf 1335331)) (node (lf 13490495625) (lf 1026940568519524410) (lf 13490495625) (lf 13490495625)) (node (lf 7315497005) (lf 137999850668070) (lf 7315497005) (lf 7315497005)) (node (lf 3309935) (lf 999876089399148556) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 1116992772475125814) (lf 1071967769371164694) (lf 11074084997)) (node (lf 59926403915789) (lf 94565114052652) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569923) (lf 1117012562409111628) (lf 14698569923) (lf 14698569923)) (node (lf 958557) (lf 134701986414640) (lf 958557) (lf 958557))) (node (node (lf 927837191354318986) (lf 1117015860944044043) (lf 111061412544586) (lf 927837191354318986)) (node (lf 11363716796102272647188) (lf 1035937872303685684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 761933) (lf 1103478674856214536) (lf 761933) (lf 761933)) (node (lf 3326231) (lf 666607518621007880) (lf 3326231) (lf 3326231))) (node (node (lf 101715631349897) (lf 9150485864056349065240) (lf 936842186887659562) (lf 101715631349897)) (node (lf 13624713411) (lf 8043735279319965663286) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 134700107235348) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162443) (lf 7453151215494289850380) (lf 3162443) (lf 3162443))) (node (node (lf 29139809902627) (lf 116553870213160) (lf 29139809902627) (lf 29139809902627)) (node (lf 981897982089117834) (lf 1008916274136809536) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753462198480) (lf 138003608764510) (lf 140753462198480) (lf 140753462198480)) (node (lf 3375485) (lf 765699907515662356) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760533807327459983364) (lf 136347495383051) (lf 7453277323980437848090) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 954857686116761644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269653250196) (lf 8486511196778003169364) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1810621) (lf 1103489673596534846) (lf 1810621) (lf 1810621))) (node (node (lf 14027071633) (lf 83567984312344) (lf 7453340379872779288612) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 1026940568519524404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321423) (lf 1103512759717183496) (lf 15101321423) (lf 15101321423)) (node (lf 3227941) (lf 6493992579054663139336) (lf 3227941) (lf 3227941))) (node (node (lf 119857371897994) (lf 9150593950447406153752) (lf 936853188446388286) (lf 119857371897994)) (node (lf 117111478853827) (lf 1035927976967716918) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911015) (lf 16845832214) (lf 16040911015) (lf 16040911015)) (node (lf 3178841) (lf 909815095054909452) (lf 3178841) (lf 3178841))) (node (node (lf 125355869642884) (lf 119852807847976) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114947140) (lf 1117009263874179136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056437) (lf 1130514568150859812) (lf 2056437) (lf 2056437)) (node (lf 94567328481320) (lf 792714904183635988) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 286739) (lf 981879286095626284) (lf 1071938082557329428) (lf 286739)) (node (lf 26940786647049) (lf 1035953265466703912) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 8043735289215570313288) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 137999850078246) (lf 2040053) (lf 2040053))) (node (node (lf 1663115) (lf 1117002668079775816) (lf 84669375381530) (lf 1663115)) (node (lf 11745452199) (lf 1008906378532012084) (lf 11745452199) (lf 11745452199)) (node (lf 52233044189211) (lf 9150612004428334268512) (lf 52233044189211) (lf 52233044189211)) (node (lf 3318163) (lf 1103503968053215306) (lf 3318163) (lf 3318163))) (node (node (lf 3556941829) (lf 1116976278525083672) (lf 101166210547750) (lf 3556941829)) (node (lf 1564735) (lf 1026920777309962294) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1103492968776024076) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391797) (lf 101164197281800) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 119852807651368) (lf 7453367415764194721854) (lf 12819095707)) (node (lf 1646665) (lf 123151745384506) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 1103489671180615706) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 936849886958714892) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 136347495333899) (lf 104465953177622) (lf 872488965)) (node (lf 95669055742090) (lf 819749695282135084) (lf 95669055742090) (lf 95669055742090)) (node (lf 1728595) (lf 1035937872572366920) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 138000118644778) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 116557561544788) (lf 107764488863812) (lf 647215)) (node (lf 97318457409680) (lf 5100798004) (lf 97318457409680) (lf 97318457409680)) (node (lf 9224362949183415074970) (lf 1103463281693196296) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 134706147213416) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856606773254) (lf 1116976278525132824) (lf 792726999885283370) (lf 10256632915856606773254)) (node (lf 105015575691422) (lf 8265042165009354391606) (lf 105015575691422) (lf 105015575691422)) (node (lf 1035953273856082082) (lf 1103472078591655956) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309887) (lf 1071931485487562760) (lf 3309887) (lf 3309887))) (node (node (lf 3422904355) (lf 1116992771199516712) (lf 936859779073704010) (lf 3422904355)) (node (lf 1663051) (lf 1035951066443415610) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 138000521756720) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 87970862514196) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 5100748807) (lf 130849266401302) (lf 13221601413)) (node (lf 97318390292645) (lf 8412616112101741101100) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076821) (lf 1035953265466703948) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056429) (lf 134702926594110) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 125351439925259) (lf 6494001601647080685604) (lf 5435957261)) (node (lf 30239992635415) (lf 119852807847988) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160135155924) (lf 1103486371437723656) (lf 123160135155924) (lf 123160135155924)) (node (lf 3162395) (lf 74772696449032) (lf 3162395) (lf 3162395))) (node (node (lf 101165338624136) (lf 1116976278525280280) (lf 855785096081817648) (lf 101165338624136)) (node (lf 1728707) (lf 954863183674900534) (lf 1728707) (lf 1728707)) (node (lf 1099008066820014244) (lf 1103512760522489876) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490125) (lf 666609717644263436) (lf 3490125) (lf 3490125))) (node (node (lf 29139809902597) (lf 126450682822696) (lf 29139809902597) (lf 29139809902597)) (node (lf 981897982089117834) (lf 1117002666804314176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753461969072) (lf 138004682506350) (lf 140753461969072) (lf 140753461969072)) (node (lf 3473789) (lf 87970863054868) (lf 3473789) (lf 3473789)))) (node (node (node (lf 84122371432581) (lf 5100797963) (lf 936849887898239002) (lf 84122371432581)) (node (lf 8707709976289488437388) (lf 9150566939844758159404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287332425) (lf 1026937270387376212) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986733119) (lf 134702925807678) (lf 7986733119) (lf 7986733119))) (node (node (lf 1543675923) (lf 1035911484024356888) (lf 909817291662245924) (lf 1543675923)) (node (lf 1107989974220161190) (lf 1026943867054456884) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008928926708908190) (lf 1130484879725854732) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 738665112659066888) (lf 3260711) (lf 3260711))) (node (node (lf 6241345557) (lf 819749693805658152) (lf 1071961177267748926) (lf 6241345557)) (node (lf 117111478853765) (lf 116553870213178) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 138002668584982) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 7674584201973245181964) (lf 3359067) (lf 3359067))) (node (node (lf 88859811084653856798556166) (lf 136347495530536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1117012562409111616) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130525563267301412) (lf 2056439) (lf 2056439)) (node (lf 9328656424) (lf 101165002588180) (lf 9328656424) (lf 9328656424))))) (node (node (node (node (lf 1138821) (lf 94567328989228) (lf 999883785980035094) (lf 1138821)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 954873079279550536) (lf 53331750395977) (lf 53331750395977)) (node (lf 991351) (lf 1130534359494672422) (lf 991351) (lf 991351))) (node (node (lf 5167751181) (lf 126450682920971) (lf 90170691616804) (lf 5167751181)) (node (lf 16040452263) (lf 1116992771199516724) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 9150621013826612281444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 1103512764146368586) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235091) (lf 819738700165857304) (lf 7453340380972290916390) (lf 117108257235091)) (node (lf 4362592311) (lf 900819985864589366) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564843680) (lf 134699570364428) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522869) (lf 855758702970912776) (lf 3522869) (lf 3522869))) (node (node (lf 123705863954585) (lf 7113965608) (lf 8191264200311683235902) (lf 123705863954585)) (node (lf 57730333745221) (lf 136347495530554) (lf 57730333745221) (lf 57730333745221)) (node (lf 13355929156955920744490) (lf 134700509888538) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457383) (lf 7674701295563557027852) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409392645) (lf 100059853537291) (lf 909831583300042774) (lf 1409392645)) (node (lf 26941055131685) (lf 94563100737580) (lf 26941055131685) (lf 26941055131685)) (node (lf 12470404363979179180050) (lf 1008922871206674508) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1693419988264583256) (lf 1103486374122078256) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433745) (lf 1035947767908483083) (lf 12349341800) (lf 1433745)) (node (lf 3557187619) (lf 125351036977204) (lf 3557187619) (lf 3557187619)) (node (lf 6241869909) (lf 134700912934920) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 630578720528236552) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346057) (lf 1026904284635594776) (lf 7453340383171314171946) (lf 48929945346057)) (node (lf 175926223028272) (lf 9150485880549023481910) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162274341) (lf 1103478675661520916) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 720657313635139596) (lf 3440961) (lf 3440961))) (node (node (lf 12013838499) (lf 119852807700520) (lf 1071967769371279434) (lf 12013838499)) (node (lf 58829040083011) (lf 125351439925306) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040911055) (lf 138001461280830) (lf 16040911055) (lf 16040911055)) (node (lf 3408249) (lf 81369766215700) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 123154631229498) (lf 909815095994433562) (lf 73735)) (node (lf 103915460059277) (lf 981879282807177260) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726246480931749908) (lf 1117019159478976588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105581) (lf 138002266783818) (lf 2105581) (lf 2105581))) (node (node (lf 9731940489) (lf 126453166194790) (lf 8781397866791225835556) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 136347495530548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034719) (lf 1130514566271811592) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293467) (lf 693629115311538184) (lf 3293467) (lf 3293467))) (node (node (lf 6107160603) (lf 8486457120597125791768) (lf 855780692129726512) (lf 6107160603)) (node (lf 1613893) (lf 981884781439172662) (lf 1613893) (lf 1613893)) (node (lf 65427989127207) (lf 16845635606) (lf 65427989127207) (lf 65427989127207)) (node (lf 3342673) (lf 6051225687487578062860) (lf 3342673) (lf 3342673))) (node (node (lf 88255274378863047984037892) (lf 954873077803057192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 125351037075520) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 1130496975964553252) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 738671708655091732) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900803498022609028) (lf 116557561364544) (lf 7453340374375221149722) (lf 900803498022609028)) (node (lf 4228259887) (lf 8486529189186280128556) (lf 4228259887) (lf 4228259887)) (node (lf 48933972287513) (lf 1117009263874359380) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014640521278) (lf 1130534361105285182) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5570256915) (lf 8412490000317058220056) (lf 1071946878650482724) (lf 5570256915)) (node (lf 136351858475160) (lf 1035953265466703924) (lf 136351858475160) (lf 136351858475160)) (node (lf 12986944728738600517712) (lf 137999447851020) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 7010510420318724866056) (lf 3195179) (lf 3195179))) (node (node (lf 1279072873453092876) (lf 94563100622888) (lf 999906881764573252) (lf 1279072873453092876)) (node (lf 954873085387358340) (lf 126450682822714) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273269289) (lf 16845176854) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539291) (lf 7453232280287582666764) (lf 3539291) (lf 3539291))) (node (node (lf 127005875364007) (lf 1035944469373550632) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 1117015860944044096) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 1130534359360454692) (lf 2056419) (lf 2056419)) (node (lf 125353654517800) (lf 7453340371076686266388) (lf 125353654517800) (lf 125353654517800))))) (node (node (node (node (lf 1204363) (lf 9328656436) (lf 909817289648668694) (lf 1204363)) (node (lf 58827831861283) (lf 900814488306352172) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396644407632502259728) (lf 8486484168583169130568) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974903) (lf 1103489672254357546) (lf 974903) (lf 974903))) (node (node (lf 94567664820362) (lf 136347495530507) (lf 91270203244582) (lf 94567664820362)) (node (lf 35737416605737) (lf 116553870164020) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765570287955624935450) (lf 137998105485324) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227913) (lf 134704133898320) (lf 3227913) (lf 3227913))) (node (node (lf 954846693886673028) (lf 83567179153432) (lf 909818390100131878) (lf 954846693886673028)) (node (lf 4228341815) (lf 1008906378532094006) (lf 4228341815) (lf 4228341815)) (node (lf 7181475939) (lf 137998105378828) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 7674755336560062316552) (lf 3522871) (lf 3522871))) (node (node (lf 123156108132504) (lf 900819985864507432) (lf 104460584681534) (lf 123156108132504)) (node (lf 48933703852041) (lf 1035944469373550650) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742797) (lf 1130534358689366042) (lf 7315742797) (lf 7315742797)) (node (lf 3441003) (lf 909804096448970764) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 100060658843659) (lf 936859778536783894) (lf 4630683653)) (node (lf 59926403964965) (lf 94563100786732) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916691) (lf 1117009263874179148) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437688) (lf 1130517867491098672) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695883) (lf 1117012563684425818) (lf 104464342908990) (lf 1695883)) (node (lf 12282388627) (lf 954873077803057204) (lf 12282388627) (lf 12282388627)) (node (lf 6510321741) (lf 1103473177297993736) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 828743704423596040) (lf 3211543) (lf 3211543))) (node (node (lf 1261056275853246472) (lf 8265042148516679974936) (lf 882798992432857130) (lf 1261056275853246472)) (node (lf 5570601027) (lf 1026920777310109750) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076771388835266596) (lf 1103489670777962516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 6493920523659648335884) (lf 3178821) (lf 3178821))) (node (node (lf 15235080355) (lf 7114014760) (lf 1071978764487606360) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 136347495776314) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248936113) (lf 134704134357072) (lf 17248936113) (lf 17248936113)) (node (lf 3506553) (lf 7010456383720266088468) (lf 3506553) (lf 3506553)))) (node (node (node (lf 22541666230281) (lf 126453166161978) (lf 7453232287984164061210) (lf 22541666230281)) (node (lf 103915728511117) (lf 94565114150956) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269653364932) (lf 8486484175180238897236) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007261) (lf 138003608961118) (lf 2007261) (lf 2007261))) (node (node (lf 10805715081) (lf 774702701744554008) (lf 7453277329477995986980) (lf 10805715081)) (node (lf 101717107957927) (lf 1035944469373550644) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087583) (lf 1103503963624030216) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 909815094786473992) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897410068490) (lf 9150566928849641881624) (lf 909823888732012592) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 1008906379203444790) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 138000118136854) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 693631314334793740) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642914) (lf 1035937872303685672) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132727140365) (lf 1008922871206674496) (lf 51132727140365) (lf 51132727140365)) (node (lf 811059) (lf 1103486373316771876) (lf 811059) (lf 811059)) (node (lf 3539327) (lf 7453250299084138692628) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1138699) (lf 125353654517824) (lf 7674755346455666966554) (lf 1138699)) (node (lf 7449468971) (lf 9150620983040286703660) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 9150593986731289870426) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105569) (lf 1103503967650562116) (lf 2105569) (lf 2105569))) (node (node (lf 12013756563) (lf 900803493190074392) (lf 828759099599880230) (lf 12013756563)) (node (lf 34638576115739) (lf 1117019159478976564) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401323098192) (lf 1103475376589717516) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391789) (lf 7453250292487068925960) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 1026915279751708712) (lf 111063023288394) (lf 4228112411)) (node (lf 1026937276696404100) (lf 954873077803057210) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66527500509225) (lf 1103472078994309146) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 7674611223571009454092) (lf 3318163) (lf 3318163))) (node (node (lf 126456052433063) (lf 1026940568519524392) (lf 126456052433063) (lf 126456052433063)) (node (lf 1712335) (lf 1117019159478976576) (lf 1712335) (lf 1712335)) (node (lf 1859763) (lf 134702523793446) (lf 1859763) (lf 1859763)) (node (lf 136347495235591) (lf 7674728321559367811092) (lf 136347495235591) (lf 136347495235591)))))))
set_option maxRecDepth 524288 in
private def p39099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bde35a80b0a5eb1a3c15352f3834e08ca978c1ad03dd4bbe044864307954ba62fd85ef05d60c9a934d26905224b1601282329acf190c1fc8d07a43a38f2194d2c5256e0ca49558e1b255636cc97481e7258a4aac95b829503160cbc1658d671a0d4bb60328003024d359e6b392ed02fa03cc02c80cd047209fc04292ef25e2031c1f792dea5e3193c32680e70b994bbe04788170b1e395a976d2911b154bae3e28706a5d34aac71a52d1811e0ff406352c5852a4b140d992d10e3e062c6d952e1a5c202c2973c7b30d814b9636092e38f661ad2970c6b7241e049a96fc0b10d6a1c2e34486c1025d1a3e347870aa5bb477c2e652db82fa06046b952d9810602146c252d7809a0772962c295258a0caa96acd8502fa357a942c08925094b3e3e186bca58b062c9628da2a597010c04d52c583164b146d752a580b24a92963c13100e94a1e05892870d354b160f3829501124b1496392cf0316063c0c980c30ca6193c13382370112190c96583cb1b794b4e14a92d185c207e2967c29503f20b8470d52c780364b1a966c7a50da94b2e321858f14da35f4964c4971b8d4b1e329864f052a02249628267013602d419552c5837608ca95dc3a506f14aae1708326843f0a4419541e783ce4aec72541e7843e079c329864f053a099c14892aa8fc709d402d80b10d6a1a2419386ed059607b210fc7e3043d4af694682cb064d1c7e14a832a843f1c7c9488d9f257a079c12a8e311af205f410f47e58fca1ba238fd2bd03ce096c725804d0e3e385c1048ce91cca1de46e7471f852a06cc38f81f8a58705f409352c1852a0baa340c6810d7a04a295fc7c30dd14af60f392b725774abc6e752b98f8a1b4295bc6530c9e09ac137808d05224aca95ac26f256706d411952b18f8a1aca957c18b255b0a2c19541e783ce4aae9538dcea55302d415752a783160caa952c0f3254702c435a92a18d121b04094529f831e49a20f3c1e7065238c405b80bd0516392c11b82391bee348c94cc04d01354a4e361926f8f4a1bba932c12700ca260e35e87e58f861a6a35dc7c50d75079e3f1832b03ce499414a828b1c2e392c10181df1bed1f8e0c58dce86530234949421f843e03b4079926e843f0164193832b059609c414a812f1c2e1b140d681ed043b1a3c37841e78c8625ec0f38193031e3ab46cf84972501079e4c189710fce4a4c718821d043e4994194859d0a3e1f8c3f2864312f6079c2fd85ef061e0c9c19582cb016e0a541458e1705d6392c0f686ed0d121ad494c80b1019a03446918dcf19d24a760a3929b808601d294cd283077619e42c992978fb21e763e5879ca52b1bc4058868f0d714a4e148822e83cf4a4c6cf817d1af1077e0ef801b03cd4a4e0bd92918c864a3e0458166a51b06b40f6528b854a4a260588705250f1f0c35852858096026a941c64307ee4a0690e8e98a4cb4994193527f8bf247ba93ec0b5016e0cba93dc1b303f149e614a9277836607ea93ac0b5016e0caa939c01d24e300a40ee51e180924782937d2691b3d49b630e926b8cea1a663ea86990f8f1f1c32552698c86499e045816aa4cb1c7c327864d0bee17bc2f385470ad647942e351cb8c2e472a931c5f90bde0e34930c40b08d9490e205850e8e3f0b8473243298c8629ac53c921d1d320ee452d43278652030419346978d2e1c7a34ad2430e4106f60de81bf0c0518de22a87630c6e1a543df525f898213e292ec15b02e5496e30b8676a46b48d439052598f6e1c3e3e5870ea4af039c0d047118c9613ec38887c8a4ab18b4929c60f0cf618ea928c1b90055493e34c8732a49b187c33b524b8d321ccc19a5249866a0b64923c7330e331f5c38c47118f961e0a349c711066a1a4c39b52458faa490e3eb870ca4830b14903c64b240e1c4291fc6070c6d1ec63d885e2a47b1b743afc7bb0ebd1dbe3b787d70db11b3634a86cca47701440f052398eea1e2439452378fae1dba91ac7d70f6948ce07282aea463183c31d522f8dba48b63dd8710a4570094013852e89ef13dc914c7b90f761e12913c6110a8e198c22f52258c3e0c5c16b52238032009c1bb522181c201d290fc0fb023548760478405069a0f3a320c67d0c81486e08d802503c5486615386e90f861c1290bc0b5017213ba90ac6250c7d484e314838ca423037c0a08076a41f1e94361520d817e00aa905c6090a824826325878f240f1eec3e641b9836e06e430152058c5210141c65203811e338420383cea403189431d51ff8b8e174414691fd881e031a8fdc5f10bfa11b28fcc6230c7d10761f8841ca3ef135427d477981be051c03a41a58f861de20cfc1a5016a067a8fac60f0c8147ce06081a0a3e3038403c51ef8bde11b28f6c64d0ca21462286c50d0a1619a2282c5050a0219a28f5ccd7092e33828f4c18d0335479e236862923c90f1e0478347078d47961ff83a523c70d141c651e181c60eac03c51df831a141c20084eea3bb0ffc1d4838c878f0ff41e351db8c960ccc3e487cb0e69476625c83b90b3e126c325876f23af1f5c3e3422b837608aa8eac6070c6a14ec8e9c7b70f1b1f2c3c647018c961c043d587cea3a312e41dc84a0a39f159c8e051cd896a12728e5c635239319d48e3c7b5238b1f5c3ea41658202059221fc6070c3618da21ec43d087e00aa8e1c2bb06220c128e0c1bb051e0802319c6070c65) (ReplayFast.packedGroup 6 0x4efe326864f0ace17229d2d3a5277d4f0690e8e6aa77f0b2c0c480c3018202ec32181f900520f3c6de53a5a756054c4b28189274a163c6d553a58312030c0608dcf1a5b159c2dd49a5a78e062402e89a51a5a4c446d74d2d934a062469682091b5d34b69e0818902f602ec32193bf050249949d28d2ca5e7030405d928d03da4bcc6d5526580ae4bb43bf86f103da003c0029264934b06240c889a51b8d4bb602b86a30d8a4bb29e9c3fb250526969df93d313494b8e97181f0a7a74f040c785fb0bde07a417781890322030c06086510c9a19c426a8dcf0b7617046e58dc10a2a0e841c38b2e934b4f4c9e0818f0bf617bc0f482ef0c8626929e9c20d0312372a9e8c643062a2c2a9e7d21d1b794f369d38e2ea79736ac9d38da2a7834f049e353c9841a39d29e3c1891aad4f169d88cf0a787190c1fb921d1ad94f060c4818f05a236da9dfc18f031236da9dece3905a2358a9b0d36116f14eee35c822127731dfc37e52b3811a4aca9dbc28d0b754ed69da8d9ea74f06d49d353b5860238c29d9c1b504d54ec60448253045d4bee97d80b0a75f1acc05853ad851a171a9d5c08d27154ea69cb8338a74f02341278230a74b04cc6ab51ef83664b4a6e2d1ef1b894e8e0a182fca74305b4685539fa6161aaa9cec0f3024d4e6e1808220a733063c956539599020ee46275391810a08829bec60726f94e3614f8338a6a70c54199496582ce4d4c4b253518ca6193c137826d269f0a1c119496582ce01744b29351029534b69a78d2ca71306140c1925b060e4d963ec87238f961c8a9a4c7a50df525960b3934926764e4449c89650666083c9ca890c92cb190c4ae892d0ca2193439a873b0f961cf439187df060e176c33b84d109aa144c4b2533b9aae04cc9a88d2c8d5f1d5c39886aea66f06340d04d2981b6096c157416782ce34a42f385ef0c9a18ec6c582fd028635f20b3c16705964d24082938d0262362c6be81471aa632d46cc805900624e246c6936503064cdc35e87c30d364cec6c380e505120abc9cc8067019633cc12d8d81042636729ccc3a31b394e2617092af27114e3e04480db04b64a629c6cd8b271a3604082938f196a011c999877926494e5e3dc8736a71f4e3c48681331aa54e56496893927270c5434a538da71e4e329c8c92d062a24e29c7c1050ca2179c2fc8461270d4e360b3934915522ae46c583151b1a0b846c182071b394e2e0dd828f04654e266c182091b0d4e1e084811312b14e1637e801527071dfc3465381851207e29bfc63526f3192c3db87cb0f9147be6ab81371971059e0b3936126d118de303843108f212dc31b4721851249ea0b3c721064e3634321886302ce17e40c891ee8e431c849bc8b24a6fb185c31a537b84464a8695086f8a4d349a46fe47718f961dc29bcd375249a1f64927c7cb0e464d32390c3270e420aec18387250f761c749a4924f244a082c73a53778c3618d416b820b06654dd6268927ea6e74b9c37c5371853a16bc2e44721864e4d246528a95056a0c1c39087d70e1a1ccc1618333042239d2925d24b0e414d264df89d1062a0cd49a487348f731eec3dc536f8d7202c29b6c4250a311d763e5875ca6931f2c3919348a6d7183415a82c4a6934d244df5363846638729b0d36326c14c060d6930125194da69b18b78a6cf016c94681ed25e636129b2cd831b1a17ec2f78d5305de0b445899363863e0c54592524fa69a0ccc9278720a6c30c5c589535f844e1be437b87b30f8a1bb4383935da51a0c5c154535b856a0b0a9acce6b07f239da9abc18f065d4d561cd803500d14d4e0c49290a6a3022c321934f81f205a29a6c2bb063e0c1a9a5c0d925094d2618382b5132d1f563eb87d524b54d1e30382b5060e1c843eb87b50c694d166c2858f1b2147ae8f58cb482bb057426f8d9aa687190c326864f23be17429a0c403018d4cfe20784eea67b035c97c533b842a367234ac60d0d29375e6eb82990656064c93f5339828e4c9a34ac2b50d294c3e9878d56a433487490c5337824e03cc0778d28a66b088c958c0b125621bda986c7c30de9375e14e930c99f7375c67d8d00a667035c03a53318c864af690e8e228d13016c13c80b10d6a1a2437692bc8fc702341488233034e1f8a997c7b30dd94cb607992dea657357c69a8cc5265304cc0934dd7848208e46eb532781be066a992ccf71a5a05b46be530b8f661a7a94fc643243a335a94ec05b04124c2a934c32924d24a74327864d0c86357494f81851b4e4b74708526980fe020c0428d831bf2063c934529d81924a746d3529f8652357494f81e7263e09e419382cb25bd4c8e02c8128a643163c704531f8c860fe498ed21d1c114b7e02c92dea53b03440668cc1253a33f294fc0ed01e64a7a98dc0d501611a561618695060d4c663eb8720a53f4a7c6c1531781860cba98ac6432627023c1e5531181a232e2987c17d1af94bae37b92eb054d4c36327864d0b9133ee11b8cfaa4230114908530b80620192354c7c50d514c2694482a6a3af178c32591d70f594c1e34c8676a60b037494c4685846a021c02d86b30d6a1a1434487490dda07c40f782cb002649f419783bf017a025c04f8d00a607021402d81ad25e24c0611186eb25ff1f1437b52e3a5c61bb297ec05b25e148667048cd725e2034490c52fb8d621f0c35352f981124b2a977c3fd25dd)) (q (ReplayFast.packedGroup 6 0x4f5c9ee80b10d661f1436886f70e9234b4321921d28465044a1080f302be0c041818ca51ce639ac2c783c50786004c1a08343098e19ac9ff8222a82335e4a088e76a8473874a0ace2b0ce238c2a08c0f30602057aa06d4152822064c9e78643281a508c90e935906022ea42d98dcea8475034a0a80c101860b3ca08819327ae4f3c4d293ab25b205ec02b864301621acc3e286d10dee1d246e7921d284203cc0af83011b6d50866b48d6d283f4ff41e25411a82a0b3c9e793ab1b6636ac6e78db70c860c045d4921d27b719c49ed53cf934a0b3c9d592d902f6030c06080570c864f3c0c5818d28264f5ca0893dd01621acc3e286d10dee1d24a0a921d28325004a0ec6711d21500625d83010b1e125c24c93fd044a089c1e08ca90cda5002a0dcd73092e35b2a0ccead092e4a02a0bcd7907f235b29fbd3ab1a5a503a9ebd3d704fa09fc6968e76a7af4eac70e8d2d27ad4f3e9e7941527ee373aa07d33107f238c29e7d3cf03260b3c9d59415282e4f5ca075417a79e50540ad89a5059e4eac96c817b016a02ec02b864301621acc3e286d10dee1d24a06921d1b9e0b546de93fd0b1e0f041128097046a027c67b53cf9b8e190c24b93cea7bb030c06086431a5a4f4c9ee931ca503190c9405415859e030c0608d2ca827190c739921d092e39aaa08d331092e38aaa07ce1d04fe39da6d9d2ab1b65503616793ab1b55502e05a80c1055d502616793ab134a501e4b29345a68a367a1e2c58f0789501605a80bb01394f5e13e93d6a8074aac72f5401836206bc9ffc5a723ad4ff613e83010022004c0af83bd044d4fde1fc93f6a7f7190c98e53f78c864c441fd93f6a7f319c4715532da65a357a9fbc18d26394fd611d91d6a7df08dc70e53eb8d6202c29f4d3e104ee38729f2c6430b823a749e2d21d07e23a429e1d2d91b0a06b494a537581a2034c6d785c11b814d9e32183f727814cee99d8283050a380a99dce17050239da98ed21d1d214bce11a82a6a4df19c470e42d385a60b348eb468d8b1e2ea2198c3010b1e125c5d442cf8d1a0b3c4d2817b018202ec02b8d531aba35cc0418331278649bc6af8233036a356c10292f31af20a0c98e929501a2032c9e28d62a63b15546bb52f3859e26946a9868d1ae602ec06180c124de357c1198d5d036a356c10293c30662020c0bd80570b76154499d929505024bca94ad29503dd49be167868d1ae64f0c6ae8331134a354c041817b0186030402b827b263a35e42dd855124de07bc378877f0d7202c499dc0d101a6358c2e08d6ea63b0b3c3468d73018219c4979cd69254e355a937c20d1aed1a36167818d1aad0cc606080bb034e06b41198d5e859f17ec2f7931d059e0cc418782ef05a21a34979926ea623190c1fc93cea5e74f9c0ad8b02a4df0a044d280c10176366c9b386f10dd21dfc3e186b90d461c143388d9f24de361c06882a8a4df26940bd80570b8236546ce80d307e60e84058800100d11a361068dcb031a4dd49f54331a63a0cc49e489a50662363406082d527de0b3c34649e78b1e3872346c643243a39ac24b89c88663030416a93ef263a26949538d7d27ca49ba167c9a501824fa416a82cf1b1a4a9c6be42d5831a064c6db42cfa7d24c7406082cf041a39d49538dca859f03049f493ef263a030c05d86430bf617bc93782ef25e60b3c13a827b05064ef470e8e7704664ec40148d0b0b820f3c7368e6b07ae125c4f342cfa5e60b54167931101e6015c34681ef0de21dfc99d8e6b07ee0cc299dc64324391a3606180c10aa216ec73b85551ce90cc6652808302f6015c35c868d0162034499d8331002a1cd41a083430f5f1f2c3d785e2a5e74c44079817b00ae4bcc9f9d3f103d94bce06180c10176190c13a827b050638e470e8e7704664ec40148d0b0b820f3c7368e6b07ae2682937c0f3263a030402b8643254e0c9c165926f1b7a125c979827504f60a0c6d78dab1b9e4ec467b85c11b820f5c4f352f380ae03cc0bd92f327e31bc43bf86c5025d49be0bd80c3018202ec32183cf005208cc0978dab0d8609ec937928ca7df39cc9538dc6a7d34c744d285fb0bde0c3c16882ef26ea366c9f493eb27db0c544cd53eb841a3aaa9f4c2d105020634079817b00ae04bc36187a50dde4bcc9f2c20d1b95366e6cd818d1af94c764d280c10c8617ec2f78d831b4e4a9c0c682ef1c0638449f2931d27a30c5c9e853e59b4e063470880c1254e380c2fd85ef05de26946c180c30176190c9f28df9046600a41e78e09092e4f9e3218b1d063e2dc29f2cda7031a384406092a71c0626946c1864306022dc498ec49726394f8e0018128a7bf08249eac20d1c914f1e02b8205006601929d2c30106454d8e98587088d031a0434d533b816a02ec016802f013a342a988c0c10176069c0d69362a57b0e7c73852839c624e9c6fb49a5934a030c06093ab27be4af49419310a57b190c042808725794c469d581891b56062499d9311274a4f1c0c7817b018202ec02b864302d2009407681270d861e9435b80b104fa09fc0fd85671ced4c460c4805d2622032c9ea8daea7c309f41398e38a7ab054c4b2818901a6370467b92ef27aa36f29efc1890322371a9eec0c301820fe46968eaca7b7163c74853a5a74a26964d281891b4d4f6602b80350736019a941c3fb1a5a4a0a9ebc2851c614f562c785c11b9d) (q (ReplayFast.packedGroup 6 0x10042078ea29ab705643218d5b0797023c20383caa717477c6d54d5b82b2190c9c58d5b07ea0fe4979ce8b23be36f26add38b050a05fc041805701621ad43d986c11ab64eac707cd5f01e604a409b8e289ab74e2c6d9942902fe0a14041805701621ad43d986c11ab6357602b8d5d01e604a409b8e0e9ab70234142805701621ad43d986c10d621f0c382830f1c8608246ad92f30461356e35a87b30dda1ac43e1869b00ae00a40d381b503de07b42a882d124c6356c1c794089c87015c9de8e431ac604dc0965429811a05641678287284f1944321864d081613bc06380e901ca14626d9c285010605fc6d9538b82b2503418785fb0bde38c474c808d2716385ca1383bb05de35e4168815b1625509e718808d2716385c187933b02fe020c2ac8d78a5071ad43d986ed1c6202349c58e17061e4cec02b9283040a06a40f682d11af15036207940d28470a5c696540d859e103c0bf8805280232a46fc8e291c32357c09b820928070b44932540184ee0a046fe53b1881e05fc0418ca91b6737e42ac8d5e99531934327829327ba1742402c643081e13bc0bf80830ca2193414e828d0b82146407280c7011a388c6fc8db31abe0a041f8855981e60b4496f41598c8648740ac423b87fa0f2a0acc23b100a3ab41678e9102b2032406880cb01a6371c7228d1b1d3a4abc0448e7302ba38ac2c783010ab22eee144855b87fe031a2accead1c2215642aa8eaa8ab317dc2f7856b1775057614393b082b308ec4028ead1d220fe40ac8e73059a38ac2c7815d280638420aec23b100a3ab41668e2b0106054c1da8e4504121a240ae89be876b0b3c95642cd859e087a0acc23b100a3ab41fc808300ae05fc14280b10d661f1436886f70e9205649d594011c55056611d88051d5a0fe4041817f00ae0a1405886b30f8a1bdc70881591c56163c18081ad044d05664028e1104763ab41fc808302fe015c14280b1092212640ac8e450412023414280b10d6a1ecc3768ca9261208d411881a7036a4a540f68def0ab61564166824323ad056604686b30f8a1a0c35887c30d4e20140418057050e4ec411782331a3608d40d3802f25b60ed40ac5409806601a29fad2691c014f3e165832ea70b023c1fe80e9018d39de0f38e76900b190c90e8804a6bf193432785cca5b700bc04c4805892e08ec9e9818101063a6496d935f1c464e14735829505164dd44025385892e08ec740535f84764b6c24b8e9905224d7a9bac0d1279e36f29afc6711cd54b6e11d8497059e5034740c6711d3120167048e3d04121a22374c2890b99123e326864f0b8d08ee321938504750b4e98586f88477123c0ad808300ae3a4411d82d304e20a3414b8299052639147088e731c5603440d6820902fe1ba41dd935e8dd3015c05892950d6215443e191e50d363a049aa8eaa85a708ec201848f1d22056c04182cf0b8239149ee8eab1c564b6c139821501a216ec2a880571a5a38440d692f1252a1bb41dd87b30df2089a11dc48f1d22124424c8ca902b6020c02b8e9d01a60fc43748271051a0a5c14c82931c8a38447398e2b041206b40bf80b10d661ad43e287b30dee1bb49848227251a08ec2c882d28dd3123c7488e9d07e20b3c20686e91c5620140bf832b1ce520162dd8551091e3a441f880d30106015c6968e111d5609ec0d686f5841a4a52374c48f1d3a034c04182cf00ae02349c5822f0466384411a81b5018e37bc15682051c8a09d40ab93088aa70b3c195415982b2005224ac057271608cc70881b505024dd46f7448f900a0a64a099409100a031405e848f092a125c0ad80830c860f2c2a9455781a2032c681455385260a5c146827100ae329c7118e3d1c1203440d682090b723a548f28e79006a0e6c034869b0f861ba437a92f103da08842ab8553059a4fd2a04c8050532504c4028297051a09c406280bd091e125424b818102b6020c32194090796508a4d2c9a5016150963e187510835508e02b8ca71d1638f470480d307e606b410480b1252a1ac435986b50f861f143d987050dee1bb4153822703da168429182d2a81320141499408900b190c2069313100a125c167940d865639aa9ffc64d0c9e17429e7d2af1c79201624b815b059e4f3c20185c127ba502498a82cf080617049ee93ff018e38f4329864f1009502624b9330a79f190c9c293cf04fa125c0c0808300ae506c74580d307e602c435a87b30dda10342dd85511a5a382416881ad03e520160448d1104d608e440253ff81ce36f29eec6530c9e02341178233018e06d49ff53cf892e060404193cf27ba4cc29e7ce23011a4e2c11981a7036a4f3a9ffc0dd04dd4f760468293046600a43218409079d4f3e02b8e8b1c12379c20680d307e60a0410285bb0aa24a529c2c08f08120f2a9bac0b1040a00cc4d2c6b5261601a2167c9a5279e034406580d3059e361c6798d9525de1704a0442cf859e4b5e0c6927e9b6738642e08e24859f0b3c6d993cf019633dc0698dc125de36f416793ab1b564dd46e7858f0c8636dc96b830117520ed45ca52d7a79e032c67b80d31b824bbc6de82cf275636ac9ba8dcf0b1e03446d780a7134a4b646db83011aae03cc9c28da30366096c96b538580ae00cc0d59385044d4dd69ba93cf859e030c0608643279e48746969408a79f269416793ab25b205ec06180c100ae4f3ca06818b031a) (ReplayFast.packedGroup 6 0x1c24a8c9f07de0fd41f8943d2501327e24a80070106015c205943d267650fa402c7c50e9112560038159059e12541fa83f10d124a0224ac17f000e10440ac8083059e015c32886430c9a12542778689267602c435986b50f8a1ecc36886f70e921b0464f8d5d243a1564a1085191b6603943f1c08d050e031a344c643051a4874a1388050602215224ac40b000f056404180570c86125400880071ce6380c0c0921d1cd61a2499d8e7701621ac435987c30f8a1a6c3a48ea5257a3712344c2cf051a16ec98785511cea38741d0827b1be5004632183f32789001e24a8d1f2676154c321921d010605fc02b80b10d661f143a48159000e0e7c008868927c63aa2008c08302fe015c05886b30f8a1b440ac801102be0c043f19282800f190c90e86b30f8a1d2436886b10f861a6c0bf81590106015c00393cb0602057c001806702624f349f1c3c528394f3616792691b9d4f2e321921d0d131acc3e2874902b2020c3449282800f1acc3e286d10d621f0c34d817f02b2020c1678057000e0044033806902be04c41028301279649a6072819a9c2b0a1c9874d1f82b20b3c321828d0b7648742a8930f24d2347c70a8df907420c041c38b809a3f05fc0ac8083059e015c321828101621acc3e287491be60e8474a8e2f077e0f5c1808d1f10aa036c0634df380ae02c435887c30ea2106c974820d040a3a546f983d71a52347a974c05701621ac43e1869b00d2001494a526982fe020c02b800724d238541d08df925d209f4058530f811a08bc979c2ad018d4ba616780570d621f0c34d875100ce107c09884f11b4e03940ce5269802605fc0418057050202c494a86b3041a08143e28e951be61b4437b93fd279912560ac808300ae190c05f80c507de12547398ca5030248742068e6b267639dc05886b10d661f0c3e286a70da21bdc3a48ea5000e004400983410686057c9348e1d0606163c11183c30cd6169c1e991d6a4d305741178d0b046a0f5c04c4ea5878a0efc70e83d702ba342a6e2c057000e4f2403446898ce23a4471583bf02ba0f5c68d449580ae10341f7808302fe4cec05886890aa612541cf87e38ce23a92344c6b30f8a1bdc368817f01064a0494193fd0d11154e70886711c2d12562a984948d131acc3e2874907de02e405f815901064a041df83d107ae3a1c691804f01391256321921d0d661f143a48159092a4a0c1808383170112560bf83ef018a02fc0ac80830ce2125474883c51c55154e35987c50da21ac43e1869b02fe02e40ac8083059e015c003801100ce01a40af8131040a0c040cd93ca835f342c0ae8e1c82b30b3c0ac81af0aa60344069943b255a50a22a9c2cf0aa61c7ca174553a5e6190c0ac815300ba51142d79443288e50ac3f191df261e4ba46e292692622020c02b80b10d621ad43e187b30d361b042a9829128520824344806527c6357a3f1c0830c86382c71f8d6f041248740be8e8b07f21a243f18e24a88f0ed4a21d4450b5e06bc321944326b348749ac5445835e50bc73b94418532154aa17c159035e50ec979d42f035e4bcca118e7707ea51141948e3904f25102a22d42f02b2190c16784ef25e61044328864d051251149578518a88b06bca1792f3284639dc1fa93d728814bce20882cf035e193432792f31cee0fd4a2192ad0b99510e99d9441835e020c02b943f9ad239c4079817d026e4a8a979c159035e50bc979943d8822190c16784ef0ca21934146921d284e16ec28c8089070e4abc6858e751cd60f5c1d08886a877190c73691df1b6d50e60a9930ea86f190c8ef92af1cd950d632183cf811e0f3aa19c751083d50be2058158a85709e41418dfc835f056416786430bf617bc18781af0192034406580d328525024180942b0112102ca169315285e477c6de8da7083a0bbc6ab8dcf28630b442c78b12a85f0c3c2fd85ef1d1635bc70582ef05a21074589858f1d4550b614480c6a857190c68a91df19ed50a63218daf23be38faa04c64327be477c6d5815d19ed4f7e68a815d1c494efe718815d1a454bce326864f1d4310442e84e8d9d46356e8ef8dce835f190c0ac83cb1ab60c040bf81590106015c32181af07de3a846b68e8d01e604dc09486c30f4a1bec9df94231d320fd497953bf9ada09f418782cf0bf617bc70482ef035a0b44113883524ca16cc1048e99083a38f2750cd5b035e0c041d8c3b107762e525c9c2ef26c110761469426835f356c13e817f0106015c05886b30d6a1f143d986d10dee1d24360841d035e35b40798129026e3a3220ecd5b04fa020c0bf805701621ad43d986c102b2102c64f8b931aba10742ac8d6c97270a5c2dd8b93277d327e02b8d7901e604a409b8ea897270a24696441d8c860564167840b09de13c46ad827d010605fc02b80b10d6a1ecc37686c10d661f1437b86b10f861d4418085e70bde19346ae81ad044e0ee42ac8d79193e328c20e8d6f084a18ec5c98b7d16da2e5c18b8573251a08247244ca380ae15449ef9294993f0a3464f455982fe020c2ac4c9f8816015c05886b10f861d4418782cf0bf617bc64f86f5284e0bbc6bc82d110691bd602b85bb0b82154437a8ea0993f190c167840b09de13c420e41b18172031415741af860209f40bf8083093212449fe858f0782089c43182250b4e06ac0d881af046a19b404b91d7193e328c02680a0a77b)))) (q (q (ReplayFast.packedGroup 6 0x26dc50185b10436163c90c42cd800e0a942c8832902aa079c68383c302b2020c0a982cf00ae190c1668b57250637e41048a030b624cc496a80b10d0a4c225abc2cf054a031419542cd859a38922c8d44105490d0e14c832a854b341c1e1800702b2020c02b864316ae0a949d593e901621acc3e286d10dee1d241a18d2d1a3e39b473b921d1cd616442c783c50026088c11a82391a16037404f4d1f9a3e4fa45ab80830c860c0442a815f26be003c07880f3044208d411c8237262a50846d9423b811e08ea6d9cd511a4637dc0288dd29a5b0a949d583c31c3a2d5c683800727d205646968d5da7a24f9a696d3ab01060b2c9964343854a001c9ff840328450a961e18b571a0e056404180570c860d0c99d80b10d621acc35a87c30f8a1ecc38286d10e921bb41528d2d1cda380c73b921d041239ac97883c50aa20cf48f28e689a5b05641e182171a3e4cec321830117524c5469693211c2d34b61e18b570106056402b820925e23a1ca0842a587862d5c041805706864cec05886b10f861a6c68382a51cda380c70e82091c5202342a88d2c854b0f0c5ab808300ae0d0c99d80b10d6a1ecc3608d5d07862d5c041805706864cec05886b10f861c14683800702b208249af8db3011a0a942a88e431d0f190c2d88ba9062a0aa2721cd070412020c02b80b10d621f0c34d8e8d23ca01a474383991d5136ce1a18db31c610a9604680b10d621f0c3828553252a0b2c0d393d1046208d41524dd381ba026a696d2951947069c118823526110d0e1e18b571a0e001c041805706864f8405886b10f861a6c6968dd31c0608240d68ca31c53479473493551ce9374e041805701621acc3e286f70da2341c0ac8643060221540af800f044208d411c82371ba6015c05886b50f661bb435887c30e0a08249ae4d2d87862d5c0418057000e0d0c9f080b10d6a1ecc37686b10f861c1468381591c1639b4104928d05964f441544343881a001c1678343195238721a1c3c316ae1034683800704ee34b41a18e2f074638a25abc17f28762d5a6e9ccfd260a374a683c3c3000e056416786431c7e390c9408e4b065237f4683928b87fe4a0c70c858f27aa280a941c29127b94a06a208e43800e056404180571c7205fc9408e4b050a02c435986b50f8a1ecc36886f70e921b046838e432756507c70c4e439c7205fc7218dfca503001c1e18e3f0806508c0038e3902fe020c02b94011bfa02c435a87b30d82390a937c30105a22c2a683c6431a0d3a9610493f49d1b00b4002802f1d1a348c11a80a09d1b020c02b80b10d6a1ecc376815904124a2c0f682cb27a134b61678ca887a738e472586711c890f0e208800727fd0d0e041805701621ad43d986ed0d661f1436886b10f861c1434d81591bf238741048069000600140af81ed06220aa20aad33b2856079a003c159059e190c00393ab051205541f783c327ee34b41a18e7707f2383c07480c70b6622f21a1d3d302b20b3c32183d30685383e98a8e8a87870fbc1fa83f128464a020aac155078605fca1c92af286e2d5a1e1c155000e0a249d58159059e190c1e192af1c1e34b40f38dab1b8203a49c280c7117a163c6de4e0f87fe37021e1c155000e0a249d5815901060b3c02b8d1f1a5a4f5c05886b50f661b0433583c306063712335ce6d1cee03a49c2866b018d0c0e32183029b8b49bc7184d1f8816103465284950ce20d0a652c40d07fe3a8a346c3ff1c490c0e18088550ce2031c0748ea282ab001c1448159059e190c68f830328720394063815510a90c0e1818007059e0a2419543039a3e001c144815901060b3c02b864327ae02c435a87b30d820c0ca1183c31cee39cc90e94270cd7164473543c385124eac0ac82cf0c860d0c1e183d386022154a1343c380ae383a1a1c6431c563ab490e83010d1a3a42181c08300ae347c003828927ae02c435987c50e924eac0ac864307860d0c6528e1d1cee48741818e6a8787347ca1180068687347c0038289275605640a982cf0c860d0c07280c710aa19c49da43438ce2373a1a0c3d711250c0e2c78ea517520f0c1a08343060619ac1e983d523ad347e2068c9f8822123a5abc17f030239ca003c2cf255a001a4f3c00500c9154e97180b081ef09ec94640078c86001c07b8e6d0aa617049ac4553800e03dc2a98689a87639ca2a9c00701ee39b40748ca51c06056404182cf00ae190c0c085530b824cec73b80b10d661f1437b8749243a39ac2c880c7050e38740d6858f078a2ea411183c306820d0c181866b0b4e131c8eb45918c8602344f388bc8aa7001c07b849587fe39b207bc00702b20b3c32185fb0bde03dc24a8689243a0bbca0b8553263e0b442d98b568aa7190c74644958c8612549e98ead07f24c7224ac643243a170474e83f71d1503de0bf815901060b3c02b80f70d124cec05886b50f661b046ae80f7000e0b3c0ac86892676190c2ac8d6f23be355a07bc17f000e020c07b84950aa605fc041800701ee125499d81590c8648742c88c9f06024f6c5d44c9f859e1bd63388e9d1c5603a43f1459182fe020c02b80b10d661f143a486f70da205643218ea325064a040748301035a4ff41df88550442025c11a809f1a451256167828d0b824c3c7058e25050206b437a40f7800e10341ff8e9d0ce23a8a07ac15f077e162c2c8866f098e03dc07a91d6800f) (q (ReplayFast.packedGroup 6 0x15442e0808302f637bc1a08d1b01264f947088e9d1d56081c02c8281019e154a35ac5fb0bde0bbc016927f031a1ad2421c04301391d261c380788d6b36ac18086b50deb190c5898b0b07722c1a35acda70aaf0b446ab402d8aae00b404682870c9a193c2e3868d81d2156a336c2ff0cda475a344c0e90d0b1004063466b800e33a42c8c67119c1155e016840d1c290d06321941b1ade33c41eb8b8d063e2cea152d2fb013100b601682a50b223632152c17f02cf05f46b4402da5b2001c0b383c3068200b46688e51054a36da20ec04500864c92152c0e1028e066a016c5fb0bde0bbc1528301005a38246b68e9900b606b407982d1162616c41e9d3f103e500b62fd85ef05de0a94180841d01c200b42ab830105a20f4c9b043bd9aba024e24b941b05a23842016c3010c8620cc41a8b0b16260eec1e9858f077a03cc70b81ad0ab204bc36187a50d161bec00a8221005a024c11a809b1a45155e70b84958b1e4d8220ec007198232cca188ce88683059c1e182a50c8638747118df91abe38c41fc93f90ab24e2c0038cc51c4a033c68080430112038404e41678bf617bc1778007051a17041a081671b1a364465a8d831aa6365407082d1081a031c24a841c86830a342fd85ef05de155c20685bb0682509c04483870cd639aca1d8e751a1639c41eb839d110d19ae1808835062e212a1a0c5c1051a17ec2f782ef0c8619ac07080c701121a1473594131cda0d0468546858c860c0441a885510c62144a0d83b905a23822335c5fb0bde0bbc0038643198232cc66891eb24dd155e14685fb0bde0bbc0038643198a38747118df91abe0384168840d018e21144218495877221021e1d34502cd0b3e7408e9081eb1d2437b86d1092e001c6608cd1193a06b418093fd01ea089a166c00719710a96152827d04f6380a152c3c31c39079e72b84971cbd0046110800f035a057c70484971c21001e321921d059a001c167821f000e0b3c1a181e6800f001c00882cd1b190046321921d054a1254152933b00220b340038d9f03ce361c6c88d83010e0fe42ab85918306354a2abc20901a20234003805701621ad43d986ed1aa60b4465181ec892b4eac16681e687a712546bc42a5881a508c00882cf25220a921dac973062a25c2152d401000e361c6c180d10412354c6cc818305a204dc932416b87722762008c00712ca190c008816b1cee0a942c793c0854b05ac15282871c3905ae321921d002205ac1679291059e38540f342cd859e4a420f3c007280d05ae00389650c860ed40b593ab194a1a342c7921d07fe3a2a0b5c007076a155c0f380c5017e00441678643267616440b5802501da03e4119921d059a0ffc1e9459187fe36522abc0c5017e001c4b282cf0c8610049de84071b2a3a2c0b5858f004a08cc71243b58022327a166c3ef000e259402b82cd010a02c435a87b30d82155c2c78e091ada0ed46a1455780ae35e46a883b51c2d0b361f780c5017e015c02e82cd1bf2357c04382d101624b9499544958b1e357a1dac2d12651004600382cf076a1034a1180111a3d1076321808b0112023c67983411b210f0e1408df88023001c1678011076b4a446c640118b82001c16783c3081a508c14685c107a610342dd8551076a09f410b800712ca015c321921d0022022c6c18d911b3a0fc41dc820d10a20c849e140118c8617041e9840d243a0a342dd8551076a09f404282cf00ae107406381e70022039405886b10f861d4424a8e091d2a0e846f944958b820f4c00389650772106c1d08dca87a7001c16780d307874a446ca43b58b82001c16783b527564a446c242a5800e0b3c3218d8d1c3a022c15243b5876a0a3400382cf0c8610342dd921d0aa24c3c9988e251b0a37e4717808707e2022c14083a1284e079c6f943b58196034c9ef42cd800e0b3c3218d911c460a96962816a83cf060c0c38d72835f02c4a1286b082b3388c9d38de6800f0b3c3218159000e034406981af054a155c6d78e3f25de4dd416681e706524a2c6fe42cd85324a9a152c3b5035f001c06980d1054a0f0c0ac8007054a06bc06982cf07a60a2424a866a835f06bc18082cf02b2001c06880cb01a60a9416680c907a6190c42a8bba87a706bc0ac800701a2032c06982a5059a190c6968d0b1cee380c9778e6b0b1e4f2450141af800e034406982a5035e0f0ea1483d2835f001c06581af000e032c0699409054a4efc16786f502b2001c06880cb01a60a941ff82cd8c8638fc7368ea327be0c043388ba91d3a163c74584071c1d0a9600380d301a203240ac82cf0c860b3420185c1054a155c71c80890602031c14b8dfd136e001c06893d4859b001c06980cb01a203241678e3f1a2a0a340448155881a031a003c159059e001c0aa83ef015e0b341e181e7065216445ab931f2506503c104868487875104166c15502b2190c16683c327a62d5c3448301175216cc654468982aa0f0c3219358878705541f7942302aa0f0c69693670d11356e11c8a389a5b056468fc5fb0bde341e1778d5c859b055432182cd27a62d5c68383f927f6477c9884d078c8632a66ad8eac96af05541e186431d460fe490e8e8a8b23359c72542cd82aa001c16782cd1c3a4cc41d783f7281a38aa166c3ef19510a9671f8e1905264f720aac00702b2341c152859103ce0ca40aa82cd1d4a1a1602b805d0c86) (ReplayFast.packedGroup 6 0x334437a8de1040608c471c8de10ca6190c3278e1d04ce08dc4bd42d5802236da07ac2930b75024e02380788023024c016864d0c9e190c07a92dd00210b3e18084948023024c16780f50126001c16a80110ce2338472f823181be02340a386f5046201d212ac0d903350046016809301ea095416a8643053612447088e2b06820c042c7874900222ea2248c0930ce20b5214dc0070b2109567228255092e0a6c35a42d58bf617bc75684971a0d0a6e04680071992037c0a386f5053608c600d804326a208c214dc00700ea332212ac007199237f470c8a57068103d66de80f5018202ec01680930bf617bc1778557045e0a6c12a8da7194236bc6e78d571b460b4410193ed1aba124424c855326d103d66de864d005a024ca00817f0106001c328864301ea36bc35c82d51b4e32e46e7804301ae163427782210a31163602d9311011a0314200822f1b8208d412a80d51b46080c98445538b1a16143368b0285ab50046d38dcf262233dc06685591aad0a6e04686530c9e4ad411740f58c9a00b4049864f05361ae416680f50112035c06384010b9903d66d3802d280219aa049c09325ae03d2049c64f0ca600b4049808d052608bc11981b504de03d406c815481eb1934016864f012602341498233003603d405a82d5059903d63278653011a0a4c1178233036a09bc16680d702a9024e04985ef0bf203d41d8c18d08d903d604980b5005a193432780f5059a010c16ac5d104430ea403c40f5805a024c06180c10b761544a0080831b560c046d78da700b606b407a92f103e6082c1688d7681eb06b437687b30df20b541104093805a50040bf8083000e024c66b8e091c46016c0d683011b7a03d402187791cad0a8606a83f3016103d67118e3d000e335c32986430c9e09ac6888239019a28e411086f70f8a1acc05884dd1d22477c7458a3708260f7451a83a71cf1024e016864301260a848ef855314ae1d2407a8043110e004652b830101ce190c8ef940102fe020c24b8e1100b600443e286b30dd60ec405886d105460c5c94646d186022592008c0830da21bdc1de801081eb0c0432191df005a50040bf8083000e33048f58ce100b60fdc07a87c50d661bac0588d5d16e20b2c151928c8e930c04016940102fe020c32986430c9e09ac5ab87490472033451c88031476125c1dd8e11016206b49dd4b57800e190c8f58d5b1959295e18080e70c86477c00386530c9e332472284970d6a215437a82671bb628e411e92cb1a05154e32191df280205fc0038cc51c3237e4715805b07ee125c35a8553133b010c3bc4553800e33140a3864323be38ac07380831a02033405886b70f4a1df40ce84f109c10a866d3802d01265004041805b0cd603746d58301035a26741668d1f14ae154c4b282a10546088437c87b30dda0c5c0f64a578bf617bc1dd8b92933b00b46d7496596f20ee45b64553835a0c0402d817f0106154a335c05b02fe020c329864f04d636ac18081ad1b5e19ac67b8239019a28ec11083bb2561211635b80b08d734b2468f466b8c8628e416ac23919ed024e01682d5012637e4180866b0d72010c3bc8e008d7337f46fc8e0b0ca6193c1358cfd07ae08e451b466b9b4e024e01682d5280205fc041805b01260d0442280430cd60c040d6899d046a259411087790dfa1dfc35c8e5b13b30fc498d499d81be4be24b2c7791c6919aea008e191c4a035433548458c865004329864f04d6211418089651c7e345411c8a3b14720ee451b496587e2259468180d50ab233c24b2c3f10602033c1eb8559146e08e46b14845a80238646808e25019a19ae1f893b08683016ca00817f068219ac18081ad12ca3a741f8884492cb0d040218497110f1de435a484581be020c72280d50aa7154c058466b808638ac24b86b5028e4cca1a0c6530c86193c135834106021d243358e3f1d3a08e424b8a388e93194c327826b0c86340c68d8497147233ec35a86f5808e1de235ac5fb0bde0b9c6ae466b8c860f5c51b8b8d0472125c72243418ca6193c13586430bf617bc70c8d011c56389424b83d714ae2e3467d831f008e1de41738b3a812700b416a94010126035c02d817f010636ac18081ad0682154e35987c50dee08841dec23525f10d066e083f1016203546d740938c9a00b432886430126194c327826b0c8636ac1808dc7092e2e3451c809719ed0b56a00817f0106001c6608cdb198a332402d80d507e20c040d680b10d661f1437b8221046a08e411b8cad197a022402682cd01b2026a049c40f0a3213ba016c5ef0bf200b40498d9b09a211b2049c093005a17ec2f782ef05aa001c66881951ca205660a382f2812717ec2f78093068238241778d6d05a20ef40ac8e94877b3a642fb85ef06022c4c2d8856b16210d06049802d018202ec2fb85ef077a063435a823300520d042a982cc8aaf17ec2f782ef1b560c0424a8dce877b17ec2f782ef012600b406080bb0bee0ef41198029091e19ac2a9c56b23b90ef6a0a8301077a190c5898b0b0b1e50621a0c48f012700b40bd80c3018217ec2f785bb0aa2024c7048e9505de35b4168834102b3056410383d3a7da26721a0c2d101e60a0402d81ad07a5024e01680c3018216ec05a80bb000e17ec2f782ef0d6a4e9c0ae823300363574049818d0682155c3a48cc0868335740ad86f48127125c06080c30b76))) (q (ReplayFast.packedGroup 6 0x22405045498c2215221e4c08f07910f3604783cc84670234119422d811a08b2117c08d045d08ae046822a88c3184c23044ab8c8612aa256c643095912be32184ae8953190c254409d8112027204dc0890135027e044809e8a8f18442a3454f8c22153a2a5c6110a951536308854c88cf184c23344638c26118a22fc61308bd119630984648c7f183c31f463d8c1e18f20b2c08b02c9058e045816282d3022c0b444b18c8612c20aec3af02b92766003929e8c47188c929497b808e47c24b2c00719ad221e0038cc89087001c6604803800e33923a4c16d1fbd1cbe761816d1d651c2e0b68fda8e0f034494e4705a70e2aa237dcf6702da3f320acc239046e3db2094c12902b2445c8aa9077226e1bdc85d43bd81ae0ef237bc6fb1f2a1bdc87380470d9d1bde13a8083035a08e411186f70f8a1c1c0668203054d1bee02186cf8ef24592358c235269505660ac9067220644ac815808302fe0c04079805b050206b416886b082b309dc35986fb02b2418c813817f01e60b4436090d92146011c36746c180b606a410193f282b31b04818815920351b063769057035a021413b8301044e1be43d986c10d0204c437ec2f321611bb616881ad010a016c13b86b51eba08e411186f90f661bb494682030d6f1adc023905a8d6b0b440c181ad010a016c13b83010d691bee82f86f19eee05b484e8fdb0dab037c368c045028201d2359c4950d66010c85186cf8ef244ca359c6b30d791b0e02180d7258d1af682b86b980861ade3bc906c8d6706b404282770602089c37c87b30d82010c06b92c70d0240c44ce901a8d0305fc02d82d12739125624a905e8cd7016495044958086035c963902501e601640bf90fb0602035c13b92a10cd504a624a8129222e455483b91371e2640dc340869f826e4652340c0f302fa06b4041827500b619b47fb90bb01b24a1411a937a8cdb03cc0be849981a2016c340929c8543020c24c4129892a0a8488190fb1df2417c812830102fe03cc84e805704ee036433586f90f661b04094466b810a02241138225035608d494c90d28bf318ec0bf80d100ae0c040428277273a1af436186c10f861e943d9869b0bf21bec3968225053e4e922fcc057010a4bb43bf86fd13ce089a2c8c4dd25bd0a8624a805b050216441e182d1202640ac7669027010605fc1048301035a089c37c86f70f661f1434f86ed0d6607bc2a882a12086406c06880d9031a066c0988143253a3ed2150c0d1054240fc8f2903d006a01a41cd90448bcf012c08d45918502016c2c88ed320ce418c80980d1041202140d68183251a499482b86ed02661ecc7e086f9269608d411145918502016c041817f0b220c040d682270df21ecc36086ed251a10742f3902b273a04c417945e782fe016c335459182fe0a042c8912a892b17e42f38495220643ec77c905f204a3ddc13b8085060205fc0798239044a1be43d986c100ae04a6094863b826e447a24ac2d1092a404a2f3c5f90bce17e4041817f0c76440c87d8ef9204a3ddc13b830100ae03cc11c866d044918ee0bf808300b60a0431d912b20560c040d686b581e61ac6113866d8e161be231dc28100b605fc041863b060206b411386f90f661b04376928d0cd7082476680f3025d18ee140817f0b23409c77f82090b2117e688b915520ee44dc7898f9504ea020c0d6820901a208e497582228bcf417c76990671eba418c02d82810412020411c93008933057c24c82268b2303442c6d2650aaf04dc8a1455389de11042574499a6921b5224ac08305020b448158ecd204e3d4c10480d1060206b411c92eb044d12463bf872e883b45441048f0c8787442c168903082bb00449cc8011064e17bc2fd815d05d50d06044884285ab011c910415d80224abc145832b017602d40ae801105160cac05a80bb05aa210c008828b065602d415792af06810b5600892af059905760ae934f00360b3416a8074876b1f0c36743418ca6193c136804724420b560a29324859f00549c186f08537009c1be41e7800e3332008c01102cf17bc2fc9291032211b2008c0112756059c01683c282cf059c728816705aa001c66880df028e01d40228043274234f20b3c16705aa0a6c16785fb0bde0ba46ae934303cd0b3e2f385ef0c9a051c31d82fc8537059c16a8011005a001c321864d0c9e33a496e829a82cf0b5400893ab0ca617ec2f7864f01ca059c1a0841d076a1244136804300ea051c1748e65059e395a248c0e5091f0a24157441d86020a240038cd719d20a6c2c7818d10c6509a1dac6f50bf617bc17487208683004416a93ab000e33141a08045008634d40b68d008683001c9d58cc501ca01d40a38e1a85ab0b3416a80e3083a0882181c1b303c50b569ff816705aa004414482cd091e100407083a900f2005ca1384e908590b5616a8db6816302c435b87a50efa138216acdbd0022059c2478dc708220a2424b819505aa0ffc18142d5a7563712118d2b1044d059e008802d881a508a008c167002200b46c68d831b16361c0038cb50ca6193c37a82311b0236141338203046e0ed20b3cd7d002300b4321864d0c9e004473582d502ce4b741a041679c0638e40038cd1068250ec0b38de10dea39420b3c40f0106059c10181a901aa0fc413a805b13b24a5435885510f8616ec382829327de0a9a1a0ce031ce6125c7288e39000e) (q (ReplayFast.packedGroup 6 0x1ad437c4d1184d204a4685c0d9031633a6098819a99a333440f64ca384461be499781ed05960bcc7864269825209a40668ca31ece3acc0668a571f19328e13480d5014a03243858d0b1dbe43146518ce92129328e0d68273046e088c37c90b125ce2eec0a28fcd1946406a685c0c90e1604a467e8d11009a342c68ac2350135342e094870b19fa02940d6827304461be49738f0d031609546858ec29a23062c0d68d111d8609547864d1184e63bac11b82230df24b9c0528d0b81e24c8c7664cfd81920d02651c0f1264509a638581ad04e6328c1348f671dbe08e411186f9265e07b416586fb19fa1bf2134c1ad04e609a4759823904461be49738ecd1a0f05f4681c0f3264509a636a8ce50dea09a2680c4250ba109a67c68239035a09cc1344cfb85320552672c1ad02b23322134c2230df24b9c672426584d219941324ca38252328c67d8edf177633f60a290b099f7062c06c819b0282050c7864ca38e1606b46518edf077a3322674c3a90125328e3858ce901b233dc11a823719463baa67bc1ad199309cc6644ce9877a33a2679d2090a7d33c607b9293193933a638581ad04e6088c37c92e7133a33967f5903119c303c40be93228e171c2c84e4cdb868a0dea66bc04b0141334616582f2996b06ac01982d384460b4c0324ca58cd6088a385cca51eee334465a86d50e1533467bb870b22163ddc66890d3019a050c37a90251df200bc17982cb0c7632f2668c0cd0472333613981ab19934bac1114cc58c96330639d8334996b32d477c434b86960d243014cbd80ca32e64c18c9c994b125477c8ca5196b08548914ca5994a442a659c2990659329624a8ef901a204a40c58ca51fb609560a18254994b32948124cad81b232a60c5819a994b00c4078817d02661bde032858d8d364b3c9914495933a442a176c6e70df104a6094849505da1634833912b1f0a42a48aa81ad02da3f9413e83010596089c37c932f03da1b5420e8f070286081486f93a30d67189c4f382ee8bcf011403a458d8b1a428c24a8129059606b413a82ed0bce1be499781ed0416163486445e78446179c11c8f5c8b1b04a424a86b320c60bb42c68f7c8d83039c216458da26e05fc16582e5204e03cc3608eff04120b2c066827502fe03cc360858d1dfd1bb6377920f025d1b0613a86f50d824362359c495035a09d4176812905960b9435990771eba404c11c86ed04463b4c37c82090d6b4cbc07b46b3835a09d42f386f925ce4cbc0f682090d661bdc78946b38412080c0bf86b30bf23b32359c6f50d6a407a2f3c22704460c0411c8f9485db125409482ed05964554833817f22560c0413e81ad044e1be497385f920550bb6176849502521acc8318eff01a2082413a913702fe0b2c8139265026204cc7ef85e7057e1bae31682ee8d67125417681290d6642ec37582091dbd1bae0d68275059603dc37592ff044e0c0482b46b3835a09d416586b31e26082407b86eb043a4bfc3518223046a4d2c7fb870702724652359c2cb0d65328e026809a8d6706b413a86b304123b4c766830102fe03cc650c2270faf1be43e9d2e7025d1ace0d6827501ee1bac10e92ff044e088c18082351da6404c9a580d103064bb40998fc085db0bb4854849502520b2c3599037226e41dc3e9820b23311f4e07b86ef241e1b0c64e42ed808604a43bc82e585ca17d4176449582520b2c82f911721f6440c180827d02fe12547bb8239044a1be497390250bf303cc0974495a22e43ec88181290596125477c905f0bf2409224ad117092a440a2c8c1870b210a9604082a48fa3016c94a47cf8c364d1a3e6c17d27111f2e902846c8f8b02149cd43c5810e0f122acc2810ab11f0e30792148f77014490d47b381c24a6a3d8c08125b51eb613d93028f5701440ee47a98c86480a034c05700d1019602b806480d7015c035406780ae019a036c05700d914f6304853c8a7f182429f41ed80b607b204cc0810131088e042822282bf020c0af43c1810e0f020f9c05b03e507be02d81ee83e3016c0f8412f80b204ba095c059025504b602c812c824f016409343bf810e0efa163c60d058d0b1630682c48593183416444598c16116222bc60b08ad11563058454858718341614227810a089a31ac6070c6918e6303863888a7182c2294225810a08922a0c6090a8114e630485388a77182429d47a78c1e48023d0c7bb0f611c763dd871c8d971eec365478f8f761e3a3c4c7cb0f591d2e3e5874a8dff1f2c37f46db8f961b6a343c7b30d0d1b9e3d986e68e8f1f0c9f5473d8f861d1a39dc73d0e751cae39e872a8e2f1cf438b47038e7a1c0a370c73d0dc11e1e3c487868eeb1e243ba47638f121d8a3a7c7890e9d1b7e3c486de8f2f1eac3d047918f561e5a3a6c7ab0e991cc63d587908bc71f5c2f144378e6210da3d2c7310f511e6e398879a8f031cc43c0476d8e621db23abc7310ead1d1639887448eff1dfc3d3477d8f4a1df23b5c7a50ed51a0e3e286828e831f143a046e58f8a1b92325c7d30c951f263e8864a8f5b1f2432547598f9e192a348c7cd0c95178e3d685e2886f1d6421b40158d220052345c68b00291a1e34380148d071a0c00a4c9f860205fc13e832281ef016c07b4c9d81e601649614bbb81ae4a6a5c9c04f28092d5e306935a94af062c99c46418c1e190251ac60f23f1279e028921e8143) (ReplayFast.packedGroup 6 0x366c06d827b271e416c65a8235013d366e102938f20b535de1cf80670d4a1d5c20f46b98d6e097435c820d040a026c6bb8d9b21ce45947ca90bb02da3fdc359c14327461acc1794d9b84ba09ec0d68301044e1be497386810d6e1ae46ccc20d208936567a9816d1f6935de9c790ee8d73026c12e86b90d6d1eb613d808500b61be497f930b265e4ebc032806d25fa0fbc01a802f071e15448f18f9a8d7309ec0d687ad206e0c0411386f926164f1c032901f005e1ae23d6cd7704f6499416887ad217535469c790e68f5b09ec6bb926505a2459407987ad21ce0b2c9c78f9502da3fdc0a182f28d734e3c7a946b784ba026c35b86b91aa23b4a6c8c3fb07e6421c2e0907e9aa3354482b4d8181c210726a8ca5720d91ae635c8d511d9a3c346c08edf1b17062c685872e9b033b7c0be828b04f606b4042805b1b02361e6c393ae9b03062c044828b07de031a6a8cd811aa242c40488d8a9aa3295c36a8d509b1b05b40cd81411fd536066c083411f1a362e37d841d808a1072336c27b035a021402d866c9b03062c1458a57206209ec0d6805b02fa36047c64d87855e4bfc11a82229b030214044933d018e08d41f793348d6f026c35b86b981c2039476f46b784ba360483b8ed320ae1ae47ae901305a2060c35b86d51f811ade13d81ad01de049c35f92ff044608f435b4d8184ba3604367827b035a361685d8301044e1be497386812035360e14682ae8d9f09ec0d6816d1af2360c7fb80450d9d360e13d81ad0602089c37c92e70d021b547da43bd8cd60ef41114d8184ba09ec0d68d7904f606b41a08d729afb05143d94d799e260c0411386f925ce1a047664d7782fe05f481b4d739f2a35be18082271ea61a2637c85c5a5ce1a0212ec09b20be1a247bb8d6f04b9170e2e285c30cd135be0b6909d1fb603940c5819b0286442a6b6c0c508591bc6072842d0b86143212ed05f222e05fc87d830104fa125477c86891eee032c017805701063824703809b213a03946b6806500ce0e3c37890d31ade0abc11a825d04b2089497f93b9275e1ab41f787b108264474286842c9adf039488b80c1051a44940d0911f073e44743388507224135b684e80e5222e05fc180827d0196015c041869b261a1d1c1128235055e0394060828d224a0fd41fd911d224235a628381a08d131a2404d84951df24e3c86986f18426448a344c09b20be125477c938f21a600cc812817d01e6359c89183a3223d125682f86f1092a4272176c28b03261a2212ac19304a905660d5822305da075a04dc09b02b24542664c05506ed056604d815922651bde261864a893309d42aa85b484ab0a648fe4159813605648364129a36e0fec8d9409b8252026c12a91032152419c7c28a571e0e032c017902b02fa126437b813722b932b615a830484ab095404d8129195a418c7ae9057035a08e40668a571da608246644cad84aa026c09481591efa428c52b8eff195a155c8134cad94ae3bfc10480cd204e00bc032870b8d364b3c6834255a0be1c2c87d409b825232b404d91031e0e095485446f781e61bda652c235194935760dc81e284ab419c06c825520563f9409980311aba081416990de9abb05f40798d5d1acf16340354d5d9a3e013c8ae839922b534f61ff842c893308348af409b995a04a404d90fb1dfe12647ef825521451eb62c693c684ab062c12a4499a0c603c4813817d02661262134c0dd0139026e69e8cad04d21eb406c809a9a2b0d141bb4cd180520de204dc09b20ad1eb669e8cad1ace35740988d3d195a026c769905719a2050c82d87ad009a34526aecd3d195a35746b3c20902b23b4a6b1c6651abf196c2e84d5d8252026c6549056995b32b40948d5d14ae428a6aec159133a415a69ec70b20bd32b65dd8147215119b69b7821d0cd910760a2807482b31c2c094809b041632b48648209035a09cc69e86d5083a05640a182f304463b341658d5b8df2355e0be80f30fa534f669e8d539f1a35460b68fea9a7b295c39741598472056437a8eb2995b082c8648cad041645fa685c143033532b6656814704d10b4e026809c84d308241058f2481371c2c0d6826901a2026c1698d3d1ecd0b4e04d82690e1604a416980b701ce342c06881ad1a7a350e7a981371f3d34f611c8cc89a17062c068827319ee1a6c032806d005e3e741d08fa099ef06b495f866da79e07b2169c09b04d2034438581ad04e604a43368ca90262050c7c68239005e0b4a672c3a31f3d19b604d82690e1633dc09887ad04723d1c3368f528f5b06b413987ad0446154437c930b19c933de6548128813709a4068870b1a16026c6888fcd19ee08d466b4d118272431a04dcd0b04d21c2c6689095009a0344139901b02fa03cc8638d11046a026c06e90c501e605f41cf858d00d934460d68ca49a1709a438581291a16344269ac1b903c934b620691e29a2332b46888d23809a347e06c809c99cb0344383806d19ca40141cf91e52005344666890e319a2050c7ea866d203d3396068870700ca00d47fe4cd181a209cc11b8cb49947183c17b46fd8bc61c32134c70b035a09cc13481311a22328c7b3823904461be499781ed05961bf2651c131194603347598f8d035a09cc37a815904461be49978cd0994704c40d6827319ca3acc11c8ca299cb04c406f8ce51a37011c03a4d1184d234443618ede8d6b))))) (q (q (q (ReplayFast.packedGroup 6 0xa866888fcc814f097400181310136029c93480e50182062c0c690772026420c6c8827b035a016c04281831b0d029e04d80e5000604c4654809b00060974051863b1a1605ec0c680a70d3e40da053c1ad00b6029c150904307f6170482342a1835a09ec18082270df24cbc04280f305a20a8407b8591041a46e231dc09b000609740728131195218ea67bc52f0c0518ee09880e504f606b402d808524d203040bd818d19ee464c31d919699ef09ec0d6805b0602029c11386f925ce33dc07982d1025d342e0728ce899fb33f40998139208133f67da8137200933de81f83f3208508c610280f6814708c476f809b0146000a2f3c1310bcd028e67b8131014533de82b86c30df5339609887b30df508c612e80030262026c072823119ca1b54769819b04f606b4042817b031606347898ecd1e460c0407982d10b220a82672cce51d863b34678c1351e413396098868181ca067c212807c8463026c072825d035a016c00181310d021b5476982311e3d1a0604d825d00061a04786809b00060974340906d0136000c12e86810d6b1b0c6a9468182621a0424a8ed28d03104c07281ad00b604c424a82318462066a31dc3f31b0d08c60bd818b031a3c4c1188f22892b03944ce82d50336067c060818d055e19fc2d5826d0cce143a209cf1f20fe400c8bd899d02da3e721a7c35106770d3c301425d8006125477c863b204908c61f980a7810a09f41808230814703842f340038136097400180a701460cec77f80d30196428c8a08f7d20c6104c9c790d88827022435a8205035244dc81383bd85a21a0494981ec8677028c85180a300060cec7be80cf22820ef41d49210877b028c83184130677028c4ce91328147000c05280c904ba026c1de80d30196028c82b907f1eba0cec7e086bd8096027219dcd9b01120cec35ac28b03161a3219dd07720260b4407780f72526049a051c003077a032c05380c904ba026c0518f6706761ad47ca87491f191ad60d68d6e86770cec1068fa086773d1c19d8f9503160a2c0188cf70d3601ac6728fa0867706b418082270df24b9c3408d948147000c1de80d3014a097404d80a30d7a0cec5c990c5051634a480d909501e600cc35a4b938096347a35ec205041a2e4c9a5825b21dd0cee0518003077a034c003825d035a029c04d8d85035a4d2c11a826104be088c37c92e7265e03dc165833b0d720f0e1e191648d73050c0cf8ca30a190cee35e91928147000c1de825d0136028c19d8205041a1ae25c9d38f21291ae614586b88677034c052833b1f9a431401880f10d6b0a2c86486b51ace406a35ac089073643045c9868c8677034c06480890d6a0cea3f2c34b06ed1ad6145818b0342108c063433b83160a2c81f93cf19e1028e1de825d0006029c04d80a3040a35440d68301044e1be49738681271e407a051c003077a028c12e431d85961ad2051c0a701a61f94051831d01e200c419d9037014a33f4027918f23320e6c6b34cfd8192027219dc1ad00b60c0411386f926164cbc343806b25fa0cec1c78551194b0ffc1c6431d9fee0c747da47e5835a464c18082270df24b9c35ec681207d0ef600183bd1da6032435e8f5d019e41fc82b906d0b8b051c1d4807c877b000c064825d013617143f283bd194a3b7c6c58f0c994b360436a90b094af10e422f43bd8fca0ef478680c90e923b7a1dec0a7014a35f40d6903101e60ef23f2c7e50e5e295c65290b099c33d9c06790c4994b295c0c580c91b1a3e3252bca570df51f9605280a7019233f476180f1051606b47668ca5055d1eb636a8f0c8de3360476f45c584ba000c05385c48d9f494c17e45c5835a361436787ad035a171437847ad835a1bc44ce8d728de306b46bc46b3a6e6089a2e2cf8d267a08d411186f922ca1714818431d85a233c2001c25d0136000c18e86b322661eb414586f1040a43646948f7d02da418a378c6f10f5b3f7c85180e50e93062c68546f1a0c6409c01880650d364b3c67046b3800644cc001825d063a026c378820521b21d2435990a28e9343649c78f7d0e92418a378d063226e05fc1409403204d1ade0d493c70fca07b2356c16d1fbe1b54851441388263f7a18ec00301363bfc89990631b023f7c18e841382da3df218ec0430ef2428a001c25d01361adc18e800308263d746cf802f00ca1a6c0d6827b261a088c11a828b255233da209c0030516104c1028d2920b5104e001828b04f634a482d93c708261a6c0bd8cf688270a2c13d808500b64f1c34d874719ee36440c990828007000c0be8d99000605f40bd828b04f633dc34d93c700ca00bc7a9828b1a52407a001c27b035a016c00187ad040a08348bf841301ca4322209c28b000e0214157823504461be497f93b926164ebc35683ef1f4200bc3d88067082605b41c790c90316066c0a18fd51a82400c12c86f0996b481c16347ad800606b413d87ad044608d414582af016a33dc192869b05960194678802f1ea5000e001869b04f606b49868223046a036c335c28b055d000e14593c7196a4f1c032800301b60a2c13d81ad1a520abc11a82230cd6407a65ac20d0d7334a4877431d8d6e097404d86b920ee32d46ce8da70d36367c18e4da79eba00bc6cf80649b47141c0d14d9d8d6e1ae412e90771b3a367e10690849b3b09eca019012863b09ec0d692bf261a03dc18e8226996b) (ReplayFast.packedGroup 6 0x1eca78fc6210a46475a789c02103f137de6fb84f89e1b1d8c229489d8b4e2272783c7b70e1e4daa77fc2c50e2e1f0491f4ef98b3e205a775c4c70976224a76fc089002e023401081e304d93b4e044808d04d609942d68e809d9b14ec761c7310e253ace159810905893ab615982c4919b15d42bd88cc9d57481c5ab4ea98f6e1c3c5ab4e8d811a3a34754816d1f8d3aa6044808d1ec122762d0889c9d4b10c422a4e99811e022c2658e989d4711541628e9d8e2e1d9274cc43b095d3a56268849c9d23144413647278f2e1c9a746c08d01164142745c5250c053a1e1368e81802e00840f14ca99952165273cc089011639de73990549ceb3fec0b68f989ce73f2c0b68f6485b31a5c16c4e578e2e395a34bc6970f8139c615a92409cdb135424e4e6b888212ba734c02f00ce4e7c3d84e658c360aec18892489cbf044c40d4e5b916e114a72bc7c10c69392e0b68f689c8b3fbc838816d1f21390e14781bb03f538fe1cd82130a6a277271ec28924ed27964fa89e506ba275a123c60d0e1e1e2412382c89c7316842d8926c838307040e186029c6b1dc43c184f89c630214139936e9c5f08548894e2b826e04b2714c18f02c5389630e86749c47039470ec18b018d386e0728e19831a031a68dc0df1a351f563ea87b49c2f474c31a4351888611ac1a886029c2b147c29f4e1187ae0f447a24e0b85f618940c58e0a9c1f3d2c09b8f329c17068c33e8e0985e618f2703c0e701b23d22701c58f00bd37f6028811e9bf3159c1004df78f0e1f226f9c0d307e2373a6f7c08d0522031a6f3c0d3073e019a6f0c0ef01e63cd26edc33d0d061a726e9c7350669373e02c92a29b9701540154dc78a5618ac3014dc5818a02e40fd801b00f136ce2028db2864b0a441924dc1a45a1cda6dec31f087e471c33b432f85160cba6dbc51d0a75236626686689197133422f412381f2058a08ec123003204723a4c74911b219ec4654db3869a0e326d7c78f0f3d36ae16385df0a7d366e2d485d086ff16a4334437586ea00741bf4d85868e0dda6bed2310be21522465c7490f4e2362460c2b30e2e0b0a45bc7630f9122a626a84b509f11fe6265843b08c11d2645487b726fa1d243fc88ca8d73167435c48a98e92232c6c286070f12366c4608771116e35f42628d911151366e26086070f11222e3ae878d0a721774229482989860d841f54309862a0c223a4c7490f6e1c8c41447499b36222c30b8749118211ec91f4da7852e16ea6cdc749118235f430b923f08e222a46ccc36d112f10e423147499afa225c6cc8d9b1b3e22a426187489b3f0db42334d7981ca143c0c691fe8e9335e43a44d9d8cfe4db26cdc4b3116e1ddc37087489b33185c4458d99247d165e3ac87970b2d0d262fe85490a8e01541a483769b3335f423a88a91b2b13346c8c43908c11fe62bd87f89afb35f426388969b1b1c946c5d22d26d5361e31682e89a3f347c22a4d858b46225a6bec105010602040bb8d798db24c644144d738dbe1f226b7c35708bd359e316846c9aa70db49134d518cca196c2e34d4389aa127a68fc7630f7e48fa688c617247d1e163c187850eba1ee422a85d9247d33f667e82c49a1714a4293802a99fb176c91f4cf1887612a2674c441095520a604180851051339615592f28d6b12dc35a4ce1a72e0cd2666c11302ed32a63cb8758916f020c04384b30992133445b86b51151328698c86d8933b1f1c15a9319061521769bc86329053217441487d7856a0c2a116c1b504591ae604380850d711ece9bc923e8f5b13043a4c083010205d2378c6f10ee51cbe39286f18f7248fa361c4010856031a35cc51f0b2d1ad621884a08d5b0a449ab469f810e0fe43a346858112036406346818032077231dc04f0139179e02881e28b23179c0be85908bcf179c808818520f9179e0c1817f030e405a2e2c0e71ad116460c0817f2075155e0c680e70d09145e96786a68a2318440f14495806a034410a839b00d1104e275844109510c7628b86590a210a860c182d1024d098622084c909c612a212ec0f9014f06240b140a3819e00ec1ee809881374bd4362405f846e3332001c00300be409c04d85571dfd026e8519063226626743568f7c80bf000c04d825d01460324053805f01a6032c1308f670d7a0a82130c413063a001c09884951f1a4d2c025826104be067c09186130a19125618e8feb027245f218ec00719fa350c13d81ad269608d4130825f04460c7435c4413a07e04dc8d740a7814e415c05380030136104c3788f0d014603242f380028827339476f40a78826029c3d64413814e41b405380030d6a3c32053c0a3014e0324769899d1eba033c2e2907e814f029c05180a50192097400181310136104c36a8ecd195203cc3eb441388263ed40b6869e882704c420986810e5d104e048899d19e218ea053c0a3000604c404d8591014e028c12e87490135029e05180030262026c2c880a304ba000c04d80a71e1a1b0c3d940a78826033c05281310c761a7c07880a7031612543ebc27b035a3c4c18082d1194116f62de86688e931d243d647b3a2f6033c7c64749814a032413d81ad1b023b3478f80f3019e3acc9a58749046a3c4c11182d10fad1a7e766899d1ea518ee761899d1e8d164676f87b319c1029e0648ce88147029c0018591014515962b085650c05164680d8137218d)) (q (ReplayFast.packedGroup 6 0xa742e453d7862e33129eacec3058d4f4e0e889d28f2b1e4c3ca87170ec64f341634fcb8ada3f2a9e8c3fd0a1d4cce18b9332a79f16c49a853cd8bc2115a9e5c59f0b3a31229e4c59f0b3a314a92cd2590c654f1e238933aa78b044c751936ca787054c674532ba6560f229e0c3fd07914efe048826ea77b15b431a53bb8b463f529dac64b0f921c5c3b192e4a7634b0c22b53af82264cea9d2c60d0f654cee751933aa7430d3420283c8a73f496c9ceccc10fbd4e6e18b8b46a717147c2ce9389a41214ea854c2b321514e0e14c85cca6f714949bcc6290c054dd69b582c505662c3a9b7c57f0ae6283a9b6d32d247d4da62ec8676a45313e49148632a6cf181c3048afaa6c709742895361862e4bea8a8d15106714d7e0718078a6bb04149b5535b888600aa9acc29d06714d5e9d4923ea6ab0bf46ee53518c3e0c5c33a534f82264d22738c60d1ce14d2e3b18792a6934dac92c937ca68f056c8385345879e4cae1aa83470a8d070e0e181b50a911bc630b84710de24caa97cd2f90fb53096238847518494d0e18b8a94a67748fc962c7b70e1e1d7496253398f0e13fa99ad0a90c714cce3498eaca1df1e2434887b7245a43bc31a50178812405c1e75331822605e245bc8b708ad4cb686487b6a65710c47be5329888a180a964d2c908ad4b9699485e125c94ca60898456a64b1114081532180aa078a98dd31b19254c7e756931d9b820ce298dc4d519114c5619c93970c694c4630b86f08c6f042c31b530f803a078a982d22909fd4c0e672826e8fab1f5491f45998a4616c42cc5301862a2ee268fc6171a3d439e873843ea5fb0acc0899123087d4bee670843e9feb076c2a64ff19fd23fd43388ff0a5f31ee49be52f5a45a0b12979cd491a7619c46a752f18c0e182c57152ef8312066a976c189018d4bae3c487b726f94b9608982c4a5c711bc2388c2ca5bb185c8ea52db8f6e18ca96cc11305914b5e2ba9116a5ab48bc16452cb88b24b2674e82c88f9f15cc3e752c7852617322cbc6090b3a165a962c4552587178416245978a3e165a95ec6170f654ad69bc8638a56306240d052a985ea3972952c46f08e22b2a951c47108e6243a7b3c4c51ecd1dbe25d876e8e9b131c3a64dbd8c3e36f2950c40907913f562b68fd49d231974748529f8882359a94ec0d505510ef614083bca53703940d052278b3a489a89bc039226d41161449044a037060480d4f9b899a3e6a7e3c6131f8d388e1458e22a53312d46a14d018cfe34023e2c27d0f890f161fc83c4a397181c8e551f7896a47da1dfc3f1077d475e0c891d69c2b167470a4df9852e37e2659c31724991ec60c98cb28b8b06342e247a981961ec2003c0070f513be62d38ef8a023010c8085295809609a2115c28f04554a4698983c908760d1c232528d810602143eb4db78ae207342d28db6a5170a240ff5285804a00640f15283836607f2940c60105d5027e06e809ea4df103c936c19309dd173e0d685cea4bb01440905249a2fe46342c79134a44f0d8470a4e759cea41ea725ce4b20b148862668460a43f12ec4a8521b81d2039418e5219958a044c60952158c5a0baa906c36106be2752902d2930259480e0d4828103d90d0606b8340a40310ec25551fd8322048a8fcc0cf07ea0a928f8c4bb24b947ae301834b23c714b401543bf867a0f441df51d7880e129c27751d38b560aba8d7c01d023546667f18ebf05aa3f4a8cbc5a30a713f5630c851d1faa18d28c9c51d0ada18d43d787b68dcf1aac37381d6a31f12dc2188452a2bf19cc8e3923ea2b704146ca515583ba15328a8c7870e7145060779322a23b082413a911ca1a7060c869513784820262899c4e10f021b1a895c7170591449631a9123a4b20b123e8c1ad0fa1448613d92fc8d6f081435b511d8306500a88bc7d526f9440e1209308a1f710e446549659cae3ab20aec15d12c93a9625b8ea4a1df176c16250e78f6e438e3878eaca1bb147c2ce853a9e1314942a44efb9e123bea869c2812805432638782c886ff18441bf50c58c2e19ca860c31524b542ee0be92a4a1531edc851c70f058542760e88b569e0f3c1c31c50958d264daa843c5a90a8d42163a0869c8dfb1bf4161507f9d860b0a83ed363054d41b63129252a0cf3f2409990188ddb1bb40f95063862e493482fc33320b71cec3ef4f0984063c2282ac70f05893b9e1058ee6a0a33a749b550478412081486e4e918cc23a42822c0752087006c0fc503fa3ba40f6316834ea07705f40bf9248a06f06a414181eea063010c06b8076a05748341c65027881a0e32812c347079d407e0de81f8a037125c0af45f982fa17e280bc44306aa180a809c01b0235195e253921c8b9f09ec0f945cb8b96195c2e7412f830604ba808c0d700f13fde67086389fcb10241aa83c89fbf3f7c084811312a93f7e484810b15b93f6e0fd8021018d3f563db878d0a711dbe24e876f02e93d9e04b8f669f9718643194fc788723ed631686029b57011403d47618ec21d9439887171b553e7628f85389d4717642ed8ea29f3710ec28384ab04ba1fe27cac18b1bdd3e1629285469b0b15242a380551b091d362d3809707db1d643a683ec9efb12d426a849a9eef0da41b8802a9ecf05e491e84568537006414d4f658b4a073414f824c9ec30c5c19a40a1809e02827a9c60d1d553c8e303847b0982) (q (ReplayFast.packedGroup 6 0x8140ac55038c5a4ca28acc2bd22b153ee05b80b90b753c0ea7d8f02aa03100c2165159857e00aa200c4010859446e2dd85ca9e2f456478b82092235472618b831f1361467e14b81fa927f24fc49e847f182124fe23c8471127d452e30b91c8a11f452c8cf8301211d53fe5de831517fd457e30b915ea93312fca4c54b196f60c7c5935499882e13fa239c473293252c463554fd8b3e2f528c1d1830ce2459aa7dc20f04063bd28a9cf1122a6082488954f99eee53de3168445057e180aa7ac5731319528e6b384430719389693786ea992319e47128c8709aa32424cec60d13392d46a518b50a9e711c4584549da93a2f3c5f3846f17ed5276a4e847508e22f1aa75d35129d619d2781d0ff208e3c0aa78c2c1069553be5b7831f163553b618b94eb862a2c52a74cbef09aa2fdaa73c0fb01fa180aa71d4e321fe083478154e5856a0acc5864ea99d524df2a5fd4bf26a1538620b94e0a9c7082c10a8ef4a9c30d6c23791a2a5f34be4862495992b211d423c894492b3305c24089588dfb186c37e54df886212dca5654dd8c5215aaa6dc1d32145536628f8592a9af18ac2b554d5862e0ccaa69c3571fa953361b094cca95b52b43e354d1a0b619d2a67c317273a4d42a66c35f1819509e3c4942692ab11fc4aa54cb8566532a9eac1d327aa3852a65d42108c1524625c9490a8430414920507fa0fe14ea8f1c6290c0614ae29591e291d711e44754d6f8bc212723eac51f0b3a5082389c6170fa91bf60e985a50c121bf421781d305660b0c38987311ade14fa69ac0551a6950862bd9420a9930acc30f87a0a98f16942ce8a80a69715b42bd8a0894cf16942ce8a669d3b3a7422b5227a696489a37ec2b30df953163b8849ca98727a425c89fca98317648e654bfa48a4fdaa5ec60d260e176c920463d85e218f2470c1cd11c152ee19a94b99b820b12a5bc70f0d910f9e27983e6949b15f45264a5f94b6297aa5ac46d081613baa59c54700aa07728e4d1c9247d52c623e8c18a95f030c21652bd8c0e4af2a56d237093952ae7bb85468c7f0bc431f527180aa49c41bb54a9880e0f22a53c2b32481507623c941ca92b14942a554318b523c22a0fc1c527e716a42a44c3da83e50c252ac5a927e513de27b923e945328a42d3859f14cd28a661e85a114a9288651094951451529621891cca3a310c48e84e8b8c223a2a378c3b90de11ece32587170586176c3d94a75886239b252cca750b3e168452c4a759896169c53a4c15982a15cc2ba89d688e711cca4c4c2788e211d423c893e982b30542bf89f688e711cc23b8c26a9472d842378b36a9430acc30d82d6a93b52745ef549f853e0cca952d2a515962bd42378ae2a54b527c952847b157d527e561847515b5527623d8bc2a9372d2423a8b2ea933259c4a3846f12b5525e30392b4a92b169c56a4df3810e37caa49c2810d6d49063069240a9231f1c91b91d0a91b0ac4a46548f868e0f22a46c6171dfd448e891937ca5874b0c24e548ba916167c2d08a60a9172a042d38c58a0bf417c33a548983960b0aa43c1b903b952160899472a907186c9d254818f1251fe39a8338a8fb090416451d5868e0f32851d37d23aa1edc2ef90a2a0ff176c83f547ba65a18e2a3cc1051b2151de3068d72a8eb16a42a7532b87fa4caaa39c4c102e523062d288c092fb074c0e8897ca8e30a242e448c183a62302a37c62b0a5a180aa0ac60d282951b60e981d1130951ae26084bb18fd51a6031813ea62f031498b5467898212ec57252f58c0e4bd2a32c2b31dfd518e33185c6a8c3181c3d9545f8af2270aa2ec5a114d52176303885ca89f48b43c782c7289e14faa2dc4cb0876117c3fc834728b3014c1bc52f5a74a1a442ed92f4a8af10ec265845ea8ab16a47c254538a5207642a454518396281a8f5c62923d5513e1ab810508c951362608af4a897131c2608c4ca8871304a215449820a1fe2a1dd43b1d59511e2609445898e2f52a21c4c71891510626084c715a150fe2638ad2a87b01540288464a877041423051558b524552460c60d118150e62d0829f23b550de2cf859d187150660e99418a86312ec2608c5aa85f16bc14e85cc9c2f167470b8f9ca52f4fb494b94229e1b16943c447939e1a1e4a4b9c1d303a225ca904d2091f3950ae25b84c3159d50a60868454a84f1f64a1154258b421f22a11c5b10c3a19ca72dc4311cb550860e691d4a83f12dc26184bd18815076086933aa83705b41f55419839627d2a0bc7b702124322822c0e1208950563e486df02f1504e00d9380a823168430b8f22a81f13045ef540d9d860b229d6d3ad0ba14ede9db85d0a813188c5784e8b8c5a3a2a72dc60b1cb542a6854843ea80f044c16484c5240f182c9035405a6b217229dec619277950062d793fca7ff0acc91253fd853a172a9fdc28901c20aba9fcc47127494fde15982c2a7eb44ac32547978eb21e5c9f653f3838a3c229f8c09702f14fbe9be82c9058a14d49e64a5b8b3a296a8aac029003a45529f6c5230b62164a510c5a10b3e28829f5cd510b920a249f4c0e9055d314621285c6918323043254a798812031a52fca790b4a168c52f4a7994f2169c6284a5b8b42167c52d424b8e02092a9f3c0970f921d3c1f5515586aa0d1c8aa53e588e24eba9f1c4c50982131c61b53e1898e30fa9efc4c717a14f76212850ea7b7) (ReplayFast.packedGroup 6 0x183c309842527a15856308860f0c26585cb0c8c710aea15fcb0a56198c1e184c2b8857b0afa31d41c38c18ac2f1844307861313ea27ec2bc856d13ae0e1c4fb56158c22184c609838718d9109e32f8655084e066428c528981aa4a22252c1d11d510f3e262924086a70d4c25283ceabff539c01552dba3fa12a2445c88b25b5334600d8cd0ab2f57fc6c8557383a241faa5cc5ad24e544162d68548a1ab55cc0154efb881e52e234bc31f0c3615d477d869726f93bee0f595969ddf435477d8eeea1ab4354104820521c1435686a820f2209584e15b82c4ac23034410a95d0ac1f015c0688273108958360d985e6a9b7185c2d294daac17135486256098cc6199c1355607aa1e0d1c00856058872359ab01c6171c2d58066ca84cd2bff014c22f55fd863e0aec18255efabde3d8aafdc0f901fa12aa0f8c28103e12c8e5bb831f164557e611e83d912ed57de0658068a9830a4c119467389aa471491b94c10ce5416e82d8f60abeb143c0738512abe7182c26287889af735ec0b68cf49cbf397c42955f1803a01e2af7c16d20a557b6509899903a62612af5c1cb039a2bea548d5eb1522072c51955eb83a2073450d5487808e521aaf4c8d51032074c41846e78072090437391369e273c4c06355d980665762af3c21500d957960198066abc707fc0fd82e303795786012811aabbf008c1bc55dd8372179aaedc52523c957661078064abaf00bc03355d587fa523aae9c0192ba54a7615d83069eb302140418f58a51309e4944929caba7009c1bc54f18052009ca7855d184e60aa2ae7c04703c60774ae6c5ad0a8d572e0dd828f03f15726022811e8347037c0d153d1991631b42388c96a06f03a411045818aaa40dc379879b0b010b6e1a394a880b7016402d82daa14713949e884a8a0ff428c2eb907ea0fb044c262933a94bb034483e806892ef29744bb55c787e2106a52ed06d14c215d42bf8a5d070e292a33ec67d0f4d57160829220ab8710941d643558bfa12ac25783552951570630085f508d956fe07385caab7b12ec3c455bb8c0e131c97555b980aa549a91cd23909393b5606880d51da94f269e48c990b463162345c33d00821a2aadbc46b08d207024d2c057134956d6046808904ca1f9aad9c185228156c6046828f018d56be06e83fd013a00741e7559dab3a1cd2900c4cb240156b60688068ab571a8403355a99b1a0c1a871d25b21c61f62acfd59f05dd569e922936aab4b32cc82d9514ab4712fc3c455a18f7e1e1c92f559f861e1c4aacec7232b31566e0898eacab330ad4183559785760b5aacac36d210d564e090814aab23131422c558f8bfe17c4175558d8b520db47c2558b838208ca901c567233d0b3e0d482cf24054a7613c929ca9b31674a6c4f9d8b3a3e7289bc0cd226d55262649548a8a716b4a2953678c1a4d9aac4c6270cfa18f2a3fd21d00214dde3039376a32718248c952e180b24b82a3ec395006a019a85dc08321754c76122947c848f4c749b54245848a091ca3f547d8f121a4439a922d28fa0ce2786c6091e19561e25c8690ab0b044c9b555838cca1732ac0c05306ed55fe0739340a98b056ca62557da3e248be917936a99c3338431a557b856a48f60848efe88ab12ec218810b08aa48f48f854b9851a386a9dbd4b92a2931a69db85c6984b138c6128c1708f631a2787cfef1e1e04cc819557989aa4932abbc04900f555d6045808f095d55ce8ac9502aae3359cab7c6011b0d55b615a83150d2555ae2dc85ca9aaf355c36955698a4e0dac2a35567896e130c44955658a9e152429383769cb712dc72d5563862a2a6aab0d2af0021557e2ff85f105d15576218845692230c54488553783260caaa4dc34522b12d46a4d8b50a1eb43a4a9b90f4aab70c443495559879a00420e1c1c3046555569d38233016e03141499554aaaf4c4c0085555885a172aaa9c52927e5554618b8a82aa9f02d4277433b8c5a0ceaaa6d4fb0b99552e136826f055608caaa4c4e319d1551ea158ad909722b32833d0671db947ae21c91eaaa8b375c4435543856a54e2aa0d15b26d5544e0e59512aa7f169c2d08b94a653176c33b51a78b4e16845ec4cad842e32b286fc6292651436618a95129edb3db486f823921b145e68d39190a2ef458c8bb867122f154f6a7d85caaa4f023ca93553b8cb61722a98c6432a6154e618a8306aa6f19c48795535910e375c0085533828a0bf28d5c0b3017a0aba6c2c3c90a4e36128d3d1a70ce246aa9d4d3a91a2154c68ac8fb4845f0a1c1174fb588823ed2a97c553095945568aa83c8a95f0bec8b440b5816a52baa96c0550a8d54ae93a866aa96753ec6c141b78bfe06dca594681804a1a02a94d11f1e4208248ae5527868e00aaa84d509170611d45cd550988e25422a92cfcf203a548e0998ee0aa430a44119550fa86a0042a4dd49b08f6543a349c69305854bc630692f0aa3f48546c3951d852a07eaa8dc2990b755466205838caa2f0bbc17a5515862a0cd2a89d49f1b822d5aa88cca5204e172aa87cb2b165e11c459b550d8aea2942a80c5d12a02172216cc61705b23442a85c9e3141a105c4f754ed8c56456430154b1a9da52c28e4c3151609460e2d3824ca08f182c8c143d3a3920f4a781cf031dd2411c868550988f62dfaa83c1cb16ad54165f383151745460e18a8e38a303460c8c041598066)))) (q (q (ReplayFast.packedGroup 6 0x3a643039431038a22344488e8d0df63f042c581131d56214a446c3e91d32224445793e5278a231423a84c91b3a2232453c6170cea0c5440d44b191a21bec7468e9907d2162c2c784b1114e15ec3f944b1811e022caf987d9088212c426890c4879f044c1e748d187d223442bd87fca0b710fc91a91c2a0af416c1f44e4b9c963f3a448c4c5098e224237dc08f0112022c37d90569fa3007c00b811a9f833f0474680bf017a163c2c58fd10d2248b416481c5286216ea7e0c08f0112022c37d8fc09b3f13346cf489587d222542bd87f0a903181ca40552f83ba50c2841c89d1df225da82dc87f0af61fba464d567114612e4448488fa0b632ca1f4c0bf07d2223c74c80bb09de41b446e888f07d23a6445f88a107722324047808b10d2056c26a9082a9c30db452b5425874a295a447d06d07d2023c0459425111e1344b1f488fa0da23741f4888ea84f190c05f80bb011e022ca97488f919222c425e860b1142167c4478387284e236a447c8a1116223240598023002e223c1bb8d3d29c1509646e88c91162182c45f84d50862476445052e184fa4b8246ac0bb0166068474643e98cfa228446a83e89dcf022caa448d5898612e477343e991aa593440c88a111ba022c1c39549111e22fc1dc859f1062183404b94250e9e0fa41c983eaac9b228446e808b2a9222142cf88bf097221a418a964cac9f07e42b548d5817e008c46d80170042007c81588010ae219fc21288d50b5231a289ec31524d51e6e10d913c8b0700bc2c195f70f361a92b26c8310c1a022404691db1d560a740e28264ac971304662564982663fa29dbc2b5276d591e32d87a6a463196491850cf841a085410990ceac8b1304a405643838a3aaab20cf390a6a3d1289ec5b122793b9eb2088b09dcb3b9c77256419d3222fab1fc441096158f62bd81d1265b4cb49be563b8b3e58e62638788ac6f13042628b9aac6b1924ab9c57b2ae558ce25d84c517312e9625d84c1174958be26084bb17d13fd62d683731fe9545e13694d181b60272a62c31529a25452083c2b9020e0b12a31c4c10f114e2ea31850ea6070c548c9d59d2a29445e32f86550a313f7e0c58fdf0716031a7efc5e90bca0a5414c856a9d3f062c6c3444f8366480a17fc4271cc2113c7ef82ff12c24a6a216c5a320fd0bfe7ef82ff028e10b409884270c1e338c6ba8e47006203bc06880670d364b3c8c9812a920717942f6860f1c4650b4a8b442d889e3f7c17f84270bd2179432a860f0c2619742f5838f254a2584236840b1206051c671839f07323a7c74180e7085a4794abf85c9285a15aa533c0ef0255240e08286610cba053c06f901118ca01e46ee80170092394c22893031205113e2f285eb08da134422784270c22183c30994c5222e299c6388ea91739299e21382ff1fbe065c22785e50bd611b420584d1298a445c283938b20fe58bc26886550c26197497c84a50b5e214c2e68ce514cd4e2e213844f0bca17ac23684d1298a445c307861309c6181463184bb271631da88bc6110c1e184c88b8c7103a227ea88bc6110c2658bc0e88be1222e58c618a8b9cac5f184c4e391172ac70c544da54c58226113aa28c61b1cae4fda227c4270c1e113ca0cc2f51cc1113e7ef82ff0332065c21385e50bd611b428384e30bca17ac23684d10c1e184ca0c8ab115762acc226844f26fa1edca628a98a833183c308861328322b8c57d845128a20cd439a878d1f3a2c02a28c60f062a2aaaa0cc5e50bd611b426886132832445c18a8a9ea83317942f5846d09a2102c23a9419070e4df43e0873b0bca17b432a865d06720cd414e830f05de3f6c14b85cca833558c88b4a2593222bbc0e68a2492fb25f4a288a70a547177c161519385960bd2481d1930c22184c4818978a327184430994189fbf109c6e44c658c22011c0f181b503be198432e901112f609aa481c1d114c90bfe2138dc905fe037c4b0819a886f18443098c6513e6074456d42ff884e0bfc09c8ce285ff0bfc3078613067f256c089890e85ff109c308860f0c2610dc48192a31212241c228844d089e11d447f833f0c2e13442718905070e242c9be911723261edc3b888fb05fe127221bc427086e044c30988e9094a249221bc6110c263f7a19fc65f0caa58b42874015867e10dc00a4c1182263042b16c3a51d052336308860f119958ae0c19140ac53034ca3e5627862e3382b12c19709d2144ab0bc60f0c26585c60c52098b3a4822670c61b19c14b8e0898c6a8ab725842ad4c2398464b8c609442d816602fc21656238092336ab10c6110c26336a4b0c5e50bd60ec24aac61112aa35e423c847112c615b44b049558c22184c6bc89570ada2554632495798ce11fc4ab496388e211e44b1561f8bca17ac236961b831a052a6bcc65f0caa19746bc56159df6171a6bcc4251a0235e46ce4427ac2a109cb0d84752c2a1844b0e811313260e1c2b68994ac3b044c4c6561b884e585430781131331586621485d0884f109cb0a85710af615f4b0c860f070e044c57f56198c1e585e0898acaaaff16e4abf4427ac2a1844307842708ea2332213d6150c22183c21388cd82262bea213c6110c2615d4b0c92192c2a11e42ba86110caa183c309865d070e4f444b488cd2c2e109c27491feac33197c30886550c1e184cb0c838727a2585c28756198c22184c90c56178c22) (q (ReplayFast.packedGroup 6 0x3e41108d9707c635c465c95e49227275c23889da9223363c65e8d6a916b1adc11082ad0c224a146ee8033116a007c6728db107de244409881a11cba13c421186e51cb12446309811c916b1adc30988b50262047245ac0c30442007c15580250d6e18449428ddd01f2362445a8e231b6122d66b285e50bda0ba472781f91bfe08140d483bc8d6f183c35b82fd116a397235bc131116a088402e8611250a03b46f5803311720b2c0a78d710156049c90786a107c601ac1098ea681570b2c05580a503061adc73782e11c1922e630792a8916b088402e801f0bca17ac17f88af2c3e498467248af8c1e0bf469c46e581a635da1bdc2ff1a710886156801906f601e41c382ab06f600942f285ed03f6088446282eb1b0222ba110c2ab0caa16ac156837b0442171c3089285003e1b9420680c712c23682372c2ab0b560ab400c891106f6088401281fb0caa171c098801f0bca17ac20680c708da064c45c8191083a35946ff8e4f1b1206a410383bc84430064110437b855a0aac3728cd907c632dc2e08ce719c6244c3089285197600644888027003e183c309855719be22d41bd8cd30a6a30b44ee86710aea333c7ef8c28916b007c2f285ed0842388c174814311691b963098611053632dc20882ad003224444898cb1059618449428cbb026203b400f80250caa16ac11a8cd30082338c2e385351df6337c0c281270d7e1aa437280a31956094c66181ab03ae081c9018cbe9317050c66e82ff195d244e30782f51995244603a88cc91a3183c03380690262084c9aa48b9803e17b432a85eb23fe064408148b5803e17b42f585e90312040a453c3d71b7517a66bc81a0884f58744eb41af84fa06ba1f1c3e3071e17a42f2860f0556229c2e0842705ea394cb1091e50036593a453c3e3114e0e3c308861306ea39ea213c2ab11a20784346842707c60e3c45a8cd3119a5884029961e916b0aac46881e10d1a23441d1817b05960f8c45c8d71116a04b246bc2fd1b0d23461f1838f0c22184c1ba8e8287c70f8c1cc88c987363a9a1f1c3e3084e338a1f1c60f07c60bd42138cca87c70b2c0f088a70556109c66c85c10d1a23241f188cd8c1e0bf466548c999ce1844307825304b6330c65d8535274233542c78a110afe3262462c60f283122f6014801d1d2122e6307813105fa397245ac38f046a0e8c45a8d17115639f245ac3a3241e1a8435f86a90c22183c30980cb005e1ea403284c70afa15fc1098afb18e2233496543e3826205ec21388b5025a0f8c68e839b195522d6658839b1ae90f8e21388a7071e184430786130c0a0ab411a86bf0d5222d41f283e306b60d7463889e50afe338c1cc92b4916b1ea466c8cb7032e34f2213c38f055a01e40228049115e22d469f84271cf922d6155838f114e0ab403c8045115e0e5c74d8079002e1a344b08dc2915f352c17f8ea6914f229c1c983911d4d22ae0279620914f0e3c308861306ea3a0c1ce8e7c91330bf46d84895912a439488982051e21225644a820d040e3ba244ad0d104263bd2449c197063922360cb85129113538c8a944a38322128c94748819222244a42fc207041a3bc2413d093041a3b62410c213040e3b6a407c315062e2c323fec4ef284e031a3fdc0ff02c51fbe77787ef219e3b923fbc31723911fc64c5897313991fbe77782110426081c77947ed8c1a1d3231ec6270c7913e68a884f88fd3012403c469982264f3492043e9898a131c61d4247802e0084a9741e183c21fc412383e90ff61fbca1881c50fd2203c3f643e987d207843f882470afe1ff443187f70c0e213442f945510a20d5c1b6859f0f921d8c34c47fd8fe2078412387fd104e167c438889910420ad4a1881c516ae1c3498c815b2a71209e44188d7286220ac0e2880f82b64e4a3fec1e1048e0fa43fb87f10c0e1ff446b94312c8620aa3fec0bd01760cac12383e90afe1fdc30387c7263248dc3c487d90fe2078430b815b0ffa203c440886d2b1a21da407c08f01160c5418486750b1e41da3fed1d10d6a21c418a83090b1e19d23f9c59f29211fc61f485750ffa091c3f883b90b3e1fdc30387968fcf10e49bc44b1874a151a0f0c3e90fe615ec3f483e90fe615ec04687fd016602f425882af0042005c0f087e7048e023c04481d31eda0ee444a47f789163baa258c4b120ad1fd630391da89630fa411a87f30af6091c2458607002e00840f195b5053a3bac3fe87ed0b3a12c23f9c87f10b6209c3fb80170042078c1238089011a0c54a89881104ca0a740ad959d06651a664298e5f2ab912c618a91da848f007c00b824702420fa474c87f31d32091c082882311263bac1f48607117a167c25881c527e912c62d48e9907d250c42a788b906da1a62123c0bb016612c41238ee703411bee05d80b30341091e12384b1017602cc6ca81a0848f224c258882307d2181c45188c9048e203c8418d730df5091e08980bb016616ac0d08879267611d44448d01053a091c42a46fb812e4cc2258c4b107d21bec3f9c8b50af61fd237dc4b110460fa437d87f31b2a3664459847b11111fce044808b1c951bee1f48607117a3bac44688a28d3315cc44444b187d23a6444884b10fe620ac74686fb0b16163c40f86070d32229a446c1131f811fce44683e901163a6444886070fe6044c9f28fc12a9223123f9c3e90fe615d4455488d87d2) (ReplayFast.packedGroup 6 0x34941188d2724ce428c481423183560b2c64e86bf0d8a4bfc10e87c504610cc6099860f05fa050c17a82cb0146094c12d82ad046a0cc46a38d331a4a06ac21342319a760b841188d30884f4a6c958817b0316349c7158d3b07c71afc97f87c4866304cc30782fd05ea0b2c09880a304a6096c156823505fe389c6b881ab01de02ac09386bf25fe4a6c958818b1b2e1f1473741338146022412d82210c260aac6d8896107c622bc6b2819f0266109c2128330884f197c32a8e1b0a1d04ce278813300660fbc2118e590dca39721f1c6130442028c4b0805d029d0cc630886131cc20dd471f8e528147028c682833119da0bfc68b43318c1e4e8c67a40a3884e034c1f1825b006610dc033869d0d52088411a8e6901460f5c2f482ad086e0f8c11a842701a6096c01980670d3a1aa40518e690b5619840e2826d0442183c30983310d0a04849d180531b711a1621b83e3046a109c0698e6907ae096c01980670d3a1aa405182210cbe17ac69f83fd1a810cc632f85eb02da0cc445383fd1b710cc619882ff1b2d0cc60468e2903124ac419892668bd3197c2f58e531caa0ff61a383fc886f183c09882fd0c2610da213c60f0c26109c09882fd086f047444c442787c616ac330825b038a09b4046860f0c260ab421b82fd084e0474457443787c616ac330825b038a09b41108613055a08d42f481050d0a048402986b7019639a46df84c71b723724308860f0c26084c29a8e3f142627d44c98425278e184430284371322281c29a853327691ade308860f0c26344c6868d1d042614d471f89f51426264c21284c527ca281a342c1430d6e184c09080530d091ade2f285ed05d2572c6b28d051c9e37fc06582d129251a1632f8655031637bc0d084231a26143c0658e69080e23422f4c3e300ae088415585e91a8a33b42e080810196575c6a7869b1a5617146a483fb0d0a349c0c08747050a4a9c69d46858b8a38a497945e98b56198412d81c504da017411082ad0d0a052c04682ad0556156a213cd051cc205b42138db11b1206242f44685811a344c0b68dbf1b2638a40c4926725623964198c65f0bca17b432a860f0bd60bd417790a32859096e1f1868501a6096c198824f117a184474086b7055622ac4028131116a2444686947d0d4a1d5c20d83ef07e6386c68c491184b632ec19848b58c22184c6558d0d07a24e8468748ab8d0a096c198824f117a1adc02e82210c260ab411a8cb911560f7492e8d3f02da363c74192b12b86109a455c0d30c1e184c4558e688d0b096c198824f117a18443098cab0d091d4e0658e688d0b18441988e8104b61adc15583e30ea61a1468985c11a420fec2ab8d188d0b0f8c3a980a904421adc19888b504b6093c45e82351cd21a1446885c10b8a244474b83fb1d1d24461fc83d91d09234673d83d91d111d4e12d83310d6e1d4c68985c10c223a04155868d1a42062c0c68d090ce234623a9c221066222d411a80cb0ea639a245ac60f0c2622ae09882fd1bfa226645781391cb91d4e12d8331049e1844740805705561d4c6898cff1a1a170404280351a4209fc402813100ce1a6c3a3817b0d19201630782fd1a091d4e12d8331049e22f435b82210c1e0ab411a86850ea60f6473d8e1f0b823a14402813105fa394a402c58f04fe00bc040805700ce1a6c986873d0e8e17141118e7f0026137c1e24753805e020402b86131d1238842e08e931d2e09fc3a9813100ce1a6c3a3925d02f635040d08425084d1d4e30782fd1ca91a1632f85eb07fb0f24a5483cd0186058c255433184b61adc02b8661055a16ac11a826d19f20204065802f07c60f0409880671cd21a6c1988de90b8222d42e28df51bc637b41ec83fb1bca0ff46ac81850e8e0a147ca8dde8783183c9aa43318822096c67c802f0b561984136808d0d6e19542e38deb1df637b46ac83f309e604dc372425b84b60cc41e0838f072a22ac6f143c18662226412d82531baa021404486b700ae088430982ab12c234bc01887530036013c6f183c1081a3bec9018df10d0a37b46e888d102f60fcc13d9286878337546fa93a107ea379419e83c08ea70ab404e44278c22184cb0b92190af6109a1e0c3d11222163c3a9880507810cc612d86b7055637a42e08df504b6094c6ea80890cbe17ac198489984b6094c6ea80890d6e197c2f582ab01a637a42e08df506630ffc34693a10aae388c0c48de5095237b46ef83311afd1ade15586b7019636846948cf48d6f1adc44c8da11b7232ee12788bd197318443098cab80aa0df24edc0530241226612d8da08d6f1adc155823511312586025812092230f44ae34899806a183c6d08dbf1a520e5467a80a30d564c2c033813111311ade02b82ab116a36846dc8d29049e00d445e8da90b82373413f8cf51b720f8c35b93c11b760f642c78c0a8d6f17046e6823508424f0435b8dbb02f60fe41ec82a4916b184430983a506e91ade3088661055a16ac67287e301123a1a110c6110c1e4a1435b88b505fa050c6d086110c260a6c11080330c1e22d417a82cb0d6e0bf4098814301f2006415689db12c224441098e8293b7032c04e8cf492c3183c45a82f505960bf409886b702860884076865f0c22184c4b083992bca1a6c96789db1b3a04ac6ba82130a6a27d45098471140d276e3088e3f1b91258630788b505ea0b2c17e81310d6e))) (q (ReplayFast.packedGroup 6 0x102c2068ce71e990c8e6768cef0b6a3cd407f8101050a03dc7a38085004e00941c68d5b071e0fe41918f51059637e207bc5b51e6a040407f8085004e00946778ced080a03dc79d8285071a356c1c78d5906473ccc0c1824f01da04bc35f86c5241e4bfc24886a106463cdc0208eb10d66089c1128005053e01a2359c5b31b4e3d4207bcf330306093c07681ad05a21f4c37c872d27220c8c14f80f70dde483c09745b59e66060c07686d702be122c69c80ed1e66060c36b815f049e021424585b51e760b440d692df0bf20eec35945b5810a093c799818300b2054c69d8845241e38c43bf8025193e3d446ad8551243a3d1c2c785b49ab73ccc0c1824f01da009496f8d59859607f264fc2970ace327a69dc0251a7637e46a7c2bf264934ee7a883f91a7348747a346d79e66060c0428059049e1b4c96692e7108a1b5c79d8d3b1a7135267588d45892a3d3a69dc2971a2534e61f78f33003e009403280c7193e159c7a883f51921327e10082cb0bf11b5e36b849127721b4c99781ad05a21f140f6829f193d34c610a8f4e9a573d3c379c3a31e950a162b185690c05093e3798271004a07e43798d2b1ea20a141274d2b8de609c40128d298ace07ea379cf3b05023d0c13884db80ca0caa141c555050608340f786f30eae136a693c3f507f23d249c28f469a4b0fd414292f69a430824ad64d1b80ca0cb268cc28d268107c6168920503e126c61d08f4e877b08347a7423f81a625c2032c9711e9e08fc79d820d1e6e06240c58f331e6a3d0c1688e0f13620ef4362920f000a087435080650aa207c2687c6630ba133ee0688970855309e41544cd581a25762032c06500d6034c1cd8f49193b47947a249b183123ccc64e8f3492e3123c758423f891e08fa127ccd51e8508fe7588e0f1e6e062c7a1818d1e9a08fc9018ce6847f3cdc0c58f4303123cd41278ceb036606ec79c8f3d0602238c0cb89b9136213040bc86e10dbe192c39c823f12e24d64132424f891e3ac47078f4f1d6205ec0608cef19da33ec10982151e9a3ce47a08f3f24f60b8416f82cb05c63ccc7a18f37031248cc79a8de1049e327479e86bf06024ae480d815f0ce23d1c24590171ea133ee0c68f368f4b572c0428f3c893307840638def04e20a541458f3d1e763cfc0d68cfb03de1bcc3d28499184f163c68744db850608341f7840b07fe10147a68f491e8e0e8406984db184d341606989a48b03342479f448f9e6e01062478f4f00823d040a386f51e72084479f904505c61b3a020cf411e9e123c06f80411e9a06340f0840b018e0a5ca16814700fa0ea42e5404180821602673c6711ea11a161d495f123b90106247840d0082480a2c0cf51091e34643388f42891f3cec7a780df091e3d443428f3f19ce0b5403e80751e720e3c02482070b011a166738f4f0416037c03e8d1b071e0e9c79c8581ac821602247cf3b1e9e037c342848f19ce01f468d83a72c8251d468246859e763d3c0f0828d1e6648cc11a840d091e388c0eb8f3d1e8606240d682d10d0a3cd268ccf41052a0b84821877899870e3c1cd838d068a3d12247c40d01be02347ca82931e86031c14081891e663cd416885f90d8a087466181a9091e07b267dc1e10aaa33ec7a84cc399863ce2376cf5107ea03542a882711e6601640c186ed1e760a3c79e8e310efe16d42c786711e8e34647a646ed8306016416886ed25ee4b7c997800f03e51bb6005800d0dd934661c494a89a2f171479b4d139ea20fe4687d3a11e8d11be6198c9308de31da686c273046e0a9a684c0e51e6d32ae0c28f328dc733548e7432583260c922a5c5551e9d123e1038f4e83af038406341bf810a09f497b41a78696372a020c02103663ce465581bb003601e47a781bf074e152cb208d05285a3d140208f3d034e123c11a81d70dc64c3479b818b03123d0c3e28f34891f06cc0dd801b195601e47a781bf074e152cb20848f1a0b3cf479c8f3f04ca08dc108897e99ff02e403c4cf9831649a267ac0d300d1339e0a38f4089131db42444cdf81aa107a66cd41300f133561708f4099970e9c3f447d1810a1f42661c6f51e8132ee12a8cb983c23d3a655c0df1e6d32467038f3689b7136c20f4c27810e0fc49744b239e66383ca014b21841e3ce2587c6711e99254e6c69598927f527c6e0948888e711cc49f8c27090211ec4a949938cea185c648498b887211b2488cbf108e22f82481d30117f92346b188be0919b22f4590831f16e922f618b8315161d22d65918317062a2c42457c46908d606f2455d0b51dba04dc80c48a7a962226644c8315101e0c5ca794899a9de11c458f831f16e5201609b81391f5d1ade0b481948d0b356c3e245e9888211b221bc0a32815109e2388113156910765f3811315750dee8ac8d86866357bc7e4425b9c223ffa110c22120060f647a4422187ba0f447a340a3814608844668cb71316028c66582218442183c12d82fd028e34ac181c2ff1b85096e72e837b0443088430982ad083a57240a08db084a7011409041338c220c0a055c01d0719028e055860f02660bf4051805d0442184c4b0814a84630174082814a8157183c09982f505960bf409880a304a6022412d82210bca17b415682ab046a050c198819704624a9c177942d07de108c17f8d71015639bc74d80ef01a6389c04292e08463197c32a85eb1a66) (q (ReplayFast.packedGroup 6 0x123c758820919f606a40f88f4283530ffc02f848f1d6201040098f3b04120194036c4991e9d017e689805f1e9a01040098f3b04ea33ec2478eb1041207c465d8f4280bf01040098f3b04ea33ec2478eb1041207c47a1806507e60fec1fb8f491ea23d1c14c92d0802706a414b804127fa06a4020848f1d62017c6988271052e3d441478f3d052a3d0c613838f018a33ec2478eb103de004c34d806c8027021467d848f1d62015c032930d0e7a1d1c0c3817f1e6e0c847a68f350a0e13bc11391d70916004c1e28f4683df0a5c7a883fb1a2e3d3202fc1a9051e3cf414b8f51008233ec2478eb11e9e08540f78f3900be34342c787091e8e4c2caea84951e8907be02081a91e9e123c7588215051e3cf41388cfb000a06cc0f795b91e8a0e6c24a86a3047e1a3c153821b136508fe2478eb1042a57547a2839b13c107be0d98041091e3ac40d48271018a02f40028f4703de12547a2805504030d1401541a983523d2403283ff1972031a0d4c041053a01947a781e1018e0a1c0208411053a159c2e540419e7e01047a740a5ab961c84136404183c202942a881a91e7608042478eb1047e01020d4c0a503c201942aa82a91ea102960f0848f1d62019419180a5041a084c79d8f391e8250b48f78f431ea2102c58740a586463d440f0848f1d6201941418f3b03521f8c0638f3d014a448495f869b00da123c3798eb085070a0c0f08065071650b2141c1e1091e3ac403282831e760a24346823f1e910c960de81fa85070c8c7a881e1091e01940d487e3018e3cf40529121257e1a6c2478eb11986123c0368eb08353123c7588283035a3cf49d381a91e710c8e0f0806505530a340aa40ab80f23714055429181c61a12143cf3f19f610342028f511e8e07ec0d981bb1e723cf41088e02847f093c7a683f3047e38f479c80331e9e0e8410980690d4a1d5c20f84f31e95093e032840b049e0a246848fda849f3d2c1cf8cef19da3cfc4578f331c1e1b5c34d92cf03fa07ec1658295025a060c7a1420180ca1aca0f9c20919f64c2c036ce0f00d907c67998183164502967588f331c1e33ec79f82891e760a2c7a1820d051a3d442aa80a503e107be03286a30d1e1a6c02b81e1018e50b414b82951e7e3d447a18cfb042a1a7c18d82a8824b22bc0fd40f78f623d0a020c3ff1e9100162478eb10082154400282cb1e66093c00f80f71e760b447a181f3014a06140be81251e9a3cdc79a840b0d5a388c79e8f3f035a08240f792bf0d3608020f9c0f71e763ccc00282d11e86093c020855103e6123c75882870596346a143c28b05223cfc79e8cfb04121f4207bc48f1d6207cc00282cb1e66016401293812b9607e47a78f3f1e7a0a5467d82151e86060c07b8e3106221a3cae841f392e20a1c70781f2850f0fbc00282cb003e00940328287016e3d3c10a820d1e7e50b479d428783f20a1a0f9c1f301520806695806c83e702b479980ed0b19010679980ed004e01041c682011e920ea47588e0f03e602b405493231306195a0f9c02700820e341008f4907523ac41d28f45006a383c7a7838f1e6603b400f806506463d340c2932303e6483c06480d10d42031c79f806b0512083479d432384023d2402080051e66007c03283231e7e0bb40748f43285a0b4479d4323804e01041c682011e920ea47588f4f1e66007c0328cfb042a07cc0c18f371e86381c12a84991ea108060138041071a00141658f33049e007c1008f4d091e3ac47078323015a060c79b8f431c463cfc1928f3d1d623d2c11f838f19d63d3caf382150d461a9434787572c220a9c20f841b0b4e13d46624323804e01042478eb11c1e08fc1c6838f1e66093c076932303e637cc9078f470d420d4c0368287877a3cea100c23f1e6606141f9897103e7009c020838d071e3ccc12780ed1c1e4c8c6e7920f000256aa020c00505963ccc12780ed004a031405c83ef081610141ff82011e9a3d1c7a48f3b030a021c11f82d11e863d046e781311c163cda002cf33049e03b400283ef081610141ff8f4d1e8e3d240c28087047e4b7a002c019008200147a481f326be3ac20f9c1f31e7e33ec7a58e0f0646483c3508f4f0746579a0f9c0051e92007c032828701d234646894005804e01041c68551049e08fc7a5848f1d6216cc1918e0f073e3cfc362920f0b6a08743508f3b00ce00140f945b39e960c8c9078e0f073e1a8436b4041871e010490786a1091e3ac42d98f3b0b6a3cfc70786d68ddf35147a246d799f6579c7a74657874a383c7a793d91e890d4e01283f507e63d447a68df9057e195c1a981028b6b00940328287051216d22d9c48f1d62010490786a10d8a08741c7824f0dae16cc79f80a9050d16ce1c7824f077a16cc03446d7841234842d9c00503d9010679b80411d620c8e79980ed1c1e04aa143cf3300b2093c076802706460a34144828b050e3d4479d8f431e7a060c04287d325ee08fc7a485b31e9e15542e7821d07521b147588e0f054116ce1c68551025e4a4c2e74323803e019419140f7803e019407b8f3f0b663cec24886b39a1250b22dacd271a523d422d9c4911e660b440d680f71e7e060c0428059049e03b400f80650fa61be497b82270b663d4414683239a12031a07bcf330306021402c824f01da03dc7a383231e760b443e992f707e20fdc79b8f490b8a3d32191c3230923) (ReplayFast.packedGroup 6 0x265c39692d6904304641b784628fa718dc57995a11a2113f623f8d1122be1efc2d787870b96104427e47a58976056ca5644038c0e4baa020c40300811dfe30c86348c6f19f458087d30c6e2b243bf867f0f4a11d457087eb88721b5c46547d38c6e2b2426684c915c22b54575847506b6463c3b187bf1a2118de212877f0cfe18dc331850e8c6f41b433f84250efe143c2648aeb099a2b8418e8d010b8e4eb40728b010c2e20ac31b890d11260552191c61306451f469cb95148f4b185c55c923f0f821ceca8a8aa88eff2b5433e8b0109a2138c57584b91552056c2a5831515711cb618a8aa88e4f044cac84709822613140b947018a3247840a540ab87520ffc0718289206e02ac66c80170c52388c2ab956f08d9093604b84c70e020932379d4c104c91bbeb0a85d08ddb10ec2718261068e1f2a371c68124b91b5e8f3850e8abf16bc2af463f8c4e18fa192c2e905d60a5419246b3868a0de2356d24705ad1a7e30d86898c0e4dfa342c1d10a7718343ac864b0e621c5c29d466d8b4a074c3c6870f0a774a8c29d413d80b2015c09e465788fe34422dec73b2a2916d65f3863d126516ce1ab810527a9165625e93f88b1b1e9c17a45818b7e16f22acc5ff057e0af47bb90868aa3093c297922b2025152e92d87d90e461dc46b7830682c7058c0b48191095113d627a89eb13ca13d41ad89dc89eb48344f24365842614d4035908506c9136e0d686890f8912d607e935a893316543938304892b4b6c73544919ae647c2247c0f90312499a20fc19f2169106ea878602881312d426a8e3509390fbe2049024878b2e5c56b930317b50ef6238885c86a7011c03d43238cfe2362190c60d23b50816190912921ee0814798432190be3bf410990d685c70b8c410882685c74264771820521410aa6573898f144636dc574428f8cb6199cb12428780a2011c0a7428385be07d48f796072a06069a127c027235d092e085810915b108fe047829714f108de4b18956844f4e1c48641f3811e101c70c4005800a3e1c7b982371f0504e678781f31f6204e476541f3826e04d475f41f19e563cbc3388f1483df0acc91e41ed898a044c82884588353169c9f3412f8b4e025c263824a824f16b42a640f78be217cc6a940ada48a4932036c21b2bf901a626284c118d5019630594de80bf0fcc0c3874680830a6470e401381f2499a005c881062e0c7c48f4005800a44bc11e90e0800b090411c90da80033cdc00980e51e7e000413b8f4304e63cf413c8f5104ea1b8c79d4001802603242478eb1000201040028f371c0e0fcc1fa800b1e9a3d4479d81f101ed001602f8f3f091e3ac41048f3b00be3cfc000848f1d62001459040418026342400082cb00823cec0568f33002603242478eb11e7e082470792648083004c648800b891e3ac41f983f51e9a3d442b3824e800b06cc00980b7091e3ac40fd80051a623cfa002c013016e019469385671ea100060008013016e136a000c0130b0200042478eb1000a083c104806d1e7206cc79d4005802603242478eb100ae3ccc7a18183000a4bdc99792e700163cec16880eb001e04ba005c001091e3ac400580331e7206cc009800d816e07e2005c0011e663d0c0c1848f1d62015c00980c9000a1d1c34d80b71e6e381c93d80691e7100160008f431e66004c05b8005010a021c0068f3d1e8e002c79c81b52b723d1403680410d364afc075927b1e7503ae16881ec80db004c05b848f1d6208240fc8f3a8083004c2478eb1047e3242005c0011e663d0c2478eb1041e002c79d82d10fd5002e3d280019e86004c0208f3b00da03ac7a28c91000a021479e81bb010e3d1cadc8f39001600041658f3300be3cfc034869b259e04ba034c48f1d62083c00980c9136201a2075c0130b0201b40058f330306004c648829d05963ccc009848f1d6210441ca80eb03524b3c093813103de1a943ab8cdf09e2067a0f7c48f1a9106a62478eb10d363512036cf330306004c064848f1d62015c3a3869b0352017c03686ef1e7d06a6648801280db3ccc0c1848f1d62004c06480b3000a33bc676805f1e7e3d0416f82e300da3ce4019820f13622692036c1b3034d017e68480128083004c7998f4301920014032855902c63cd2009c1a90026102c6558f4c802707bc7a181a900be123c758804100263cec10480651e6605f40c28f351e9a022c12a806d1ea107be0f781a983523d2402f804100263cec13a848f1d62082467d8065044e3cf40f98f45006a0e5411f89a50d36021c00692bf1e8e07b42028def1e860b4479941f3844e3cf404681a91e92017c02080131e7609d42478eb119f6015c032834503e64bdc0438f47080a37bc0638f4305263d4437680131e76152c3a441f3844e3cf404681a91e92010403281f305060e346f780c71e860a4c3764283844e3cf40328491043e3d0a113c1a91e92017c02080131e7609d42478eb1041233ec02b8065010a06b43e88e3125ee15449dc930b047e3d141a281f31b66409c1c68f471ea203142c79289044e0c543368f4283e7123c758804100263cec1c781f2847f00d41ca8cf48353017c02080131e7609d42478eb1041233ec02b806507fe06a47a781e1018e0a4c79e8085047e4bdc3e8930b0aa2125464e423f83520ffc0328f4f03c2031c14c8f4303df060c79941a99ea201040098f3b04ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7a6ddc7f915b536de6db87f92c6d36de86093652a8536a6048829d04c901a62f491fd09a2054c83681ed00d1369e9b295389b470c543e393072632176ca9c40698ff24bc403487890d221f1c3e487d9245a4c6436f8d9717662aaca428ba29b2f364c18a93292a71364e20e936b1575363e2608b8e9b1b087c13245178a2e0262639c6610ca631ca6c4cd89162a52c4acc4d89a69a3d845bd4d8189824af26bfc65b0cca35ca6bbc9c703a22f826adc1092a2a24ca612c565062a58da4e8c5e12481253632d8665184923c62ff83248ff7273ca1189d08acb1314a0741eda0da07b2254cb8b08e22e3a0f6c5651ab613b427584a90882199caba86610ca6196c33281ed28a623c44a68ad506aa1fec634494d8bfe0afca5548f18ca619947c28e8b057e3dda0f6c565070e15946ad84ed09d6110433395750cb619940f68ce5070217442e291dd02964e8424a41ed9ab6138c0cf88f1023a159427684eb03da110433395750cb6199467283810ba247744a64d758b0e088a3fdc5c50c5a47f43fd8d7505fa40fc0a54d758ff60c922b2c4a91ab6199c2b28e6b069a13ac1e4456589da18b422086610ca6196c33287fb069e54646ac8565273217224a2c9410b3a25126b9cce50b9135be5f185b117c9356e94f84a89ab31984329828505dd354e688841c9aa326ec2ce89be9a930fec54a4d458fa2344269dd22f0e1134e60898932924b044c08489249a6334a439640ad815a4daa695c3a9029534a60898ba09a4f0acc18894ba895307b4478866709522c645e88aaf16da0acc089831f058a1c348e29319249a4d3426893c2895307b447884a916722a245838113276d12a62548d1389a2223a639c28505d530966728d2695e70e7c3a94957833e0c9c00590ac91e32bcc3fc81050cb61e9c47881ed12ae30945c88c558b3a2e52612c1ed184a31549db8bd698ab4dac38b87c103da16749de838718a93096569859d0e592bce478866728b62bca4a6c2fd20ce24044a6894f124612944734af3888212540b195d308c9255e56b8b97276e2f6a478c66728ae0dac4ab945311e1255e333945706d611043fc8957092a52a4afd49f985fa0c92478c4412aea211667a8d9083db344c0f687f90cca55a433394e108821254a54841288df0f940bc441388821f2a0f6d06d03d90eae16e832683db07b4689859f082612a41d584e308dd104e2548c25075712a427584410cce55d427184ed19ca199432d85c9108a031c2dc829704aa06846cd83ab0bfe17c41aa82ef23fa0a4420943ab8cb6366c22086672aea19849f9908703b60da41d595d52a621254209c58d029a04e444488f087fb569c86041ed9a42344c2cf83fd03da27e432493ae87fb104c220866724460ff40b144139a42344c2cf81ed15e627e41b483710882199caba8661082607142a1953121522d3a4fcd45528ea2e8463981c5056a27e42ba933495e7344c6948af328e934a6689841315e7071457944138cce196c3328549286247946a88fe5082631a2693c6f30b9107b66908d130b3e199c5df8c77056a044c0f682c506ae0f9438a90870dbe0d540a98ccc9a43167c3964d1b862a1c4a689c4a909c6344c2d1859f2c8e1cb46468c99157231ba254c4410cce4e842544d138cce1fe4220849528b6117c68c84eb1a253466333865b19d257ec12e8957253e0e9c2c681509a2f552427193629a271104333845f0ff2523c24a4d0d862a4e7a684caa5173a2eb455c8bb89a0717d42f685fb0c02562a0acc5a70b46167c00183db07aa3dfc7cb8eb51ef23dbc140815899f74a741828d07252644820b1c163095d03fe07f816899eb045c08c802a8fd713343f5404181ce0102075c28101d51f9e30987e6894b15ec2524cf1810a583a677c0d12bcd33b60c68da2999b13146664175898205d2675c2091c5d33660708cd899cf032caeb4cc3805e57da65dc1352b6532e62658cf0995702047ac4c9d88725802648c0e7008207849578dd71c91309e06e863a9647190ca3f4b218c2647aa587c1b52aa92c0615f82ea95fb16acaa54af98cf638223d9c60d0f652bce26293c495d71834a644ae1826a548a56ac6431f6929d625b8a7495930af4a374ab9898a4f92554c57926dd2a56899914094f310e453c8a951ff6118c3fc89b11f3205b483d8189251d2a560a1916894f329e40a08117028604c42688439152a029c9004a9597261344247921d0b2241ac785902f22ca3e2468183f701961b1c90787810d421384aeb84f30732459c8f3916294f3134421c846d0c52364423186630cb2479c53c80c318d129e621c846309a2364491091e7253619646874a2383be078c0da960893cb030c0d049b181b218ea4cbc6070c1a2bb24c1c3a51a7925c6028925092c70a2470d4957823604740299456921b033488148d9831e37ba445c293045917ce2f9928091030d1495d482b897e0d84238888a8fa727e42bd8c6e8e5b18dc5798ab920da2c0441587d309aa2bac3969361253e2a5242fd515272e195a396c63715e61f4c26a8aeb20da2c04396847b08e22b24570838709962bf4a70856d15f11cb655c872d157241b45808ff720da2c044158ab90c6e2bcc2388ae12c0a2a549a18ce090bb07ec71e85290a9121162d49618905713443e94827a0da0bd23e9d06d16021f4c31b8af308f62b241c38afd1572) (ReplayFast.packedGroup 6 0x1be624b83f72266341a345c13103561f1437c930b25ce3354683866f9d9e051c81943e3a28643b482081ab07c6341a22ad19d232a060424b83f709c21dec9738d07207104a60058231026213c40348129233a060481c8d07243a1b1c8ca8781047f125c1fb84e08253002c32d86670462223428995f5026208fc066812908aa40cc13b90bb07ee461222ac12900d248748be4129819a09dc0bf829d0016196c3338231111a144cafa813109e201a40a1814707fe04a43378455243a54a48208f2121a6447a337d04b1e5644748934129819a09dc0bf829d2b6209940d99203243a04a422a816d20151156041849707ee02c485d80571d9d04a68208129217508fe13b81311f4e3e440a1814700023d5475b8d0701a2483c85d86a107ee0fec3838f9f1f5608fc7bd42318cde08c47c8800b0a0e08c41a08150846319bc28380830376002c098806908aa015c1188f691f9e56bc12b826304be258461390c7214a425c85580ed218606ac0198ddb19a9115600585070cde1a2c08285070016052c1a084548d1704c403487051a0e483c34588af028a3adc12b82631e0206ac77648af8002095c1318fe103563f5a345c70501e60164041868b028a22ba345ceb72b5e098c6138f211dda1a2c78d48af8106054c72595af04c6309c8028fd70d164002337c5070376002c03482350cde42d2382cfb7028a3b3a337c0910a0e054c7258131028a40747708d070d7e483c35486a10f52339c1c784db21860f6490e90c689b7488c4ed445582a6392a1d5c62d25820dea0ddc00b046a43ec64e8d950cb61fac28381bb0cb636540a287eb0a0e42d20ddc6610ca606ec08b843908d647941a283ab23c6078486543ab82a2045c09883ab09b633d40de81c108a9136e010808d05820b7c22ad01d217a429426d909e837747f482c400b80d2002c6ca81bb0cb6199c64e811b059e143c00f86650ddd0cfe0bf817d20710b3e8ef8a788377365464e811b21f6199c33086530cb6144c28c846b23ca539c29288808137092c4a881131209002e034800b09d24a3c08e86670cb6026c93a832b043e066c14c85191c9656bc7e7822720b2056c125895d214a43342c790c681bb0fe496f409b80d2002c274928f09ce0474333865b046a037428c819b0192037c06c80e51cea0b3c7e18fb71fce3b140dd82771fba0b44104809b0bf10b3e1138315059e042469c42cf956623f422a8ab0844f360449288fa837719843298fc31f6e3f9c8038ec5000205fc02c8277005e042c80281bb23f21ea480786ab25ce22bc64f41bb87ba4094800410b87ae345a06ec069251e04748ef8e4b011256bc12b826304be309c06e80c702160a5c7e79059217a431c85290cd0602163c382410b9f9e416404180f1203a42f486390972156430c84f8059067a00f41688203059d002e08e80690cce1984329865b067e143c2898b730186062c085866f0106002c81c8e7500b203cc68395af04ae098c613920f232a44ec874919103561a2a005c6530cc20cfc32d86670a1e144c5b980c3031601a4085866f23f6570408e800b059618b4177833b0376299c8df900b02da3e9cad78257236645242c7822694cf01a4338900f209e05b40778a671f561afcad78257257246dc8a68301203519be8fd95c1211a41ec338800b212218b4177833b0377159c212838c8217199c32d851316e6062c08e81bb211a41ec7e1866f0ce204240858d81298a2ac20ddc6670cb6144c5b995c1031605ec08e8d1902b6092c7fd900b062a0c7c1808671163a3f84807862d05de06ec9014d199b023fec7db8d1901e62dc40af83171aad3606084810b153d34668058497243a401268bc3f1054933f625d81730dba1b64916923725852dceafa819b0a2529e621c91e71195203e09f806314091a5e19a87350e6e1c3c3dc8cfc89d74144752433f8cce196cafa92ef0a2507b619f810b02122b8a034c65b0cce01a42718261088211b42878629084a36ca0b7cd171b2901a683681ed0cce01a430a86290c5a203c53c816f09d6181c2608f232c96100c45a87f70ada538446644eb82de07b483680690c5a203c53c86070c2a110433384eb15322a142608f23063e4c1c55687f908be134468c44eb8882199c6e08b030982532a0b7c1ed00d218b440784eb02de2dcca228dc489d707b483680690c5a203c53c862915e22a8c5478697132105be333844102de2c3427594ca82df37149db816f260529e633394b114f22bd45d98bf716c25394ad284d119d236440a981052b5129e6a5883270916199c53c8d812c962dec26082b528f249026c0d64b157529e63068e4d15762a5c17b888f14f236d2407c0690c5a185483681ed101e4bc46e5866709821e243e38735263236046e6930709a233a40a98d892b324af42388b6e9b9b52c445392bc9b974bc46e58d81ac9652c44538d809b972aec6c084711561203e0f6906d00d218b49788dcb156a2b6c40784c51989372e034862d03da53946e583cf1735372e034862d29ca07b41e780690c5a41b43148c6b18ce2d2434b89f29b93084431a4dc5856a50843fc40698cce01a49d08e6a9b8318342608691245a4d743fc4dbba45a364a6dbc1bd0dd513ae2638b8e80d307b422086672aea054c2f484d109d613b48fe80690c0e36dc3c487d9218a16bc6bf4db7898213146dd8db70ff2)) (q (ReplayFast.packedGroup 6 0x71c34140ad863e0894559811301590896262815b086208c2020c4d10cb613a4193928f23ea0104032cb7b16de11d42128b6a808301045f78bdd163a2acc18f811321c5010625d815b20d653bc18f8431150a12740898d8b0ee5002e32d84e90082199c28c819902621344034800b044a19040a1814700ca087654c8b712c662dbc10e811308621c3438a92370dbe1d8c24d817908ae0f645b64065846a01a400184e9064e4a3c26884f100c908c691c929c80cb0194a778bdd15621214118815b0ed6043c83c8ed10d42379a032c065150a2c74038c11300e1019618f8231089a044c559815b00ca1dbc83c8ed107c22bca118cfbf1ff23ecc7608d07073e1224363422596f62aec5f78be7164e056c3848ca126990876581959b1531002e00580f18cb619948ff40418cb601a4268863d008203c20d5c15b0976152a078cb7b15762fbc20e807182b633f2020c6670cb6146427484e70332002c063865b0cca4eb2005c1e1103e212c9a78876800701a4333865b00160a3c001850f0a32139c0cc80410c7a01c407881ab16f62a6410e907d16dd087605e8c9d1b2a43ec0a18345043906ae332806900160a3c001865b0cce143c28c84e70332010431e807101e21344947813104ae06ac8af85af055617320d5c5b515762fbc20e84ea81e34a3c06381f303c2212c43c88851dd6056ca4b887121120f54840407180160a3c32d86670006143c28c84e703320104034928f0356095c0dd84d1026201c40a3822506560c540788ffa844b196c0018665044a0944963422580160a3c00186670cb6143c2738519033201040d58069251e095c0dd807104620aac13886670cb614640a3828f251e0b2c0988225068609cc189827d04fe0c047f090291e02451c13190fc84ff405476b90611daa0824932427da0d20c048964273a0f6466c7fd903922ae3c5488c826381a600c41048cbc8463196c33282970dd101c6005828f0cb6199c001850f0a32139c0cc804100d24a3c12b81bb029e08c4021c043003a0e0403c4043843e0a1c03880432a3207dc17292af1b1908c60cc823084af066464e8d9521f6050c1a2821f04630cac063808d03c2423a0d5c00b0082196c31e862d0cce000c28c81990a1e139c14781ab020a050c0dd8c9d21f60d1410f832b018e0ba440d948d10d1087e05e821da2b20eaa0ddc14303764abc195821f052a485415f896124ba09920ddc1430cc2194caaf82e529ee56c4090896124ba005c4b182648357002c020865b0c7a01a433380030a32143c268828f251e04c433282351b2a06ec10e82730b5e08c482490892336341c0b683190d7e3e8c97f825704c6451c0d590f084e7457c11fcaab02262e8a118c235044a094412f8259195608c41fa823f04e605b47aa42739a0e05b435f8e751f023dc497f8319035706ac9c8423fa0f640547af831b063203bc0678dce84633eac0b69090844b196cac1421da55e4e0c19541bb82623f0c7db9007010605f468392e7241e06ec957832b1fce09c414c80d521760fd480741bb9f6e01640988ffb03763b140a38fee83771a840698d25201e40340f083a11df633bc7f340418016000c034867d008104b644781299506044c58440f1862a545483d919b20723c5439a8733010603c419f80d30e46471433c867707ea176c6e7827f0609010632d828f064e199c28c850f09a24a3c3328041025a2c0c54c8b7b0566186c0948712825b223c58a861722be50bc9ab4041808256940208d1b062a2d640ad907a808301045938a850c2e1c4c15a81299dfe04140898d9529dd010602081431b2a0c7c6de841d1ff5010618f9168800701a4005828f251e000c838804100d2002c147928f000641649578003001601a4147928f00820944832907b04fa097c6558f5f026217140a18147211a3f0c80a85911dae58ac02c921d01964b9c0949080808301a4005828f251e000c020906920e204b413b827520f60b84830412d80d2002c147928f000604b476b814720b104b6034800b051e4a3c0018041202a0b2c834813101a204b483d82e120c2082482c92650b8a0614846412d80d2002c147928f0006010480a80590c5a0b2c098830f0306416409681990b8a4b9c84695c107fe0bbc90e95b1210241941fb81be8083002c034828f251e000c020907082530fdc97b40418cb61632001c1290006002c32d86670462223428995f5026213c4034921d008206ec15591fb07fe031c011801f002e008478984250b82537481541bb87fe054c2c895c1026218b4ab882ef028650b40f091bd201a41348da849707ee2a52094c0030016196c33382310a2604c42788069243a4abc020d16122ba0f8c81640038016196c3338231111a144cafa8153037604c42788069025201041ff921d20823e5468391430d8a087419382cb06560a5414c911f000646dc2d885ce808304c41ff8f9508aa0104825818107ee08fc3be8cf10cdd010609883ff1f2a11541398069046a05f468386bf0d8e483c97f8781047e01041128cf11e56051c8c242258776056c11240418d160fe48df8041002e007c45188230242044c805468b9a0e483c0be8273217633c40668f2b06823e9a22ad14920520f8e0c086f88253002c333865b0462144c09884f100d208d409495af04ae098c22a817f07c61c1434591490df240a2382d0f32042) (q (ReplayFast.packedGroup 6 0x152c274928f09d6010c165800b050206640dd8fc48503066c993811d019249d40728ebb1f5a3eec7dc8fbf026e0824140831324c91636034862d0a9613a494785070b191646021800b03da369c860458da3ca43ec2128ca507c60a440a590530cfa0bf2092c62d0a9613a42758125017a0a5c6bf41258ca6198431681250a97199c32d850f08da10942218ca489d7199c32d83ff248512160ad848489130cacab8448598c6044c5764455866a4e5c9be4435802e007c05e8121065639e2219d2ad1b190196032854687f30c549db83350e6a1ccc36d91c524b60eae8f88aec860b056c04d42278316570446b40438cfa010a0e7c8051d79010e034804310d2215425d81cf00e301c443141cf83c2100a038c59f10a1010e03481cf09a2010c5d58aab097601c40828227177d08c62d18b96844f18345cb859f13a24762038c043155618340348bab039e13446ca8ba308622efc8ec8b968087010c0e786670cb601c428c84d100d2198432983ab1b2a052c3808227046217fc292903e8463199c034865b0a32089c1fc8126844f58cc1138231060a34c42ce9573080636742bc89b287f3038c6ce80928757010c0e7807109ce13441d543bb953e11d454d43ab820a199c32d851900d21984329822707560eec6ce83e3071a1494a7b925d024d0f8e013801d02410eee4ed95db29ed0eae64e90fb022e0d0e6858256860b2624550872d09760c142cf8a9c860b100c2bf8d9d1535089e118822713122a8439684bb0af61674201423193762e9c5db84bb0462094e2cf8b908463100c2bf8d9d1709089e303963d136e26fc6a884bb2482100c2f085791b3a47644ea404385fa010a078cbab15562ee45df84bb0b3a52f2038c04300e2066417e4071839e01c42e280f0839f01c431686670cc2194c32d850f2bea57048fd83ff018e0cec0e782ef05321094a6e838c839f07dc2128ca480e3010c333865b09d2223417e40438cce196c02184e90a26570474f4043808618b4330865300e210e464e8d95049e4564639832480e3196c333804316e6139c034928f046a04741138fbd00e23afc02b81cf0a323fb40cd80d324ea03640728fe900023f8c0bf8277005e042c9898fea839f089c08e85071f9101c608e8227264e3f22021c6610ca60a3c1188071039e0afcae0825309ce06ec0638043029d094e0a6825302a108c6333865b033214640718150839f361c38f921480e318b421c8c9d1b2a43ec08b82570a5623c2005c653001601c40e7830100d219f46ca810521f6327411882c50e1a1c5c98c87c10686448c5f7888506090d0e9be8b7a86030ac415982b5068508c60e780710016194c180823105620acc1a1cfc7160508c6034800b06023654082807104c60b14920870d238a08c419fcb750b462db2180c1e100d2002c6ca81050ca619f403881cf21f632749b5870d26320c045f7830582b6566412b94b08603002c6ca810500d201c413182b526d61c5436f870d238a490411882870af6168c4e24287a3e22faa13ec27d04e509fe2ce8bcc84fb15ec2bf8bc884e7517c4e6423183c2073c32d86530cc2199c005867d21f6365464e84390cca5384a29854906d600ac67a825913ce0d4ca7b82fd0fce1b5c0fe84d111121fea0e7c07100d2002c33e8d950462073c131c4bb098e2f4a118c10503c2212c9a48884839f073c118800a839f002c87d80710c1a0d5c29281cf03c221fc9048882839f17c421c81ce80e301a45598a9902b612ec32d8653001619f455d881f21f601c4118881f193a1fac268854b063e2a1412bd49b1f8d08c62f890fb0872196c332846d09d2139c8f2821d99ca1742038c65b0ca61984034800b0cfa2aec54c881f156643ec21c862900e2073e23684e909ce15846bf407182b612ec40f8c9d08721fac268854b063e2a141a294ec8083198432994310a4a0daca738970801719f40208be70016196c333850f00d22f74558842517862dbc0ad83ff00e2528c5f194ef0f9e2c6a038c0410006002c333865b0a2621dc28783ff17ce10945e1848112660a3c332957f1ae5010633e80690006002c0208071039e2dec55d841d23e21b749169584839f11d45b58aad015b056c0898d3a80e3002c333865b27b9019668581db0a9d0106333865b0a1e19f40388bee8017000c03484d10016010449a8bdd08f219f45f7404180822dbc558893302b6042467e40418082247c23c867d16f5010621884b702b612743b9922d0cfa364c23c958511f9002e00180410cb618f4005806900ca2fbc5ee807188ea10945e240658976019432d80410c7a4bc426880710bc210c45f38ab102b602b424f81cf0f1226743ec90c50b1e2f920e7c65b008218f45f3806509a2071c185872b0fbe43142c28be4838f162c5f240ad9562196c020863d17ce019497884d10eee1dd439587dd0f921f5c862858717c901c6032865b008218f497884d100e22f9c5588617056a056c3d2849d0ee61ddc3d0872b0fae16245f2407180ca196c020863d25e2000c00584d1084a056c3d2849d0ee61ddc3af86e100e211d420e8bdb06b6115a038caad1782044c66683e508ad019632d80410c7a000c032800a8083002c098806909a2000c02082f5043a13c40568a85163a01c458d40ad8c5e0c7c0568bdd10ea2ac443989c7090a12ec0ad876904621a5421a8433039e) (ReplayFast.packedGroup 6 0x16bcb05412d820a199c6c88003044a2a7c694859f0951010e0018043025a07cc112c47102262a8a0f9c66700864d84088412d8cce010c082800300d236445cd8b9909aa199c0218111059604b2088c1051532044c6c88b6e8087000c03480430596041433381111b22109c5ef8bdd29de088a088c069008604440898ab302b607ca111c4d5035507ce30d923f249e1eda088c00300d2010c3338110824b199ca3c4111820a186c91f87bf0f0e36445ef88a917b9010e18892fb06220aec30d81050c5e181c00180690cce08d46c88c3d00861c3c391878923864a7467083351cca1cdc39981351a0e1c7435f82d725fe09ec0d682230b12178c22681110aea081c9fb92a5070e2b7a088c06902b627c2038c2f50299010e1888dd280172b6c26a8ad8800701a411a84f10006002c021867d024a01c418881f3020a365411281108497492c94e42259ba61c8c94e82bb0c3640ec0ad824b298a223c6a48e64822304146ca92f10622196c333832703da0a3c947825f15da20b4571861f022212ec0ad822508a24d3426884df09ba41d439587230a1e0f1c61387df0c961cd483b8f5b29d60cdc1ed80cd04f20a9212fc485260507ce092800b00e219f403481f3276e2bb40ad934d0e521b7c1d541f3824a002c03880690cb6199c33e825f03e60fe426893dc84bf0c4467041f383c2002c09280711a4e0c4402183270cfa198432981bb03e615ec2bf82f5158a2b1c7f4945328aa18a4292805329e257fa0f9c003001604940388d270376186c18882bb03e61204a8a8e650e6a1cdc391871d19f60b5a0f9c00b024a01c4693898c837715d4a7a4129984e1bca038c1250cb6199c0058071087243ec68986d680e3002c092865b0cce000c33e804300e207cc19380692c664bc418b8129023a097c268850f0a26050c0a08ce1066a33147858733074648748e2916503764d4212fc00b111e04920f9d333155506ee2128585170d04a60058125062e19f40388043064e0bd47f440718016000c33e812500d204146ca963325e20c5c30f823f00e24e7433a4071862e196c33285af00e213449ed906280e3331403886670cb6143c2d78425084635fc1dd888d1249049633e80430016000c0348125037604146ca81288377002c0218069000619f40928a83162a196c3338617161612ec41a866503e6143c0dd825f08aa19d42d78425084635fc582888d0afe1204471425f80d2010c001800b0cfa0494585865b0cce19945418b1503e6097c26f84dd0a1e12ec140948106721cd439b870f0f720b249be81c50a6622f42a78f0923c90a0658a82810f824df421287f70afe266a140ca83162a2c2c25d86e10e2e05e416482810f6e4df4108899a850320cc01c8319046a03341528a830c1a58ec589425f897606ec12f90c483771f7c0dd8cc084bf16bc12f87352809097e30684bb0db61c3c3b8878902f20b142f0849b07b62c1a0f9c00b008601a4001867d024a2a0c58a8b0b0976199c33284d109d2139c9cf81bb218a16bc41a8d7e837718343ec87db0e1e1d743c487b9058a0b249be85e1038a14cc45e854f1e120d5c58884570ae62c24a708b04824b0c540dd84d103e6097c1fe8b590976056c092954284bf0c540f981051b2a09420f9ca8d03562a5a0ddc1bb020a36540f9825182262d1c113c15b260507ce0828d950cce196c2878a97151611d42128a8683770c549db8a8d152e12ec0ad91f10c0e185c36c8491238a4c6433a83090b0e18da092c7290e561dd43ef93690939010e09282510086002c18a81bb084a10ac21186610ca60a041138ac905ba07cc6b3850702960d04049825e83e70c4c0f980c685bb13a46b34227824a06ec21586230cce196c16e835109d2089c289435188d22dca189c0bb033610d216ec1bb08461804092862304a24bc4021800b062a1094215862d0cc2194c14782dd002e078444887e528aa11549e48cc485bb17f406382cf83ee16e4a6e428184a204940dd842b084618b408e9295051e0a0430084450242497400b8433018e07dc1774281824a06ec211825107c61094ac09455023a0a3c94a804300160c5433086531592359c28385e704bf10d44a642518086002c18a8125037618b40348439193a365487d8a79059e22042748041017a078419590be844f089c0cd41f38b7235fa0ddc1250cb6199c28784d10c46010c005806907f2456c021800b0cce196c28784d1024a188c03483f92a2a1cd4399870f0e46471486084851b2d0496316865b0cca152c27484e7024a43ec8f285d103e606ea092c65b0cce0494128866516e6066c2e280b30ddd049612881250086002c333865b0a32144c6ce86610ca6329400e835104d204740a9825f05ba0cc212fc3151ce5094632d863d024a010c316800b00d2152c26883f90cb618f4021800b00d2343424241f385120ab47ed415986560a2c9c141258c5a199c32d86650a9604942c68519037605640f086ee8377199c32d85190cca36543d385d1255e4e8c17241598cce196c2c68519024a18b42a584e909a206ec0ac819b24ea0bbc158867d0b2105662c681250c5a152c27581590cca16346af41598cb618f497886670a32066403484e9251e1344021800b04a2097c12c92af0556339417281f3002e22443bc831508aa368c0ac83c48377000c333865b0b1a146409280690c5a)))) (q (q (ReplayFast.packedGroup 6 0xa74428885b0b465202080c6671b2211fc23d812b022e000c21c845f00a601a45d280f70016181c3298101053a4c7c19c87350e6e1c3c3dc82c505920ac42ed8789164218d4299812d29c22e445da963b04a226fa096c05302ed04063338d9108fe11ec0958117000610e422f805300d22e9407b800b0c0e19843298101066a1cd439b86db0e1e1ee40bc8ead058a0b2404885db038a592c31a82650a6604b40bbcb0506862e12096d4e106ce4dd467a95b72c0904ae21c845f06ae2484a70892312524eec1c3892a822301a40018ba50cce023404481e1109a0994a7081c510a2216c2d1853a82030c3c21c866708be0d5c6c8806900062e9407b800b0cc2194c08a810102f2024409586290fee538408888cd29963f54588412b822e198432994f112e233d40e082648223194c330830f0cce364421c845f022a538446685a318a9040636e9477245a1ee475682c505922c142ed94e10c6a14cc9ba40f78016181c00180690cce19843299467020203dc5518a991542206c0888a9f0872364408b845f06ae04ac23d8a9b29c20d9c54e8aa519ea168c9dd87890c962a9c39a86e10c520ce40bc8971038236a2095c12d066a4bec39c8a830f0e04acb02412d90360c3c08a95508257134492f411188e21e1445440f7800601a4a33800b0c0e03dc572815b02222b6c218812b0db21d6c3e3817708ae0f94568412b80d2000c00580f702222b9456d815b28ce181c91b86b5025a1edc36d812b0f1104b6096862f254a3442096c38715e209444c8412b82ee0f6c5684111800601a407b8ae502b6209455a810128ce199c33086530872364408b845f02320444095871b0e6a1edc0968257151e0aec9bb8990825b2094685852b15de4ef4578412b8e461dc494e8307151e178474a8d66822320941878311022a2a3a07bc0690c5e002c0888ab3025603dc26883f881ef10e4b028a8d06224bec19a847b0e6e11b456087b90c5203dc57493bd15cd04ae03481111566000c1e38d448223000c03494670016044208ac119087218b412b83450bfe36dc67a411182b6181c8f884910db21b8436f92370f161ce4a8a84d5093e13ec1ea8aae8203000c034800b020223ec482890711fa056c08894728203000c0808aa308fe04b454c4101800601a40058101156a2b948f881118dbe1ce4a8a4101800601a4a33800b01fe217c55940ff88fe181c0ad91f109221b7436c86e10f721b2c91b93190f1648fc31c813d027e497c27f85d90bb60e8406984d709a61284183830b010e0f540d7404381be024a005c18f024a000c0348223022218bc00592a501fe010c0cf830520b1010e005818f00d203fc001862f024a088c952811100860eac08a934681ff05a4080802701fd04560ad813120b240540a380ef02563b5c35f80310d7604542188d4508122ad20ddc1bb158e15fc4ca400b824a000c034822302220c4c00583c795ca11c456c400b878e11c45588315001606aa1e3cab513220c541c38af10aea1152189c003044604441898d4515690c4e111811100d20c4c1d5cd4515650c4e034811104460494189815b262229d2189cad906262ac20c7c125000601a4111811100862a3c5458a8d08e210c40ad840881ff18b407f928f0186063c6ac838c8503181c2bc9208844b005caef4223820a199c6c88225000601a4111962f02220ad4021862f0c0e044c5ef8bdd10ee2c6c0ad8281293a0d444e38be30aea186431a87b70e461dc4ade81c78616071c6a142818222088c00180692c5e044c5ef8bdd05020eac0ad84d51c6a127a1d5c5d902b60ad4303849317ca1cbc185858b1bed0a061118113022201a45ee815b00062f7cb1782810f6e18bc6a942818ee239b2112c113024a088c0888be1094a271a111c069020a04443338d910226088c4f8815b2ac6464a111c069020a04443338d910226088c11384a518b9088e08980690006199c08282811b2230f4021860704461e243db822507562d22112c665022201a40018667020a364461e82231ea6071478486070f121edc0899645044a056c62f86191b9227c2111c11104460f160e2956c8757000c45289f306a2319c128c6190aea18d2111c2510cca0a040898667020a3644088800300d218b411187230e6a356c2a4854f0bfa47eca5a83a72c3509460348667020a3644088804304a1088e0898667020a3644088800300d20eac2cf8c37186a0c5411143bb862a11521d5cc6102b6550a1a8c6610ca61994a298f850a4a53e2189c4d51a350a061408d4502210a0633381051b22044400180690502304423a8c5b02b60c4cacc87250f7227cc2bf937c86270c5408842818cce04146c88069022211c423d8227181d0896b228f530c96267414e81c50dc2085c132809102e9044608286671b2204420f9c109124d04b60348003174a2a8c55088fb09aa13e414e84fc822304b40348003174a04445518aa1153e10c40f9835708a61d743c188a883e704440018aa300d22a840968ba50c5e07cc684945513122a9c30c857509aa48a20f9c06900062e94096811115422a7c0f985a3153907ce3038e5b0d220d7c3dc8a9b1f960e1c5534111822626d43338111025a01a40018ba503e62e2c2cf8d2883e7525ca4082110f6504b6333811100d2000c5d281050c0e196c3328d91044a2e6c5cc812d0f1252043ec829d0b92) (q (ReplayFast.packedGroup 6 0xc034946b01e23ab416282c9162a0ac40e281d11a12042c3b2873b0dc20cd419c8179061e0a7404882651c861baa085c4310cca115c1ab854e815b055c005800900d241b438486dd0db248b491b8a752b0a2eaa005c003001201a4836946b02ae03c433386610ca6071c10189c1015a24bc17e810902160b1492087150d9a002c5c494e104622ee2085c43905620acc58a862d064902b63338d91020a01a4836800910d203dc001815701e21984329865b0cca02b408542038ca61984333800301e241b407b800900d2055c32d8665056a080c64388bf140a088c4af80ad16b218840f58311035d088e08493b6815b10e4056420382ae089c07b40ad819a3644056845e838f03dc004806920da055c6318227174506be356833481ef0024001865b01ee1e9c5fb40f781ee01a432d80090f4e2fba07bc0092c8e06bc5f38667038e53845e7820317b6105c1b5837301e22dec0ad8bff110a055c03489d301ee24ec0668d91164e0bd467a811703d607640b4905d20de4704945826904c9080e0049647035e2f9c3338a56838f0024b238bfd038e168c5ed41c78012591c0d78be701e200245ff851d0872055c5bd82b5000601a4b17860d0cce1a449e9944e835f196c3d3844b0012000c0348b7b02b653a4a528dbb0ee5055e83680f10012199432d80690006519c55d8aab15da056c0ab8aed15ea0c540bf87350f061f6419b84fb053a10442e685af1325055e001800900d22bb426a8af481e3002400180692c8e03c457a8aed09aa0024b2380f1155601a4576815b1576000c57a81571ba605fe3918771060e17848e6415795560c5455d40f18012591c0788b7b00d22fbc0ad800317ee51ac0ab8125824a30020abcb7b0c1a26743e487c70eea19cc94c858f180104962cf8bda81e30024b238125035e03c4085d333162903c60349647001206bc5d58003176605fc092860d28d6194c11a80f10e2a1c5c36f87870c9605e48fb83e1172d03c65d584d519fa055c43284390c1a0b2416285e105623a2c5dc8bbf01e207542ce83190f9251dc388877502f2033c0858f7c835f04949db418faafa31fa0bfc12500060024034964728d619949db8bb317562e8c0bf87350f060ce414e8bab0cb6199475091f682ff10c4306870f0eba1e24164845706ae14dc7c28bb8824b00240349647024a097c11f412d9b2231aa07fc311049503de084936b296e002e23e9468801301a407f803901ee0024005812d08f605fc78340cd887203320bfc38f056a15cc2bf89cf1392056c32d866504e63c240e28259058e172438685af0ce504b607f8039001203dc0058003269215fc4e54115a4b24daa066c45f019a581207fc00b01ee4edc00440ad8872359c08a83a524de171a01cc0f7001600249db803901ee002c004800300d258bc9b587150dbe0ad492082870b4616745ec4039800601a4b17803901ee002415a800b0cce194c9b5870d263202b421c94e110da2f140ad80ff060e24c46c881170232342c22f8257063e2c5a056d3c726d61c3498c9237056a49045ee815b038d00e607b8009000601a43338039025a2f1c5f494e1015a2f7a0bbc575139504b601c800301ee0024005806926d61c5c3e0812d02b6306c4598d2716a60d4463d825113f904b607b800b025a002201cc0f70012002c001806900722fc463c815b025b4dac088c70d2632550a01cc0f70016000c01c963d139500e607b800b00124dac38693190072168c00180692a86056c620403981ee002415a800b000601a4891857b29864902004c0f70016181c00180690cce19945d28009022210e401c8691025648b422f82c906ae07140968b8329c22e3c5d693bb070e2eba096c5730af22ebc7848bac8073000c0048039171d04ae30390ee8223000c00580f7001201a45d28b9b2676199408880390951044630387890d221edc916875f05921a649f781c506ae153c5d640398b3e2ec2004c06900062e9407b800b00720444004847102564ccc584412b822200e4034800b01ee000c5d2800908e2196c332812b173e18644da82510aea1edc3de9125262a1c3c3c885df053a0b24101855f0b9104ae01c8069001603dc0018ba50222002423888532a1218bc1a889b52c7a3422088c03900d2000c5d280f700164f1c5b740cd868a546201cc06900062e9407b800b0cce19843298039019a04448738b02822301a40018ba5001603dc32986610cce00e406692f5109608d4165811116ee18649b6923f1dfe1edc3df83010db61b343c3812b123e364408b81191a160cfa095c13f027605cc0bc84ff01a600cc2fc83e10a2d0446329866700d2000c5d28039109610e46c8845f00a60d5c12b8525070e2dd45bc828116d5040621c8d9119ea0d1422f40cd909610e423f847b1b22117c48f8b6b06ae53841b38b6d16ea33d42d193bb29962ddc5648b02807301a40018ba501ee002c080800980120ce49ab87350bb64152004c65b0cca0a7401c800905921c543c38ea109fd002697a869704ee14cc10880cd247e176c16287150dbe1e1c0b981790f5a497c27f817f07e60f8448680090dcd03363db87bf0db61c3c3c381792c2613fc1f086e680731a5c13b92f5046a18e4a3d87b70f7e1b6c3c3817302f2497c27f817f007203341f983e1109e0a92080c06900062e9407b866708f60404426811129c2) (ReplayFast.packedGroup 6 0x17a20d5c56f035a0b5c0d582d9057606bc5e48bc7098209fa0d7c4d30576186c19a84551cca0fec0d787350ada15ec42f85ce85b3181c5c28b6b17060b64b2541ab85ae15bc303867f099a124c2b28bc90b0a13440d5816f17891616266867f0a26143c5e08f9b0b4616245e2456589e20fec269c0ff0b2213f2249cb6b170a223c2b284d10926134a16bcb31160a2c5ca8a86070e6a2ca42d1963883d3133428941ad8ade06b416b81e92a1211cca4e8c230262176a0f4c56f0b820aec0f485e31786131413fc27f0c0e100c2b685851795178e27883fb8576186c19a8455111e531473280ff035e1cd42b6857b07f61f340ad872309c257f43bd932f224107a65e482bb0c36115444794c5035e155426885af03d2095c61445db8576186c19a84551cca06bc39a856d0af6173e3918cfa8b83181c5c28b7f16d613142b2ccc505b3168c5be42d796622cac2628b290b46100c2bd899e835b15bc2e0861b0bb648fc3db87b50e461c642f381312296173c15d934d2bfa0b6416b81ad04f6178c6a2861b247e1edc2b294611e1a35d49b98d068bcf15bc19394ae8bb7176c2e045e3a6c22f222edcd110f6e1c8c2e7934d26c2054c0ad95491789173e9b08b6a8b832c146a28b168b6b2cdc5e78591911e03fc268858d82a648022c4c15b097616222c5c113224916263e393192699161e59584791229161630f8789260e1c6c3ec84d105ae19d40f485af04ad15be3fb8b170fee0c7c5b540f781ee52a22b4c4cb2995157e2ab86ee8a972b1c4608a508a2f0d5c082889689fb056c60e44f98aea30a2275c51f0df9137e21c91e289bb1fe460e44d78976131c60144d389762e02254c4c70982301224fcf0b0ea63e2224ec0b723e5126e24d849d07ae0f447c5449da2e20f747c6449b9f1e45ec1ec91728927516c65c416b82d62752248c1b926410246761809082d705ac4f04485896e130c601447d8b3e592a229c5a30b3a302a226c10921290f6e261836107b6175c2ec8793232d10d62d2859d14a510ce2bd856d13bd02ae1dc80aa884f3064a668c2c8827044c60c44098cfe3142202c1f529ad0ff6074942c87f31e3cac343e7821244921f2c59f0d110f863858ce687b7168c41543d58b461a221d8c4cd0a1d059621d816487570eac1d88c970afa30c21d8c5770ae230b21d5c9e3142615bc50b4295a40e0b142f088b6847f184ca73845b12e1058e29481b30a9102ae7ce8daf29b101be03783ab01c602ac099c04500f102ae03783ab01c60e2c2b48567026600341d880ab02c6008400b8089017a08fa0b1c06f07620e2c1d583d501c6058c115c1f71c3a55c20b1c06f0756038c03c801b202200340999495146a0ec42b383d50ad211b422285e9112e07e4060829524ce058c7228ff1045645da1eac3ab01c606346b443c78b92198c2898d3c876301bc0a643ab8716159c2e580e1051201e400b80450756386c0a643ab8ace172c66c80e100f20114ab892af02990ca64be8a2484cb197432a85c6847f525490888970652023404781e104ca001440b8811101220341af823e865300ac06384450761097e04592ec82c711a4194406f80de188c17a406f82c60eac00d92d300de006400b9011028e159c00681f704be2bf415785cb07fe110423486b7018d097e332800304bd0d463f98c0685bf25e45268a648447321426a8c8e82c7058c1d5801b002e0b7c202921d286a1f2c14284ed04450b7e0b183ab00364b4c00c8011050a0b7c160422b872e13d42288c130af630620b1c3ab00de006400b9011028e051400681330cba19840b1822b04da48740b48d7b06a108ae808822b0cc2197400680a304dd058e32f86550cba159c0b18405082613b4a1685c88757159c03c80e301c2172a1a8cd331a9635040008d3f2bf234ba099c00d00920e9c1a2813300f201ec05c8145058e0e32183c4610ca20a12099c3a7068a04cc66c83072a210ca68c5916d0ce24632183c307074e04cc66c8049001a33fc1a283770ad2159cb108439058e045c19481bd0056549c046808903c209940029249102d0ca61949606860f0e9cabb42c786ee36443318f0906f104ce02483a700f20d1431680490166456493a82e8801b011c0d98133060e01e400680b3016e02e493b862b0ac60b1c1a2828324ea0dea19fc081010e3d7219dc3f107ae10643578098866f16ac6804313899a119a188c33b21a90c1e1d483a70366480c2e582c71c790c1667a846286034eac13542c7808e078c29295ce809b01340f1428788561732140c5a3133909ceb248f0a84d34af41ce840284bf196c9f54257a3f65372048c51d03a20242125c43f238e4d4211fd1ad227e163c8d04231aa3247ea006c00d00f1088e00c806f018e07dc160420382c213b467441c7898e301a0c7c4c527c1055e4d389af08e2268a032c5ad00ca514c7bb412d8bea17fc2b54111a98e29ec2d08c98821716942d1897681ef093c94840f1838a2d5a048c5710a7901a60e28692801747641dc83e68007000c004806920da03dc0ab800b1766199c048818f020a04b2048cc7f02b60444ac2400b801201a483680f702ae002c0898091015b4edc5d54091801610c4056815b02ae044c001800900d241b4a35860d01221c5438b86df0ec6192c0bc845707ca2e5a048c15701ee02b40ad800920da270400581130896))) (q (ReplayFast.packedGroup 6 0x1346bf85ab19ca17243268655021613bc2208d2b2bba1af4137410bab820ea4375814b0d7a0c02026c06f0866114c30b84210822013426884ef074a515c194810b02d3111c22184f708e213d2026c06f0c5a114c30b84110c0e58142f48216807305a4037843308522aa40f080c106f60aa42d58039032a13b490e80110a6613ec37582bd04660132299c0a30b86133c21c83812bc620848ac86ea832b16ac31680c1032a58142f4927f2b82156c26786eb0b8613ee721927704cd0aa6037845308220aa42688a5f0653181c3c486910f0648b427d83288553502c2f3806f08a605a430b84110c0e58146748217842e297c1a886910f0648b43c7832908e247dc3e989f105521f54531437b818201bc1bd416980de10cc21492b102d2048c6954169832205a227ec56d0af6168c4f641698c5a359c2f4844502d113e62638c3889eb15d44fa4447888e281a269c8ed0aea25a2154ca6b174e0aa4a8389fe895b4804203841a890b313c2ba89ea88a7510c224c56d0af6131c4f644478aea322a194c32926962bbc5ab8bac86f7078417281fb003600a41bd4433955210cc55484f913b9106e21d84cb09290ff630986030ca211821e3c67f07610cce30986430876180a170c15d2a890b7e309843d29d90a3e2108429018d085e61e821684af54ec026406f870e01ba115c6652a75085e52f946083eb000c13641f18cba19542e840a7888e11241e480a7095906b633f86630a02171a0b5c28f08a630aa096c7e9029501f60848fc8809b099c026826a80df01bc09685af00fa457c2689604825b01bc31783890b8207d4b02406f80de134403e812d0b5e457a096c06f09a206b403e827d0c5e185c68887131a361edc387812d056216246128d0903e24e92096c07d00de1344389830f0c5611a409683890716158c0b5841a83ef18bc17e841e825b01bc03e862b025901be0d6807d00de07dc2d782b104fa185c688914b0f6e0c542e7870f0b120b0c10b8595137215ec5d642179aa214cc10b41f780de159c0fb42178afe2e120fbc06f0b5e01f431581f705dd07c629982c282d709940f0865d0caa172421b83fc80df095c1c481e102d60e2c03781f105c205441158e232b7d07c60b5838904ae01bc03e81ad071609f41ba81f102961b042e5829d275107c6b0681f082d701f40b541ad835a16bc03e82df0ace085a16fc4d122bd085e2d795c10dd607de187914a83e345e40f88e3f21e906b603e862b02d606b410b84d328560b7c1c481e10666359c1c58257085e07dc03780c7032e052c0828d1e842f18ac10b82df89ce13a416f81f7025b04b42da4217871219fc0f083330716095c0fb806f018e065c446814b0966041499d92f5286e1f4a0b5c3750c5e0bf48ba84f50af615fc4a08c071826176c562407d80fa085c2b2847b02d5085e10b83890b81085e03e8216851f114c2cf8c06842f165c0b5c98d0af62b1203ec62f03c201f40b58439042e07d42dc856707120a3c2b083c7267e38940c682bd22b20c1467a804902950f1e30987f9023254c2147c56705fa54dc17241f583c20e241e3838b051e07dc0fa806f020233d40a58e1b0bcd0a3e21c862b03c20a3ca6e81930a5a040426594b4878f0e2421c81e105fa17e41c58563078e198c32c84cb2a9e171a1e3c61308c2565c6d581e729d9085e03e816b087218ac236416b8c5e165c611857b122501f60f0807d099a365464e90fb06f23344080824e80fb19fc13e862b0c0e07842cb807d035a05ac26884e709d2085c2d785b9218a1b0c06387d9238a066424285190ba212cc156835194be1e2210bc4e909ce134431581ad05be07dc147830f042e496a0b5c62b00fa06b42cb867f0c62181c0f08d67071605ac19995c1085e16bc2dc80c70ace223437584b3061e19d43ec878908a630ac5c284fd06a101f62cb867f0c5e181c0f082fd00fa16bc2db85b912b20f1c26884e909c61b0c86280c70fb2471424286ef0ba2146415684b314b61e22242c59b09ae1f1a1e3c5b90b6e078419980c705ba159c2f943338cfe486c2158d0f2be90b7e33f81e10d86031c2e381990cc61462147c12d0dd5085e18785970cfe181c3ef91c50e760ccc14e85c90b3616ac3e3848516fe275ca8982de82d7165c31581ad071219fc0f08d6704ae4e2c1c5842f088a07dc037842b018e0a3c0cb888d02a2052c1e3866309660b84b068961055e06541368153042e05aa2cbc57f0af211d44fa416b82d630ac2bd89e082d7181c1a8857b02d6165a1a8c351183901f631782fd0cfe07842fc81f700fa13a436185c70b96198c2d5818ba466146203ec62f05fa17e40fb867f0c5607849c5842b084601f406382dd035a55bc187818b12b20f1c455829d0bc617d4190943708ea25122fcc12d242917d690f848588ea12122f3c6630cb217222f1c9370af224c22edc4c32839173e468857916fd170664e837921f516d6268959e8b2325c42324589953615e45524585898a50722b2cac30af22bba269cabf0af22b7225bc4c72749124e2d3824c88ab12fc25e8c38888731b455c8af68827131c59443fb89822b0a16cc44323c505fe18f957909aa056c0bf87d885af12dc2188e9d26d509fe0d58b89179e2cdc616860915960b5c13f85a318190b5e209933284ff2cdc2c485b5184105be266816e835f0d5c87d41ad89c6) (q (ReplayFast.packedGroup 6 0x1396a3c9464895f28cc5b1941116b503de266843b240212bc27280f68c4328cc3a68b3e8c3f181c3a684c7073a520a2cbc70d0e324892194c3290b2d1806aa2960682ff282c4df817f140516262c482668bf300e44cf45f58436416a2dcc67f0b91165e2dc85f9007218042cb8c130bea2b12300cb3108ea2d2a2fcc0390af215ec4c6899f13ae17d60b582b3079d16e62dc827d26c2178e01c89a90afe2cc22dcc0390af215ec4c6899f13ae2784159859d079d14ae295856a8317390c0c54163887218440f08525159253dc0b145b7a34e25dc2cf8a468b2311142ed416382c604a61b5812882c71494a4a85472972058a16fd3a104c10b7650a89ed1402282437889f6831707ec144826682c718440f085470c9e198c2c841298a4a0dcc16f40398072058c09481e10316019416e838702510b76212867f0b5211146b384e718d1062e01c85a902c604a4204867f084a4eb468082af070e53ea094c1630cfe00e42d4862f03c204a4266956906f645640c59453087a158416e85d1055a01e417e81e706463a2c2db42dd8072058c09485a905ba178a2dbc5a904b20ba617485488ac333d491044fb899a103c287418b82c619fc01c85a909f64eb42e88129099a062a1bdc01906e60dec2b0454f8976131c62244fb82c600e420885a90252133416e84fb06ae51d4340837a89f7181c27a84b10e9a54344ba44b193aa15d46044495985e1684528437baad218440f085470bfa17dc2f8859085bb108c21581e10a4a0b3c063843905b90d263c4963b0b4225da094c03902c619fc2d4837b0252171c69680390b52058c33f81290692171c1bd840d09290d260b1867f007216a409485c706f634b42a7412982c612c401c837b0b5219fc21584230692172409482d301ea002413544958b52151c2f8951b09f504a6a2981290a9d0d260b18423085612c401c837b0b5219fca298495069218442db809304b236140ae85051acd16de01c837b0b2b16a48f2854e89eb181c2bf857313021d344f644b1807216dca1892730a4a16e224ec4b108d90a0e8f285ca83ef344495e87bf267229620b1c5f5050600e4317816303ee56542fe85f70be207842ac861113f112560fd919f28e107de2fa816303ee08de11b8575092a180423f88e8892b11c44754163850600e42d4816304570db42b1416385060e0c2fa8039050607842ac85a90c2218b424a849d06e20da42a1953102c60194a29822b088a359c37584b1832652d224ec039050617d424a85a903c2156427a862d0c22151c2fe85f70a4e14a48fd83c90b2a019400481db0962127437580f92a36064c2a98ce50bcd165631686e3290e187a24ac5a90a9e554c8f28c690b2a196c57e85a9092a153a115d2771c86467c71e80b7045616222cac63b01b654f222cd23f0f6e1d7422c92bd26da1cb42cf8acc8963578c25880b7013912c60f095e31c86467c71e80c11afe09aa24ecd6703c2040c30f819100e60d0400682ef19ca2364135416386e207842ac85a9092a150c0ee81630dd654aca8d84b10b95125631683690b5215242fe91e5079231a42fc83a70cb252d424a814b093a48cc2ca85ca8c3f359c1d685c502951806633857513e517e6060940b223517d61c382828bd329642388a288b6f08c42db45b98b52421c664854885070a0c01c85a90b72178eab484390bb754646b345cf88f611522dcc283007208c401c85b78b52421c2a485b580aa34522cac49d29f627942dd458985a609aa2b3d1591f8d1596316843907f913ee2d485ff09f5158eab481e10a8e17f4294830485d317fc174456183c2153c2a483731a1514ce29985750afe250a299c8e50ae623ba27dc52905de467c71e85c885d317c41744449829e010c0a642e985d6112417444f78a5233d2118c527046113d6a8f81632429134e14495e288ab15fc2b98a088893058ca8e43df81722792141c62b007214941c59455286201542d4861103c20decab484392c0a54c48ac94b503260a0a1bdc03906535154a18805506510a0e3158d8705060bba194c38906ed0c3e050933d07590aa62cf83b90f2d09269ca8c94845f168cad1421d899219a2037c1e100dd05a62cf946080df16ac10e4039807216bc037861702d208bc2ba8bf9298a2ed2117c1690c2e00e42d789bb298a27320b4c617007216bc037856d0af626f4a6289ce807301bc2198039084a10242e5859b0b5608bc14e86072a56092424282a90aea2fe45da8c9502d229da154c9bb139a283c508897f062a1e6a124c6070ada15ec4f689bd139e28544c08169862a4d4c8ed821b0e6a44e437f83df0491042e3038453021605a42ba91db17f105a68ed89cc8217181c2b6857b269659144e740398072172c14e806f0216111c31682a902d215d45fc8d0d176905a64dd8d0d1399042e303856d0af64d2c4e784fd2c8900e601c830f00de10cc20881e10c2e05a4223862d0552042cb02942505da179a154c4d109aa17a44ff8575190105a6303856d0af64d2c27e964b139d00e60378411007205a415484d3088e121432b84bf26090aa62b6857b269626f4477885f139d05a60b4856d0af64d2c23f88ee82d3134c23f84468217042c0b4934b032a13da10bc47109ea4f420cac56d0af64d2c23889f68217112422a8446809b2fe42ba89cc807301bc2198429007206840f084210c5a) (ReplayFast.packedGroup 6 0x70e01c8956813f00e406a83870c5e0bd4193809f034205de8568039116a15d41e9409f8c5e00e406a806d00120bd40bb94530b5607840328019070e07f419380c10b76085c44c81c3004e543c04e83c904d607dc04f818d2159085e193910f22d246242aa88b4813f01b42d580c10386002413681c501aa4f8c01c83270c5e0bd4098945303fa185c11a838f23f6421c1ab83a7029e041422c809f0786460444c8f8907ae127a0fbc611042e133c2e1417780da16ac06a83870c2e05dc0dbc4250cfe31a20bbc04d0072065491f87b5238a1c640db85750ada05dc4d441b7879e0654221857b132a41f44fb417f898a13e20b0c91b08f22d2204fc0390c5e05842ba815680db03540d5806d013e05a633f84251b3616a4a598408813f06ac03680d5084a05fc1e384d1013e00e431782f5009a223c0b4417f8356035401c862f0c0e0bd4026809f02d20c5c19a87350e6e1ccc1a8871d238a05dc1f4406d80da06ac06a81f702fd0136026856d0af6273a0bfca5f0652035404f80390c5e181c17a816904924f5c1ab804d0ada05fa0b4c169036d07deaca836d1b3214a43d5947482ff181c52f8691245a07dca24817e8493181c52f8691245a515c44b810502fe15d42b68a1113d60aa44ff417f82fe15ec7568af683ef181c0bf857b090a29dc12481a882ff265450788c1130105de18b93510b621554a50872c82c32d742388b4c80db18bc01c81ab0c2e181c0b088a702fe4f8c2f487890c960edc3ec872b049a01b433a847102ee092a0bfc03902c218bc0d588a7032a185c30393e30bd21e2498387350fb2134433a81f702fe15d4125949f2c9629ca125cbf308e235ba0bfc62f02ae0b742d8817e83ef110421f416183ee4f8c0d58039257a16dc12583010aea05845a041f788224f8c0fb43018c0e0c041e989ad1c7225ba21fd1fb23ce421a10bc4ed087e47ec8434195832a18bc10b83ce887f110427691e6879f4d2c22343b78c0e1f1c8e2862f0c2e4af445387f5280219d21d9c4c1098e2cf21bdc4c527bd0ca6a21857b098e13044f4406d80da2902125c43f0f821cec125940129a9093658f824d163501b65b7806d17c90c3e303861724d609f601c83d30af62332126c4712579071e26284c7167106ee2638b3e836f00e4519857b12dd06ae1c380d482d3077c01c81ab0af62a440b48b3e8357261c4d489a103a605a604b8f6a813f027c18741618b4e167c53e40d581aa06ec0b480d50356093425881b70b3e131c0b041b781aa27842ba8c2e82c305843038691245a4fdc0e28231220906ae0d584c702d2035425841ab838e06dc13e84cd035605a42f186070d22532c91685fd283e4fda13ec169095206ac2f181c701aa181c348922d27ee071411893f2835705a40d585750bf1071e0d5856d02d206dc01c860704fa30ac59882b3038e301c78f82a9085e15a460e41ab82d206dc06a80390c0e2ccc6178a51092a0acc0d585a91812131c920810502121fe44a18c1f0ac60ee41ab81a8835729445998c29035612cc275416981aa05a40dd4301942a26ac4c089bd0bea273a0b4c5730afe06dc06a803903c20c042d58169099a0934a29956906f610f450a89ab13da158430d859f098e14cc240946082d303542e785730afe00e422a8a15135627b4260861b02d10c0606a8301073a0e5c27a430181aa0c0430d85730afe035450a898113da168425b43018ae615fc01c89aa836f035418081b718290c0606a81ba836f06dc06a83010aea05844f082b3079e167c4ea4301836e035401c8b33185e0acc1e7859f1811093606a8432836f03540dd80d5182a035401c857f0ae611d497e89aa83572ccc2a58c2882c300e44cf8575166503de2cf8abc81ab03540db832903c206ac29285ad28a63fd4ab4843d0056093425484d70ac203dc0b08123244109360db803901aa06ac2929105038a093406a81ab0c5e00e417a81b70ade0c9c72883290a4a3fd4a2981e10b5a55a488281c5087a151c3098629001208fc224902f06020d4c13985af126252fc47f434981b209aa126cb35150e2ca458282198b3e3d4a06ac1b7065206aca1881c528aa0d5c01c80d5095e178c25484e481ab00e42f18607166a28b441c883b162e2a1c2098b290692185c325874d035204bc12687d90e2e03541db83b30b1e086433a82c9020e0c6c0df810f0d0d187e20d87f88bc7178c525859f14a5178e2d085a71815139630387c70c964c6438b93f70e5a287c0368a9a835700e40db862f035509f621a8a4f0b4230aa0dbc329036e09f401c83270b562c8c004832284fb06dc13e862f00720bd419485ab0afe0c9cab4943128aa14940f086290716581c11f8449033e0f4c85643018c525374390901f060202dc16944df8c26137a13ec5790afe178c13e8631140d12bea2a85a92ad250c40f085250c5236541c5823f064e581a134c4c709762cea0dbc269065200e4a2a85a90a4a50c41c5948f064e00440db87e684d30ca425782690af219fc3038a5f09ca0e5c1ce861f144e1d34569461f8af2181c31b861f098e4f5c522463797ae0c5c3f584e3198a188625d8c4289cb297c30d84cd28c21394a1f4269807215e45198b630b42181c59f84c7257a09a41cb8620895f15e401c84af0c3618dc52f944328c20e5c23d8aef0c3e312231bca4514e218c618b847b25f5))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf204fc015013e03de0048402813f16742cf8b3e80db4044137401585ee01b400a861b00121cb41599125020a044c6ca8be480db00545fa806d17b2186c004872d0c6a0acc55c91250f7e2f9408287871b322f3423d949880db00545ec8bfb0b46131c07b405b811a0224136401580b6027c30d80090c0e19fc1e786350f6e1ed48e2801506a20f94262806d078e2954a2843e58c36002431a87b70e1e1a7c210959b14410d4630d80090c6a1ed48e287eb09a232ca00ac61b001218d43db860706a20fa400a43cf8012111c004809f00b60f3c6ca81050c360f9434f43c7ac764f3c61d405b878e16b430d805b001218d43e0873b0f6a471404f84338cfe4d449b894d4870b0e1487d43e98e1e1e3421943c78c36002431a87b70e1e0f1c00a845307d21a7c2ce959b15a5114ea1b869e802b00240bf801500d911262d58ede878f16ac30d80090c6a1edc04f90fb078e0e168ea838480b7016c004844786f6186c344859f155e111c5e844438b3e2f5a02dc09f1b2a041487d800900b616b41b6836b0dda0f341c243e5898e2594557438580060c8c13ac3270021027e0048449013e09d42f493e30d3d09d630d80090c6a1edc387843904ea11ec52c84530d3d09d621c861b001218d43db870f0c0e114c1a8869f070a178ca2881c50495027e17b84490c36002413a94470892186c01e8009013e110c1f28bd4888711ec344859f17ae21c45e08065022e366204fd4470c36002404f42758c6a110c3db847129fa09d2229c4b328765102224c62f05ea0f6a1e3c70f0c36181c3fc9457020a0d5c7568e17078d09d6303878904ea130c5ea444397be2f442cf84bf0d1110860048a290d11104e2cf8a3687d3167c261869e870b0024510869e80b7186c31a87b70e1e181c02d8ead0b3a385c3c483570976515c559409f8b3a1a2201ec3e9007a027c48e848108f211fc59a8b4f16be133487d8387168653841ab8b6727762d8a04fc03d013e24e417bc61b0012108204fc03d0c3600241c28634807b00f404f8009122e07262cf95ba813f00f41f48009090211e40e48b1b013e161c17b83e78b3e2ce217bc403070e0bdc5a641c987d211fc240803d001207241f384cd29c2104c21f8b2887cf2cbc1d98b3d0b3e0f9a0e4c3e908fe120401e8009039243ec1ab86070c2e18d470b87b72c762cfa0e4cb5b165e07242ce84b307cf1a2430c838716b90bde9be87b5238a1edc3ce85b127da508c8e583af091a09849cd41c996b62cbc2ce838714ae534c5ae40f780121a7a02dcead156d00f630d80090c0e03dc17b83e70c6a1edc221861b0c6a1edc387837d2b36252200ac61b0c6a1edc3878ead28a200f43da87190566016c3ce86070b3a147c35c8e17039257cc34f87af020e12ec00a44478566162a1f3c61b0012181c31a87b707ce110eb1d890087cf186c00482b322b6449217bc62f05ee067c00490b681ef0fa400480f72c4e0f9a210c6350f821cec7b043e788f2186c1f38ab081ef10841f484810c36002426686350f6e1c3c22190fb1b2a5384376810509ae3ab407b869e8887186c00486350f6e1c3c3c68607086743ec6ca8357020a3e7475683c688430fa423f84790c36002421083e715b510861f4847f0c36002431a87b70e1e108421984b30d3e167c7598ad0884311fc21084b327961a7a1f3c2b307cd10fe2cf8402886711fc24094e1158651e4756442188fe186c31a87b70e1e1e3421c8d9108be04141ab8ead1f3a2bba1c2c7b70e1e0e1220fc1d127ed106e08482c9041e04fa202c7b70f1a06bc7ce43e98c5e0bec1edc009230d0926104824887a716ac05b82ad1a06099a0e6c9730fe2073450e41bba1f60d5c7ce81ba879f16842cf8a3e878f58ec56943c3a8821e221dec5a10b3e28ba1dbc5a128c50eaea9f8a3a870b3acc39642318a4a08c21bec60d2c750d9623883da850f19fc143435988660eaa19fc52d08090cb627488928653039c676430f81060cfa180c6530c9e552a16ec4c50d3109f6306931c806700cc1b241a9898e06a213ac4bd07790936144885c83df186c0f7423783c22552115c0e70ab5085e1ac85210a71070e25d8ace836f16ac191412388360f240618123095906ae029837c82c3180c1a5845b2b01042eaf98b4a81ab131c310409f82c211c423f891880db13142638acc809b132ca70400980da002404f85ab01aa01341b6822b0496042c16a83ac8217174432c94e0809b01b400481ab013e16ac06a8237009a0a74085867f081213ec0db404d866e172c22985af061d0026317803905ea035421281ab013e01b42d58009009a0a74085822b05aa067c45581c2809b035421480390c5e0bd400482d303564a0c212809f00da16ac11a838f042e01341b6822b03b6067c03a90a71ec63b7484d90af00760922026c60708a608dc026827d1989002606a84250356027c004829d0496042e11b827d0215092e1b69474801301b400481ab01aa1084214809f00da16ac2c4826f01ea309c35e85e708cd092613a8a5c846f13f4242859f142215d464a421780720c9c2ba88b5220e082c8a7409f813e02e405b806d01aa10a415685cb02ef0e1c2dd409f813e01b42d580d5070a085c317803905ea0314061832d07be05da10bc40d081107de9e58c8c813f01b42d580d5070e06dc04f80390c5e0be41c38237083d) (q (ReplayFast.packedGroup 6 0x4564192421f82ca087c0fd45698b5a14a40ec854c86930d242c44567870233d20b2c62d1601004e0b280132441158e1b688ca89ef133408044bd8b5256546cc956909ed105e20b8710868f515c25e83468ac3151c2a480550621156e196837521d508be304822e8aa7044c63b454b822631d229ec11313f514de0898a688913562405f80bd0176023c045863d0c9a19642a984888a33146446f81d111e914ce91383048a5b070419b42d9898e0b6228cc1d311c1073629881cc84d70234044826a829b0544099814c895f12bc0a7446f8182030c2dd443392e200a6014930e885b0d5c29e41c982fe0714216417f8256049c1318ad302fe00e40938263025610cc5eb417f824e098c0958bd702fe312459f8ab918724ccc447810509aa1fe4621417f824e098c0e480d502de05fa0e4c12b024e098c569812704c604ac5eb812703922cfc01c8433a6fa1f445c841c98392529c2cd8ead0e1a1c3c8e287350865072608281131b2a30e2095c46f0a5a072409581270012098c28c412b8012098c0938d9505be041409541c98392098c093859f00120eec5db452d8012098c093943f09f2100a28cd443080513ee01c83ba88df098c093817f01ee098c093817f09f2167c637811300124df43db86db0e1e1d7423793b08393049c131800903922fea256c00306190dee256954a860b0d8422b426386f613ec005803926fa1f0439d830508064df43e0873b0976098ca8a812317190c162ce830484c7098c5578b6d28924d221bdc4fb001600e428c837b26fa1f0439d84c52a2a2e2a290c113059214dc9d84519801600e49be87b7080613ec28c852107761d743878a9d25ca2e2a290d37d0f6e1c3c29b83bb153a4b645c5451997a22abc9a78b6c89ff025c7b244fd8072100a27dc00b0072135a27ccd2115a504ae06a812a89eb009c2c844eb8c864874008828b2a6d01060209454860f184c18342458c9209120b1c62902c500ce1cd803289cb0acc15a899a878f0f1c34444d78b4656ea267c0e32a0112f630886431d3210eca2b8ac90251049ea188126867718b422294b4819f033c19d44ad809612b2182cbd92a2a2e52093c127049612f4005418b88720c120b4cba10b3e2e2a093c1690016554c00185ad024e12dca3a83712a420cda093c0030b5a062c37585ff07a62bf431d812682d351d41ab816927c6002426b84ce82d305a425b44d78c2e17a434444cf8c721edc3ae84cf14521c9c51044cfa7c6525a1a3c43906d6176a1a1c3730685048e30f87f928ae0d1c09144bd88725814a8c823106d606a225bc23127e512d621c862d296912c60898ea3258a18ca070c0e104dd0fae26383ea82df19fc0b744af8fd2037c0a644ad866e1af405b8232882719fc10e43ab875654fc20944ab899212aa24fc4c71b1d001604681e10112001224acb9707722eaa002c0050fde56d2246c021004614ba242cbbb05aa09aa23fc95f0772253a23cc1d7029511d66298c8507723262233cbdb18020ee45f74459837233da22ac43117cd114e26384bb188d111e2e286ee884f0a749df4421816601da196c32d084d0fa63048cf287cf29a404b8c3e87cb2e4c94a8518869733441a5852e879f12d423643c78bae0a921dac3b502bd0ef62d1864a850f53ec14343b3991e2d945fe8c8509aa223a1cac42b0ba10e4e63b85b118e90cdea8b8266865b0cb419b8c70870b131425d8c6286a3227477c880a866f0d6c1af8c52865b0d741af8c3e85ef206410d8868843b190c10e42d98976130462042a58c124e22139c273205d0a8e321955684ef149c81340e981d2260a136c0972305096e0858a1884430d1490941bb9a2a043e0dd810f07460e5c1ce8f18838f437c16c802a8387088412d8ffc8377043c0dd839907223ca20ddcf1d073e46920d4c45f0cc61532087c10f03520e4c1ca8f2c83533c9c1cd91ba830f01541bc4175a21e04dc81141559a0a26940658f8e821f46a48d183a11e35042e4f783b91409027ea8e82ea80bf342c2b34015898e070a005c01500162c94004937d0f821ceca8a8b12807b1304201400b813e00540e380150012002c1de84028017002400a809f0216002c201859f15122ca423a907c8017002c01e805f0b5219fc00a8009084a0cdc20493ad065a0ab4201859f10820552085c3e70805027e00a805f0016133400490fb29c21bb413484030b360e141de405f813e192400580150012017c9be87b70f1a06ec085405f80120054005809f038e43ec1ab9602801700541d980150016017c136859f01ed017e00480150016525c2cf8b39167a2ae4544400b8012005417b805f077a1a24a4b85d9021e04143fc8d99112e0d5c0058b2908f62cf2005c607001628c45a983b90351043e30387c90dbe04ac54493f11435017e004803d002a0bdc02f8175021e2cf423d8d991651043e3fc86070b3e1f24344810f0e9e17646cc889706ae002c5a983b928361fca005c6070b3e1f243a7847b00162cb20bac105022e043c2cf8b3d108211ec0328b28821f1a240958619151e2a4c23d8387150d017e11a8009002a525c31c859f0f6e1efc3e08b19167a20fc41e8a890db61e1c39d925f066a0ce427f84d107e626840c382770546017c3538351021e0a940ba8153240222a459d43518c721edc36d947b226e05e217bc0150766027a136cb3908e2) (ReplayFast.packedGroup 6 0x117a073d10f026a408a06fce81086503661fa83f3222a3bec88840c9891e122c25383bf2215016606c80e7016602e402c80b72136386c87f80df1dea0aa40648753046a090411c822d21a1039e02c80e7221a0f5c1ee910b05b64422064c0df016305d477a405980b2039c886911109e6443a02cd11100b202c488582d5069a09e495091148163039c88683f301921d5498580b105ab43fc072909a81630aa40588f7505aa3bd406fc0df21350b566758cc281930aa4073910d019210641eb8f7501b6337c87f405980b203667ba80b181b2426a02cc0e7221a44441f982a9019202048118059030a02c2116c22d21f102c63a380b10ea2122c20c83d705290aa6073910d221e0e748894295a43a442a146c39b222509de1d1911284db1d4c89b82350472434444590f881cf039c84d421d9a9a352c3344207839643620aed3ab0b1d001e003815c8387004417091ef03cd06660cc8bbc83771cec3708339084e05e20b6c16d142e2ffc53f829f067229fc57f81cb17fe0a7c39a86ff04da315a0cccaff17fe16f430681990c96315c2cf8c9a833312cc5ff8aff276e04146c8854a82db53fc0b6417b8c160a520b6c16d02f631d457f8bbd0b5e066438695408333471498c959902a6056c643920109a219e20bdcaff177a561438693192b32054c0ad9549190d05b62d5867f0b922ef40518bff053a4d4c39a816d190e1c8c0ad954315fd05b633f85ab000608720aad5570cd1033e6ca85b321f502ae308854d0c9e180a021c317133d00de33f850f0cc6033c02180ab006e0554a2a82770a8d055633f850f096605ac07b40cf8cfe02ac0bf8037076216d2021c31d0cfe00dc055817f00860ec406780550375033e01b831d015605fc021810e815719f405581c5006e19fc28784c909660ec40aa8531065a05b40bd8c47019e30fa0bdc16d0cfe0ec401b81550a620cb497880ab038a143c26484b30332044c2d18c6307f205ea0ccc5a30ec2066418285dd0f2a14fa0ccd40d02f7385463b416d82aa02ac0e2867f0a1e132425983b115da2b5c571816d086214cc3964155815600dc33f850f09920ec418e815515f62bb456b8ae3159610c41ad816d1ece0664515416d95ae19fc1d88ae3006e2b2c1ad850f09922bb421892f109661cb42cf83b90fe61f240b6874f07d5055633f83b125e202ac0e280370a1e13242598155040e0d5ca2a828d02f6152c0898c3f0552154a0bdc0ab038a00dc33f850f09660ec418e81c30cfe0ec428784c9006e081c146835728aa02ac16a8c3102f61e8c6068c33077216da16ac67f0762143c2648037040e0a341ab9455015616bc1ad8c5702f61d943cc8ea5072e3164291861d0ab90a366318c4706b63082103c0ab0cfe143c26484b30762081c631811302f61d9422b842f1ace2d649998bee840f19fc1d880ab006e143c18e82070226107497884b3187e154c2cf95051989081e0e284b302f61d94aae81c398320b2438a86df02f20f9c0ccc1db008606ea0bdc1c5225505561968c8518e2033e2188113259102ae01b867f0a1e132425983b1019e19f419680ab15f6321463884310226115c3b286e123e22ee2055c67f0762143c01b80cf0cfa055419684c90b5e05ec4cc8aed15ae15f4055872c82f719fc1d8850f006e033c33e8155065a13240bd857d03a2156a0bdc9fb140a044c16b89c082ab2b2c61689e3181a30642d181d1280d033e01b94311a5a51d201bc31d019e224c33f850f006e199c3318199081a055402d8ce5018e0a4c1a441558332360c6804139802e007c45088311162048408981c2819f19fc28786631a0219fc28784c9076200dc067921d023a05fc14e921b075a01741a080750036480c3d381ed05fa070c8cc8ff3040e3f62067c67f0762047401b817f074e1e9c0f682fd02723f4c7f98ebf042623ca01bc67f0a1e132418e85db271e486c2f083ef006e1e9c146840d04be0c3c16a838f19f24e9c934817b005a0bf4172815500df002ca58403791260c742f085db243619fc1d884f102624e3c1469233046a0e3c20683a704be031c037801f24ba00dc0008fa11f4a3ea475c83f10bb100de01b80cf201205b484540cf819e46d48dc8f2507ee1b9201bc02f006e3b1a2f0c5db243619fc9c7828d063a0eb420682d5008e1de40a0825f112648cc0378ff320e605b47c945db8cfe143c3318d0087ef0fcc1fb91b08bb300c4372453780365782290c53714550ebeaf683af2bd651b451543af942657ac53d42a3803a0a8c13a83af13b10a8e03c80b924fa0a8a162c70f0eba0b1224cc75d0e1e57cc2628520863f0c7c24c42c5858a1784a1445d78072536a2e7c00925b9108600b84208b6f167c9f641d983b6076401542f385e6189c17e41558b223c2c8b59131220e3e248b3827b005e0fcc0aa45919e16441c106916c8b1f3c5c2c78215041a44022c7cf0504163bda103c20713dd07360e687f1156e072c522410b9432285c08592968b1700e41e34587a04e32942e342dd86c20b722bdc4b905510246048909c88d718349fa446988d611a40dc41cfaa4a20140e78ae11d9115ce05b8d6c80fb251c03e8aca8adf395c16444938072472a17bc2f711b90da64fd89d31382285c4c2904714310c4614f8492843f0dc41b4821f1eed059e8ac802b0622059c6a7456d8c2217f42fb85270c5a))) (q (ReplayFast.packedGroup 6 0xc601883a728e900c61c380330062010605e80bf0b7500fe0f0808f05ea002c8bf88bf11ba0ee445040318062011c01f40338062011c019803f9a160e9c84340338b52102404580bb074e0ea484385c70bfa17c432c8355296900c61d3800d070e41b40188165006601cc0058199210e17fc8fd8041001a059401f90b70aaa42e43d88057a96242b2020c3a90b52111400f86d50dde040c28492b0806700340188165004e0e1c023906d00ea02e407183c91776002c0cc803f093627bc0f58b4480631114013801f001a0e1c023906d07060ea4018862d22b2359c1778193015e0bf403980c70516172a018c6f520da0beca998070805f426c0178033221201041d2910d27420364885402f816200fc77a8041071e00bc7ec8031006644241d2910d01a6019c35287572742571c885403380820e3c0178fd9007e3bd401880330d3a0322019c02f1fb2443c22880b1007e3bd49d0910b067a0104018838f222600cc86880590e820d8c1ec82d31ee9010601f8ef5008244241468041221200fc0178fd90162443c44b8451029e24f2020c03f1dea01648898041221a408c31d8f7500ba00bc7ec80ef007e3bd484d80b100b2339c34d92cf2646061405491108083408c058803f1dea444c1d0802f1fb200c406980670d364b3c985841103c20d1484d80592282341c0c2905d2222102ca8c805704bd00fe020910f01ce44349d0910b005e3f640589109007e0cf41c883d108a20d8c3a1876b2226002424340e7a3c2408c0178fd9221e442422893a122160cf401f83a92136444c1cb90111eea0f641b1873f259e32ec2e2911081b30f5c4d88f74815f103ca8d40a98a0e100202ec3a3221d015e060910d1dea034c02b805900ba441c0c1956b01b21f8c0df90f880bb0a6471185ca80830164665403b9b3625ec9f9402fa04600bc88480b1007603e482e8041045a3bd401a870b019101060179109221e0e5c889403b805e4424887805900760e3c1cc81328077426c020905d221e00ec27880b100b2341c363920f0eda1a84241844b00ba1b4477a405d816209e2020c25d213500be017845d00ba276a017c02f01ce3bd2017c02f221a01744ed845b23ca18a4029803b1c02220433f837f015e0102017c0a91eea00bc887803b09e202c407683d72216487437283f309c64442076c0b1221e0e7c67386a50eae1a7435480cb007613c420c83f507e24454885808f04da43fc06c909a81cf014c02c83a700f1017602c805d055102a602c86bc80bb408c07c905d016201741c783a707c23bd202ed02301f241740be80ed221e02c4991920f0d42426c9088ef504ee339a01dc0590d7a00ec1168ef480773dd401d80f920ba039c1c780b119ce1a6c96781a28077017401d80a924ba2252054c0a92212039c01d925d22260e3c7ba90d10a6a05fc2c140c99dea02c40358ce7029902a60ba80a9015f078488940a9a046039c88680c92212050484d8135071e02c405780a907ea105406c911521fe0e9c88988891dea33bc34e86a30d521a3c13682a70d623dd20a0c0c922124434073909b204605041f8910b074e023c88980d911121f0c0048a0c8283426c09ac135222206340649109221a039c0588059074e102c8898ef503c2034c0638271047104d688683f3221e13cc064910901ce426c8118141026a0e9c77a4135871e04d20a0c18501624b3c0d28d0709c24174245848e826b034c1f984f32865032684d910d019244441f9910f09e602c402c9023026a061482e848f0312122c0ce84e102821dec77a930b2c5104d60649111221e443481183f309e602c40c08d070d8e1e04270848b092e0a52064d09b0daa426c811910d01623bd4b14869b259e1cf4064813485531af47ba414d9eea22249c7889481cf443c01d87c3020a52740738b51254a0acc2cb8eac81cf00ec3e1910f293a0aa40738473020a01646ff8e01029a059431682e50be64abc95293b701be0b547818d5081cf00ec3e1910f254a041401d87c3221e0b542cd80e7221e00ec3e1949d05ae08c42a642d7a21e00ec3e18105038a0b24386871924ba05949ff8b5085ab4f8c92094a7056248545a8413382663bd2073c0e70076276a13ccce712c23dd2073d22300770414058844b0076443488780e720460b5416b8ef501a609e456184830ece1dac96786a11a0e339caf292d502e109e613c834508ba00ec88682d71dea034c88780e720460b5405880591bfe3804279909b222206348fe905d1a0e483c3508ce72bca3dd4868808908d221140ce427985ae3bd401d910d204602c488494572c521a6c967827885af039c15442d580b20e441cf91091dea014c03c42a9a422426a13cd09b1a0e123c82e4239a1764ac482e41a39a0e408a073c38f221e00ec886844b0162016488981e103461af47ba838119ea08e43b586a119ce039c77a4239816237fc7008483090e13cc0bf84692221068e01d81a3221e443422580590c763dd41c780b1074e3bd467386a10ed6120c279909b23d244420d1d10f221a02c488483ad28ae487488583d1129613cc84d9111031a068a01dc0591a7a05d411c910b071e442419e844b01624a547ba803b07b20d8c3a286a519ce0ea477a423982ea515c90e422d8daa426a0bac059130504d6683905c81cf050484d40b18162426c07386d51fb103f608e811b01fa) (q (ReplayFast.packedGroup 6 0x2bc42b8159175a12f40f94159a4aa2ecc01c8aa303922e3a099c04f15f902be0a0813327c602bca84800909622a8a0aac1c5024d04ce551906d17662e0c4dc857f02b204cc5d786190c661edc5d8837d171d04ce8368bb3170626e42bf81590c721edc3878aa320da2ecc0aa8525024e0714099862b170626e42bf82c305620ccc5d2816d971e10fc5d84133a0da2ecc5c189b90afe05640aa8b0d0c3618cc3db870f0266049a0acc1411706120449381590c5e05320acc155024e071421c861110ae00e4316823102b219447e381b929ee2a8c15883430586062c38b83890f821dfc5d74159868e581431684390202565c0668025057a06cc712852a82731edc09c90c882ab2e0c5d68aa313722e3c2d1835d0afa07442a087310c12127c3ac414d80162eca0a0d06d176504e60e889b8826707149fb8aa2813f0bf404f4103990a074450240fd8a3e0fa2019d06d006502c692982f30c8100ce48780b10066242a058c72d121e002c47e85b10161031e1b684cd1b3e014407e4073826a2aec89e8aaa802716f432540078c2216a40038413002619fc08182610006108c8aa4037aa421622003c67d0026001c18e80370cfe004c00381e8806f004c01b80c7027204cc08e8073100a07b408e8fce80e700dc06381ed023a01cc0098ebc827316a499580c7006e001c009867f03d204740f68fcc826711fc4b640c7806e002417e8013216d024e4af8c6308ee308203cd52d0a9100de01b85a90cfe001c0098513099a01cc03c854709b6052a03cc0370cfe16a429385250b0d01ce01b8007002616a4308867f00e61524a3a85f70bfe17c402481e90fc901ce01b85a90cfe25ec02385d1085601e201bc007084a16a401b400789ce001c03980930b5219fc1e580c718d10326a588e76812716a430880930bee12b428240938856001c0398425079616a430885490126070c1868504818f18a4a2a8525286216a433f80c9070e49c46ca9569047d01ce27384e90b5219fc672839509ce13a467280030b52184433f80c70b1204cc14985010b99001e00383cb09a216a4308808d002e008c04480b303c219f403980790282000c0fa81c3064614141bb92f90271050633e8eeb002e008412381dd024e236c45088dd10622214306814080e716a40398408800f05342d783cb0b5219fc2e480bd0b5e16a4308867f000e03242e381ad0b86000c9f440078b5e0554059801700f202f4011802109a216a4308867f03f6001c8d58003035a19a20a6c5af0cfe16a42e385af029a05640aa8611084614042e1816d19ca0c320b6c5010c22170c2d4940b04b250c40534159879616a433f801105da064c0ac41558b5210220a6c5af0b5216e209ac5b10e5904ce00181551bde1622009c0130b52184433f81330a0e140c37785d10b8e023cab0858104b246aa099c5a9006e4cac25685a90c2219fc2868133192255842e440378cfe00dc2e3410b892a2efa009c67f0b5235f400940a7994a479405340138b5219fc00985c70216004c01b410b802650c42d4867f02160104377410b802619fc09a40138b52042c130801282174f04aea80a78a4e1532009c5a90216029c0cb84250026499c00c956481a72b5c0698aec814f049ca18816d0b521844053823b029a2b5c576872d0af60ee465384ad0a19029e28585070846029c255414d8846109433f85070a160534600817529462da20bad333020a36442a9414d8c1a141c0b685230b6205345f78bdb08ce167c2c994a30f3e2c9c3f5845515d505362d884530282528ca678b44828316c430e859f0af649ac18a8baa8217042ca188594821719fc08581358b52171a085c10b286211bc93441338c2216a4209867f0846142c0aa410b8cfe16a42e494310b520a1c237819a82071324271851481f307140bf40f58c224dea077ca91130e25bc0e989a881db49f433540a98a3202a206dc0db2a99039e26284b081bb0bfc6f540d9838a162a069c57b0e59032e0f5802e8067002c004862f11fa0bf4019943121ca242428c85ab26fa1f0439d80b10b5e0cfc47d831526a645b414e952104ad00ce39681c5006624242ce851f0b9d00ce317800905fa3984731800b11fa1f8401985af016302c447d4033a8aa015429282cf0c560cfc2b581dd068a00cc22281d881935154a18852503860e9c8f0803a815f02bc33d87a7015f31ac057800a81630c5424940af98d62f7c01c83bb173502a647b8909039623b203fd64b141901d62d0821b05760c7a033c06700ea18b42ac82ea80eb019c01782cb0062022c046807f0112023c0f08f931e2244d48bf9073019609ec0399035231a05f407980dc80e702fc05e817680cf0e1c02c928324ee02f40d9821f210e016494192792abd0166a1885a900ce0ba402c93f30a5250c4a3a803100e61fbc8cf828280e701648368127286206649f985f70bfa00c430884d300e602f405f88dd0b7616c41024073a8624fcc2fe85f70c22134c033803100b217c42ff82ef0706388c1714067806201649f98529286207f4413889480bb044c0bd4059a0da049ca3a94310b520dc402c898527e6200468591e5000627bc50c859f10020e0c634865900ba172c672820323f61344085405d8b7e03d41334059824e41b44f7824b13f6130c30593f3143250c40cc851b0b6227bc2cf8ca904362702019d4ed203d) (ReplayFast.packedGroup 6 0xa6091804923aa016c025802906da0d5c21c8821004e00640018613005607042d5833680570b640bf86150c4a18a401540499b2a012c0148027000610e43098387009216ac06f4049824647540bf836d06ae006430a86250091016e1b3836d0006016c224884480b7012c21c88210006198c19b86632a9608cc05b863a8097009c1b684391042184c6ae86290c4a185409191d5003200a41b6835700160126229802b83324f249b394b105ea01cc8b2825b08ea0244085402980320c9a013c0190c86194452b91d504e9006621c862d0166013400c802b004e17dc3dd83fc804f006430980b3009a00ac01380290c5a10e4248402994ae225c3288fc7070e1542013c02b0c2610e431680b3009a0064024802700520d641a98802805300a422c4049887202cc30980491b8e00640268187009a006401587bb112d0126328843907120e2c22f802b0092078421088028093543c321804924da10e42fb802b016618b40e183fc809310e400c8651287a00ac0b08d948057006402680b32c0a102c01580490712012c321950f0b8249b2025c3890c5a10e430981b91d024a140d3818a809358142058613019a0e34328903c805758142058019009a02cc31684390c260e1c1c084590c9a17dc321865109d6543c09983fc80330134059862d000610e4309804b009200ac1c38019104201dc2b385ab066e01f40e04049809602cc31680030872184c44b845f0232198c328805b066e0d3c0e08cf48057012cb02840b009a02cc001843919a2574c1128345020233d401595190cc60c1c02780490dd609bc711814a80ef0084044848d0602180a025c04b003210e403b845f2b2e058203ec62d0006193c321837b066e475411480112a6e11b203bc04b003218b400184390c26198c32880de80330134059862d000610e43098d910286225c2b286630ca20dbc00c805b09be0382025c04b112e01dc059804b1b2a009c21c861302ce19446e3819f02fe0b1c02482fd216a01f485b83a31db9059e21c804b08c101de025843900ee1194328816680ef012c0268027016605ec1ac807682f718b4309834b1f8d01de00184390c9e19444018465009201da0b3c04b009a02cc31680030872184c7e3834b08ca198c1a780e0809716ac001804b009a02cc31684390c26059c7e3817b030206f4142852e830302cc0b38fc7004e0bf4ac7417b8166059c3168613069d059e0b384390ca2117a0b3c04d0d650596029816081bf037c1bd404b8036012caa5404d816605947e38231016605947e385290872009c3168d9906da232c0268167296a02ec2b381da82cf36640b380b302ca3f1c29485ad004e000c02d856705f9059e0598165087203d431686130649059632894e10bee190c32680b30872159422f836b23aa0044931838b1ace13ac099d26d07ca4ada013c0b30c5a10e43098133004e18f40bd82f105d619340de8100804f04cc6c884392b2e009c0b0c07b023504ce316923081c314bc22c80df803614b2013c62d004d02ce2ff80b32b9a02cc15f82bd0bf618b400184390c26225c22f80df0cc60dea05ec19928d6490406940b381c20af415f80b3011200ac2fd83430052000c1e9809c8167038415f82bd0bf6000c0998d95023613dc05980bd1da6474c1914133857e17ec099834301763a6425a4133857a000c57e81e301c30af40018055026501de81880e100ed050e1b38896804f48c452b4019888a01ec6a7862d08da064400c8d950ff20cea00cc29b00b201ec0138019003e0094308854302cd027e15f80250c5a027c46b407b80f6050c3168025070e0afc0b09253013d058631682bf0d9e361a03fc07f13a501eeae986110286006403d82bf003e009431683cf04624e840b084eb2a69050e013801f004a33d49118445057e006400f80250c5a11b41c183a503ba06040b286eb250a14440a185450a86066c56a91ed24d906060ee83a703d218442a194f70302079a0f4c0250032078c0eec01f004a009c67a80590535068e0d1813883b714940ed82fd0ad907260cf81ed1f91070e29b8053079d06fe259845f27c506ee0fb93cb0b46312a0d6ce3323b5069632583e90e2e4a8a0d1cb57015d0676396800921b9066e2a3861129ee080201ec19b125224bc00380af007a24b20cdc92f001200cc0e48922832f002431a41898a3a107c0e885711d9900f6004803d0b3e05fc4918033038a3aa201ec0090079061630683211ea6192c14e81c50e5632b413341818c864aaca3f40f78b3a03da06cc8f3001223cc06c86490066060447680f920fd036683688f3030223b447385a3001603640bf4181a0da23cc0938009038a23cc0198ea911c505ee178848882ef03ec92e416d89820904121941482b3190c15195588087278c07c898d13c6010c75489b28087278c01c899f27ee1c3c39a89e30072270c02183351385053600380fe828307140dd40ff970a2b140a08bc9062a11344a0863f16622f2407f933302b6041426e9218828330b413f803901f23aa209cc72d15a2167c0a0813915e90506a04814d028215d44c8414da0da2bd49be87c10e762ad4a8a80ae828341b457a4139a88203da057c0af20da0532057c141007202bc9f1816c815f2a8c92a8bb302b202bc5d6813902eb00e49be40af815e49545d98039154656341258baf038a18642b741599546)))) (q (q (ReplayFast.packedGroup 6 0x5612011c00328a616b401b8031004602742e540318006514c00385ad00f202dc2b985890062057203cc23303f61624071858e80b3001c9f185ad00b1019e09c872d15762b5c555831508f901969f1800902ea049c3db81c50e1e1e240d180650e5a167c54e83bb155d01960048b57059234c40b4859f08e2032202cce71083a00fe18a80030309008ea2985ad016e0ab41198d6301b5007ea2985ad003e0c9c17a81fd005e002c0cc803f000652c48b680650aaa45bca60840d19ca099c8a781c50416038200fc2f50016007c3089455286218a41c583272962581c8b694f103c20764222846c803f514c2d68611003e008c05d80c10186064c2769345002241b402c800b29620bd40fc802f22da01942928079038d019623781990aaa45ba02cc6110ac21bac29281fa8097167c6984023803e001c011838b09de190c05240238046441429380592a31008e00f945320da012c01193ab2a421baa025c00328a616b402581fb049a02dc2c4404b8046000c00f85ad0dd649d495685888047001c011401f8006007a011c00b01b1007e2d685ff00f257342a49453000e012c00f8023058200641bb86fb02ee41b4033803102960bf2025c5ad0bfe01e4ae6906d00960bd42ac80191a29012e02585ad0bfe01e4ae685490bf6514c003806501060b041a18121161e039c1728193255a00da073c00d02920f7c4b18348810703ec257406580ca00c407d814e809741b417e804b00ca019c01880fb00160c9ca5882730065012e17e8007033e020c005804a81070bf400c808308e60f6a070c9af133252fc4e940dbaa7a162206cd44b0332071494182f5005e036406d8b15168a08645b440df8c3a2aec5558135298900de93a803681b707ac15989d32ab6270206cca9703d62662066c9ef0b3e286204ec5892982006c04e8028812f074c04b40cba0da2f9c0658be3138e09443db870f16de03640e28127019a2f8206ccb57156103360e88ab08197188c5588be70196001c5f089c7094a2dba065cbe515624f8c5b780cb1ea6167c5e840cb95620714a188d7680df0bd40378590807716a42a4800712f6133c01d40c981ce2e2a05ec613037234d491d846280ab015434340b380aa4c22052c44101e9025e2d2853a812331f455c8c60810f044c9964085821a0b1201ec53d133100ce49d896d012225ac2ce8087007a257c019860d09761a443af8085129d02464a7896d007a257c1dc8007033e0bf49d090b0810f00cc306894f11f203640e5831081070bf4043403d810600f2042c2dd0056256a041c8f3129e00cc18a82b5127e23e417e80850b4625ac0038083010f04740e44083862a020a042c033062a0ad449f88f9010e130c042861312b5021e019860d002502162d584bf12ce000c20940838032012419382fb033e42b2040c60b0ded01de56b80971455015e00385371fa2014408e843d049e015c2f78643079a12740084057823a150c028811b0c26539c1b6862909ea0be202ac0770122226c05287b70e96015404088ac80ab01dc048889b0b46015c0048083010a1e34391805506ae14e42ef830b10c101563b8808711960152043c0911136020c043842f087622ec25c84a080ab01dc048889b00ae002c0048055118620541b280b2812301dc02b800901f20242059c019115901de02b800b00ee05d43db86db119e001c3d688c280ef015c00580770f3e1ee40ba407780ae01dc00580b30e92020c04280bd02ea1edc391830910b102f602b800b0a4a50c416780570012021c04292b327424512059c087010a1662052c0570c2e065c02b4081810e02042d18828812343746d786b880ef015c03b887b000e21f4005803909ae21ba03bc86f098e015c052880700ee21d423893af103901de02b817f038a01dc3db881d012211ec013886a8123015c8548090814b015c0bf81c510de181c042812e80ef1c8c03b40918c7200e441b407d8c120ef202bc0570cf61e9c02bc07d118e1eb436c931900ae219a03ec82f000e234c041808510ce227c263828080ef2124946881c80b7064c3fe4057a51a20ba02ac0f9001600e4a6d85a528820f1a024c0070057012402b80270092041400c843921f6515c0df800b26ce0ecc02a805b0055015609c8b6100aa313202dc05b09aa53a45ac933315d9016e02d8b450b46105a02dc88f17b62aec02ac5a3294d01266ca8049004e006421c88970ff2574c02d807724ce01cc98b83df068a0de402a817f019101de0618073844211b202dc7f9112e365402480270032485c02d818d03220cc409682fa80b7009c6ca87f9242e225cae980490032499c0d084ef262e002c06440498092006494a8341004e015c087827e80af009c027c34528b101260448027112e574c668804f040100ae5e78b3726662b2a014d3b304dd009e0018027036e00ac024802900320bec0cf804b864e015a024c019001500ae01480190c4a2be2014c0270032000c21c8613104200a452b88970cc61964015826b0702062c2b4804904de037c94a86bd0c52036a024c82714460d046918150807f20040658846805710e441094d10052295c331801900060294015838728ae4874005906d05ea066424d89ef01962d12015c3870052225c0828a570cb2515c87d801907521e9c155800b05ea07fc01f8199097a4d9c9e480bd29620c9c069859109c9) (q (ReplayFast.packedGroup 6 0x130400581750f6e00d44cb87890052003c0104029801601042ce80288083002c55c801918b900d6550802d806a00b45764035878a55b40168103286206642de83150c3a1f7c33a86770b624c6a016c4fb001500a600c8090804b001c5d3402194da175c641400f8c9203dca2e400d80c6263a002c60d1331000600785eb0bca11b400280210cba1984000861103be011c28881b5090a0514012802901ae3a0437a800d0bca17b412a82ef0081000600082ff1d4e000401a8021000a00943078613005a39046f5821113f626640868033028e370a016c2ff0003184c000811d0cba0094330802d04de00d4308860f008500b60008bbb00090006000803500420014012865f0c22198432a860f0cba05146978d37043a08445098535074e34fa000c005004a198432e802d00da0002016cc65000900060029011000a00840168145006a014c00080dd006a184430783ae800300946978d3704820002029c01f000a1844307861314f629a4290835f2c4634fa016c0350042001401286110cc2183c309865d06a640c413781ed005a010a01ac021000a00d40a3860f05f900d618180348083183c03840358042001432f86610caa197401a8041028a002410e4041800a0d4c0bf4035808200840168d47006a0e1c11b4041804200b43078035007201c201ac021005a197c33086550cba0872016c0050c26051408e40218042001401283a903e10086730801f0042394c1cb8e5c8043001430886132c45003e01286550cba1722002c025000a020c20580410cbe17942f686550c1e184c32e85d10b92338c680842900b633746588ccf004232fc177807905a2055a002c08308160104012865f0caa19740378429084a0e942e4805300b600147338e3b1ad658b4068802d026e07848698e05052e157c6dc4005804a197432a85c9000a391c0078213041a37642278dfa801f01bc0208053004a00146b081370cbe020c2058429084a197432a85c900b638dc01a838f00d61a6c96792bf00d237ec150800f01d501a60128e4703c2197432a85c901060a5c2af8dac800b197c041840b008201bc2148425004a197432a85c900b600b4002405b8532016a016c215011100160378053000a0086012865d0caa00b42e440058cba195404180051c2607842238da4800b17b42f282ef006a01041c780250c22092411a808d00d2008400b81e500090236098813719463592034c0d10bda1794177865d0caa020c03490d3088e3552034c60f05ea393a029c0250cba19542e480410852020c7208d711d4e03440f0821504aa39bc6e1855706520a5c09890d31c190106046801f00a601bc1d1804080a7007c0348cd300a6338a034c08d0c22184c17f8069195d023666e86110c2602341ba8e7c811b232400f40898412083c709844f1be1020e2f285eb08d901be01281f080a70e5c1cd8cdc8083197c33086550cba007c020806f00a60bfc10e4079804a08341058cc680df184430983a519b501061d183991d05009601280a3086e183c17a861103be37740e680ef065e0c5c7274025886e17b4012828b05121baa012c0a3036248cc8d581d7196e028c9f49233004a0e1c00f861103be0a743078da11b7e0ebc0e6839f2751009630880a3004a023404481e11d0237c47168d1d047a010440b88130b623aba012c0250caa197421b806f03ae0a449d6406f818a01e2021c3af1a5d0096012804300dd01e6346840d04c901be30780a30c22077c1e082fd075e01bc0728db080df17942f6866b05ce002a021c043004a028c3078613010601e40528d7927c602a4145800b00de0da2054c60f0c264f8c30885e50c0a17ac147822b029611b408284d109da002c0888199296252f406940a5808618443078359118901e600580788107010c05186550cba4eb4308860f0c26077c46282f52466377488b83af032a22e203cc0a30c22183c0f08e812bd237c2034c05319b5010e05185ed004a1bac14593e90c221954309865d00d20f8c2c381ab0759009605193fb1c7a0a2405186110c2607ec00d80252466010c08f81cf01523682021c613051248ccac9401fa0da01e400f8043029a181c298800b02ea1edc0b58788808701e400f80090c92020c07f800b02ea1edc021872d014a57cc55f40a5880a05d2021c0790106010c07f4083800e007e2548079003e181c04181750f6e178c3c44083801601e200fc079010603fc303801f02ea1edc3878789014a167c0938b7d01e22af2052c72d170e02760aa8b56810701e4303800b02ea1edc3dc80830d2210d42ce872d0932006460b408380f20fec021d63500850176262805c80f32b2c60684c717121834619859f0c9616f45e74069a81606c491991ab08f1019e2218bfa809705fc0e281750f6e1e34025819d09f1012e0bf81c502ea1edc387803916ae0b2402580c880cb019432386450596007c4cc82f514560a7c72680ed03590196165801f13321cb4032943914550196003944c80b3001c50689af13324ccc4478105007a13543fc8a04806f1c3c5ab83c2806318bc011c023000e007c303801900c9008e00f8007006219140338019004500c6003944b003e16b4001801925e2019c325805916f62e8c0898141280d008e066812500620ad418a802300d250c2018cbbf0b3e2e5a011c1990c3a0c54011829d26a6417c39a83930e1e) (ReplayFast.packedGroup 6 0x1fa007c03500a600dc208835700f20202002d1e1000a001cac680b5004250c40e2803700860b340b18031062e003c0324021800e0014ac68573016a50c41b991e1004200bc10580e91112221c0204021800a07840d9927b07fe04a41959606800b41b406a8021000a008c1b680350ae20202011c00520da035401080dd0101001683680d5000a008c06e803680ff014c02587ed008d008e1b6800520da035401a8571006d001683680d508220d5c03f835901ba014c002874d0046012a03fd06d01aa0084208835706da00d42b8805300f3168c25f80790c1201fc3a6831b06320fb41178711012a1cd426c80b306710086212906d0041025e04e80970145016683680588127038404c804d00fa001c01a8f0d0125038604c804d0272021c06fd46301271cd4049401f873a007a031c063003d03762bb801e81b715f400f40c7891613ba061c48b26250036265800c8163190c006409b9cd613ba04cc08d00fa0244043802326ce004a049d38d008d021e005859f0139021601180c881070274049807d0072026203ec0c3016205bc063406d86ba007a035c0d307d1018615a82b300c1016602c80368087001c92b400b8016008c005802b0085002e396808700da026c0058083016e1834a31806a8017131c0438007006a01f438184ff001501ae39a938d0015010e042808700d6545439a870f0085002600492e2806b002401a400580120012032c00900c90166004805881b3002406f4077801201da01ec009007900ce004803280ff002403f40d78012148206ac0090331034e00483ae81a30024a8540cd80120bda064c0092791031e0048452818700240c740c18012044205bc009291502c6004944a815b002441840a980122dea052c009187d028e0048a60813b002456b409b8012316204cc00917b5024e0048c4c8123002455d408d80122aaa044c009152d021e0048c00810b002463b40838012324a040c009141901e600487fe80e30024534406f80122922036c009150101ae0048bbe80d300245cb4067801228f2030c0091629016e0048ba280ab00244e04053801227ba026c0091455012e0048984808f00244cc40378012274a018c009135d00b600489fa80172864004c009005a002c0ba87b70e1e00c41d5809d144100b600581750f6e00b40048607024e071401b849f09f900b60038009808e00b40048a5f0805011e13184bb001a0b7ca214043ab0a1cb2016c00b000616ac025802d04c6002406a8403008e010a025c04b04c60024a2181bb0805012e00580090982100c00c937d0096098c23889110fa22e72023c26309f6019a021c253176d00be421802f003e15fc2bb819906e6010617a81631a2900d65fe8afb177200d4113800c8073010413e9414806b240c5dc8441008629ec01a8c8f2a92054c57d803912a657146384035aa2a00d4629404397722bec9db8113005631c2020c649048a05e436e86df245a1ce4164816d067100e60898952806b1ccc8e287350e461cec5fe831509e2169c25f80810f1231c42e985d50cee54e4268858d044500060008468805b000420940298002180a012c46b294e03ba010c00706b100561b5837322b1003e15983170d2500360078007004200348368c84801b003c0148025001a0084304802d15da56245468317002a3312016c021005a41b4502402d804200b40e88025001e322422994070a3e318c0d783e8805b18240148025001a003cac48623005a2d542a793d6805b003c0069589004a06242b882690d0900a6010906d17dd0096010906d008232142d18c46801b0084006800f0cfa00ca010c00b005205d401087d12c66002c27e8041001600e4012802102fe07140438c5d0b4630d2014c039004a008406580f9010d00960078035008500860078021001605d401c87b702fe07140128015159e168c2c540258e1e1e3486482c3020a177c21683128043003c021800b02ea1edc387800f02fe07145ab8024801b003c098800d003e0084016802902fe0714063800b15ce505c0ba4029808e00b400780290041011e016800f0087001c573402d805a008401ac00b0072185c00a83d5159d00b6010800b02ea1edc387810901f20b22010c00f004204c4058402195da2fbc08480ac801b003c010802d0092008401a8041190a00340848a6f03a60b2438a86df08a64fc46234041800e003a01ac00d0212185c240804100864db434b9357247e07bcabd923d038a1edc3df82b7057204ac36d870f0d9a106c09d86e7030600d40b84043801e001c5f540418902185c0068109001615e40ba81150f6e1efc3c686db0e1e19b486486cd020e584c0e281d5025604f409f813b00c2010402a82170c9205e40b9809902fa0ed435340418d561b4c3d4817102fa057a006c02d001a04146ca800e801b00845768617090248fc3df86cd001a04fa016c0210262026c0168ab315da551c30b8481247e1edc3df8d4526c21b6c3668173027605f407980348053001c01440359aae057a016c131013600841c7802d01260e1463180850d92203a016c1310136185c24080f926d900a62c28c5c804319f4007d06d132e003c5f48bef15662ae4065800b17da05d43db83b70032290a007c00f027231fc0058c7d02ea1edc1be8c40801f00b45d58035005a003c00581750f6e265c5d48ab9076e2e640268a38801f))) (q (ReplayFast.packedGroup 5 0x1cd49c6802c80074bc404c85ab00fa0014348864b245a003c01182c900060502007c0990b5601f401f8005810a00142d3800b010d001604280c1000e028c04380050105003601182070079002e033806f01ae4eda002c11301490006008906d000200d400a800501b6003c02580310016014c03680470566033c00c4005a0da000401a801500fa0044002806d012d0016008800d20da000401a807d000a482a008d06d000200aa006d06d0002034a002c00120da00ac06040018002225c0008d95002a41b40078d910cb2003400284b70a8600ec00886290716262cb0d80c6802300046c88659002a16a4ab48586800b0bec0024001802a41b40078439002e0074000800708be015c002c19f216e42d4002801f0035000600e801714ae0dac08b801520da003c17a8001017e031405c81d924f60abc3f4888900b10006007906d05ea001c00e801714ae0dac00a843900e600440108cf524fa056400040218fd24cdc0a8401d802a12da00dc2fb033e42ca00cc0d100fd005e00a823108ba198c2a34015a0da003c21c8027002e158c1b68d992b2a092cac681bf020a146c0e280d5016e008400a4017870e41b406a800f004e030401a80d300fa005c01785170049005e06980350a3a03040238571054900560058089009a023409a80748023022c0478010801f41b400740118176026a007c037001e006c00b801d06e632740c5803300220114028819f0032005417e80d100c63b7200cc037001e0044028824a802b067c1b985a928aa0bf405390b28023003c01b8373112d003e00880370c5a006421c800f01f601ec00a85250d0202aa00ac00f013e004408b800e8023010401b82310032365444b8565002a033446a400f88720104b02840b0052194405884eb001e117c008860124ea1fa2014c041006e08c421c862d00520ac4082807d0032010c02f8343071206a406a81c5016e11ac06c404386a249040564041806e10e42b18d9929c2194400680412c0a045c2058381018e02ec02f4041806e0e1c6cc809f023500de01b86590f4e00dc00c86510c5a10e405e80370082128cb024041803201040508cd7112d010600c80d3006e00640608035001a12cc020804d08d6145c0174041a6ce01040348055062202a2020c0c102b63d5c7a98076806f364401b8a570c7e059201bcd91006e013c52b4037806a295c1c380d50a3a0d5c00c80c100fa01aa011c11300b5008630680611969003e20380c2800b0d5c002800f00460082017c6090349008e011807d006a002c06480fc804700d40e8809901a5008601a8053084a02042088079006d003e002803501b6003c20883570092) (q (ReplayFast.packedGroup 2 0xc02d807d0025000e00392f10126000c002805c8007000c003c09101964bc4002807d0c961c5cac280a880074bc4002807d0006001c004800f0016003401c400f81be0132003c00f0006001c01a8361013a001c069807d022600142354009827201f400280091ce202ba007c00300fa4bc403880050f12) (ReplayFast.packedGroup 0 0x20da000400392f1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39099 : (runProg 6 (evenMask 217) (s39099,get4 s39099 0) p39099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h75 h78 h84 h90 h93 h96 h99 h102 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39099 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4184 u84 84),(R Z7148 u108 108),(R u1 Z4 1)⟩,⟨(R Z969 u67 67),(R Z5167 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2012 71),(R (R Z5648 u96 96) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z6412 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4452 u96 96),(R Z7384 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5308 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2262,Z5823,Z2262,Z2262⟩,⟨Z3318,Z6620,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4788 u90 90) u102 102),Z7579,(R u65 Z431 65)⟩,⟨Z1461,(R (R Z5413 u90 90) u117 117),Z1461,Z1461⟩,⟨Z2482,Z6056,Z2482,Z2482⟩,⟨Z3531,(R Z6825 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R Z5068 u84 84),(R Z7760 u28 28),(R u7 Z720 7)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5524 u93 93),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R Z2689 u56 56),Z6240,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3757,(R Z6978 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4272 u90 90) u102 102),(R (R Z7211 u75 75) u108 108),(R u65 Z29 65)⟩,⟨Z1044,(R (R Z5197 u90 90) u102 102),Z1044,Z1044⟩,⟨(R u120 Z2062 120),Z5685,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3033 57),Z6470,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4548 u102 102),(R (R Z7421 u16 16) u116 116),(R (R Z298 u78 78) u102 102)⟩,⟨Z1196,(R (R Z5332 u90 90) u93 93),Z1196,Z1196⟩,⟨(R Z2320 u61 61),(R Z5894 u16 16),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3355,(R Z6684 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4814 u93 93),Z7620,(R (R Z491 u78 78) u90 90)⟩,⟨(R u63 Z1569 63),(R Z5437 u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2515 57),Z6098,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z6870 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5091 u84 84) u102 102),(R Z7806 u116 116),(R (R Z808 u78 78) u96 96)⟩,⟨Z1837,(R (R Z5547 u93 93) u117 117),Z1837,Z1837⟩,⟨(R u62 Z2781 62),(R Z6294 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3806,(R Z7025 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4328 u102 102),(R (R Z7279 u75 75) u108 108),(R u1 Z45 1)⟩,⟨Z1088,(R Z5237 u96 96),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5725 u102 102),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6518 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4655,(R Z7462 u16 16),(R u71 Z330 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5355 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5980,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3425,Z6739,Z3425,Z3425⟩⟩,⟨⟨Z583,Z4843,Z7673,Z583⟩,⟨(R u1 Z1677 1),(R Z5459 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2586,Z6146,Z2586,Z2586⟩,⟨Z3633,(R Z6891 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5113 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,(R (R Z5587 u96 96) u102 102),Z1894,Z1894⟩,⟨(R u120 Z2914 120),(R Z6332 u16 16),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3864,Z7062,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4407 u93 93) u117 117),(R Z7328 u108 108),Z159⟩,⟨Z1118,(R Z5266 u102 102),Z1118,Z1118⟩,⟨(R Z2185 u108 108),(R Z5764 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3206 126),(R (R Z6562 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4752 u84 84) u90 90),(R Z7520 u116 116),(R u71 Z366 71)⟩,⟨Z1372,(R (R Z5378 u90 90) u117 117),Z1372,Z1372⟩,⟨(R Z2423 u43 43),Z6020,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3458,(R (R Z6789 u16 16) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z638,Z4883,(R Z7727 u108 108),Z638⟩,⟨Z1729,Z5492,Z1729,Z1729⟩,⟨(R u99 Z2651 99),(R Z6190 u75 75),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3712,(R Z6934 u16 16),Z3712,Z3712⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5134 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1940,(R Z5611 u96 96),Z1940,Z1940⟩,⟨(R u57 Z2947 57),Z6368,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3988 u90 90),(R Z7114 u108 108),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4208,(R Z7165 u116 116),(R u1 Z10 1)⟩,⟨Z976,(R Z5173 u84 84),Z976,Z976⟩,⟨(R u71 Z2019 71),(R Z5658 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6428,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4484,(R Z7388 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5316 u90 90) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2267 u43 43),(R Z5833 u117 117),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3322,Z6654,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z452 14),(R Z4793 u90 90),(R Z7589 u28 28),(R u14 Z452 14)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5421 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2490,Z6066,Z2490,Z2490⟩,⟨Z3547,(R Z6837 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z7765 u28 28) u108 108),(R u71 Z733 71)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5530 u93 93),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2726,(R Z6254 u28 28),Z2726,Z2726⟩,⟨Z3763,(R Z6992 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4295 u90 90),(R (R Z7234 u75 75) u108 108),(R u65 Z33 65)⟩,⟨Z1050,(R (R Z5204 u90 90) u117 117),Z1050,Z1050⟩,⟨(R u120 Z2075 120),Z5693,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6480 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4571,(R Z7438 u16 16),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2342,Z5942,Z2342,Z2342⟩,⟨Z3373,(R Z6700 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u43 43),(R Z4820 u93 93),(R Z7632 u116 116),(R Z515 u43 43)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5443 u102 102),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z6108,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R Z6876 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R Z5096 u84 84),(R (R Z7813 u108 108) u116 116),(R u1 Z814 1)⟩,⟨(R u99 Z1851 99),(R (R Z5562 u93 93) u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6302 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3825,(R (R Z7032 u108 108) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4371 u93 93) u96 96),(R (R Z7283 u75 75) u108 108),(R u65 Z65 65)⟩,⟨(R Z1100 u30 30),(R Z5245 u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5732 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3191 62),(R Z6528 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z334,Z4668,(R (R Z7477 u16 16) u116 116),Z334⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5359 u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),Z5988,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,(R (R Z6749 u16 16) u75 75),Z3433,Z3433⟩⟩,⟨⟨(R Z593 u75 75),(R Z4849 u102 102),(R Z7682 u108 108),(R Z593 u75 75)⟩,⟨(R u65 Z1694 65),Z5466,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),Z6158,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3663,Z6896,Z3663,Z3663⟩⟩,⟨⟨Z873,(R (R Z5119 u84 84) u96 96),Z873,Z873⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5592 u96 96),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R (R Z6342 u16 16) u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,⟨Z3874,(R (R Z7072 u16 16) u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z164,(R Z4416 u93 93),(R Z7349 u108 108),Z164⟩,⟨Z1125,Z5275,Z1125,Z1125⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5770 u117 117),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3210 126),Z6572,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4758 u84 84),(R Z7535 u108 108),(R u71 Z370 71)⟩,⟨(R Z1390 u75 75),(R Z5392 u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2434 107),Z6028,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,(R Z6796 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4889,(R (R Z7737 u28 28) u108 108),(R (R Z650 u78 78) u93 93)⟩,⟨Z1741,(R Z5504 u117 117),Z1741,Z1741⟩,⟨(R u99 Z2659 99),(R Z6200 u75 75),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3726,(R (R Z6942 u16 16) u108 108),Z3726,Z3726⟩⟩,⟨⟨Z917,(R (R Z5141 u84 84) u102 102),Z917,Z917⟩,⟨Z1948,(R Z5625 u96 96),Z1948,Z1948⟩,⟨(R u121 Z2951 121),Z6382,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7128 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4232,(R Z7179 u75 75),(R u1 Z16 1)⟩,⟨Z983,(R (R Z5179 u84 84) u117 117),Z983,Z983⟩,⟨Z2030,Z5665,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6440,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z247,(R Z4516 u102 102),(R Z7394 u108 108),Z247⟩,⟨(R u71 Z1169 71),(R Z5321 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2304,Z5845,Z2304,Z2304⟩,⟨Z3327,Z6664,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z458 14),(R Z4799 u93 93),(R Z7594 u28 28),(R u14 Z458 14)⟩,⟨Z1554,(R Z5426 u93 93),Z1554,Z1554⟩,⟨(R Z2502 u108 108),Z6080,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3566,(R (R Z6846 u28 28) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5081 u84 84) u90 90),(R Z7772 u108 108),(R u71 Z746 71)⟩,⟨Z1829,(R (R Z5536 u93 93) u102 102),Z1829,Z1829⟩,⟨Z2738,Z6272,Z2738,Z2738⟩,⟨Z3780,(R (R Z6997 u28 28) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4308 u90 90),(R (R Z7251 u28 28) u75 75),(R u1 Z37 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5215,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z5700,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3079,Z6492,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z317 7),Z4584,(R (R Z7447 u16 16) u28 28),(R u7 Z317 7)⟩,⟨Z1235,(R (R Z5342 u90 90) u96 96),Z1235,Z1235⟩,⟨Z2347,(R Z5962 u75 75),Z2347,Z2347⟩,⟨Z3382,Z6713,Z3382,Z3382⟩⟩,⟨⟨Z546,(R Z4826 u96 96),(R Z7643 u28 28),Z546⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5448,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2560,Z6118,Z2560,Z2560⟩,⟨Z3613,(R Z6883 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5102 u84 84) u93 93) u96 96),(R Z7835 u116 116),(R u1 Z830 1)⟩,⟨Z1873,(R (R Z5568 u93 93) u117 117),Z1873,Z1873⟩,⟨(R u63 Z2836 63),(R (R Z6310 u16 16) u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3837,(R (R Z7043 u28 28) u75 75),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4380 u93 93) u102 102),(R Z7295 u16 16),(R u65 Z69 65)⟩,⟨Z1104,Z5253,Z1104,Z1104⟩,⟨Z2151,(R (R Z5739 u102 102) u117 117),Z2151,Z2151⟩,⟨(R u126 Z3198 126),(R Z6536 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4680 u117 117),(R Z7491 u28 28),(R u7 Z340 7)⟩,⟨Z1358,(R (R Z5366 u90 90) u102 102),Z1358,Z1358⟩,⟨Z2401,Z5996,Z2401,Z2401⟩,⟨Z3443,Z6770,Z3443,Z3443⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z4860,(R Z7691 u28 28),(R (R Z597 u75 75) u108 108)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5471,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2613,Z6168,Z2613,Z2613⟩,⟨Z3689,Z6900,Z3689,Z3689⟩⟩,⟨⟨Z879,(R (R (R Z5123 u84 84) u96 96) u117 117),Z879,Z879⟩,⟨Z1925,(R (R Z5598 u96 96) u102 102),Z1925,Z1925⟩,⟨(R u120 (R Z2930 u116 116) 120),Z6350,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩,⟨Z3878,(R Z7081 u16 16),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4428 u96 96) u102 102),(R (R Z7358 u28 28) u108 108),Z182⟩,⟨Z1129,Z5292,Z1129,Z1129⟩,⟨Z2254,Z5777,Z2254,Z2254⟩,⟨(R u63 Z3231 63),(R Z6588 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4764 u84 84) u117 117),(R Z7557 u108 108),(R u1 Z392 1)⟩,⟨Z1430,(R Z5398 u90 90),Z1430,Z1430⟩,⟨Z2454,(R Z6036 u75 75),Z2454,Z2454⟩,⟨Z3505,Z6805,Z3505,Z3505⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R Z5059 u84 84) u93 93),(R Z7742 u28 28),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1754,(R (R Z5513 u93 93) u96 96),Z1754,Z1754⟩,⟨Z2670,(R (R Z6218 u75 75) u108 108),Z2670,Z2670⟩,⟨Z3735,(R Z6955 u108 108),Z3735,Z3735⟩⟩,⟨⟨Z942,(R Z5149 u84 84),Z942,Z942⟩,⟨(R u7 Z1981 7),(R Z5632 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z6394 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4148 u84 84) u102 102),(R Z7134 u28 28),(R (R Z4148 u84 84) u102 102),(R (R Z4148 u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R (R (R Z7192 u16 16) u28 28) u75 75),(R u65 Z21 65)⟩,⟨Z1030,(R (R Z5188 u84 84) u117 117),Z1030,Z1030⟩,⟨Z2052,Z5670,Z2052,Z2052⟩,⟨(R u57 Z3020 57),Z6452,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,(R Z4536 u102 102),(R (R Z7409 u16 16) u116 116),Z270⟩,⟨(R u71 Z1175 71),(R (R (R Z5327 u90 90) u93 93) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2313,(R Z5858 u117 117),Z2313,Z2313⟩,⟨Z3341,Z6672,Z3341,Z3341⟩⟩,⟨⟨Z481,Z4803,(R Z7601 u108 108),Z481⟩,⟨(R u63 Z1562 63),(R (R Z5432 u96 96) u102 102),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2506 u108 108),Z6090,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3572,Z6858,Z3572,Z3572⟩⟩,⟨⟨Z802,(R (R Z5086 u84 84) u90 90),(R Z7785 u116 116),Z802⟩,⟨Z1833,(R Z5543 u93 93),Z1833,Z1833⟩,⟨(R Z2745 u61 61),(R Z6280 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3792,(R Z7005 u108 108),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4321,(R (R Z7261 u75 75) u108 108),(R u1 Z41 1)⟩,⟨Z1079,(R Z5227 u93 93),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5711 u102 102),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6500,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4632,(R (R Z7452 u16 16) u28 28),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5348 u90 90) u96 96) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2356 62),(R Z5972 u16 16),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,(R Z6729 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z561,(R (R Z4834 u96 96) u117 117),Z7655,Z561⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5454 u102 102),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2581,(R Z6130 u28 28),Z2581,Z2581⟩,⟨Z3618,Z6887,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5108 u84 84) u93 93),(R Z7840 u116 116),(R u65 Z847 65)⟩,⟨Z1879,(R Z5575 u93 93),Z1879,Z1879⟩,⟨(R u120 Z2858 120),(R Z6318 u16 16),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3860,Z7055,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4399 u93 93),(R (R Z7303 u16 16) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,(R Z5261 u102 102),Z1113,Z1113⟩,⟨Z2162,(R (R Z5748 u102 102) u117 117),Z2162,Z2162⟩,⟨(R u126 Z3202 126),(R Z6550 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4703,Z7506,(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R Z5374 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2409 63),Z6010,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3451,(R Z6779 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z606 14),(R Z4864 u117 117),(R Z7703 u116 116),(R u14 Z606 14)⟩,⟨Z1715,Z5486,Z1715,Z1715⟩,⟨Z2626,(R Z6178 u75 75),Z2626,Z2626⟩,⟨Z3706,Z6920,Z3706,Z3706⟩⟩,⟨⟨Z897,(R Z5130 u84 84),Z897,Z897⟩,⟨Z1931,(R (R (R Z5604 u96 96) u102 102) u117 117),Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6358,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3882,(R Z7097 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4440 u96 96),Z7365,(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5299 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2258,Z5817,Z2258,Z2258⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6608,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4782,(R Z7568 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5404 u90 90) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6046,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3521,Z6812,Z3521,Z3521⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5063 u84 84),(R Z7747 u28 28),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R Z1761 u102 102),(R (R (R Z5517 u93 93) u96 96) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2680,(R Z6232 u75 75),Z2680,Z2680⟩,⟨Z3750,Z6966,Z3750,Z3750⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5153 u84 84) u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),(R Z5638 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),Z6404,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4171 u84 84),Z7140,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4197 u93 93),Z7158,(R u1 Z5 1)⟩,⟨Z971,(R (R Z5168 u84 84) u117 117),Z971,Z971⟩,⟨(R u71 Z2013 71),(R Z5655 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),Z6416,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4456 u96 96) u117 117),Z7385,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5313 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2264 u43 43),(R Z5824 u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3319,(R Z6622 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z436 u75 75),(R Z4789 u90 90),Z7582,(R Z436 u75 75)⟩,⟨Z1464,(R (R Z5418 u93 93) u96 96),Z1464,Z1464⟩,⟨Z2484,Z6060,Z2484,Z2484⟩,⟨Z3534,(R Z6829 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5069 u84 84) u117 117),(R Z7762 u28 28),(R u7 Z722 7)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5525 u93 93),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R Z2692 u56 56),Z6244,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3759,(R Z6980 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4284 u90 90),(R (R Z7217 u28 28) u75 75),(R u65 Z30 65)⟩,⟨Z1046,(R Z5200 u90 90),Z1046,Z1046⟩,⟨(R u120 Z2064 120),Z5687,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3046 121),Z6472,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4560,(R Z7428 u16 16),(R u7 Z302 7)⟩,⟨Z1199,(R (R Z5333 u90 90) u93 93),Z1199,Z1199⟩,⟨Z2325,Z5898,Z2325,Z2325⟩,⟨Z3357,Z6688,Z3357,Z3357⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4815 u93 93) u102 102),(R Z7621 u116 116),(R (R Z492 u78 78) u90 90)⟩,⟨Z1574,(R Z5438 u96 96),Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z6100,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z6871,Z3591,Z3591⟩⟩,⟨⟨(R Z809 u96 96),(R Z5092 u84 84),(R Z7808 u108 108),(R Z809 u96 96)⟩,⟨Z1838,(R Z5549 u93 93),Z1838,Z1838⟩,⟨(R u62 Z2789 62),(R Z6296 u16 16),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3809,(R Z7027 u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4340,(R Z7280 u75 75),(R u65 Z62 65)⟩,⟨Z1089,(R Z5239 u96 96),Z1089,Z1089⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5726 u102 102),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6520 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4659 u117 117),(R (R Z7464 u16 16) u108 108),(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5356 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2365 62),Z5982,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,Z6742,Z3427,Z3427⟩⟩,⟨⟨Z584,Z4844,(R Z7674 u108 108),Z584⟩,⟨(R u1 Z1678 1),(R (R Z5460 u102 102) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2596,Z6148,Z2596,Z2596⟩,⟨Z3637,Z6892,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5115 u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,(R Z5588 u96 96),Z1895,Z1895⟩,⟨(R u120 Z2920 120),(R (R Z6334 u16 16) u108 108),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3866,(R Z7064 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4408 u93 93) u117 117),Z7337,Z161⟩,⟨Z1119,Z5269,Z1119,Z1119⟩,⟨(R Z2186 u108 108),Z5766,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3207 126),(R (R Z6564 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4754 u84 84) u93 93),(R Z7525 u28 28),(R u71 Z367 71)⟩,⟨Z1376,(R Z5380 u90 90),Z1376,Z1376⟩,⟨(R u107 Z2428 107),(R Z6022 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3488,(R (R Z6791 u16 16) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4884,(R Z7733 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨Z1734,(R Z5495 u117 117),Z1734,Z1734⟩,⟨(R u99 Z2655 99),(R Z6192 u75 75),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3713,(R (R Z6936 u16 16) u28 28),Z3713,Z3713⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5136 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1942,(R Z5612 u96 96),Z1942,Z1942⟩,⟨(R (R u57 Z2948 57) u61 61),Z6370,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4121 u84 84),(R Z7118 u28 28),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4212 u102 102),(R Z7167 u108 108),(R u1 Z12 1)⟩,⟨Z977,(R (R Z5174 u84 84) u117 117),Z977,Z977⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5659 u102 102) u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6432,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4495,(R Z7390 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5317 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,Z5838,Z2295,Z2295⟩,⟨Z3323,Z6656,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z453 14),(R Z4794 u90 90),(R Z7591 u28 28),(R u14 Z453 14)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5423 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2495,Z6068,Z2495,Z2495⟩,⟨Z3550,(R Z6839 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R (R Z7766 u28 28) u116 116),(R u71 Z739 71)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5532 u93 93) u102 102),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2729,(R Z6256 u28 28),Z2729,Z2729⟩,⟨Z3764,(R Z6993 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4300 u90 90) u117 117),(R Z7242 u75 75),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1070 u93 93),(R Z5206 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 Z2076 120),(R Z5694 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3059 121),Z6484,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4572,(R (R Z7440 u16 16) u108 108),(R u7 Z314 7)⟩,⟨(R u120 Z1212 120),(R (R Z5338 u90 90) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2344,Z5954,Z2344,Z2344⟩,⟨Z3375,(R Z6704 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z517 u43 43),(R Z4821 u93 93),Z7637,(R Z517 u43 43)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5444,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6110 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z6878 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R Z5097 u84 84),(R Z7814 u108 108),(R u1 Z817 1)⟩,⟨Z1857,(R Z5564 u93 93),Z1857,Z1857⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6304 u16 16),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3830,(R Z7033 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4372 u93 93) u96 96),(R (R Z7287 u75 75) u108 108),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R Z5247 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2136,(R (R Z5734 u102 102) u117 117),Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6532,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4675,(R (R (R Z7484 u16 16) u108 108) u116 116),(R u7 Z335 7)⟩,⟨Z1341,(R Z5361 u90 90),Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z5990 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3434,(R (R Z6754 u28 28) u75 75),Z3434,Z3434⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z4852 u102 102),(R (R Z7683 u108 108) u116 116),(R (R Z594 u75 75) u108 108)⟩,⟨(R u65 Z1695 65),Z5467,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),(R Z6162 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3672,(R Z6897 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z875,(R (R Z5120 u84 84) u96 96),Z875,Z875⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5593 u96 96),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u120 (R Z2927 u116 116) 120),(R (R Z6344 u16 16) u116 116),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩,⟨Z3875,(R Z7073 u16 16),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z165,(R Z4423 u96 96),(R Z7353 u28 28),Z165⟩,⟨Z1126,Z5286,Z1126,Z1126⟩,⟨(R u107 (R u99 Z2232 99) 107),Z5772,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u63 Z3228 63),Z6580,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z386,(R Z4761 u84 84),(R Z7544 u116 116),Z386⟩,⟨(R Z1391 u75 75),(R (R Z5393 u90 90) u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2438 107),Z6029,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3500,Z6800,Z3500,Z3500⟩⟩,⟨⟨(R Z651 u93 93),Z4892,(R Z7738 u28 28),(R Z651 u93 93)⟩,⟨Z1746,(R (R Z5509 u93 93) u96 96),Z1746,Z1746⟩,⟨(R Z2661 u116 116),(R Z6202 u75 75),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3729,(R Z6949 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z926,(R (R Z5142 u84 84) u102 102),Z926,Z926⟩,⟨Z1949,(R Z5626 u96 96),Z1949,Z1949⟩,⟨(R u121 Z2952 121),(R Z6386 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4131 u84 84),(R Z7131 u28 28),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,(R Z7182 u75 75),(R u1 Z17 1)⟩,⟨Z986,(R Z5181 u84 84),Z986,Z986⟩,⟨Z2031,Z5666,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6442 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z259,(R Z4524 u102 102),(R Z7398 u16 16),Z259⟩,⟨(R u71 Z1171 71),(R Z5322 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2306,(R Z5848 u117 117),Z2306,Z2306⟩,⟨Z3333,(R Z6666 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z459 14),(R Z4800 u96 96),(R (R Z7595 u28 28) u116 116),(R u14 Z459 14)⟩,⟨Z1556,(R (R Z5427 u93 93) u117 117),Z1556,Z1556⟩,⟨(R Z2503 u108 108),Z6082,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3568,Z6850,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5082 u84 84) u90 90),Z7782,(R u71 Z751 71)⟩,⟨Z1830,(R (R Z5537 u93 93) u102 102),Z1830,Z1830⟩,⟨(R Z2740 u61 61),Z6274,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3782,(R (R Z6999 u28 28) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4313 u93 93),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u1 Z38 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5216,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2100 57),(R Z5703 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3092 u64 64),(R Z6493 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4624,(R (R Z7448 u16 16) u28 28),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R (R Z5344 u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2348,(R Z5964 u75 75),Z2348,Z2348⟩,⟨Z3384,Z6725,Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4828 u96 96),(R Z7646 u28 28),Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5449,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2573,Z6122,Z2573,Z2573⟩,⟨Z3614,(R Z6884 u75 75),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5103 u84 84) u93 93),(R Z7837 u108 108),(R u65 Z840 65)⟩,⟨Z1874,(R Z5570 u93 93),Z1874,Z1874⟩,⟨(R u63 Z2839 63),(R (R Z6312 u16 16) u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3854,(R Z7044 u75 75),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4384 u93 93),(R (R Z7297 u16 16) u28 28),(R u65 Z70 65)⟩,⟨Z1105,(R Z5254 u117 117),Z1105,Z1105⟩,⟨Z2157,(R Z5741 u102 102),Z2157,Z2157⟩,⟨(R u126 Z3199 126),(R Z6538 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4687,Z7495,(R u7 Z341 7)⟩,⟨Z1359,(R (R Z5367 u90 90) u102 102),Z1359,Z1359⟩,⟨Z2403,Z5998,Z2403,Z2403⟩,⟨Z3445,Z6773,Z3445,Z3445⟩⟩,⟨⟨Z599,Z4861,(R (R Z7695 u28 28) u116 116),Z599⟩,⟨(R u65 Z1703 65),Z5481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2617,(R Z6172 u75 75),Z2617,Z2617⟩,⟨Z3690,(R Z6911 u75 75),Z3690,Z3690⟩⟩,⟨⟨Z882,(R (R Z5125 u84 84) u96 96),Z882,Z882⟩,⟨Z1926,(R (R Z5600 u96 96) u102 102),Z1926,Z1926⟩,⟨(R u57 Z2933 57),Z6352,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3879,(R Z7085 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z185,(R Z4429 u96 96),(R (R Z7360 u28 28) u116 116),Z185⟩,⟨(R u7 Z1132 7),Z5293,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2255,(R Z5779 u117 117),Z2255,Z2255⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6592,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4766 u84 84),(R Z7561 u108 108),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5399 u90 90) u117 117),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2459,Z6040,Z2459,Z2459⟩,⟨Z3506,Z6807,Z3506,Z3506⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z5060 u84 84) u96 96),(R Z7743 u28 28),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1758,(R (R Z5514 u93 93) u96 96),Z1758,Z1758⟩,⟨Z2674,(R Z6224 u75 75),Z2674,Z2674⟩,⟨Z3737,(R Z6957 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z943,(R Z5150 u84 84),Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z5633 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z6396 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4152 u84 84),(R (R Z7135 u28 28) u116 116),(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4260 u90 90) u93 93),(R (R Z7196 u16 16) u75 75),(R u65 Z22 65)⟩,⟨Z1032,(R Z5193 u90 90),Z1032,Z1032⟩,⟨(R Z2053 u56 56),Z5680,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3022 57),(R Z6456 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4539 u102 102) u117 117),(R (R Z7413 u16 16) u28 28),(R Z294 u78 78)⟩,⟨Z1177,(R (R Z5328 u90 90) u93 93),Z1177,Z1177⟩,⟨(R Z2316 u61 61),(R Z5864 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3351,(R Z6674 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4806,(R Z7603 u116 116),(R (R Z487 u78 78) u90 90)⟩,⟨(R u63 Z1563 63),(R Z5433 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2507,Z6092,Z2507,Z2507⟩,⟨Z3574,(R Z6859 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5088 u84 84) u93 93),(R Z7787 u108 108),(R (R Z805 u78 78) u96 96)⟩,⟨Z1834,(R Z5544 u93 93),Z1834,Z1834⟩,⟨Z2772,Z6284,Z2772,Z2772⟩,⟨Z3800,Z7010,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4323,(R Z7262 u75 75),(R u1 Z42 1)⟩,⟨Z1080,(R (R Z5231 u93 93) u117 117),Z1080,Z1080⟩,⟨(R u121 Z2115 121),(R Z5712 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6502,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4635 u117 117),(R Z7455 u16 16),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R (R Z5350 u90 90) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5974,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3413,Z6732,Z3413,Z3413⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4836 u96 96),(R Z7656 u108 108),(R (R Z569 u16 16) u28 28)⟩,⟨Z1659,(R Z5456 u102 102),Z1659,Z1659⟩,⟨Z2582,Z6134,Z2582,Z2582⟩,⟨Z3619,Z6888,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5109 u84 84) u93 93),(R (R Z7844 u108 108) u116 116),(R u65 Z849 65)⟩,⟨Z1885,(R (R Z5577 u93 93) u117 117),Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6326 u16 16),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3861,Z7057,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4400 u93 93),Z7314,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5262 u102 102),Z1114,Z1114⟩,⟨Z2171,Z5761,Z2171,Z2171⟩,⟨(R u126 Z3203 126),(R Z6552 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4704,(R Z7510 u116 116),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R Z5375 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2411 63),Z6012,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3452,(R Z6780 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z609 14),Z4866,Z7706,(R u14 Z609 14)⟩,⟨Z1723,Z5488,Z1723,Z1723⟩,⟨Z2631,(R Z6180 u75 75),Z2631,Z2631⟩,⟨Z3707,Z6923,Z3707,Z3707⟩⟩,⟨⟨Z909,(R Z5131 u84 84),Z909,Z909⟩,⟨Z1934,(R (R Z5606 u96 96) u102 102),Z1934,Z1934⟩,⟨(R u57 Z2941 57),Z6360,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3883,Z7101,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4443 u96 96),(R Z7366 u108 108),(R (R Z191 u67 67) u84 84)⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,Z5818,Z2259,Z2259⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6610,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4785 u90 90) u93 93),Z7572,(R u65 Z421 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5406 u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6048,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3522,(R Z6816 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z705,(R Z5065 u84 84),(R Z7754 u28 28),Z705⟩,⟨Z1762,(R (R Z5519 u93 93) u96 96),Z1762,Z1762⟩,⟨Z2681,(R Z6234 u16 16),Z2681,Z2681⟩,⟨Z3753,(R Z6967 u108 108),Z3753,Z3753⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5155 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1997 7),(R (R Z5639 u96 96) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6406,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4172 u84 84),(R Z7141 u108 108),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4200 u93 93),(R Z7159 u108 108),(R u1 Z6 1)⟩,⟨Z973,(R Z5170 u84 84),Z973,Z973⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5656 u102 102),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2965,Z6418,Z2965,Z2965⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4464 u96 96),(R Z7386 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5314 u90 90) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2265 u43 43),Z5826,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3320,Z6626,Z3320,Z3320⟩⟩,⟨⟨Z440,(R Z4791 u90 90),(R Z7586 u116 116),Z440⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5419 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2488,(R Z6062 u28 28),Z2488,Z2488⟩,⟨Z3545,Z6830,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R Z5071 u84 84),(R (R Z7763 u28 28) u108 108),(R u7 Z723 7)⟩,⟨(R u99 Z1797 99),(R Z5526 u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2722,Z6248,Z2722,Z2722⟩,⟨Z3760,Z6986,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4288 u90 90),(R Z7221 u75 75),(R u65 Z31 65)⟩,⟨Z1047,(R Z5201 u90 90),Z1047,Z1047⟩,⟨(R u120 Z2073 120),(R Z5689 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6476,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4564,(R (R Z7430 u16 16) u108 108),(R u7 Z304 7)⟩,⟨Z1203,(R (R Z5334 u90 90) u93 93),Z1203,Z1203⟩,⟨Z2332,Z5918,Z2332,Z2332⟩,⟨Z3359,(R Z6692 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z499,(R Z4816 u93 93),Z7622,Z499⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5439 u96 96) u117 117),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u121 Z2535 121),(R Z6102 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,(R Z6872 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5094 u84 84),(R Z7810 u116 116),(R (R Z810 u78 78) u96 96)⟩,⟨(R u99 Z1845 99),(R Z5559 u93 93),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u62 Z2790 62),(R Z6298 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3823,(R Z7029 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4356 u117 117),(R (R Z7281 u75 75) u116 116),(R u65 Z63 65)⟩,⟨Z1092,(R Z5241 u96 96),Z1092,Z1092⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5727 u102 102),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3188 62),Z6524,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4660 u117 117),(R Z7474 u16 16),(R u71 Z332 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5357 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5984,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3428,(R Z6744 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z586,(R Z4845 u117 117),(R Z7676 u116 116),Z586⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5462 u102 102),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2605,Z6150,Z2605,Z2605⟩,⟨Z3641,Z6893,Z3641,Z3641⟩⟩,⟨⟨Z864,(R (R (R Z5116 u84 84) u96 96) u102 102),Z864,Z864⟩,⟨Z1897,(R Z5590 u96 96),Z1897,Z1897⟩,⟨(R u120 Z2924 120),(R (R Z6336 u16 16) u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z3868,(R Z7066 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z162,(R Z4413 u93 93),(R Z7339 u108 108),Z162⟩,⟨Z1123,Z5271,Z1123,Z1123⟩,⟨Z2187,Z5768,Z2187,Z2187⟩,⟨(R u126 Z3208 126),(R Z6568 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4756 u84 84),(R (R Z7529 u28 28) u116 116),(R u71 Z368 71)⟩,⟨(R Z1388 u75 75),(R Z5390 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2429,(R Z6024 u116 116),Z2429,Z2429⟩,⟨Z3489,Z6793,Z3489,Z3489⟩⟩,⟨⟨(R Z647 u78 78),(R Z4885 u117 117),(R Z7735 u28 28),(R Z647 u78 78)⟩,⟨Z1736,Z5497,Z1736,Z1736⟩,⟨(R u99 Z2656 99),(R (R Z6194 u28 28) u75 75),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3715,(R Z6937 u16 16),Z3715,Z3715⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5138 u84 84) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1943,(R (R Z5613 u96 96) u117 117),Z1943,Z1943⟩,⟨(R u121 Z2949 121),Z6378,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4123 u84 84),Z7122,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4216,(R (R Z7168 u108 108) u116 116),(R u1 Z13 1)⟩,⟨Z980,(R Z5176 u84 84),Z980,Z980⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5661 u102 102),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6434 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4500 u117 117),(R Z7392 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5319 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2297,(R Z5839 u117 117),Z2297,Z2297⟩,⟨Z3325,(R Z6660 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z456,(R (R Z4795 u90 90) u117 117),(R Z7592 u28 28),Z456⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R Z5424 u93 93),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨Z2500,Z6070,Z2500,Z2500⟩,⟨Z3563,(R Z6842 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5076 u84 84) u90 90),(R (R Z7768 u28 28) u116 116),(R u71 Z740 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5534 u93 93) u102 102),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2731,Z6260,Z2731,Z2731⟩,⟨Z3776,(R Z6995 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,(R Z4305 u90 90),(R (R Z7244 u75 75) u108 108),Z35⟩,⟨(R Z1072 u117 117),Z5210,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2078 u102 102),Z5696,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6486 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4575 u117 117),(R (R Z7444 u16 16) u28 28),(R u7 Z315 7)⟩,⟨(R u120 Z1224 120),(R (R Z5340 u90 90) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2345,Z5956,Z2345,Z2345⟩,⟨Z3378,Z6708,Z3378,Z3378⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4822 u93 93) u117 117),(R Z7639 u108 108),(R Z518 u43 43)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5446,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6112 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R (R Z6879 u108 108) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5098 u84 84) u117 117),(R Z7817 u116 116),(R u1 Z823 1)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5566 u93 93),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 Z2816 126),(R Z6306 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3833,(R Z7037 u75 75),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4376 u93 93),(R (R (R Z7288 u75 75) u108 108) u116 116),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),Z5248,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2140,(R Z5736 u102 102),Z2140,Z2140⟩,⟨(R u126 Z3195 126),(R Z6533 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4676,(R (R Z7485 u16 16) u108 108),(R u7 Z337 7)⟩,⟨Z1352,(R (R Z5363 u90 90) u102 102),Z1352,Z1352⟩,⟨(R u126 Z2386 126),(R Z5992 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,(R Z6758 u75 75),Z3437,Z3437⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z4853 u102 102),(R Z7684 u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5468,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2611,(R Z6164 u116 116),Z2611,Z2611⟩,⟨Z3675,Z6898,Z3675,Z3675⟩⟩,⟨⟨Z877,(R (R Z5121 u84 84) u96 96),Z877,Z877⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5594 u96 96) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u120 Z2928 120),(R Z6346 u16 16),(R u120 Z2928 120),(R u120 Z2928 120)⟩,⟨Z3876,(R Z7076 u16 16),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z166,(R Z4424 u96 96),(R Z7356 u28 28),Z166⟩,⟨Z1127,(R Z5288 u117 117),Z1127,Z1127⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z5774,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R u63 Z3229 63),Z6584,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z387,(R Z4762 u84 84),(R Z7553 u108 108),Z387⟩,⟨(R Z1392 u75 75),(R Z5395 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2440 107),Z6030,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3501,(R Z6802 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u14 Z657 14),(R Z4899 u117 117),(R (R Z7739 u28 28) u116 116),(R u14 Z657 14)⟩,⟨Z1752,(R (R (R Z5510 u93 93) u96 96) u102 102),Z1752,Z1752⟩,⟨Z2668,(R Z6212 u75 75),Z2668,Z2668⟩,⟨Z3732,Z6953,Z3732,Z3732⟩⟩,⟨⟨Z938,(R (R Z5143 u84 84) u102 102),Z938,Z938⟩,⟨Z1950,(R (R Z5628 u96 96) u117 117),Z1950,Z1950⟩,⟨(R u121 Z2953 121),Z6390,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7132 u28 28),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4239 u117 117),(R (R Z7184 u75 75) u108 108),(R u1 Z18 1)⟩,⟨Z989,(R (R Z5183 u84 84) u117 117),Z989,Z989⟩,⟨Z2032,Z5667,Z2032,Z2032⟩,⟨Z3018,(R Z6444 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u14 Z262 14),(R Z4532 u102 102),(R Z7405 u16 16),(R u14 Z262 14)⟩,⟨(R u71 Z1172 71),(R (R Z5323 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2308,(R Z5853 u117 117),Z2308,Z2308⟩,⟨Z3337,(R Z6668 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z464,Z4801,(R Z7596 u28 28),Z464⟩,⟨(R u63 Z1557 63),(R Z5429 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2504,Z6084,Z2504,Z2504⟩,⟨Z3569,(R Z6852 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5083 u84 84) u90 90),(R Z7783 u108 108),(R Z754 u75 75)⟩,⟨Z1831,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1831,Z1831⟩,⟨(R Z2741 u61 61),Z6276,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3783,Z7003,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4316 u93 93),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u1 Z39 1)⟩,⟨Z1076,(R Z5223 u93 93),Z1076,Z1076⟩,⟨(R u57 Z2102 57),(R Z5709 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6496 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4628,(R (R (R Z7449 u16 16) u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R (R Z5345 u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2351 62),Z5968,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z6726,Z3385,Z3385⟩⟩,⟨⟨Z550,(R Z4830 u96 96),(R (R Z7650 u28 28) u116 116),Z550⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5450 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6124,Z2576,Z2576⟩,⟨Z3615,Z6885,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5105 u84 84) u93 93),(R (R Z7838 u108 108) u116 116),(R u65 Z843 65)⟩,⟨Z1876,(R Z5572 u93 93),Z1876,Z1876⟩,⟨(R Z2848 u56 56),(R Z6313 u16 16),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,(R Z7047 u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4392 u93 93),(R Z7298 u16 16),(R u65 Z71 65)⟩,⟨Z1108,(R Z5258 u102 102),Z1108,Z1108⟩,⟨Z2159,(R (R Z5743 u102 102) u117 117),Z2159,Z2159⟩,⟨(R u126 Z3200 126),(R Z6546 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4688,(R Z7499 u116 116),(R u7 Z344 7)⟩,⟨Z1361,(R (R (R Z5369 u90 90) u102 102) u117 117),Z1361,Z1361⟩,⟨(R u63 Z2404 63),Z6006,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3446,Z6774,Z3446,Z3446⟩⟩,⟨⟨(R u14 Z602 14),Z4862,Z7699,(R u14 Z602 14)⟩,⟨(R u65 Z1704 65),Z5483,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R (R Z6174 u16 16) u75 75),Z2620,Z2620⟩,⟨Z3691,(R (R Z6913 u75 75) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z884,(R (R Z5127 u84 84) u102 102),Z884,Z884⟩,⟨Z1927,(R (R Z5601 u96 96) u102 102),Z1927,Z1927⟩,⟨(R u57 Z2937 57),Z6354,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3880,Z7089,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4431 u96 96),Z7362,(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5294 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,Z5781,Z2256,Z2256⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6596 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4768 u90 90),(R Z7563 u108 108),(R u1 Z404 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5401 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2465,(R Z6042 u16 16),Z2465,Z2465⟩,⟨Z3517,(R Z6808 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5061 u84 84),(R (R Z7744 u28 28) u108 108),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R Z1759 u102 102),(R (R Z5515 u93 93) u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2675,(R (R Z6226 u75 75) u116 116),Z2675,Z2675⟩,⟨Z3739,(R Z6961 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z958,(R Z5151 u84 84),Z958,Z958⟩,⟨(R u7 Z1987 7),(R (R Z5634 u96 96) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6398,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4160 u84 84),(R Z7136 u28 28),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4263 u90 90) u96 96),(R (R (R Z7198 u16 16) u75 75) u108 108),(R u65 Z23 65)⟩,⟨Z1038,(R (R Z5195 u90 90) u96 96),Z1038,Z1038⟩,⟨(R Z2054 u56 56),Z5681,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6460,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4540 u102 102) u117 117),(R Z7417 u16 16),(R (R Z295 u78 78) u102 102)⟩,⟨Z1182,(R (R (R Z5329 u90 90) u93 93) u102 102),Z1182,Z1182⟩,⟨(R Z2318 u61 61),Z5874,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3352,Z6680,Z3352,Z3352⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4809 u117 117),Z7618,(R (R Z489 u78 78) u90 90)⟩,⟨Z1565,(R Z5435 u96 96),Z1565,Z1565⟩,⟨(R u57 Z2509 57),(R Z6094 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,(R Z6861 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5089 u84 84) u96 96),(R Z7791 u108 108),(R Z806 u78 78)⟩,⟨Z1835,(R Z5545 u93 93),Z1835,Z1835⟩,⟨(R u62 Z2777 62),(R Z6288 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3803,Z7022,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4325 u102 102),(R Z7266 u75 75),(R u1 Z43 1)⟩,⟨Z1082,(R Z5233 u93 93),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R (R Z5713 u102 102) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u108 108),Z6512,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4636 u117 117),(R (R Z7457 u16 16) u108 108),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R (R Z5352 u90 90) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2360 62),Z5976,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,(R Z6733 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4839,Z7659,(R (R Z571 u16 16) u28 28)⟩,⟨(R u1 Z1666 1),(R Z5457 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2584,Z6136,Z2584,Z2584⟩,⟨Z3620,Z6889,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5110 u84 84) u93 93),(R (R Z7849 u108 108) u116 116),(R u65 Z851 65)⟩,⟨Z1888,(R Z5579 u93 93),Z1888,Z1888⟩,⟨(R u120 Z2908 120),(R Z6328 u16 16),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3862,(R Z7058 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,(R Z4403 u93 93),(R Z7322 u28 28),Z141⟩,⟨Z1115,(R Z5263 u102 102),Z1115,Z1115⟩,⟨Z2180,Z5762,Z2180,Z2180⟩,⟨(R u126 Z3204 126),(R (R Z6554 u28 28) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4716 u117 117),(R Z7512 u28 28),(R u71 Z364 71)⟩,⟨Z1368,(R Z5376 u90 90),Z1368,Z1368⟩,⟨(R u63 Z2415 63),(R Z6014 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3454,(R (R Z6783 u16 16) u28 28),Z3454,Z3454⟩⟩,⟨⟨Z615,(R Z4879 u117 117),(R Z7719 u108 108),Z615⟩,⟨Z1724,Z5489,Z1724,Z1724⟩,⟨(R Z2634 u35 35),(R Z6184 u75 75),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3708,Z6926,Z3708,Z3708⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5132 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,(R Z5609 u96 96),Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z6362 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3885,(R Z7103 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4447 u96 96),Z7367,(R (R Z192 u67 67) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5303 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2260,(R Z5819 u117 117),Z2260,Z2260⟩,⟨(R u126 Z3302 126),(R Z6614 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4786 u90 90) u96 96),(R Z7574 u108 108),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5408 u90 90) u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6052,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3524,Z6817,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z5066 u84 84),(R (R Z7755 u28 28) u108 108),(R u7 Z716 7)⟩,⟨(R Z1763 u102 102),(R (R Z5521 u93 93) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2682,(R Z6236 u16 16),Z2682,Z2682⟩,⟨Z3754,Z6976,Z3754,Z3754⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5165 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2007 71),(R Z5641 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z6408,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7146,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4203 u96 96),(R Z7163 u108 108),(R u1 Z7 1)⟩,⟨Z974,(R Z5172 u84 84),Z974,Z974⟩,⟨(R u71 Z2018 71),(R Z5657 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6426,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4472 u102 102),Z7387,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5315 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2266 u43 43),Z5830,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3321,Z6628,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z446 14),(R Z4792 u90 90),(R Z7588 u28 28),(R u14 Z446 14)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5420 u93 93) u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2489,(R Z6064 u28 28),Z2489,Z2489⟩,⟨Z3546,Z6833,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5073 u84 84) u90 90),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u7 Z725 7)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5528 u93 93) u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2723,Z6252,Z2723,Z2723⟩,⟨Z3762,(R Z6990 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4292 u90 90),(R Z7232 u75 75),(R u65 Z32 65)⟩,⟨Z1049,(R Z5202 u90 90),Z1049,Z1049⟩,⟨Z2074,Z5691,Z2074,Z2074⟩,⟨(R u121 Z3048 121),(R Z6478 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4568,(R (R Z7434 u16 16) u28 28),(R u7 Z305 7)⟩,⟨(R Z1205 u56 56),(R (R Z5335 u90 90) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2336,Z5930,Z2336,Z2336⟩,⟨Z3372,(R (R Z6694 u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z514,(R Z4819 u93 93),(R Z7627 u108 108),Z514⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5441 u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z6106,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,(R Z6874 u108 108),Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z5095 u84 84),(R Z7812 u108 108),Z811⟩,⟨(R u99 Z1848 99),(R Z5560 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u62 Z2792 62),(R Z6300 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3824,(R Z7031 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4364,(R Z7282 u75 75),(R u65 Z64 65)⟩,⟨Z1095,(R (R Z5243 u96 96) u117 117),Z1095,Z1095⟩,⟨(R u121 Z2126 121),(R Z5730 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3189 62),(R Z6526 u116 116),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4667,(R (R Z7475 u16 16) u108 108),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1312 u28 28),(R Z5358 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5986,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3430,(R Z6746 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z589,Z4847,(R Z7678 u108 108),Z589⟩,⟨(R u65 Z1692 65),Z5465,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),(R Z6154 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3661,Z6895,Z3661,Z3661⟩⟩,⟨⟨Z866,(R (R Z5117 u84 84) u96 96),Z866,Z866⟩,⟨(R Z1919 u102 102),(R Z5591 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z6340 u16 16),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩,⟨Z3873,(R Z7070 u16 16),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z163,(R Z4415 u93 93),Z7347,Z163⟩,⟨Z1124,(R Z5273 u117 117),Z1124,Z1124⟩,⟨(R Z2188 u108 108),Z5769,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3209 126),Z6570,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4757 u84 84) u102 102),Z7533,(R u71 Z369 71)⟩,⟨Z1389,(R Z5391 u90 90),Z1389,Z1389⟩,⟨(R u107 Z2432 107),Z6026,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3491,Z6795,Z3491,Z3491⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4887,(R Z7736 u28 28),(R (R Z649 u78 78) u93 93)⟩,⟨Z1740,(R Z5499 u117 117),Z1740,Z1740⟩,⟨(R u99 Z2658 99),(R (R Z6196 u28 28) u75 75),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3725,(R Z6940 u16 16),Z3725,Z3725⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5140 u84 84) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1945,(R Z5615 u96 96),Z1945,Z1945⟩,⟨(R u121 Z2950 121),Z6380,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4124 u84 84),(R Z7124 u108 108),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4224,(R Z7169 u108 108),(R u1 Z15 1)⟩,⟨Z982,(R Z5178 u84 84),Z982,Z982⟩,⟨(R u71 Z2023 71),Z5664,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6436 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4508,(R (R Z7393 u108 108) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5320 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2299,Z5841,Z2299,Z2299⟩,⟨Z3326,Z6662,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z457 14),(R Z4797 u90 90),(R (R Z7593 u28 28) u108 108),(R u14 Z457 14)⟩,⟨Z1553,(R Z5425 u93 93),Z1553,Z1553⟩,⟨(R Z2501 u108 108),Z6078,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3564,(R (R Z6844 u28 28) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5080 u84 84) u90 90),Z7770,(R u71 Z745 71)⟩,⟨Z1818,(R (R Z5535 u93 93) u102 102),Z1818,Z1818⟩,⟨Z2735,Z6262,Z2735,Z2735⟩,⟨Z3778,(R Z6996 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4307 u90 90),(R (R Z7248 u28 28) u75 75),(R u1 Z36 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5211 u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2083,(R Z5698 u117 117),Z2083,Z2083⟩,⟨Z3071,(R Z6488 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),(R Z4576 u117 117),(R (R Z7445 u16 16) u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5341 u90 90) u96 96) u102 102),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2346,Z5958,Z2346,Z2346⟩,⟨Z3380,(R Z6710 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z519 u43 43),(R Z4824 u93 93),(R Z7641 u116 116),(R Z519 u43 43)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5447,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z6114,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3611,(R Z6880 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z828 1),(R Z5100 u84 84),(R Z7833 u108 108),(R u1 Z828 1)⟩,⟨Z1871,(R Z5567 u93 93),Z1871,Z1871⟩,⟨Z2825,(R Z6308 u16 16),Z2825,Z2825⟩,⟨Z3835,(R (R Z7038 u16 16) u75 75),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4377 u93 93) u102 102),(R (R Z7289 u75 75) u108 108),(R u65 Z68 65)⟩,⟨Z1103,Z5252,Z1103,Z1103⟩,⟨Z2149,(R Z5738 u102 102),Z2149,Z2149⟩,⟨(R u126 Z3197 126),(R Z6534 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4679 u117 117),Z7490,(R u7 Z338 7)⟩,⟨Z1355,(R (R Z5365 u90 90) u102 102),Z1355,Z1355⟩,⟨(R (R Z2396 u78 78) u102 102),Z5994,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3441,(R (R Z6760 u75 75) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4857 u102 102),(R Z7688 u28 28),(R (R Z596 u75 75) u108 108)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5469 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2612 u116 116),Z6166,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3677,(R Z6899 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z878,(R (R Z5122 u84 84) u96 96),Z878,Z878⟩,⟨(R Z1923 u117 117),(R Z5596 u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R Z2929 u116 116) 120),(R Z6348 u16 16),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩,⟨Z3877,(R (R Z7078 u16 16) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4427 u96 96) u102 102),(R Z7357 u28 28),Z178⟩,⟨Z1128,Z5290,Z1128,Z1128⟩,⟨Z2253,(R Z5775 u117 117),Z2253,Z2253⟩,⟨(R u63 Z3230 63),(R Z6586 u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4763 u84 84),(R Z7555 u116 116),(R u1 Z389 1)⟩,⟨(R Z1393 u75 75),(R Z5397 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2451 u127 127),Z6032,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3503,(R Z6804 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u14 Z659 14),(R Z5058 u84 84),(R Z7740 u28 28),(R u14 Z659 14)⟩,⟨Z1753,(R (R Z5511 u93 93) u96 96),Z1753,Z1753⟩,⟨Z2669,(R Z6216 u75 75),Z2669,Z2669⟩,⟨Z3733,Z6954,Z3733,Z3733⟩⟩,⟨⟨Z940,(R (R Z5146 u84 84) u102 102),Z940,Z940⟩,⟨Z1977,(R Z5630 u96 96),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6392,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4140 u84 84) u96 96),(R (R Z7133 u28 28) u108 108),(R (R Z4140 u84 84) u96 96),(R (R Z4140 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4240 u117 117),(R Z7185 u75 75),(R u65 Z20 65)⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨Z2041,(R Z5668 u117 117),Z2041,Z2041⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6448,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4535 u102 102),(R (R Z7407 u16 16) u108 108),(R u14 Z267 14)⟩,⟨(R u71 Z1174 71),(R Z5325 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z5855,Z2310,Z2310⟩,⟨Z3339,Z6670,Z3339,Z3339⟩⟩,⟨⟨Z470,(R Z4802 u102 102),Z7599,Z470⟩,⟨(R u63 Z1560 63),(R Z5431 u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2505 u108 108),(R Z6086 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3570,(R Z6854 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z791,(R (R (R Z5084 u84 84) u90 90) u117 117),Z7784,Z791⟩,⟨Z1832,(R (R Z5540 u93 93) u102 102),Z1832,Z1832⟩,⟨(R Z2744 u61 61),(R Z6278 u108 108),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3789,Z7004,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4319 u96 96),(R Z7259 u75 75),(R u1 Z40 1)⟩,⟨Z1077,(R (R Z5224 u93 93) u102 102),Z1077,Z1077⟩,⟨(R Z2105 u43 43),(R Z5710 u102 102),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6498,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4631,(R (R (R Z7451 u16 16) u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),(R (R Z5346 u90 90) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2354 62),(R Z5970 u16 16),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,(R Z6727 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z555,(R Z4832 u96 96),Z7654,Z555⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5452,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2579,Z6126,Z2579,Z2579⟩,⟨Z3616,(R Z6886 u16 16),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5107 u84 84) u93 93),(R Z7839 u108 108),(R u65 Z845 65)⟩,⟨Z1877,(R (R Z5573 u93 93) u117 117),Z1877,Z1877⟩,⟨(R u120 Z2857 120),(R Z6316 u16 16),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3859,(R (R Z7049 u75 75) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4396 u93 93),(R Z7301 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,(R Z5260 u102 102),Z1110,Z1110⟩,⟨Z2161,(R Z5745 u102 102),Z2161,Z2161⟩,⟨(R u126 Z3201 126),(R Z6548 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4696 u117 117),Z7500,(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R Z5371 u90 90) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2405,Z6008,Z2405,Z2405⟩,⟨Z3447,(R Z6775 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u14 Z603 14),Z4863,(R Z7701 u108 108),(R u14 Z603 14)⟩,⟨Z1712,(R Z5484 u117 117),Z1712,Z1712⟩,⟨Z2622,(R (R Z6176 u16 16) u75 75),Z2622,Z2622⟩,⟨Z3696,Z6918,Z3696,Z3696⟩⟩,⟨⟨Z887,(R Z5128 u84 84),Z887,Z887⟩,⟨Z1928,(R (R Z5602 u96 96) u102 102),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6356,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,(R Z7091 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4432 u96 96),Z7364,(R Z189 u67 67)⟩,⟨(R u7 Z1137 7),Z5298,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2257,(R Z5784 u117 117),Z2257,Z2257⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6600,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4778,(R Z7566 u116 116),(R u1 Z405 1)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5403 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2475 u64 64),(R Z6044 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3519,Z6809,Z3519,Z3519⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5062 u84 84) u102 102),(R Z7745 u28 28),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1760 u102 102),(R (R Z5516 u93 93) u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2676,(R (R Z6228 u75 75) u116 116),Z2676,Z2676⟩,⟨Z3741,Z6965,Z3741,Z3741⟩⟩,⟨⟨Z961,(R Z5152 u84 84),Z961,Z961⟩,⟨(R u7 Z1992 7),(R Z5636 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),Z6400,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4168 u84 84),Z7139,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4264 u90 90) u96 96),(R Z7209 u75 75),(R u65 Z28 65)⟩,⟨Z1041,(R Z5196 u90 90),Z1041,Z1041⟩,⟨(R Z2055 u56 56),Z5682,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6462,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4547 u102 102),(R (R Z7419 u16 16) u108 108),(R (R Z297 u78 78) u102 102)⟩,⟨Z1193,(R (R Z5330 u90 90) u93 93),Z1193,Z1193⟩,⟨(R Z2319 u61 61),Z5878,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3353,(R Z6682 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4813 u93 93) u96 96),(R Z7619 u108 108),(R Z490 u90 90)⟩,⟨(R u63 Z1566 63),(R Z5436 u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2512 57),(R Z6096 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z6869,Z3579,Z3579⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5090 u84 84),(R (R Z7792 u108 108) u116 116),(R (R Z807 u78 78) u96 96)⟩,⟨Z1836,(R Z5546 u93 93),Z1836,Z1836⟩,⟨(R u62 Z2780 62),Z6292,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3805,(R Z7023 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4327 u102 102),(R Z7278 u75 75),(R u1 Z44 1)⟩,⟨Z1083,(R (R Z5236 u96 96) u102 102),Z1083,Z1083⟩,⟨(R u121 Z2119 121),(R Z5715 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6516,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4644,(R (R Z7459 u16 16) u116 116),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z5353 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2362 62),Z5978,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R Z6738 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4842,(R Z7665 u116 116),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1668 1),(R Z5458 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2585,Z6138,Z2585,Z2585⟩,⟨Z3632,Z6890,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z7850 u108 108),(R u65 Z853 65)⟩,⟨Z1893,(R (R Z5582 u93 93) u117 117),Z1893,Z1893⟩,⟨(R u120 Z2913 120),(R Z6330 u16 16),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3863,Z7059,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z158,(R Z4404 u93 93),Z7326,Z158⟩,⟨Z1116,(R (R Z5264 u102 102) u117 117),Z1116,Z1116⟩,⟨(R Z2183 u108 108),Z5763,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3205 126),(R Z6560 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4751 u84 84),Z7516,(R u71 Z365 71)⟩,⟨Z1369,(R Z5377 u90 90),Z1369,Z1369⟩,⟨(R u63 Z2417 63),Z6018,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3456,(R Z6787 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z625,Z4881,(R Z7721 u116 116),Z625⟩,⟨Z1726,(R Z5490 u117 117),Z1726,Z1726⟩,⟨Z2635,(R Z6188 u75 75),Z2635,Z2635⟩,⟨Z3710,(R Z6928 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5133 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1939,(R Z5610 u96 96),Z1939,Z1939⟩,⟨(R u57 Z2946 57),Z6366,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3886,Z7112,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z194,(R Z4448 u96 96),Z7383,Z194⟩,⟨(R u7 Z1145 7),Z5305,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2261,Z5821,Z2261,Z2261⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6618,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4787 u90 90),(R Z7578 u28 28),(R u65 Z430 65)⟩,⟨Z1459,(R Z5410 u90 90),Z1459,Z1459⟩,⟨(R (R Z2480 u16 16) u64 64),Z6054,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3528,Z6823,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),(R Z5067 u84 84),(R (R Z7757 u28 28) u116 116),(R u7 Z719 7)⟩,⟨(R Z1764 u102 102),(R Z5522 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2686,Z6238,Z2686,Z2686⟩,⟨Z3756,Z6977,Z3756,Z3756⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5166 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5645 u96 96),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2962 121),(R Z6410 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4181 u84 84),Z7147,(R Z4181 u84 84),(R Z4181 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39099 ok39099)
