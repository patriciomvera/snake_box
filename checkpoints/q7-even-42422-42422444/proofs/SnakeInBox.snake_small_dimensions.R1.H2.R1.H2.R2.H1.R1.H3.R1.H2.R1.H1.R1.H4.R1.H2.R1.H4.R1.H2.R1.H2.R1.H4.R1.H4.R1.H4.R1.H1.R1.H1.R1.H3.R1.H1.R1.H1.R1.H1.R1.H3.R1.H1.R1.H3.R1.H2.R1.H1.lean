import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026920779927552054) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 12080119860) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 828750301493461000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 60480320979018) (lf 118754235842586) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 106507) (lf 704519) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 126456051843126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027432077) (lf 6493920523659648335884) (lf 14027432077) (lf 14027432077)) (node (lf 8121147495) (lf 7305703377987562766374) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 12482723864) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 8634112164368642523208) (lf 16174686353) (lf 16174686353)) (node (lf 14564368533) (lf 7969885229540465754124) (lf 14564368533) (lf 14564368533)) (node (lf 3211559) (lf 972874283515314224) (lf 3211559) (lf 3211559))) (node (node (lf 396334361072533512) (lf 9150503880653881835548) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 32438948806682) (lf 16643981398) (lf 32438948806682) (lf 32438948806682)) (node (lf 6308954144) (lf 720658410730946582) (lf 6308954144) (lf 6308954144)) (node (lf 119856096296984) (lf 999917871512141912) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1597573) (lf 1116994971498381370) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 1026919677798563892) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745223) (lf 8191102041038283653128) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856897071) (lf 855785095008075808) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95117487743109) (lf 1053967666459263076) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 12482953274) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 720652908340920332) (lf 16040730831) (lf 16040730831)) (node (lf 16712130745) (lf 7674737338654227218470) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161207443) (lf 1117002666804314136) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8486529206778466173004) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 891794094777647124) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 972888582535184458) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 126454307012636) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 9150666050922397696102) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442787) (lf 936849887629803542) (lf 15772442787) (lf 15772442787)) (lf 85771235622940))) (node (node (node (lf 1409392645) (lf 136348770959424) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 9150639001836842729524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270217) (lf 972878683709308936) (lf 14564270217) (lf 14564270217)) (node (lf 1080995317913600174) (lf 891800694129475616) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 647199) (lf 15704612970) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 1117009263874179136) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 7969714092754625363980) (lf 114912858317001) (lf 114912858317001)) (node (lf 3326217) (lf 855785095679164458) (lf 3326217) (lf 3326217))) (node (node (lf 810733704834072708) (lf 1035947767908483096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091763) (lf 14227783764) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644776148) (lf 828759098391920660) (lf 16644776148) (lf 16644776148)) (node (lf 3342673) (lf 8781541996272953114686) (lf 3342673) (lf 3342673))) (node (node (lf 10805829783) (lf 1026915279751872556) (lf 10805829783) (lf 10805829783)) (node (lf 1728707) (lf 666607513386516488) (lf 1728707) (lf 1728707)) (node (lf 61029808136231) (lf 936831192845123606) (lf 61029808136231) (lf 61029808136231)) (lf 94567328645164))) (node (node (node (lf 581639) (lf 13690830859) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 9150485880549023481910) (lf 11879620745) (lf 11879620745)) (node (lf 129207314800843) (lf 7969903241739952013320) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507124760752) (lf 828759099465662500) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695919) (lf 94563771711512) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 16643981376) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 7305703363693911605260) (lf 6107619411) (lf 6107619411)) (node (lf 3211543) (lf 8781587021274110623786) (lf 3211543) (lf 3211543))) (node (node (lf 86871553228934) (lf 7379508363183486566428) (lf 86871553228934) (lf 86871553228934)) (node (lf 7010591510958326464662) (lf 1080983764853276758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 936830093333495828) (lf 1826911) (lf 1826911)) (node (lf 85770966892568) (lf 8781560015069509140550) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 4362346513) (lf 119858310889516) (lf 4362346513) (lf 4362346513)) (node (lf 15369674953) (lf 7010438362724686807048) (lf 15369674953) (lf 15369674953)) (node (lf 62129454243941) (lf 101166210138138) (lf 62129454243941) (lf 62129454243941)) (lf 954862086377865268)))) (node (node (node (node (lf 548869) (lf 12214919222) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 8855337974269622157364) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 7674566185375712411656) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411962059) (lf 7305658338692754096160) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155211) (lf 1026940570868416602) (lf 1155211) (lf 1155211)) (node (lf 129204227498147) (lf 136351656640566) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 7453151215494289850380) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 909828290939273254) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 126450682822680) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 8855491107652069310536) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 5903633724897170210836) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326247) (lf 936853188446388286) (lf 3326247) (lf 3326247))) (node (node (lf 85232590831888008332066826) (lf 9150539909450900865052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752216234) (lf 128657491050586) (lf 12752216234) (lf 12752216234)) (node (lf 1859683) (lf 7969732112650693017622) (lf 1859683) (lf 1859683)) (lf 126453166161944))) (node (node (node (lf 1597575) (lf 109960491499584) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 12080300084) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 7010528434717234380808) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503521126143666798638) (lf 999900283084193824) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 112711552868493) (lf 15301959780) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309580) (lf 126456320278586) (lf 26391299309580) (lf 26391299309580)) (node (lf 14966972615) (lf 792710503452590092) (lf 14966972615) (lf 14966972615)) (node (lf 2040049) (lf 8781559997477323096102) (lf 2040049) (lf 2040049))) (node (node (lf 29139004497941) (lf 13690830872) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557064724) (lf 8855473095452583051340) (lf 3557064724) (lf 3557064724)) (node (lf 5973385289) (lf 6272613642368306118676) (lf 5973385289) (lf 5973385289)) (node (lf 3260743) (lf 114361558171728) (lf 3260743) (lf 3260743))) (node (node (lf 10537304204) (lf 136349911810076) (lf 10537304204) (lf 10537304204)) (node (lf 105015844126878) (lf 136355146301546) (lf 105015844126878) (lf 105015844126878)) (node (lf 6980149346) (lf 1071957876451164182) (lf 6980149346) (lf 6980149346)) (lf 85771235803164))) (node (node (node (lf 11074084997) (lf 918844284206678088) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 136351522422836) (lf 15503581351) (lf 15503581351)) (node (lf 58829979623499) (lf 7305766411889671651336) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913489) (lf 8781587015776552484896) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187975) (lf 16643981319) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 136347495612480) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 828753600296828940) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260685) (lf 999900283755282474) (lf 3260685) (lf 3260685))) (node (node (lf 7822230220957683957892) (lf 1117018059967332376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 8634103163766457532500) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 909828289731313684) (lf 1794139) (lf 1794139)) (node (lf 3228009) (lf 7969930293024530235454) (lf 3228009) (lf 3228009))) (node (node (lf 14966579351) (lf 8486403088396713525292) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 7305577260705321746440) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 999881587628425238) (lf 131407143526567) (lf 131407143526567)) (lf 1080958477897957420))) (node (node (node (lf 1630343) (lf 1080980468130512980) (lf 1630343) (lf 1630343)) (node (lf 101166882275492) (lf 8855392018564662329398) (lf 101166882275492) (lf 101166882275492)) (node (lf 8634058124478226456714) (lf 8191291192222633558024) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811091) (lf 936849888569327652) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 900818886352863256) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 954873077937373256) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 891813890684928012) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 936849889374634032) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 98966515908636) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 1053967664244621398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909938767) (lf 1071938082557460500) (lf 52232909938767) (lf 52232909938767)) (node (lf 100064618266648) (lf 8781587036667273412678) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 10805821596) (lf 126455380754476) (lf 10805821596) (lf 10805821596)) (node (lf 14295867525) (lf 7969669054559328321544) (lf 14295867525) (lf 14295867525)) (node (lf 62129454243913) (lf 1071950177184858138) (lf 62129454243913) (lf 62129454243913)) (lf 981883684142137396)))) (node (node (node (node (lf 286739) (lf 918836587893719098) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 9150503893848021368884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 8781370829800298774536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857656139978) (lf 7010528447911373914144) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 24740957921293) (lf 1053962168901124186) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167022243) (lf 8486403096093294919738) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 666609717644263436) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 101166210678822) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 918844280247222296) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 131954818023496) (lf 12148170915) (lf 12148170915)) (node (lf 4353854988144777773126) (lf 7969669061156398088212) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3260715) (lf 1071961177267748926) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 1116978477548617756) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 9150621013826612281444) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 8191102048734865047574) (lf 15504023779) (lf 15504023779)) (lf 136348502523928))) (node (node (node (lf 1335443) (lf 9060401216) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 8486529193584326639668) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399367) (lf 7010555456314998652936) (lf 14027399367) (lf 14027399367)) (node (lf 132507192090831) (lf 7674701306558673305632) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6346382602072256233604) (lf 15436144742) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 13422362688) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 909804095509053452) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 972868785957175334) (lf 3252619) (lf 3252619))) (node (node (lf 83418980732527781374738436) (lf 1117009263874179096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101167217918100) (lf 128656551526476) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526426865689) (lf 7453205263087864905748) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195211) (lf 1071975470918910040) (lf 3195211) (lf 3195211))) (node (node (lf 2214846487) (lf 819749694476828716) (lf 2214846487) (lf 2214846487)) (node (lf 4362584112) (lf 6051162634893771505672) (lf 4362584112) (lf 4362584112)) (node (lf 15369789605) (lf 855766399552307222) (lf 15369789605) (lf 15369789605)) (lf 1035913685531148316))) (node (node (node (lf 1155205) (lf 981894679258415176) (lf 1155205) (lf 1155205)) (node (lf 8486322024707295297670) (lf 900819985864589366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 855758702970912776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129789796432) (lf 999887085186564128) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1302667) (lf 85766202163224) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 14630469696) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 828755799320117260) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211535) (lf 7969849217236121141290) (lf 3211535) (lf 3211535))) (node (node (lf 30238650343447) (lf 1117019159478976536) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 9150621005030519259220) (lf 135802102669463) (lf 135802102669463)) (node (lf 51683154083866) (lf 101165002719252) (lf 51683154083866) (lf 51683154083866)) (node (lf 3244399) (lf 972881980096708670) (lf 3244399) (lf 3244399))) (node (node (lf 4362346527) (lf 954857684774584364) (lf 4362346527) (lf 4362346527)) (node (lf 14295834819) (lf 8191020976244990836744) (lf 14295834819) (lf 14295834819)) (node (lf 131407143297191) (lf 101165807435802) (lf 131407143297191) (lf 131407143297191)) (lf 819754097556504628))) (node (node (node (lf 79791760533807327459983364) (lf 119856096297046) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101166882259080) (lf 1080963973643943990) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388921869) (lf 8781623031379431981064) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 855774096133701668) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 1035926877187244056) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 1053952271081717832) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5906276434) (lf 101164465848332) (lf 5906276434) (lf 5906276434)) (node (lf 3277083) (lf 7969849220534656024624) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233367) (lf 102265050841116) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622839) (lf 1053968763756265558) (lf 16711622839) (lf 16711622839)) (node (lf 122610177917086) (lf 6051252714582900473878) (lf 122610177917086) (lf 122610177917086)) (node (lf 109960223064088) (lf 999907975907491910) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 1335331) (lf 8633895980591412068404) (lf 1335331) (lf 1335331)) (node (lf 954875284611940484) (lf 720650709317664776) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 66527500738633) (lf 118759604551706) (lf 66527500738633) (lf 66527500738633)) (lf 1053941278180196404)))) (node (node (node (node (lf 1106053) (lf 1026922978950807610) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 8634031088580233429044) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 8191093033839028895752) (lf 1646665) (lf 1646665)) (node (lf 1071985919098699946) (lf 7305703374689027883040) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 80999653353768227677749252) (lf 14630838362) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 116560715481146) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 6272568601973985820684) (lf 7449862223) (lf 7449862223)) (node (lf 8121139304) (lf 7969849215037097885734) (lf 8121139304) (lf 8121139304))) (node (node (lf 10134659219) (lf 1026930672914726936) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1026932871938097228) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 747678904554307604) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244337) (lf 999907981276201030) (lf 3244337) (lf 3244337))) (node (node (lf 17594132414484) (lf 8634103132980131954716) (lf 17594132414484) (lf 17594132414484)) (node (lf 34638576148527) (lf 9150666049822886068324) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772475619) (lf 7969786155846221561878) (lf 15772475619) (lf 15772475619)) (lf 774704907143184412))) (node (node (node (lf 1089541) (lf 126452897726528) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 125356405981236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 855785093397463048) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411994799) (lf 8781505950983259668512) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253969) (lf 1117021359509012586) (lf 253969) (lf 253969)) (node (lf 96768634470540) (lf 116554004594752) (lf 96768634470540) (lf 96768634470540)) (node (lf 7583965261) (lf 828750301761896460) (lf 7583965261) (lf 7583965261)) (node (lf 3211529) (lf 7010555475006696325162) (lf 3211529) (lf 3211529))) (node (node (lf 99516339626117) (lf 126450683002904) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 1026937269984608340) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 828753600833699860) (lf 66526426767385) (lf 66526426767385)) (node (lf 3342667) (lf 7453376422963449479230) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 9150404810258172526636) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 7305541231908302716936) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 891795196571336726) (lf 61029942616135) (lf 61029942616135)) (lf 10469212171))) (node (node (node (lf 1105927) (lf 13422911560) (lf 1105927) (lf 1105927)) (node (lf 12416589991) (lf 1080963973643763766) (lf 12416589991) (lf 12416589991)) (node (lf 120410282221763) (lf 7969885227341442498568) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194321) (lf 828755800930730020) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433735) (lf 1080949679992307736) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 15435874368) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823225868432) (lf 7969759128750899150860) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3326223) (lf 7453376411968333201450) (lf 3326223) (lf 3326223))) (node (node (lf 84023517438318590189256710) (lf 1117024657037197336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (node (lf 14899962066) (lf 8191246162823429537812) (lf 14899962066) (lf 14899962066)) (node (lf 3342703) (lf 7674755370644922777670) (lf 3342703) (lf 3342703))) (node (node (lf 2214830097) (lf 1026915279752052780) (lf 2214830097) (lf 2214830097)) (node (lf 15369674947) (lf 6051207670890045292552) (lf 15369674947) (lf 15369674947)) (node (lf 1071983720075411622) (lf 936836688792256538) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 900818890849321012))) (node (node (node (lf 13490004101) (lf 131948912230411) (lf 13490004101) (lf 13490004101)) (node (lf 58827831861283) (lf 8486529194683838267446) (lf 58827831861283) (lf 58827831861283)) (node (lf 5369339916) (lf 5903624713299868942348) (lf 5369339916) (lf 5369339916)) (node (lf 1859763) (lf 7010528451209908797478) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 12080021528) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 8486529204579442917448) (lf 16174686383) (lf 16174686383)) (node (lf 5906276372) (lf 7969849200743446724620) (lf 5906276372) (lf 5906276372)) (node (lf 3244321) (lf 7969930285327948841008) (lf 3244321) (lf 3244321))) (node (node (lf 48929945329673) (lf 1116978477548437532) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576115739) (lf 1117021358502264918) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376071201) (lf 7305631311597431685142) (lf 6376071201) (lf 6376071201)) (node (lf 116557561364504) (lf 972888577166475338) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964864132) (lf 999873890375385096) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 13282196226605860044872) (lf 999903577189629978) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 100064618348598))))) (node (node (node (node (node (lf 90117) (lf 1035927978913873974) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 7527172400960118521908) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 7010483398720960593928) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 60480320978986) (lf 7305649331493499338784) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 221195) (lf 1106006) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 128655075131446) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968260748) (lf 828743704692031500) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147479) (lf 8781442903887011250214) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 116553870213144) (lf 10805715081) (lf 10805715081)) (node (lf 1080961229026328720) (lf 8855473093253559795784) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551708308) (lf 8781541968785162420236) (lf 118761551708308) (lf 118761551708308)) (node (lf 3227943) (lf 999895881279586352) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 8412670146501176623132) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 8634103167064992415834) (lf 105015911276715) (lf 105015911276715)) (node (lf 6308888608) (lf 8781370837496880168982) (lf 6308888608) (lf 6308888608)) (node (lf 125353386082328) (lf 8781650096957661364312) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 1138823) (lf 12482723851) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 1053941275965440052) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 747672311913824264) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503521126143666995278) (lf 891813892027105312) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 112709673787525) (lf 1117018061242564708) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 119859250413626) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 738667307118837772) (lf 13893198023) (lf 13893198023)) (node (lf 136905775325369) (lf 7969885243834116915238) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 945853788350218387) (lf 13422362648) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3557179428) (lf 8855464088253328293964) (lf 3557179428) (lf 3557179428)) (node (lf 5973401625) (lf 909808493555564564) (lf 5973401625) (lf 5973401625)) (node (lf 3162439) (lf 111063023288394) (lf 3162439) (lf 3162439))) (node (node (lf 87971467526284) (lf 9150638988642703196188) (lf 87971467526284) (lf 87971467526284)) (node (lf 860289795624386718) (lf 131956831289446) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8634112179769926238370) (lf 972878684648833046) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 900805696709787676))) (node (node (node (lf 2483134469) (lf 1105984) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 128654940913716) (lf 12282290339) (lf 12282290339)) (node (lf 119311039013001) (lf 999900281473581064) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080995317645164718) (lf 7674755349754201849888) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647215) (lf 16107233392) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 14227767360) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 828752500785184780) (lf 132505178595533) (lf 132505178595533)) (node (lf 3178765) (lf 891813892698193962) (lf 3178765) (lf 3178765))) (node (node (lf 954848892909928580) (lf 14630469656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 8634058127770183745620) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006204616) (lf 7969786154746709934100) (lf 136354006204616) (lf 136354006204616)) (node (lf 3318163) (lf 7969903271426765963326) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 1035922479140831276) (lf 12819112095) (lf 12819112095)) (node (lf 1859779) (lf 5903624711100845686792) (lf 1859779) (lf 1859779)) (node (lf 65427854647335) (lf 8191327228716233981974) (lf 65427854647335) (lf 65427854647335)) (lf 981879286095626284))) (node (node (node (lf 1122439) (lf 13691347020) (lf 1122439) (lf 1122439)) (node (lf 12416491657) (lf 109963377180726) (lf 12416491657) (lf 12416491657)) (node (lf 129207314768067) (lf 8191264170624869285896) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 7010555471708161441828) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 1026915279751708696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 7822338331533634011208) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 7969786150348663422988) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 972870984980430890) (lf 3227927) (lf 3227927))) (node (node (lf 100065692762246) (lf 8486313007608072929308) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 1117012562409111638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087639) (lf 8191327227616722354196) (lf 6376087639) (lf 6376087639)) (node (lf 85771235328024) (lf 7969930297422576746566) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 87045020344130017658339344) (lf 9150611975841031946284) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295834757) (lf 7305586267904576503816) (lf 14295834757) (lf 14295834757)) (node (lf 66527500755045) (lf 855775192826560538) (lf 66527500755045) (lf 66527500755045)) (lf 98965106901044)))) (node (node (node (node (lf 548871) (lf 12214951990) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 9150485879449511854132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 7969714090555602108424) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411962027) (lf 7969741125347505913888) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1400971) (lf 1026940571136852058) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 900822184887844922) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 7674512144379207122956) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 936849888703545382) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071633) (lf 131948912050200) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 9150639012831959007304) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 6272568606372032331796) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162411) (lf 972881985465417790) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897477251082) (lf 116558702215196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12550815914) (lf 131956025983066) (lf 12550815914) (lf 12550815914)) (node (lf 6913040483) (lf 828753600967917590) (lf 6913040483) (lf 6913040483)) (lf 128651921014808))) (node (node (node (lf 1204363) (lf 112159514787904) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 8634058110177997701172) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 7305676339897124077576) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503521126143398363182) (lf 101165808025632) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293049477) (lf 1053968765970890854) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741830492172) (lf 136351925076026) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040714439) (lf 101164465209356) (lf 16040714439) (lf 16040714439)) (node (lf 2031856) (lf 8191291208715307974694) (lf 2031856) (lf 2031856))) (node (node (lf 46731190542357) (lf 116554004594712) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 9150621000632472748108) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901717) (lf 828750302298767380) (lf 8120901717) (lf 8120901717)) (node (lf 3293511) (lf 1071971072872398928) (lf 3293511) (lf 3293511))) (node (node (lf 87971467526284) (lf 8633886968994110799916) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015575691422) (lf 136355548954736) (lf 105015575691422) (lf 105015575691422)) (node (lf 57181383442468) (lf 7305766419586253045782) (lf 57181383442468) (lf 57181383442468)) (lf 981870490002604060))) (node (node (node (lf 1122437) (lf 954873081225707592) (lf 1122437) (lf 1122437)) (node (lf 15503646887) (lf 8633913996089433210934) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 7453340364479616499720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913457) (lf 8191327234213792120864) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 704576) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 7010510422517748121612) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293453) (lf 101166479114282) (lf 3293453) (lf 3293453))) (node (node (lf 954862087519248516) (lf 15301640216) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505339063) (lf 9150611997831264501844) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909840411) (lf 936849887495585812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309929) (lf 8191291221909447508030) (lf 3309929) (lf 3309929))) (node (node (lf 14966841503) (lf 109962706092076) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 7453151213295266594824) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 1071939182069088278) (lf 127008828350631) (lf 127008828350631)) (lf 1116987274916986924))) (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 9150539923744552026166) (lf 96768164659336) (lf 96768164659336)) (node (lf 8634058123378647646346) (lf 936823496263729160) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 101166076461092) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 954862082686615576) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 8855392028460266979400) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 936849886958714892) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 972878686393663536) (lf 3162395) (lf 3162395))) (node (node (lf 13745439023113) (lf 819740898383806492) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 1080989262411497558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967062734) (lf 720658405899059222) (lf 14967062734) (lf 14967062734)) (node (lf 100064886702104) (lf 8191327255104513048646) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 88521290514576) (lf 9150638997438796218412) (lf 88521290514576) (lf 88521290514576)) (node (lf 15369609349) (lf 8191029983444245594120) (lf 15369609349) (lf 15369609349)) (node (lf 66527500755017) (lf 96764002959386) (lf 66527500755017) (lf 66527500755017)) (lf 1026919680415924276)))) (node (node (node (node (lf 548883) (lf 954865384912748602) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 112162266251316) (lf 11611185315) (lf 11611185315)) (node (lf 1035937878814244998) (lf 6272631650169745866760) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857656139946) (lf 7453250305681208459296) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 42333143965709) (lf 1080983766665396314) (lf 42333143965709) (lf 42333143965709)) (node (lf 6862972516324592599178) (lf 109963645616186) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 8781316788803793485836) (lf 7449731147) (lf 7449731147)) (node (lf 136356019617974) (lf 1071957877524906022) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1543675923) (lf 954873077803057176) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 136352864600136) (lf 12148170899) (lf 12148170899)) (node (lf 4353854988144777773078) (lf 8191029990041315360788) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3309867) (lf 909835988728627270) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 10469687324) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 126459138850916) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772459235) (lf 747680008495218710) (lf 15772459235) (lf 15772459235)) (lf 136348770959384))) (node (node (node (lf 1597587) (lf 9328836672) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 8634103146174271488052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270279) (lf 7674638242969750470664) (lf 14564270279) (lf 14564270279)) (node (lf 132507192090799) (lf 7969849211738563002400) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7526974222789667537028) (lf 15435874315) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 1035940071326974016) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465229) (lf 972854491231764492) (lf 5436465229) (lf 5436465229)) (node (lf 3260675) (lf 999890383721447462) (lf 3260675) (lf 3260675))) (node (node (lf 99516339626131) (lf 14227767320) (lf 99516339626131) (lf 99516339626131)) (node (lf 828761849185206420) (lf 9150666036628746534988) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8120901705) (lf 7969714097152671875092) (lf 8120901705) (lf 8120901705)) (node (lf 3244363) (lf 122058139566174) (lf 3244363) (lf 3244363))) (node (node (lf 4228128799) (lf 819749695953223724) (lf 4228128799) (lf 4228128799)) (node (lf 4362584096) (lf 6272523563778688778248) (lf 4362584096) (lf 4362584096)) (node (lf 15369781412) (lf 7674737329858134196246) (lf 15369781412) (lf 15369781412)) (lf 1053928084040663068))) (node (node (node (lf 11074183301) (lf 1053952273028038728) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 954863182198341686) (lf 11879637157) (lf 11879637157)) (node (lf 113813212455107) (lf 8781505937789120135176) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129789796400) (lf 1071944679627227168) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1433739) (lf 900805692213133336) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 1117018059967332416) (lf 7449600047) (lf 7449600047)) (node (lf 8855378520966094717072) (lf 7010528436916257636364) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3244303) (lf 8191210146121038413866) (lf 3244303) (lf 3244303))) (node (node (lf 47830836387863) (lf 15435874328) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841255) (lf 126458065109076) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033282596890) (lf 1071957876316946452) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260783) (lf 8781623061066245931070) (lf 3260783) (lf 3260783))) (node (node (lf 18143888220177) (lf 8486457131592242069548) (lf 18143888220177) (lf 18143888220177)) (node (lf 15369576643) (lf 666607518621007880) (lf 15369576643) (lf 15369576643)) (node (lf 135805189808295) (lf 855771894291628058) (lf 135805189808295) (lf 135805189808295)) (lf 837768496066019380))) (node (node (node (lf 9740205138888510980100) (lf 125353654517846) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 12214517814) (lf 1400875) (lf 1400875)) (node (lf 5369339978) (lf 999873891047030792) (lf 5369339978) (lf 5369339978)) (node (lf 2023635) (lf 7969885242734605287460) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 1053941275965161496) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 1117002666804428872) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48384216547348) (lf 1071957875780075532) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293467) (lf 8781505959779352690736) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346057) (lf 1026906483658850332) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622837) (lf 1080990361923141718) (lf 16711622837) (lf 16711622837)) (node (lf 14966964382) (lf 6125039690877872898070) (lf 14966964382) (lf 14966964382)) (node (lf 109960491499544) (lf 8781650087062056714310) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 2617548835) (lf 9150404814656219037748) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878649868420) (lf 101164196773896) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 66528037642313) (lf 122058139484186) (lf 66528037642313) (lf 66528037642313)) (lf 1080962875944468532)))) (node (node (node (node (lf 1138821) (lf 1035930178205564986) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 8855392017465150701620) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 828753600028393480) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 7674638256163890004000) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 14630469643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 1026922976333447226) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 6493929530858903093260) (lf 14027448523) (lf 14027448523)) (node (lf 8121139288) (lf 855775195645329446) (lf 8121139288) (lf 8121139288))) (node (node (lf 12013707411) (lf 1035937872303685656) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 1117004865827684428) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 765693303332225044) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260721) (lf 108864000032838) (lf 3260721) (lf 3260721))) (node (node (lf 17594132414476) (lf 8855464061865049227292) (lf 17594132414476) (lf 17594132414476)) (node (lf 96111964126363120197550110) (lf 131956697071716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 855785094336987158) (lf 15504007363) (lf 15504007363)) (lf 810733704162213916))) (node (node (node (lf 872488965) (lf 126453166161984) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 9150620987438333214772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 891813890416492552) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080995317913796814) (lf 7453376406470775062560) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 385041) (lf 1117021359777448042) (lf 385041) (lf 385041)) (node (lf 95119165653132) (lf 1026937269984591936) (lf 95119165653132) (lf 95119165653132)) (node (lf 7583965257) (lf 7010483400919983849484) (lf 7583965257) (lf 7583965257)) (node (lf 3227913) (lf 7305703380186586021930) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670533) (lf 131948912230424) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 1035944469373567060) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 747678908983590932) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178833) (lf 7969885257028256448574) (lf 3178833) (lf 3178833))) (node (node (lf 4228112407) (lf 100067101294636) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 7969624018563054534664) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 8781541974282720559126) (lf 61029942616103) (lf 61029942616103)) (lf 10470121500))) (node (node (node (lf 73735) (lf 981896878281670732) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 1116992771199598646) (lf 11879637129) (lf 11879637129)) (node (lf 129206375243971) (lf 8191246156226359771144) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194289) (lf 7010528450110397169700) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695879) (lf 1116978477548142616) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1117021358502264896) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 8781415867995595816972) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 7674737340853250474026) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 16107044888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 136353669906516) (lf 135802505322663) (lf 135802505322663)) (node (lf 14899962058) (lf 891794097059708948) (lf 14899962058) (lf 14899962058)) (node (lf 3252619) (lf 7969903275824812474438) (lf 3252619) (lf 3252619))) (node (node (lf 4362346525) (lf 1116987273641639980) (lf 4362346525) (lf 4362346525)) (node (lf 14295867593) (lf 6124994647185017716744) (lf 14295867593) (lf 14295867593)) (node (lf 1108012517094375590) (lf 972865486348091418) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 918833289090400308))) (node (node (node (lf 13490069641) (lf 131950724382806) (lf 13490069641) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 9150611981338590085174) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027432139) (lf 6051198665889813790732) (lf 14027432139) (lf 14027432139)) (node (lf 1728691) (lf 7305676356389798494246) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 1116992771199516696) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 8855464086054305038408) (lf 11879686289) (lf 11879686289)) (node (lf 14564368595) (lf 8191210129628363997196) (lf 14564368595) (lf 14564368595)) (node (lf 3277089) (lf 8191291214212866113584) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233353) (lf 10469507100) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 15704342614) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376005665) (lf 7453205264187376533526) (lf 6376005665) (lf 6376005665)) (node (lf 9060401176) (lf 8191327260602071187536) (lf 9060401176) (lf 9060401176))) (node (node (lf 11476967587) (lf 1026919677798383668) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 74773770223624) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 936857579513495578) (lf 1925227) (lf 1925227)) (lf 900819990092513334))))) (node (node (node (node (node (lf 155653) (lf 1080963975456096310) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 7822320306140008218676) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 7305631303900850290696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 60480320782378) (lf 7969732118148251156512) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 352267) (lf 704523) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 9150666024534118629430) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 7010429357724455305228) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 855785095410728998) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 5771886616) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 9150620998433449492552) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 972854492306014220) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260711) (lf 891817192172601406) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 8486457122796149047324) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466155454634) (lf 125358956118106) (lf 104466155454634) (lf 104466155454634)) (node (lf 51682952740896) (lf 6272631657866327261206) (lf 51682952740896) (lf 51682952740896)) (node (lf 125353654517784) (lf 1071978764487688286) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 1204359) (lf 12483387450) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 1080962874132316212) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 6494019600652427411464) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503521126143666995246) (lf 936849888300892192) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95118293082253) (lf 15301927012) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 9150611983537613340730) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 747674506507796492) (lf 14966972619) (lf 14966972619)) (node (lf 16711884985) (lf 8191246172719034187814) (lf 16711884985) (lf 16711884985))) (node (node (lf 1220629) (lf 1026932871938015256) (lf 1220629) (lf 1220629)) (node (lf 3557179412) (lf 9150611993433217990732) (lf 3557179412) (lf 3557179412)) (node (lf 48934106505241) (lf 972858889278275604) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211591) (lf 972891881070067792) (lf 3211591) (lf 3211591))) (node (node (lf 10738704532) (lf 128653330300956) (lf 10738704532) (lf 10738704532)) (node (lf 105015844192430) (lf 136354877866086) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 999900282413105174) (lf 1876069) (lf 1876069)) (lf 918820095219302428))) (node (node (node (lf 9463472261) (lf 524299) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 9150666023434607001652) (lf 15503515811) (lf 15503515811)) (node (lf 972891882211819656) (lf 101164197412872) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1076488969238724782) (lf 8191291205416773091360) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 16107044875) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 125351037157440) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595529) (lf 7010501415318493364236) (lf 132505178595529) (lf 132505178595529)) (node (lf 3195149) (lf 936849888971980842) (lf 3195149) (lf 3195149))) (node (node (lf 954862087519248530) (lf 1035953265466703896) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107957911) (lf 119860995244116) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644776136) (lf 855785094202769428) (lf 16644776136) (lf 16644776136)) (node (lf 3178857) (lf 8191264200311683235902) (lf 3178857) (lf 3178857))) (node (node (lf 14966595743) (lf 1116987273641459756) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 6124985639985762959368) (lf 13624729795) (lf 13624729795)) (node (lf 4353927054535982596134) (lf 972859989864153110) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1035922481624170540))) (node (node (node (lf 1237127) (lf 116557561380948) (lf 1237127) (lf 1237127)) (node (lf 12416589961) (lf 112162400469046) (lf 12416589961) (lf 12416589961)) (node (lf 8043708269824413548682) (lf 909801898499457032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 7969786163542802956324) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1116987273641295896) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 9150503904843137646664) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 792710507210866700) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 855785096081817648) (lf 3277079) (lf 3277079))) (node (node (lf 100066162565254) (lf 8855247889082935050268) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076653869361651925142) (lf 14630469718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054863) (lf 972858890352525332) (lf 6376054863) (lf 6376054863)) (node (lf 94567328481304) (lf 8191291226307494019142) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 88521290514576) (lf 125355869110316) (lf 88521290514576) (lf 88521290514576)) (node (lf 15369576581) (lf 7453160220494521352200) (lf 15369576581) (lf 15369576581)) (node (lf 57731273498697) (lf 891803990382395418) (lf 57731273498697) (lf 57731273498697)) (lf 98965375336500)))) (node (node (node (node (lf 286731) (lf 102263910039610) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 8191075019440519381000) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407411765419) (lf 8191102054232423186464) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1663115) (lf 1035947770391609434) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 1116994970222854202) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 7969660049559096819724) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 972878685722574886) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 136347495432216) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 128656283091016) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 828744804740546580) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195179) (lf 999903583229689918) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 1026906483659030556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454634) (lf 136354072559706) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181475939) (lf 7010510428015306260502) (lf 7181475939) (lf 7181475939)) (lf 128652189450264))) (node (node (node (lf 1335435) (lf 116557292929088) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 9150566944242804670516) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 8191120055436793167880) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503516619794991923246) (lf 1071957877122252832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552835717) (lf 1117019160485757030) (lf 112711552835717) (lf 112711552835717)) (node (lf 26391299260428) (lf 1035937872303685696) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040845519) (lf 855760899175301132) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 8781587019075087368230) (lf 3187075) (lf 3187075))) (node (node (lf 46732801155093) (lf 1035944469373550616) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 126457528238156) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385241) (lf 7010483405318030360596) (lf 5973385241) (lf 5973385241)) (node (lf 3342663) (lf 999917876880851032) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 9150395803058917769260) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 5460866824533992112136) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778798116) (lf 7969849206241004863510) (lf 6778798116) (lf 6778798116)) (lf 1026906486276390940))) (node (node (node (lf 10000375941) (lf 109960223178824) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 9150422830154240180278) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 7969849198544423469064) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 972865487422292000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 16643981323) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1053962166686400576) (lf 7449468971) (lf 7449468971)) (node (lf 132505178546321) (lf 7305658327697637818380) (lf 132505178546321) (lf 132505178546321)) (node (lf 3326221) (lf 7305766430581369323562) (lf 3326221) (lf 3326221))) (node (node (lf 1237015) (lf 1053968763756265496) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 125358553464916) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 972878684514615316) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342697) (lf 8781587032269226901566) (lf 3342697) (lf 3342697))) (node (node (lf 999903581619609750) (lf 9150503889449974857772) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 15235375299) (lf 7674512142180183867400) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 747685501624123418) (lf 135805726941383) (lf 135805726941383)) (lf 11543085067))) (node (node (node (lf 40133852209157) (lf 14228185172) (lf 40133852209157) (lf 40133852209157)) (node (lf 101166211170440) (lf 116560447045686) (lf 101166211170440) (lf 101166211170440)) (node (lf 8634058124478159274122) (lf 8191327221019652587528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 7969849213937586257956) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 98961818288152) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 9150539933640156676168) (lf 62126769446957) (lf 62126769446957)) (node (lf 981901281160872082) (lf 972878683977744396) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195163) (lf 101166881767472) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346069) (lf 9150404801462079504412) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 1117018059967332438) (lf 12416639157) (lf 12416639157)) (node (lf 122610177917086) (lf 855766396733440022) (lf 122610177917086) (lf 122610177917086)) (node (lf 102263909990424) (lf 972886378143219782) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 10805821584) (lf 128654404042796) (lf 10805821584) (lf 10805821584)) (node (lf 15369674885) (lf 675614717875765256) (lf 15369674885) (lf 15369674885)) (node (lf 66528037642341) (lf 108863999754266) (lf 66528037642341) (lf 66528037642341)) (lf 1035926879670681652)))) (node (node (node (node (lf 548899) (lf 102263910219834) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 8412670159695316156468) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177416278150) (lf 6493992579054663139336) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857655943338) (lf 828759099197227040) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 42333143932933) (lf 1117012563415990362) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 112162668904506) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 675616911664529420) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 7305766428382346068006) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 109956934729752) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 8634031101774372962380) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 675621314945531924) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 936857586492899398) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 8486484144393913319452) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 9150639028225121796196) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 6494019608349008805910) (lf 15369789635) (lf 15369789635)) (lf 1105944))) (node (node (node (lf 1597603) (lf 119856096297024) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8855464075059188760628) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 7969786148149640167432) (lf 13490512009) (lf 13490512009)) (node (lf 132507192058031) (lf 8191210140623480274976) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046280383705464964) (lf 15436177510) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634470564) (lf 1117004865827602496) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436448841) (lf 999876089398640652) (lf 5436448841) (lf 5436448841)) (node (lf 3318163) (lf 8781650069469870669862) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 119852807929880) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517749035156) (lf 131955086458956) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973286937) (lf 8191075026037589147668) (lf 5973286937) (lf 5973286937)) (node (lf 3260747) (lf 1071978769453793374) (lf 3260747) (lf 3260747))) (node (node (lf 2080595991) (lf 8633895976193365557292) (lf 2080595991) (lf 2080595991)) (node (lf 35738289045536) (lf 6493884492663606050824) (lf 35738289045536) (lf 35738289045536)) (node (lf 1892455) (lf 7969885235038023893014) (lf 1892455) (lf 1892455)) (lf 1080949681804935196))) (node (node (node (lf 1220741) (lf 1117002667811340360) (lf 1220741) (lf 1220741)) (node (lf 12416508069) (lf 100061330014262) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 7453376393276635529224) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129789599792) (lf 828753601907441700) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1695883) (lf 1026906483658555416) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 15301640256) (lf 11879702699) (lf 11879702699)) (node (lf 1080978823360118928) (lf 7305676342096147333132) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260687) (lf 855777394668585002) (lf 3260687) (lf 3260687))) (node (node (lf 47832447000599) (lf 1117021358502264856) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 128657088397396) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 7674737328758622568468) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 999903577860980798) (lf 3285391) (lf 3285391))) (node (node (lf 35736342732825) (lf 8634031084182186917932) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295867587) (lf 675614712641273864) (lf 14295867587) (lf 14295867587)) (node (lf 1108016365720846534) (lf 891800691847462938) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 98965375156276))) (node (node (node (lf 9740205143286557491204) (lf 126452897726550) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827831877675) (lf 8855419040162426601526) (lf 58827831877675) (lf 58827831877675)) (node (lf 43985633099788) (lf 5534689831825006821388) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023603) (lf 8191327236412815376420) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1080962874132037656) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 13422477384) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547348) (lf 7305766414088694906892) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326235) (lf 7969885249331675054128) (lf 3326235) (lf 3326235))) (node (node (lf 18143619751945) (lf 1035913683047809052) (lf 18143619751945) (lf 18143619751945)) (node (lf 136351858475188) (lf 1117019159478976598) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610177917086) (lf 828750302432985110) (lf 122610177917086) (lf 122610177917086)) (node (lf 112159514787864) (lf 8191291228506517274698) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 2885984291) (lf 100067638165556) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696379524) (lf 855758700152045576) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 13282160193960349040712) (lf 12348882970) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 12080701492)))) (node (node (node (node (lf 1204357) (lf 1053944576715079738) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 9150539922645040398388) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874311) (lf 7010510420318724866056) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929895) (lf 792721502327144480) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017446539126980612) (lf 14630871130) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1053944574500323386) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 7305586270103599759372) (lf 14027448519) (lf 14027448519)) (node (lf 8121024600) (lf 8781505954281794551846) (lf 8121024600) (lf 8121024600))) (node (node (lf 14161191059) (lf 1053952271081603096) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 13690912844) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603545) (lf 101165002080276) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309873) (lf 1071965575314260038) (lf 3309873) (lf 3309873))) (node (node (lf 15944663597068) (lf 9150611967044938924060) (lf 15944663597068) (lf 15944663597068)) (node (lf 11732412989545260630046) (lf 136354743648356) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 891813891356016662) (lf 15504007331) (lf 15504007331)) (lf 819740903416971292))) (node (node (node (lf 1409359877) (lf 128652189450304) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 126455917625396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564335817) (lf 909828288926007304) (lf 14564335817) (lf 14564335817)) (node (lf 1080995317913796782) (lf 7674737335355692335136) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647185) (lf 15704580202) (lf 647185) (lf 647185)) (node (lf 96768634421388) (lf 1035944469373550656) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436416017) (lf 7305631306099873546252) (lf 5436416017) (lf 5436416017)) (node (lf 3260681) (lf 7969786166841337839658) (lf 3260681) (lf 3260681))) (node (node (lf 117110136348821) (lf 136347495612440) (lf 117110136348821) (lf 117110136348821)) (node (lf 531458844581576742) (lf 1080980466318360660) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 136354006204616) (lf 828755799856988180) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244369) (lf 8191246185913173721150) (lf 3244369) (lf 3244369))) (node (node (lf 6375596055) (lf 9150422824656682041388) (lf 6375596055) (lf 6375596055)) (node (lf 1630403) (lf 8190984947447971807240) (lf 1630403) (lf 1630403)) (node (lf 57731273252903) (lf 7969930271034297679894) (lf 57731273252903) (lf 57731273252903)) (lf 810742500255236140))) (node (node (node (lf 188423) (lf 1053954472319729740) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 12214337590) (lf 12416508041) (lf 12416508041)) (node (lf 129207314784459) (lf 891787499989942280) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507191877809) (lf 7305676355290286866468) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433759) (lf 10469212184) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 15704342592) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 828759097855049740) (lf 5839167571) (lf 5839167571)) (node (lf 3227925) (lf 8781541985277836836906) (lf 3227925) (lf 3227925))) (node (node (lf 100615985488019) (lf 16643981336) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 1035947767908483158) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698561738) (lf 909808495569223700) (lf 14698561738) (lf 14698561738)) (node (lf 3187075) (lf 8191264204709729747014) (lf 3187075) (lf 3187075))) (node (node (lf 2214797329) (lf 11543429164) (lf 2214797329) (lf 2214797329)) (node (lf 15369609417) (lf 6272568599774962565128) (lf 15369609417) (lf 15369609417)) (node (lf 1108016365720617126) (lf 765702099425329178) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 918833289358835764))) (node (node (node (lf 900799099506311300) (lf 136348502523990) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 125356540198966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 6124985642184786214924) (lf 114912724082829) (lf 114912724082829)) (node (lf 135255098540210) (lf 8781415882289246978086) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805715085) (lf 12214255640) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 9150611991234194735176) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530389) (lf 855760901994168332) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195173) (lf 936845486496284720) (lf 3195173) (lf 3195173))) (node (node (lf 144128933447761928) (lf 7822320292945868685340) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 32439015923739) (lf 1117024657037197398) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973352481) (lf 7969714098252183502870) (lf 5973352481) (lf 5973352481)) (node (lf 9328836632) (lf 972891875701358672) (lf 9328836632) (lf 9328836632))) (node (node (lf 12013838499) (lf 1035926877187342388) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 6051252706886319079432) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 108858631045146) (lf 61030076604459) (lf 61030076604459)) (lf 954863185889493046))))) (node (node (node (node (node (lf 286725) (lf 1116992772475125814) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 900818887292551220) (lf 12013887651) (lf 12013887651)) (node (lf 113812943986883) (lf 7453205256490795139080) (lf 113812943986883) (lf 113812943986883)) (node (lf 58830449360938) (lf 828753601639006240) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 614411) (lf 1138774) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 131953610063926) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 7305577262904345001996) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 891813892429758502) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 125351036977176) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 126457259802696) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 675621309711040532) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309863) (lf 909831590682116158) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 8855392004271011168284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12752216242) (lf 126458467762266) (lf 12752216242) (lf 12752216242)) (node (lf 5906235424) (lf 6493992586751244533782) (lf 5906235424) (lf 5906235424)) (lf 126452897726488))) (node (node (node (lf 1335431) (lf 109960223064128) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 1116991671688151092) (lf 15369412773) (lf 15369412773)) (node (lf 57730333810761) (lf 828755799051681800) (lf 57730333810761) (lf 57730333810761)) (node (lf 110620845065368920025317422) (lf 972878685319921696) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112710479126669) (lf 15301640203) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309604) (lf 125356808634426) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040714443) (lf 765688905285713932) (lf 16040714443) (lf 16040714443)) (node (lf 136905708208312) (lf 8781541983078813581350) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 46732801122323) (lf 1080976068271767576) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140413874196) (lf 125358016593996) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526426882073) (lf 6125039689778361270292) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227975) (lf 999913478834339920) (lf 3227975) (lf 3227975))) (node (node (lf 10738704524) (lf 131951865233436) (lf 10738704524) (lf 10738704524)) (node (lf 105015844192414) (lf 131957099724906) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731139264549) (lf 101165136936982) (lf 57731139264549) (lf 57731139264549)) (lf 954848892238331932))) (node (node (node (lf 10000343173) (lf 1138752) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 131953475846196) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 1071957875511640072) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 936836690403262496) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 16107266160) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 131948912230464) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579145) (lf 7969732107153134878732) (lf 132505178579145) (lf 132505178579145)) (node (lf 3244301) (lf 972878685991010346) (lf 3244301) (lf 3244301))) (node (node (lf 954862087049461892) (lf 1080989262411497496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 8486529211176512684116) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354006204616) (lf 891813891221798932) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211625) (lf 909831585313407038) (lf 3211625) (lf 3211625))) (node (node (lf 12819095703) (lf 11543248940) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 828743704423596040) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 8781623039076013375510) (lf 131407143526599) (lf 131407143526599)) (lf 1053936880133685292))) (node (node (node (lf 1368199) (lf 1026937272601968724) (lf 1368199) (lf 1368199)) (node (lf 828759099600830600) (lf 8634031089679745056822) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634004080183119200394) (lf 7969930263337716285448) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974899) (lf 855785095276511268) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 11543085080) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 112163608428616) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 855785093665898508) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 891813893100847152) (lf 3293463) (lf 3293463))) (node (node (lf 819742003734659206) (lf 9150395794262824747036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 1035953265466703958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054815) (lf 999880488116797460) (lf 6376054815) (lf 6376054815)) (node (lf 98965375057944) (lf 936857581124190278) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 88521290514576) (lf 8855473077860397006892) (lf 88521290514576) (lf 88521290514576)) (node (lf 15369674957) (lf 7674521149379438624776) (lf 15369674957) (lf 15369674957)) (node (lf 66528037642343) (lf 1071947978161569818) (lf 66528037642343) (lf 66528037642343)) (lf 981883683873701940)))) (node (node (node (node (lf 548875) (lf 900822189384204346) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 8633995059783214399540) (lf 55528894341157) (lf 55528894341157)) (node (lf 927851487757353094) (lf 720650714149552136) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207851638955) (lf 747685506053357600) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155085) (lf 1053962168632688730) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 7822320309438543102010) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 8191020978444014092300) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 999900283486847014) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252833928) (lf 524312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550840499) (lf 9150666034429723279432) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 7010438369321756573716) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 104465953521726) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 1080949679992782876) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8855473108646722584676) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 7305658333195195957270) (lf 7181492323) (lf 7181492323)) (lf 131950724382744))) (node (node (node (lf 1597579) (lf 116557561364544) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 119858847760436) (lf 125905692565637) (lf 125905692565637)) (node (lf 468422745127460934) (lf 828759097586614280) (lf 468422745127460934) (lf 468422745127460934)) (node (lf 132507192090855) (lf 7305766425083811184672) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112711552966797) (lf 1117019160754192486) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 1117002666804314176) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 891789696731136012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195139) (lf 8191327237512327004198) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 1080980466318344216) (lf 46732801187861) (lf 46732801187861)) (node (lf 101167217918116) (lf 9150639015030982262860) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526426865737) (lf 7305631310497920057364) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162443) (lf 118759604682840) (lf 3162443) (lf 3162443))) (node (node (lf 2214846491) (lf 98967589650476) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 5534653800828964536328) (lf 35738356162593) (lf 35738356162593)) (node (lf 6980149284) (lf 8191210135125922136086) (lf 6980149284) (lf 6980149284)) (lf 1035913685262712860))) (node (node (node (lf 11074117765) (lf 981894678989979720) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 8191210127429340741640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454063665) (lf 8781623044573571514400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695889) (lf 16644137080) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1117012562409111616) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118984) (lf 8781397853597086302220) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3162383) (lf 7453340383171314171946) (lf 3162383) (lf 3162383))) (node (node (lf 30238247673875) (lf 1080990361923141656) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669479) (lf 8855473099850629562452) (lf 135802102669479) (lf 135802102669479)) (node (lf 51683154083914) (lf 999900282278887444) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162479) (lf 8191327250706466537534) (lf 3162479) (lf 3162479))) (node (node (lf 1318945) (lf 112161729380396) (lf 1318945) (lf 1318945)) (node (lf 13758963907) (lf 7969660047360073564168) (lf 13758963907) (lf 13758963907)) (node (lf 135805726941351) (lf 765699900402040858) (lf 135805726941351) (lf 135805726941351)) (lf 11543863340))) (node (node (node (lf 9739988966106397196292) (lf 14227767307) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882275464) (lf 1026920777310191670) (lf 101166882275464) (lf 101166882275464)) (node (lf 1679437) (lf 972852293282758664) (lf 1679437) (lf 1679437)) (node (lf 64877763379250) (lf 8191210142822503530532) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 2214731785) (lf 1026919677798285336) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 116561655005256) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 999900281742016524) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 1071957878195994672) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768329) (lf 100066027552796) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297269) (lf 15301640278) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967062686) (lf 999881586956779542) (lf 14967062686) (lf 14967062686)) (node (lf 9328656408) (lf 8781623065464292442182) (lf 9328656408) (lf 9328656408))) (node (node (lf 10805805200) (lf 136350985551916) (lf 10805805200) (lf 10805805200)) (node (lf 1026937276964864194) (lf 8781325793804024987656) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 62129454227529) (lf 114361557975066) (lf 62129454227529) (lf 62129454227529)) (lf 1053941277911760948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886982677020730) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 8486457135990288580660) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 7969732104954111623176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207784521898) (lf 7010555469509138186272) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 42334217805837) (lf 1117012563684425818) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 8855392020763685584954) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 6051207673089068548108) (lf 7449731143) (lf 7449731143)) (node (lf 66528373178456) (lf 7453340380972290916390) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1812127763) (lf 981894675969933336) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 116561923440716) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 720657306387431444) (lf 5973401685) (lf 5973401685)) (node (lf 3211569) (lf 972886383511928902) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 119857237147676) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 128658162139236) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 828759098526138390) (lf 15369789603) (lf 15369789603)) (lf 1138712))) (node (node (node (lf 7158066364012550996100) (lf 125353654517824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 9150611980239078457396) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013063) (lf 792708308187611144) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407411994831) (lf 855771897110446112) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7527046286980775231620) (lf 1080992562758418538) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 13690830912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 6272613637970259607564) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 828759099868315690) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 125351037157400) (lf 117110136283283) (lf 117110136283283)) (node (lf 101167217803412) (lf 136353133035596) (lf 101167217803412) (lf 101167217803412)) (node (lf 8120901657) (lf 828752501322055700) (lf 8120901657) (lf 8120901657)) (node (lf 3293515) (lf 130854232637544) (lf 3293515) (lf 3293515))) (node (node (lf 4228112411) (lf 8855256905078282829868) (lf 4228112411) (lf 4228112411)) (node (lf 4362469408) (lf 7010393326728413020168) (lf 4362469408) (lf 4362469408)) (node (lf 61029942616163) (lf 8191246163922941165590) (lf 61029942616163) (lf 61029942616163)) (lf 1116978478823964700))) (node (node (node (lf 1351813) (lf 13422878792) (lf 1351813) (lf 1351813)) (node (lf 11208532105) (lf 1026920777310011446) (lf 11208532105) (lf 11208532105)) (node (lf 129206509478091) (lf 7674737322161552801800) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129386946608) (lf 7010510435711887654948) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1302663) (lf 1035913683047514136) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 1080990361923141696) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360086160) (lf 7453250294686092181516) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293455) (lf 8781505956480817807402) (lf 3293455) (lf 3293455))) (node (node (lf 84022336846697872777953286) (lf 15704342552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 9150666041026793046100) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 7969885233938512265236) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309935) (lf 1071961172301643838) (lf 3309935) (lf 3309935))) (node (node (lf 2214830105) (lf 116559775957036) (lf 2214830105) (lf 2214830105)) (node (lf 15369609411) (lf 5903633718300100444168) (lf 15369609411) (lf 15369609411)) (node (lf 1108016365720846502) (lf 909815090625380378) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 900818890580885556))) (node (node (node (lf 9740205143287027277830) (lf 131948912230407) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 58827831894059) (lf 119858981978166) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167988748) (lf 666609712409772044) (lf 5167988748) (lf 5167988748)) (node (lf 1859795) (lf 828755801064947750) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 1116991671687872536) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 119860189937736) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704925204) (lf 7674701295563557027852) (lf 5704925204) (lf 5704925204)) (node (lf 3178785) (lf 8781541988576371720240) (lf 3178785) (lf 3178785))) (node (node (lf 48930482233365) (lf 1080949679992602652) (lf 48930482233365) (lf 48930482233365)) (node (lf 1531963) (lf 15435874390) (lf 1531963) (lf 1531963)) (node (lf 6376071249) (lf 7010483406417541988374) (lf 6376071249) (lf 6376071249)) (node (lf 116557292929048) (lf 8191327257303536304202) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 2886000675) (lf 9150422829054728552500) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964814980) (lf 891787497707880456) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 13282196222757368004680) (lf 891817184522125338) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 12080734260)))) (node (node (node (node (lf 1335429) (lf 1080966174479351866) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 116560312827956) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 7969741112153366380552) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929871) (lf 8781442900588476366880) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000834017453136398098442) (lf 1035953267681312868) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 1080966172667199546) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 675616916899020812) (lf 14966989007) (lf 14966989007)) (node (lf 16712130777) (lf 7453376409769309945894) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013723795) (lf 1080973869248479256) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 119860458373196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973401673) (lf 855765297221812244) (lf 5973401673) (lf 5973401673)) (node (lf 3309887) (lf 936859785516154954) (lf 3309887) (lf 3309887))) (node (node (lf 17594132365324) (lf 125354795368476) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911309487) (lf 128658296356966) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442819) (lf 909828289865531414) (lf 15772442819) (lf 15772442819)) (lf 837755301926486044))) (node (node (node (lf 2483101701) (lf 131950724382784) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 8855491096656953032756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027399305) (lf 936849886690279432) (lf 14027399305) (lf 14027399305)) (node (lf 8855513644349823500462) (lf 8191246169420499304480) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 385055) (lf 15704342539) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 1080980466318344256) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 7453205258689818394636) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293449) (lf 8781442906086034505770) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283269) (lf 704536) (lf 117110136283269) (lf 117110136283269)) (node (lf 531458844581576726) (lf 1117009263874195540) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14564360392) (lf 765693307493105684) (lf 14564360392) (lf 14564360392)) (node (lf 3293521) (lf 891817186803892286) (lf 3293521) (lf 3293521))) (node (node (lf 6375858207) (lf 102266124582956) (lf 6375858207) (lf 6375858207)) (node (lf 1663171) (lf 5534689829625983565832) (lf 1663171) (lf 1663171)) (node (lf 56631493189671) (lf 8191291199919214952470) (lf 56631493189671) (lf 56631493189671)) (lf 837764098019508268))) (node (node (node (lf 319495) (lf 13691314252) (lf 319495) (lf 319495)) (node (lf 12416589989) (lf 7822320307239519846454) (lf 12416589989) (lf 12416589989)) (node (lf 129206509461699) (lf 8781541966586139164680) (lf 129206509461699) (lf 129206509461699)) (node (lf 16174948529) (lf 7969759141945038684196) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695903) (lf 900814488306286616) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 16107044928) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 7010555458514021908492) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 8781559999676346351658) (lf 3162391) (lf 3162391))) (node (node (lf 819742003734659206) (lf 9150359765465805717532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 1053962166686400598) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244874) (lf 7969930269934786052116) (lf 122060489244874) (lf 122060489244874)) (node (lf 3219847) (lf 909835983359918150) (lf 3219847) (lf 3219847))) (node (node (lf 4362346521) (lf 9150566939844758159404) (lf 4362346521) (lf 4362346521)) (node (lf 13758963845) (lf 828744803935240200) (lf 13758963845) (lf 13758963845)) (node (lf 9076870067985174806694) (lf 792723697592205338) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954862086109429812))) (node (node (node (lf 1138699) (lf 136348770959446) (lf 1138699) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 8634112154473037873206) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758980237) (lf 6272559594774731063308) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 828759099599880230) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 1116994970222805016) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 125357748158536) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916693) (lf 7453376395475658784780) (lf 14295916693) (lf 14295916693)) (node (lf 3162407) (lf 8191327243009885143088) (lf 3162407) (lf 3162407))) (node (node (lf 396334361072549908) (lf 109961632350236) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 34088820293674) (lf 16107044950) (lf 34088820293674) (lf 34088820293674)) (node (lf 6308954192) (lf 8191075027137100775446) (lf 6308954192) (lf 6308954192)) (node (lf 119855827861528) (lf 999913473465630800) (lf 119855827861528) (lf 119855827861528))) (node (node (lf 15235063971) (lf 1116991671687970868) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 6125039683181291503624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 58830516477995) (lf 1071965570347876378) (lf 58830516477995) (lf 58830516477995)) (lf 100064618528822))))))
set_option maxRecDepth 524288 in
private def p35779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e2a869c2e720a14346344866ea19f07040afc06502bd433604181150322061a865c59f006d432608c816380ca058a820c0f12081059603281649a6334c40c98191191134c665f81951a61431e16280f5075e0bba38bc06503820592386c7170e19417e0db805f0676417a862c18f03d1105e0348416a18710dc26b50c1838a15ca832c1c503da033c2b9471f8e861c7a383d0650e0d367e744833b1b3d1ce639087388dd71d7437550bf810203ac1528043013142f6089816902ad42ee01983f6a1730704071504ba0960a027cfc08b1f3d3eae0258faa8dab0b84322454d8a9a19ba11dc05f0475031636a80c4964311c459050b780be0cec81150b5821a127407150b389c23e82858c10d215f127c071501fa03e0272856c2f901c542ae32684bea1530ebc0f150a78e461ada852c6ed0e49420e1dd9082a047408c0624fff85923ffa851c10d213d428639287318ebe1cc284fc08b05aa038a234c08d08d11b3e02d80c50d9e1d7435b8073000e4002812c2ff01c51c9e062902502b11b4e06286cf0da61d743ad86b70e4e01c400483fea12f031436786d30eba1d6c35b8727212e0ffa84ec3590759426e07f909888db0234236509980ce0b5c0715093836e020c8495097801201ca84ac33b2015424e08b833b208d4246345866ea11f00ec04e508d81e2123c8405089890e016c1dd9088a117016c844c41f08011cee39d84be8db31b640625087818a1b3c3ae86b700e5421602d816f02b1420e2fe8450a1031094358c05b0d6141fe36780c48a17142c3375001a00208ea83ec155154141ee0298fc0a0ef016c83b50798d761c6203bc05b00ed41de01f806ea0eb05bc07782c3201541ce02d901aa0e30ebc179500b80b640ac3a1870704720044003900aa057016c35f86e72055408e811823ea0df1b8c377500d802e031480686ae8e271d0c38950138116404a836c11920d701940e48160a0d307ec15c472d8e421cb2833c71f20cb1d0c379501fa03e0312368c6d10189403e1bd80c5201e061a831c05b01ce026403890618d761b1a82fc11702ad09ee1bd827aa0bb13842b18550a0b70b641d45059810a09ea366c7410e421b32365c7130e861b2a82bc4df0a6213ca36bc6d7018941561848324a0a73e645bd50518942038a827c4ad0ae11bfe07d86fe874f032c06883a6a09b0c24191504b818a4034386470b8eba1c2a824c1f70b820902381c75b0e051be637c86bb8eb61aea820c05f2081411e02e80c5204a056a822c10b03d9410e386871705e13f3e0238fcea08300f403746c58ebe1b127fecffd05e140fe3af870ca047408c381503180be40c281ec1af0326031404d901f8d9e1d7436146ff8112011405846b5808a011c0d446ad8dfe1c1c35686b50d6e1cac80f503b8da60312358c0c50d9e1b4c35686b10d6e1c9c80fd01f00e540e606284010da640de3ad8726a06b01941a48164a0671c1c3a1872aa06307dc11d502f8776143c202502d81c600ac0b0502b80de00140ab50298d8a1c5e3af8716a04f023424d80e2a043408406246e38eb61b8a812c6e320471d6c36950218daa3f2c0ab471d8d6a1c7280fc00908011b7e3ae86dea03b017401f80ef02de406e0378ffb818a3fec35b46f18eaa1bc280cc43107e5401e80386fea02f06d40ab50158eba1bfa376c75f0dd9404e0fd829a8e471d743915011818a403e376900d8ebe1b420afc11902bd1b9637287550e09402e0ab806f20131b7c803c75d0d6d1b6e3af86da9f8702347e150058d6a1c1a801c58d0c01400638380c50d6a1b5a7ffc1f704713ff606287151ff71d7436743a7809a02c21d2c3a701ba0e927fcc5331b7717cc34b42058406081433e4db99b76363c2dd8db89fef075c2c04ff58d0217ac34b4ff3861a0cc27f8c1cb07523fbe07085729fdb07fc01b4feb83be0eca7f4c1db07650cfe0aa833e9fcf0e1c1c4831b05293f9633e8fe3806200cc2d14fe184120b8414a45138d16148c0aa85129fbf0b7c14944d985ba0a52267c4cf019e13627eec5191fb713742784fb3803a00cc1f84faf870e0e2c04581fb05be0a52595c32b02360502594c4890c9e3eca592c3c51f5d2c8e04684a3078a11b2590cb21164617842f68b2a96472ccc2f18b2896432c9459185e716413f667ec8c67083a31627eccc5d18d6108462b4fd78196033c2b64fd5895207242b64fd380d219f42e584169fa3033c06f81e698bb109c20d8c5c881f01a42074fcf80c6040c03e4001801200140008489083614241ff81591f9b1ca47e5c7550dc93f26187832e9f8f035406d803683ff07f40ff867c9f8b01a4251840e9f8712942364fc1865a05027dfc4ad01c53ef608e84ec9f670024000841d07fe3ecc25f4fbb8d1a1a9a7dcc10300c6110403e41ef8232050a0f4c1ef019607a27dbc49f09ad3ed608483029f671c8c3ae873a9f630b6c3214faf811a128c2324fad838a07927d4c08d077e3ea22b7c49d00d210c41de84108ad715bc06f856a9f57018c083843f00f93ea623d849b08c93e9e24e8439081d3e96118821d006d3e8e29b869a9f4311242a74f9f85c20a5a7cec20105253e6e2e88f8a9f331a0c293869a9f2f14842958b3c9f2b1a1434d4f9389ca139c01b4f918d36199c1914f8f85da195a7c6c30b07220dfa7c5c20105ba09427c4c56309c2153a7c3c2ed054d) (ReplayFast.packedGroup 6 0x480606780cd0c8147fe05482b88e1b0b04177870d20b147f616081f5053e09f28fdc4970b7210028fcc471054a0274814d02905e147de32682f2a3c7128c8f151f5812e11e28f9c0ff016947c605781aaa3df12b47d851ed89ba145c27951eb8b1616aa0a5c21f065d05160a5801d028947a616f83aaa3cf12b432151e5820213528f1c3c50821478605782bc87f319ac2d643ef87de00841fc51df820202d28eec05108fe476e1df83f0a3b3138c28151d7861e0e2a154c081010a0aa28eac22d0669474e05781a8a3a314ac34d51cf8cee16cc02b83c107e10cce1868332a39b0a2c1c551cb8a3613ca8e4c5930c21471e22e8556a38b0c1419251c38b2e00da8e0c66d070146fe16f83a8a37b13cc332869aa377077c2c351b98b2e165401b51b78d06148434d51b589c6155a812c2f7204946ce341869aa363145434d51af827a0cd2154c2ed055146b628d869aa357089c19751a98516184a8d3c5930b6546961458384a34719fc34d4475897211d28d0c0830102066e0ed819aa33f1634303519d89be154a8cdc05f0e5640dc802903b001a08ea8ccc08709261d3a8cbc08901fa038a6fcc3bd0866103a6b7c05101650e761bd839c9adb35b40da91969adb35bc6b681bd1bf135be0dd81b7037e35ba8cbc1b9036e36ba8cac6c50e49464e1dd8425232310048c7d0a700e546360e2810b215d462e02e850f205e3f340ad5189832e02621cdc2c5075e0e6a8c3c5990c21461616283af0dae1c7c1cd5183a14e01c28c0c045016545fe06780cd221245f62cc8640a2f719242dc8626a2f306ec19d8156a0870a7c0fa9042868b10dc0b18345224145de0e38160a2eb072c2b951298c8644a432050cb8b42432a7bac49f0ae53d762a4856a9eb33d7424584951eb13d767ba84891eb91736019811b023a105c2e3c5c70b9a19f28b7c5490ae91c3e0fb82c906f60a04387870322dd45ce2d1867ca2e304240f6516f86763ffa8b6c0dd03d945ae16c8302868b0d141a883c987920f1c33e5169810a0b2c82586d9002a1cb41ff500f810a0b2c807504b810a0b2c1bd904aa2cf401c11d505f8676417c37282389b3f367c7835165a1be0fc28b1c49d082145860f9907722bf401c11c5033a06608f28aec30d065d456e19c8164a2b3418404d51578392059a8aac2db0cb60c0a8a9c65d060542e603290b8a2a3042486b514f8b1616b28a6c2cd2075452e07084d0a29315240c6514786f60b2c375870b228a0044140514586f606dc0c35143838607928a0c3a9075644fe18a838aa27b0b640e590b09f7f072c7df513b8286052c08d832ea273190c32091378b32185a89ac63101c5434e0e3806521a544ce1ae83550cf944c62548416a25f0b0c2dd864b0c4d3efe1738fbea25b12a420a512b8b26185a819d03308051b7636e86c6a25316642ed5127877a4496254840ea1c31aec36e86e321c201c2891c49d222d448624e840e802f05647e58016a23f1274268511d8aba15d288dc30906fd446606680cb0751445e1de840ea22b0ef41f85113806a0fca888c00907fd443e287815a8e771d3c39d510d8266085401b510b831e0502884c2e70c85441e0e590daa20b185c2c985a10465440e1de8416a20306a40f250ff838e059287ec5b5082d43ee0ff8232a1f3401c7ff50f78956105287ac1c702bd43ce17390f18956038a821c2c1208609f2877c2e707511cf6381873ca1db00c408f8331046543ae1c783b2a1d30ddc1d150e78d7601da872c6bb00dd438e080848101694386098851902b1437e1e183c10cf943760379009202d436e17383aaa1b30c1c19150d7838607b286ac10b09a142f608c8160a16b05bc80b5093883215121b4c0fd03d90d861b0867506d1423e11f908da0661002845c1c103d9407e040901ea003017c800502380be408a81ec0e920794216043908c8d5b0184356501d8362407213dc08504f541c61629070a107021c841507f859e424a824c061209140be248902ea0c702048314b2981f22ca283ac1b12179317603490b48ebf06c4842475d836241d23adc48921151d66040908e8eaf10a462e407380b601ca037c05b00dd01d602d807480e3016c03841878106061a11cc05f04710276040809c84fb021413e4189810606220c6c0830319100603084008133020404c444d810e11321ffc06107fd1016030840488070184201418b8106062a11ec05f0479090602f8240847f017c11f415b80ba056a0acc05d02b1055e02e81568897021c225444f810e113a04dc0810135027e040809e8eab12e42394281810a0a02228c08708a109fe042827e8e931d6c3a446dd8eb61b723a7c75d20fd1d363ae874e8e5f1d7439747218e421d623a5c7210e991d0639087408e871d0c3ab46fd8e861d2a37dc7550df51abe3af86ae8d671d7c37e40178d66005a357c6af002d3ffe02f8ffea02f045c02e9016a19b06bc8664fe181163f8226cc08b09b13f7e0458fde9657014c5954fa780d23e9a232c08d08c902de04480b6816b022405a4f9b80ce3e6a233c08d08cd11ae046846a84a3019c128429b81160a6a149c08b05250a560458294852f022c14b4f9d81163e7214cc08b05311046034841082cf01940b3407d80c601f2059c089016502c604480b082c301940b0441380d2104a20ac06908293f161e28fc49f73012c7dc4f8b80ce)) (q (ReplayFast.packedGroup 6 0x1940348db700ce364434a80db019201dc6e486bf07b616f437e84d50c8e17e2752d2f90a12308497e817310ea0dc403480d700ce3a9406c876906760eac79e52fd80d201940318c6d17d6142462d52f9a5f220c43bd92fb81ae032403181df03da30328bec5db22fa177297cc83125f21dec06b80c900ca077c0f68d7ea5f3308441880d7019207b43bd81df02e6392a43acc2125ee019403480671e5a3c646d28e8f0a121a9c34688750b7a3cca97bc0db25eb035c2b952eb81ae032403292eb25ea05cc0bd81ed1ae94bd697580d7019201946d1816f03da389a975c0d7019207b4975806500c64bc6620817117bd308606d80d70ae63082976ceab25da2f1c032806325df05a45ef52ed80ca3aac975c06318013aae755816f02ea3432755cd2b02d635d2610c6a51842036c0648f271a6b1aa426b4d1382de38a2610c79501b6035c064853b0ae63aac61081ed25d5308606b80db0ae6009400c8d13028e0dbc6104d1380ca018c6898beb02d22f42689c0651a6a05d46894c2181ae036c2b98c2101b20194012801907561fe49768d3502ea4bbc68952ed80ca018c5f5833b189d4bae0328063181a34d46bf4eaba5da1e5406b80db0ae63084034806700c64ba497592f11d563e1432e826ea5e7310c6d2816b1a9d4bc606b80db0ae6019497852ed8f2a035c06d857300ca4bb435292e925d64bc6401928510e934d606b80c9004a00640b5816f03da34d4977c373028d308606b80c900ce01940318c211b2205bc0f68e0ca5db036c06c806900ce16d43218eb39f0a3acc75285b91d693e167c28f710b763dca7c2c5bd0b823e12755c06900ce3dfc7b285bd1d554bae06d80d900d2019c34685db0bba1aa48be52e981b2035c033806506c21a3c1b3831507511fe60ef87f8904f1dc40ef8826a5cf077c4184783a5c21e0a416c77703be20b2972c06900ca018c6ce8c3b02de388a971c06700ca0c341b352e180d2019c96fc5910bb54b7609691eca5b71af4394841f07fe0024038439b83660e6a96cc2c323354b5e16190008d5b1ab411d52d58cee19ec10552d385364b4618a8386a59f07cc966c2d104754b2e02280fb00f94b267e38410a58f12ac20852c581be033c0f652c38c6e16642ea509d85c64272960c0cf019a191295fc47f257b0efc2325213889a189c3a187368d930dec15086c9030e001400892128d931bcc37887130d9209ec0038098a577152c0c652138582484a95cc1b5022e056a95bc05d037a1b5a95ac3cd0cf94ace1648240a56301541f983f70a021112957c12102cd4ab60dd815aa557129c30483cd08cd40b6032902ca553025c0cf52a78d021a5a952c58d0b514a8e33284f2a543070c905529f8cd216b28edc5b300ae476a94ec45709054a6e18981370669180630e858f0c014a6605782b8a52f0f4c1f28036a177007485d529580a202da89bc08d011644da949ce771d1217f4749422d8112022c11682baa523087c19b5167a2ce01ca947c5330d354a36344858f0cdd33461528cd0a51702342ad52898ac62272943c5630f014a160aa8da4a50712e42bf528188923e2293fc2270b6534766958d1d0326320a652cca9248e0dec652527d8d0a1a6293dcf9910e549e611182b6a4ef0c1c9385275860e0c92939c089035149c60948324a4df124c936c62b0e861b5a738c20f2099398e67e82a31ce132960448ca5248d337e151829f19bd331666282a11cc549ae2c685aa9a3709d4654c08b1a3632a40c981951a5132a668d8089011631fc0c88cb6994702240458183012e328c654829f194d49a629591bca49314b492452678ac6370a932c08d1b99498e93192650ece04bc3bc5265825604a43f052638ec61e6c09687a69a0f341c63a81931a110cfe345833ea4c3137428e84f2a4bf06a40928324a4bb163413a925b8892181a6efc4df0a5a04b42794ddd8112069a651c0890116328c6ee82a11bbd3736271855c9a33022404582ba994b329419d8d071ad6065c64a4ca58112373468c819719490e0613a83809a3702240458ca71b9e065c68d525990160e4442352578076464e2479192a4ab087c15d5247811232b66568dd3a48e34b40ca8cba995b32b46e952538112374465581971a39494626b8482a49f0e441d9524d805603440b3524b8a563e52924c4df09e532b668f81971959491e0c88193190949160ca8cc0a487014405a45118cc619a4288437f84ea0dfa103c207041219f2920c08505821b5a91fc5730196135291ec48f077610148508450a477043426a523989260eec2e08404a46f045c3935235810e12443a75233859e06fc81d523181fe0ac405a522f8212070c071522d821248ae0e280e2a453140429f522785aa0abc912c1fb05250126024807c960717c42f68b0295f7179c2f585e315f5488e2c685aca443482c1c5521f85da0ec28c1d18307fd4876646817318e9486e08580fd1915463e244841f231e100a90cc5fd2085485e01d84710135484e1509212a42b014c0a3521381321b2c82c52118ba20942907c1b5022e061a8fcc04323f1002e24985fd059a03b4238809b0d861c2c397844d089e002c00a9199030a0a02906d0e50d8d41868308098a417022c16f80e2a413044c08b8c768d5f1abc35c472780ba1c9a837c1b5030e41bc0ac520780ae00da902c1f505464162901c6910cf9) (q (ReplayFast.packedGroup 6 0x1b745e48058979700f4872405988de05d4077803d00d2016432f865900de1adc35c86c51782338468182c308f6466467f4bc981b6032420c8bb98902134236ec0db01921064268877f00d216140338e870dba120466646dd80ca01a40338d8f0226036c06484d108de05d4077803d032e2f0436e86c709de43842a18ea28eff018c034806517c616143bf92fd180a06c4089816902b21b8420c8bb918ae2f162bd8c209773018c0348c0501b603242688bc500822ee25e2c46f0d8a018c0348bb91783065c5e04bb989022ee25e0c0e90135222602080e90db91dfe2c2806300d2106406b80c90eee31642a287690efe315c2bd81ed18091dfe03480630eee31642a287690ac214fc0328be301b6032426892fd180a05a42b1877f09c611ec2ab483986761d723fcc6b700dd1e1e287877a8eb30ce48114585983e106406d80c90052006441c858507e214043ac841f084a13446b0475980c61064014801907e2140406d80c90ff213445e645858ff6307c20c8d6900c620e42c280650eb2143c5df84251a291d664448585107210645e08425178211bc24a80db0192019c0328d611a76345423d848109ae06f46ae8c9107761d6491c87868eb3039c04380671a76036402c80270e4a40dc39886c5207611343ac82c90bf60a7414a8d3e9783018c237849500ce019402c8bcd177e2f1423d8bcb07762f4c2de902f0e4a1cc4225854b1781222641c8063083e10745e9483980d2018c4448dc91aaa20e45e44dc98ff6307c20c8d698a02150e35285429acb09d47c64889983e10642c285610ff6036c06484d108f614fc27d85570d4a0f9c28a8d01111222546abc5f10d3934062b188828ff7106406d80c900ce018c3fd8c61a5da135a3fdc06318c21fec6e48c3e8ff7318420f87fa98c3018c0348c3b1ad23c5260fcf670b0a48dc60f8d0118c1341607882c30e9e1c9c35b800500dd340696c841901b60324268846f00ce01940318059004a006468084251aca3c047588dc508f6120407882c3037a3de46829235007609ac361809b065a442a680d2d90832036c06484d108de135c323806900ce019402c80250032355c77a8db51d4603c40de82c308f612047ad8d01010e124491a803b1ffa1b0c04d82a5031e3f0473952d988321dda630d2f9183f48dc2c284190eee106406d80c909a201a4033806500c6016461a8c5917d2307c24a81bd18de16f423d848118c22eec81780eb25b148de91b8f669ec701a403192fb1ec548de20c80db0192197c26b4f6780d2018c91b875726023d9c62b53018842108c6355237a60248dc7b3530180d2018c7ec8c6ea5ff07dc80052fb884648de212841f1ef940c616490309ecf01a46114f639fb231bc03480631fb2106c6354dc9884a3ca26b4c42b1e35356e712841f1c45356633383249847308c214842b1ed9308e7b1842d1ecd20e62158d5a8f0f19646b445dd8a121dea2c2c0630bba161497b8bd08b0b4bec3b485dd083201a403185850a8a31622c2c769246e177461085851b921e1c61185c11ab11e1e30d806900ce16e42ec878703be20e26e4c4190ed2036c064806325fe135c6e48c66a5ff10643b4854500c6319c32c8c709847019c0318c229ab3186c3b4806900ce17646ac47838f221a6c7fa869d0cfe1e1c2f88782a5eb16442d9489f8bd617c444f503d810640f26b3c2cf212917762ee876925fe4c046b3923725e9359e2118d66a60310643b48dc8a5ff10643b4842d084a151497ac0db01ae01a42b98f6a9acf036c97a8f808bbb177421292f71acd356634e88ac8bbb036c06b80690ae635622ecc5dd0ce2176297ec0d7019207b297cc06925f14bee3b49236a5f34be421684231e354be678b84251e5d4bb632f826e9d873b0c1508ee68dbb065c36e5191a32237540ca8cbca323065c0c88cae984346442158429184210643b480690a8a3db2975c06900ca35e40b58d2ea5cf117430851918ed2464491bc5330a3e21f28c8c0691842018c62c84190ed21512849c1f325ad30863b48c209b9314042a34c2180c6107420f841b212631ba416c3bb0895209e0da92368dbb026c36e81308ff701a40318c3b083a31123fcc06900c62f4c20e8bc88ed31fe43ca876902de1fec28a85808ed31fe43b480d701921e540f687fb0a2a308441381750a7620b497384f589ba13d2610c0db01ae01942b98d7e90eb005400391908ff3035c06d806500c61fe42b98bea8ff31e543fc815510624bdc97d47f981ae03240f680db00c61fe42b98c0c8ff31da406b80c90f2a07b43fd80250032209c3fc853b10ea051c1b88dc88ed3035c3b480db0ae630828cac06900ca018c5f6841d17c540360348063181e10746024ea58b1616a26e4c06500c64bb20a7c151029e40326c8d19501353086034806318423dc42158c5a9843107c20e8c728ff736443b487fb25ee01a40318c6d083e3daa3fdc769096230846c880d7019201943b892eb06e207b441387fb1afa05544264db7a0ee1adc11b874e9b231da42588777184301a4031844490eb1a3c1b792e28ed34bdc3b447778eee148c29a884c8eef1dc428f877a8ed3308403387771d5e01946e192f925fa21d406c80d7019207b4725816f06e21da419d83ab1e9d1dde61092f900ca3a946df92fd00ca01a46db842301ae03240f68d7f01de05ec41385170eee) (ReplayFast.packedGroup 6 0x47b2925c29b01b200da919c12f24d148860fd85b2914b1564275867b0cee19cc26d8387114a4c2a8e5c51b23652bc68cf8b9c917b04bc8e548b196f6472c5d448a5850e115413988a523ee1164046844711622d5497c83eb10da00da458c459011a111c45e8af107d600dc03380690bbe181c2c788b095e3467c57891ed025e267a578d19f16dd22f645e8037134a04bc1ef84f30a52145c57848a58d52115404684592466111c452803724420fac1d0930d233e2d345ce924b14f94c369868b54a62314ac987c12f09e54c365d4924b150522962238059117a467c42b83dd11494c2e2ac828709d609cc22c808d088e1fd401b83eb2613290c983d19f14714c1633484f0a4670324054803705fe48ca981c12f06494c063008a3ca5fb4be45aa52fb8a564b6696c84f28faf01643eb52f9a33e2d32975d2eb0cc2489c2d952eb8cb60b8480982bca5b7088c2d952d98cd2181a966c1d7120d212e02c884aa57712ec2c352b384020b7414d52458a5214ac28b8af2a47f14a428b8914a47304bc27c52378a4224aa919c2210579285650a919f1431358e6998d5f0af6358a917c4f3242719b41925211858a03e47fe51f785c219028cacf9513e9463e294852b1415462e0ed8586a313124c90946c9858a1b22886c2252219403e0db900ea09706dc82550ed823243b23c1c5e30f05337e07992da998b337c662518181f247da8bdc05f2465442e24f923ea1cb03cc8c750e1887a48a284ec1bd23150e76165839ca107125c8bd505f859e417a2e6c4ab0b9941d60dc92ba9607178c581507185b248ba837c11720dd418e020918884f70b2c13d504981ea41c2820c48f210540be1669048a01b01848174fe18076418a5e0c04117813f660e081609f83071c84e4f9d8bc247aa7b3c2e524213d8e02e90749eb7182c7f04f2385ba3e7277acdc11bf602d2739c04f046538661df84669c1311a423383cb0ab1380e13286609bf7007c0108ddb852a03842334dcb8b821ab26e4c5590cf60e2a6e0c0cd019e0a5401a84669b6712b417080e29b270a5416a826a9ad3163c3034d61895237e26aec31506c51b4e3698003001e460a43ac8750479355633c85da9a7f05bc6b34d3b8cf60d9a69bc30f070d345614f90c699ff129c170860d0c7d1ab643a86ac99c307dc9594cbd9e463cdc2fe8eca99673e444b447618ec249146ed4c9f9d56310264ec7930ef2146c3be4c6b8d0e1a0c5d24c678bde17a42f98b9098af03fc159830298472c1c30e8b0c960b2c147ec4c2187160abc7d74757960a31ac3ab8c6e960b4bec6114afb8bc217bc2f68b0495f32bf457d8af8983f07cc167823897cf03ec8c04bdb85120aea5e9c4e30ab12f2633e90df178b167401b4bbb87160eb226cc20109b122b62cf845b0c21227e0e383aa8c7b07e4128463b8c76038431e47fb85160ad23d7cd41178e098469b478780a202c23c1c6810d311616183866e8a871704966405980ca018c2a180590b0a1e0c97e8bd68f07109403292fd1b011616032854300b216140928419039e1e1c20f84250f0606ac6e0806501b60324034806709ae196464f8d931b9617640cb85c10f5d1e0e20c8bd30f051e1e2c2854300ca018c3c38baf032e073c02c81250832036c06481ab178a2f9c26b806300ca019c5ed80690cb22fb42ec85bd0f5d1e1e031854300ca2f248ca8be68f07019420f84251b81177626f84f08a872eec20c85dd0ff601642c280db0192019c0318c1f0f0605ac3c385430d4a308497e8bff181216f4456889f07ce1342610c16b083201a403385d901b6032403192fd1812196426b478780c64bf4607478380b21e1c2ee85150f05307e2ee84190a8a16140b480590f0f1e1c3b44be389b613c25ddcbc500b2107c97e900c906318bc2ec4761832e064465945dd8b0a17740b580590f0e1d842ee858502d61da43c8476180b2177421184250d3917762c2876100b205b42ee476197c6018c2c281251062302c20c8c1f17a62eec0cb81ab0ec1307e0318c0b178a319a418c0591ec6018c06b80c917c607ac20c80db09a22f245dd818f08de073c418857318d920c62c28041022601642878bcd10621b84362809b01d60eda5f1c58500c605a497e8c0a97a7036c0648bb8979b06f45e5c50f02b11dfe23d8fa923b20fc236ec1bd02ad016697e80588d8f0bb41db40598efe161403480591c461b7470c86c717963904034841901b6032421584d11c792f2e0348bcd1c811b1e03480651af2044c09292eb007a10640148019197a039c5e98bcb0d8e026c237825f1c0641dc35c86db026213bc1f84bcb80d232f4073812525d62f2a5e9c06923211b762c2806900b21dfc36e91910b0a1dfc02c80690dba063c0328d790226049497580671c12410435b86df22f21afc38e82c301e2032400c80b1053a0ecc1774bcd8856120471e46dd80d201946bc8113024a4bac0338e0920821ae436d86c501e200f420c813109de1b7471e8069005200641f8846f0902026c65e46dd80d210ac7204059978a1b7402c877f0b0a01940348db3022605d4077803d08323d9c03786b90db604c4277853e8dbb01642c28069032237ec2c2877f085606440348dfc80b301640d8877f0b0a0194034817501de00f420c80db01921344237806f09021ae464e86c5178101663bf85850832036c06484d109ae)))) (q (q (ReplayFast.packedGroup 6 0x4c8a302c9991bb64d84452860516aa09cc223919f1dea02344c18abb1c12069c07081cf07660e3c7f34605914a26646ed936104e626944d184d904e64d9c2238604934b111c4cc82731bb64d844528a149347275458a9371169118168cf8d690c0a2d1c30d85d8914b26646ed93611dea13641399367088e1aa44528665134a268c0d48559024a136c27b49a5a33e181c30285890b1e186c4d28b909357049426d84f2934b177c3398558914b26645b086a91bb64d841399367088e22944d289eb165e4dc45ca49a584e61364223919f26ce15643398677079626945b68467094e177a452c8a51356467c30286071462186c2c4931ca6e3083c155c09705552d864cc8ddb26c248cc5b04ddb806200cc6ed49ab9356283c9b7c09708ed4d866fd83bf08ce22c47e349998d5226624cec307261526662979361133a262c4ce8999143e2b0c1c583050646083415a936d85d219b60ed83b6864f19b4193535f85fa0ad2953c2e905692b4e2f192a6946f092c2ed499d93322674504c2fd26bd19b633684f6933b14bc9b0899d0cca2824520499d933214bc9b084470cca28dc4ce936d130128de51b8ad326da2ad251bc1db146e04bc0cf808f07120ae41c7936e946f28dc508936d88ee4db4911536f85d20ed2332c52b0d361994278536d841a023c15d533580660f3499a91daa5fb14cc7fa49998a5e4bf44cc5335811a4a5a985c20d06454bf697e82af0b6619dc2ac52fd8ab20f2c23392d989364c9a5f3cbe7057928ce2758558946328cc6b48a3096f3484c27b499984e6111c97e86a913312db65b68d6916d3145c5b44b6d8a2e2d9a4d2c12f25b126665b082730a5e4d842238999233e26942958a0993464c2c5bc49a5a33e48e44d2499996c214bc9b0844713322824295933493332e545b488bd133128261398a0926da4c2c5b6536d825e46f29b5c4b508e54da60ed84b50b0d4d9e1e284a308cd4d9633d8386a67b126c99e5363809611129b0c5591b9213ac1e5828708ce033c06f8fc701563fe29afc22305694d76183935589c219ba297c52f26aa037c4c6535b94ee3e545c6535195a23e24565524b888e492a297c52f07120e2c18a935121b60eac17b8660a6b32b0c9abcfe913154d562978dc8a6a70bf415c535188fa197c15c534f8d2619f29a6c07d04d54d2e9a4808d1f26140c1df8135006d4d2628081a8a68f1a14539534583b64bea9a1c68f06e21a9a9a0c1d70b0d4cfe04683bf006d4cf62538b04a59b4b344b9533b8a664ce629b8918a65b037c1d55327894e1982987c5330a6e2472986cbd304e60f9c5668447233e4bae5b78f891709497e03e826e970737e42ec4b4380b2215a42ac05910a92b365a18b88914b4cb4520452f8a5e2294566930f015e09cc22386070cd6497a5afc12509e5132626480e2959b4bac566402980524c32566cacd1687111c9934acd96862e0c5668b5f015e13e42788125253e47c410681cf057a0ba41db4b5f8a2e2d7a99bc52116714cd628b8b6ca6671aa45d45331841a4cbe17e82bca65b467c51b5323828e06a2990c24b0bb14c5e0198021028d4c3e5b092eb815e4baa986c0db08d94c261e6846ca5d70f5c23680cf2443037c7fcc1ed034d36ee08581a696c309cc2239308934f13745b048b184124882297d30d134e4bac13984470a5e2d645ad8b550c0e0f743318ff915dd14be6dd88a5134e4bac1398447261e22c430386690cd613c429783dd260625fa987c273088e2ea430389a90cd204bc27b4dbb943e111c139930d134e4bac5248a43148e181c33183dd141a14bc6dd53078216135a97dc5630b014bae4d388a504e6111c98492eb25f24bec8cf899ea5f704bc97d8af0a5d722c45aa4a09a33e181c4ce866323a1269e98688a5164609cc50484a7260e4c941ee9321088e4c5c975932316222e2c4d3852909be4c3a994cf8916fd4c962c8931ca60f09cc2239325260e4be48cf899f26522e12992ca43264a2d52995c58b0bc216a2992cb8926522692991d3250c0e137c2c7932313414ca609784df09ed4c9e7c48b7aa64704bc302932318454c966b48b86a64714a42795321948626945aa930b16f54c7e13782af04d94c7634685d4a63704bc09688dca47f14b491f53179ad228f2986d30d14114c567c48b40a6233ef433e530d894e130c582c2fd0cc11d5e5828756a6032e345d28b1317020ff42b18f6aa49728bc7c48a2891632e2426f88b0941322944c6c3bf08d922f626e88bc914b22940468459015e26340d4855909d6282415e81fb00a6492a504c2d50536007c0a3498d815e115422c808d050e474c0d38559023a19ec1c3898d003300640a347e3a3da1f8a4c6c03720e2014c15e48a58ab219cc33b88a5131a28245aa845523ee4acc22c8273088e4be41ee840f0bbe4bae5ac8605169718745a94a0984e6111c5aa86a925d6467c50491b7169528268cf8b38931b2294959855909d619dc33984db08aa11640468447261a28244c691f7262a09cc2eb919f17362e4c30e8604931b4bac1398447233e1aa44c68b9d117a267a4c6c98d26222db2504d2b308aa11641398447262e47dc98383dd081e177c9808a251fba282298cc68314514c5e1398447260e4bae23d847f25d54c369868a42a62b0fac910924a9163269409788b0a6272e9c25d8b0ca61b2dec4d2930b825e) (ReplayFast.packedGroup 6 0x213c2248f8910991f6e3ed87ef89c62f4c2ae84a524651f9e25c84bb14051f6e1ec83e708d6268c1f683e10ad64f149da93c1274a15149c78f770fce1fbc22487daa78b27249e1c8b107154f069e085330a3e289a9e0ca0b0a42281a9dfc5630afd4ef69d88a270a4623da9ddc58f0c3a180a9dcc4a50ae54ede2ed85d504921902476c8ed11d2148c50348ed8a6a147c47653b5945e158c51453b381b20a529d8c5370a4223b29d7ca251f3223d29d6c369070e4eae0e181a4a7530e1c1c4808b271d4e9e0458388a74b031c06881ed1bb94e8e9c789c8a7434e847a5857d1c694e862bc85771c614e667198f490af63d3a9c7c31b063a00da9bdc69b0d0a1a0c52a4369834a0da40d4536b8202135a9adc2d50529268e4d1933589c649945e9855d094a4e442b9523387ce3862584c31b0b2e19f24d1c9a307ce0f845848b1f15ee12d45b284790a3e023c2c381cf034d2c26584923307c20f9c99a86a926b6158c270851f1f422b9a919c3e1161a147c5bd4b0987c20f9c5849233266a1aa49add35b07ce2c7299acb37162611249b54b0987c20f9c5d48b310d522c2499a52338ac63e242c08449156e077c4945053966e2ea422492329347414c1f383e115e2268a9adc4490eaa11cc25a8b1095e314842998af493471a549c789a326f62bc49cc935aa6f7112423b808f0351268e9bd89a31f214e7e29b893ea6f74dec34d5053a0a6255a99ad3350afd4e7629a91ba961312e425a8b08a7371a4412585910bad4e6618a8faf25e94e5e2ed85d7272712ac207539181ba072c7f35329a6522e2a9c0c2570bb14dc60929353839e0692989cadd13da0bb45869313173e17a432b5351871e4b429a5c2ed0ca922966e492b511494cf61528328a66b158c5bd4acd8a2a1a72014c02927022b3298cc49b1c314c36322866080531aa49c080292715049e12d85d8805300a40939381145a111c7c48a26a5d7083c2d6524b8d22167433e4127824e00a4975930d2446083c4f75003809a03fc0584b6189b20e124e4c38b070e0b7c14a402980524e0492549c3a6321a6a014d38127164bac093938126a24e449b889c900522c8c1f483bf08fe0f6c9a5846d094e1e0c99e89c3266a2ab24e4c58d005202342239003233e186c139878316c20fa41df847f07b64d2c2d4922308da17c4106820f01c2037c9c982bb13912d8633d84e5070a11b41c784c316c14c369869352a72325ec223919f04e6400c30d847b27222d829c6d38d07114dc69869370a5d74e0497553958d021a0c5bb539380620c6c5e483850d220eaa9c6c2730c0d4d469c69381088e4d44223858d0c0e09cc7f49391871e0e229c7c1251ab14e369c092eb27170efc235535388fe4d4a975c127088e0f9c9755389a3b24e1e1df938580aa0fca9c1c5f10d314e065e98126a6ff165c10b85b29ab3356434d537d956e025c4e3537b8d022cb29bcc597043616ca9bacfc50bb14cf612285d8a66b17c497c519d921e3e6456550ad91de3e645104ddb862a0e7c1c24b63862a1a3c33e4b6196c20ec2302c3ab0709049e0938605168a111c98a4b3b8a422cea597c2e921592c5626f84dd16c5198e096894288d31d0c39541278d52049c30284691646198c1df846b08da130c2538a1517522c545cf46638a5e2e5a1fcc3f9064514be52189ed26f22ea2093c6a90c0a049c29783bf08da2c8c253846b0986285406f80e1011a111c3318ba50b1e181c139933c8cc714ac223869b0cc61a04342860726ea2a02578cb870de71a0434d452f824e1814014852f08d600d499a454f8a521772093c469165e18142238ddb26f6049c5ce89ef15e2083c13990d9227e2a22093c4df0c8e0ddc9be9003233e2de416681270a9e467424c81b9030e1bcc3a187830c554df6295869b0cc61a14303937514f94dee5c68b8513c24de62959377841e3e426edca391492467c6ed937584e644fa99ed1411fcd11a6302852f267a11a28dec12d23794dce2b18b6ea6e30bf494c536d937627740aa88e6a51f0a541c24b2f965e1814223928ea5f3083c935528f8d522e34919cf8917012cbe9198b2ea1a304ac47c4d698cea19e42ea4b2f8c0a492a4ccc50f191d260e18390d08c0b18144cc8983165e35a495a898a9ad3260c5aa84471306372413992f89967186c3304b2f8d52260c5618605165e260c4cc83dd088e35a465951c38b660fac8e14d6996aa275c5ad8aef03b614cc9478663076e181c14f8f909967260c50f4b2f888e26643028983143e2d544eb8b4d041e49ac801861b165e1aa45ad4b2f8be22bbc263866126da2b0a4c1c6a9133218146b492b507ba260c4bf89a90a522cbc97a820d19654ad651984551b92156433d838705be11fc1f58295034e4ad401392a0a6670c547fac69106cd2f8e10685b293072f8c6b4812f0c0a0f743549245130613ca5f1cbe30d5229225f1d2330c0a35a41ee8a0d0a56376c18a8ff5147a16443488be30cf94c8e2c88a378d2228da6b4c665266619942238d6926454d8609688d2a6471aa45ce52b5814e4c8a8e8c20f244542b60e783b69bf70c048564ddb8a5646526b4d19f04e637225c8c20f229d2db602780b696c30ba43304b2f93422c5634091d09577083c86c4a3187964ad250ad2f5134b176412986609347083497a46058c0a37224c1c4db0ab122966ed8dfb1dea)) (q (ReplayFast.packedGroup 6 0x2c7c56e918f0d522e9a8c7c4490d524ca256ed18f15b913b62b184eca51b04f4198518f963a24a42b18fe6963f0a9c19386a917150a9e1468327231e2b7458f928d05da4c4c9a58a43041e0a9c86c8273227e2a0a9a5c2ed08923e249eb893ea627284c1078f8721b209cc89f8a64963f0c9c1468b1f15b9463e146832715ba0a341938b1f231e4a364e789ed250227728c7d18f1a6d2c7e5b28943163e077c29192518972161a56ecab715962b449408adca46714b4910c12d245d463e1c7921ea1e30dcc3534fe783be13b62918580851b0a3418793a509da04941828327064a23e45148523125513b60d284ed06d124ae9da8a01134623e2276c0dd03863f9a146c9c90716082435484ed16c647a414680cb0606136400f8faf125637041ed934c89db4eb419389c9006a00c427f84eca0a73fac4a54a3f888e467a193ca3f1dea19ec27183269deb15642ae925127710c9e1c58faf1b820c9c7e4925106de47a251fca3f1dea138c9f14ef58aba156422a92510ae538262c68602947f0c3c51f4dc1a46627226b1c4a50ad9132628b8fda898313042644c9f80d243c25c4c20f06452c262f291ea95d704b493a4ae98792105a51fcfaf12570dcc7e448a5834a069c02681468a5324ac574852312250c9e2ad8e091dea3704910421d95d60c9c10e88a524a214a48f4867b14574ee42ae4a2381be1342507d23b021a038418148f38242058a44ac10b03da223e06f84d4864f0c9c34a8b08909b13cc332c12506da0cc2193c84d07ba19945d4884d064e2254515888f193d2256354821d064e2e245078a19147e12e44798a230a5a4efa332cd63109a414c3328895193d414e1938b89145d358e42683dd109a358c46788cb20a5358e193821d1ac62e2450f4d63864e137c5c48a13276a3e825c4c30f1711327e187885320a52e261b991aa909b2134584c66515d70c3c9e2484d909a0fac35487e307ae2bac193821d143e21341f586a90fc60f5c5758327145e153c1938a0c95d7327c8eb49a383be1602426c21d064e213418793ce9257147c29a892a91db04e41188334909b28bc50f84df27aa2832193c321064d1dde00f8031028d198e25c84b515d519569e68051035116de27085630a250c9e3bb821d064e2294354856124a21da4476852923d219ec2ae84a51c3114a63bb821d231e0c546b18b62864f08742db8b89064e1954426852914ee18065a283070cc60c92294c5910a52180422487548c034f845324529966a11249944327971216dc3bb821d064e2c249f3852909be18049f48a808c03268c183860093474a34300ca870c022992294cb1f17162e1c4f08ad1097218749a5432797120c9c1f589a2864f2e242db877707ba0c5442983eb043a14a45a2889927460c9a294c529247e1772294cb5316b22bbc2f493e4864f16cc5b1820d09b60c9c278812d0a52245a5c4c6a90eed16de3bb85b70b2219549f08a82966313cc9b88580909b1ddc346859107d60f743f1884c8cab2c243bb45b78d520874584931316aa2b744f68ba716622e7c5c48a8305da12e434484df0cae19542db8584a7d3463c9f049a391da0f5c4d14b09843a2c22989c3dd26262e9a9f3cb17168a2d4c5ac8601889218029f2d3e513ad47a61c591e9070d4f965a98ac316b218741768652a467007c91953e38cf6358e27589c9003e358a9f0cbe321b12c2618a868f139200d458449a381ae03641d589a291db0f741f587e311d94f7e25284668eef19943bb93df278a0f941e9867b06360c747e384670ab94f7e332877727bd2296452855aa7bf08748c793dda3b6473c2ae5053a78a0c6c18e92968ccb1ddc332905317194c5612285da8ccb4c5433293dca6b707ec9ad53dd843a2d129edc53123794c563bb93150a5617729ecca6d27823e5298ad3d9043a2d542249314a7b3087458b53d783be0eda9eac52909e14f4e5c6854f16254f460968920a79f4f2c4e453cd834a06a407e80b4a797007c01a83f0a793012c13553c3889211ca901c59124054e8e2cb8595274521361eb92e1109a16ca9e0c53712654ad62948a60a31f19e42cb89c893470e1c1c493c70636268a501ca03141614a450e4a03a31e14cc50247778eee087450192510ae60fac22a855d09d6036c06a83d7006e19ec9e1525181a24e42501d2b50ab51f8e044808d018e035492847df88da120a3bbca03024a08743bb93c10fc61f7a501c77707ba4f243eb821d07d60f5c50153c987ae0fac9398c9f227d4f1e01193a89efb3df4726857b1f012c2601884ed16114ece9c78384a48b491457889310a462cfa64fc8b113474ecc9d14777843a0f7429e83eb13460dd49e0802500c6019406480d70eee01640a381ed193e1dc29e0d3a5043a0fac1eb938f274648ce0188d63828e4eb2501d273271e4e8c018859709da19f4349821725e9268e2b5821d07ba14f41f589a3004a032406b8777028e07b40d584811ac6212c02c812d0ee1268e18a885307d623b61eb93a300620f5c10b91c290a700b44e4484d842e4e8a424cb3f0a3e2bb23f7c6850d022a023f3c16106c1087610e830f0fb704f4351cfaf066908761f383e1043a1aa426787ef07da0f644d1856b148e4ed43f3876911da3dec27d850124e64e8c58486a31e4d08763f783ed07c20f641f387db061e04f49398335043a4e8c02c884910a6) (q (ReplayFast.packedGroup 6 0x4b1486a930ca7e301540a353e1a7e22b82635c3ab0386069a5e2cc6b178908c611893e0a833070c8f452ef9d5630049778bc6a82f0ff45c05415853e0ec2a09c62f0c254c9e2c992f50c5e4fbc30992d99e464dd275ed3ef234d3ade88c81ec9cb3022c1c54cd19d6e334472c4e659d8e3bac1508cec9cb74b043304cc5998a3ae466982a51cb5397e2b88e1983960e1a671d1cf0aae4b6470c4cd9877e11ac23684c3264d331e6638ebd19c60a8c7324cc7998e0a7c1528cd8998f331c1508e5ea8233dd42ad540f872227d2a06c2d5052d502e2b9855aa8130b5416d8612a80f164c32d91db23914ffe9ff91a69447032c511540596b617745c6540383f60a62a00c30f06614ffe2c991db27dd4f4e5e78770951f14ac5474d11a7a62d6a5e7d3f91a662f3c0b78d10a7fb044c0ac53fb8b26184c30b863125794fe66058be902ea35f2605c16902d6302a7acc4911eb10f2e1e58464a2ef0d9c8bb836294bf14cc52f506785ce19121cec115228a419c1ce53f7895210429face4d18de3c046e2875d1d614f169e289eea7e7143c41353f195560e4454453ef8b26472430b81fb27613bfe7258f4f075e3bfa6adcd5b18014bde97b8036a7db3f1c01b84d101b24c328b1d163258e19829f5d3df0ab94c062b59300a7d304d49d653e78c5e4722530cda318823bac746875d1c4d297e52f852b14c14f867d2937127c14f96348934b0cf94f8e27c8b5aa7c304cc19851899e623cbc7638f171e420eec2dc85fd23112a0e1c8827515054f6614c93b123912a3e2998a8ea7ab0d9c9e7c1210cf94f165d4827515554f0620e842b18754ef62d98679065d4ec630b863305254e8e2d986790b2a165c19a9391826600da9b8c311062600da989c3d926254d763f7869aa6970c5c9a550e380a2438a9a5c319006d4cde24f84d0a62b15742b54d0580be3412989c13d262522c645893150cc14cd6784857d1c414c568a5829aa6274a6c19a8311006d340617088b1053522666808898961716f4757484990922c2a987c4351e2d4be67c98037026a140a95aca99209a287a946c0af090549be95a8a6aa4d73c2c77583af1c4d49261c889008a5348fc29451d1928646562b1893e8da701843694b35962212d459a4ef58d1e3bd2825c11b023a19f277ac31906c53bb62c992da9b832b3c560854f155d36660fb904a978b1a045bb4b578b260a2c3098b571b920e2417381cb22812d5e5ab828b015e2e8611182ba96af0a2c2c986170c26129c95e4b0b96162b02424c8490a36212429889049573013c05a490389521112424cab90a4e240a28cc8490a5a1462598cb5712b214745be4b0b9592147448645199242146449e4a679c563bb41d78f0e94830a5417082d50cc128b606680cb075528661de841293e309bc024826893ab17945d049a789be269a4d9c52f065d26ae34d88e18d062dfa45dc01b028e49ca45cc5e10c3a49aa289c521043b14dc49b41e18a26078410e878b96de3e644a546658a564cda289c1e126250a362b18d9883c3078418e831b0cf60a3428988e10cca1454281813b11724c3c29b83d10f161e349c748b9917622e44aa80370a6a0f44585466583c2144c33289ab062a0c14191820f136526ae3328513051a21344f546658a260784187828d0cca2902470c51303c20c541878dc111c214ac50c8a6715762752470c1e1062a370428989aa8ccb0c547ca89f08a2728b4289858d03c20c5497588e10cc928b628981e1062a0c3c9d8919493db193c7fe49d1816a069a289c28d0a2616340f0831513a226e44ed868b1dea4d744ef49d1a3a2144e6e081e1062a0c3c146851313fe28b45e98561277a268c47b49b58cee13949cb492b8b362f123edc59d262907860f087db125614845bd48e18a6e148447041e18fb624ac29b852103c2474447049b39f2a26d2495c1e10fb64ddc8d989dc8ccb46cc7ca89b283c31f6c0f08665276107860f086650a9224aa437c5210a5627420f0c1e1266a1f6c429d1b716c9213610783f88fb70a349a583868a270a344f98a270ac6138428988f68ccb1f6c0f0452f842a089401b42eb8d22092c2cd84090bb507866e0828d03c20bac29586650a5e17744f091d1145d1996175886f0a561a742f1866510a6137c426485392862e1c0ef869110a51996568890f0cca49224d5cf95150521be2958f950bba29da435c3ab05ce0b8c2ec42eb93ae0bac50f820f27823e42429c3b3071e4a32175cfaf27464f620f0cdc11f5e078429582eb10a627b49d193771485214e6e081e10a560e2c139919f088e15742ad84db0ac22cc2175c38710a647a49c881c30ab226ac0d241e1871609cc1c3838f1f5e2b0c43789d710d62d549b88a6d2746287c1078f8725f2467c1d983b10bc607840e882eb24de38229b8cb55071609cc429833923d24e4451f855aa6270a3410e8b9c9b830a3498993711b8229245c68ddf12b937066e08ef58cf63bd26e0d3711b814e8e1b68fc8a6e30a349a58d36a69b0834911534b871e4ca64ae8feb15c14c4e1468b5a94df3e548d98a6ea4d749ac329829f1c114a361b68b60a31f09cc848c61b0c0536669a985809abb0c042668660974f0dbc9464b61862a2d846ae4b1f85da366256ec30721210c9e224919e854f0c744e4428d864e087414682a7170a2c9c5cb928116dd0a9e1468327054e) (ReplayFast.packedGroup 6 0x19f2993c13d1fe50f3633b85590aba0f349ef4ba7861a2e9a980c5990bad4bde2318556a3cb3e2c13451858b1a46142d550ab80ae4cfa397c47d23c909fe03293a884fb17042dd8f1a813b03e4855400b8bfa0b1c249847100160a840048007089a09f43898736801711c415085fd058e03e4249800b013a1b0c385872f04fe060c227508780b6421a88ac03d022a06440778189222a01c2970c1bd0a0e4ff2857c10700c6072c85752d3891e0eec1ff52ad8862449a8fbc115035e0622887c297052608243084d89836a05626bfc1bd221d230e30691f69133164c309488382de3622436ce8d06763c2a42bc0f100e5006600c87f5a36e220a02cc5992351006644187f50f2a006402c88cb10ae14ec96e886c90bf05ac0ba8d7e8ed30c541b340198032220c06b80c900ca018c3ca852303da2f3a00cc0db01ae15cc441801900b2215c95692d311961da43548899118646d41ed84470eaa217a969d1b311054ab629187948033009400c527f82de392a689cda51a26310a82bc49703e6415a82ec60d08cd1be60c1905c83c703bc0f186f900e1477633c867106cd1abe3578072a313143c80851859c12083413982b4a3071a44a11867906d54606170820725a5337e2448cdea2d30b1c8c04f598ac23d62831c0e920c5459608c8fd89fa70f247e94db780be36da0a7c05d029d458e0db9168a0430174810508d8366461282bc5c1211a150a808c16f19be107c7e5875f002600148c148278106209a7ded33d076d3bae17e821f04e13b1e11192f49a03011c03e4cd9a6fe4a5a635c10b20a10ed617683b496870c249384a8f89be297e09584f294070b6c91648bb8b2249fa42ac319062e1a44970929690973534620816b1b45177e06e80df0c8114f63098f230bbd0e761ce82270b6619e447693a516864e8a1cec53d073a1dc60578223265d0e7629e83e70a7a0fac2a3839d004a018c03280c901ae051c0f6884b10aa016429593d2873b14f41f5937f07ae22ec1ce86770b221dc4519855d23ba11542b981c5034d1dc62098547248a297c980439da6fe14f41f5877107ae22ec1ce84eb0aba117414c853d26fe0fac1eb88bb09d6157422a845d08f647745198111031e2a3ca128fc514052a3e2d9811127ee280c2b98ff101ba05743228d010cc1280e2a38375074a49147928df11d8e33b478b8f0b0912020c0db9145059603b403090108a333e047b5842518d90e762d9820d0ee214643b8937f073a0a642d9853d07d60f5c45d81110a8e063c50185b50ad650941ba83a51be23b1c7968f0b228a1bbc38190311d1a094c12b8cd91dd63104790805b01e231aa501d37f0a7a0fac1eb88bb1406048408c811f269e05741b44a038a7a0f5c209856b0ee24dfc1ce82990b660fac45d81110056151c237818f14064d2c54786731f7a415c8b180dd06d1458e9d59140a0af0d9412a836a951f048c0928a5f27c5280e1ba8a031b463cb42878f1694074dfc14c864706ea0e946f88ec71b463c2c16591450dde1b8c956833b1d1a094c1288cd922c60b948c4439d8b664dfc29e87710bf64c9c9f7847b0fae0a4c922853d26fe0fac1eb88bb0a8e063c50181210232047c33e934f06a20d7419c8df11d8e3c2c6a681b70739280e9bf853d0a8e0f5c1f588bb23ba00ac501934b151e3ef40d44a8f8cfa048c33f81250d364f8a501c375074a09446f88ec71e16368c3878e8c8a33280c28c904d151d340612f93fe917722ec01b4c6b8922403a427c6730cea048a3ebc2f90c6619823b8c53d26fe07841f583d711621dc422e855b0aba13ac97b477183c214f41eb83eb07ce31ac3eb884b10aa01643b8812d20ae213a635c5471162164c1bb937f031e4ea49c7803707164eb41478119209649142b58d010d224f9c8ee8c6a9a03104c34983390696368c6f88f171e5a483c28786ef0dc64ae2458c08b01a2034c8a093c68a7b4dfc29e822305fa282497a85b3057a022c33c86710b2a164c02880a522ca4fb401293e91a0222c2a13c591284b1a441259396a84303ec05a46c981d61b22a06c5b30b2a0fc292bc0e724ad14f69bf853d274a2d0c1f683d925f214f41f68501279914ce29994078a6e1dca9ffc36104a616cc986c6790ce20d92937c2430415445637686b89a2303442b94bc58b9e19f252fcbc50d3514f693793ff14be338c29e8d11019e4b0433090e321aa069a688ca5f19c614f493793ff2486069c8b6930c8a7b49bc18094072486503429e4ce3a5ea164412594230452445229ecce3045216c4130825304be0fc48ed83bd0a7a49146884ebd83960ea2688cf2f1e2e3b1c6768c411e423a3424784250b7a039c16486ac99c716cc33c867122ca01540d44a5f9f66473c9378a5f284216c410b91db063e3af433e867f248a4c546718d10a84316cc33c867122ca012c1ba827094bf3ecc93783012486508410682290b62085c130825304be297c1f891db063e0ef486f86930b6a176432e853d19da3cbc7908f1718823c940769256a8430be497a85b30cf219c42cb916504a2012ca1054238d22176a52fca0321b2297a688c69b1a2150861ba826ca4df07842c985b30452085c93783d9274a2d0c9f4d38f27d149be0f085930b6608a47d993f12799297e52f926ea6270fb498953e9a7d200daa0fc11d0351507631786350535506e066916ca61b))))) (q (q (q (ReplayFast.packedGroup 6 0x234044807f01163afc6f48cdb1dba3b7c77082c5036e03ac030848f083a193c238873a9123521c3e78847904a09d4460473787ba1f8a048c81704ea2242005c08d01aa034c31f80c7011201fc045826f0e6e135445a8d33108e50840058091176201842de848f1bce333c75a8ead01d60a840dc89ec9763022403f8ea71bfe340c7b98f6900be03ac15081b9092227b2005c08b108e023469980890b7616e40058de4908f211c2dd85b91cf52e860458c2904ae2eda423cedd0b7a39f2410c023119e034c063808901161aa45d083029017181499180228c0b008c3028bbd119d181601180c701a6208440583030c0a2ec435488469043008c044808b17411816044808b1742098413280d3018e0c0c2d986790c0a1aa406980d1074600b4128880710822084457839128b9181606980d1011618125dac5bd1d8633a25d9d1911a5d202e4058bb181a603441d54baf97662ebc5d8829f17692ebe15082a31829211e420880701a6022c01688af04a22ebc42383910b7a3072405c80b00452ef6a4380d501a652649924847811630ac6248bf69017233c423880b17792ede044808b1989202ea43808901161aa415c880b118e1f3c460839105da2eda5ded3a710492ede13a8eb8975f0e2441045198112022c93c40919d0616f477b40238122146401188ce950719d46aa48018112068c40087ad194a2062011c6a90045221e3a587088047008c34688868047221c54187370116022413b825b04ae0ae400d80d301a20eac011802f2752035404685730ab64e94431c825113a218c3e78ca30f752a0e353825d04ee221a28cc8cf0d521a3c28c8887916a231c2f088a88e6f0234044848308861f8a28cc24b04ed112e17e82b684f3034c068818b0751024604888b51152178446786a9118d062e18a8e588127023404586168123034c068808b0122024c33a86911775024e04880d301a2022c0c5827704f2175433c809284f3062c06a80d3011a022c89c427781aa034c8be418b8d52233a049c24b1775024662a8061011a022403f808b119e42949268093029e35b413b8bd5175e2f745f58be50a9612541dd8091208211445f785fb29350246165854b06f61cdc39a87390e261bc436c907503160244008827a84ef4294541924d012616d4044802b011609dc5de8bf9185a0dec16582790e4a40fc3769205241e30640c7819520f62f4213cc08d18c60eec2478bf901122ef403080d1018e00bc00d84050802142420c851907e60fd4237850117a201040f6903d181909de2878886812716d4046808900fe022c5db8c4b17ea30a40a78be10126313a0a7c0d51a21024e0da81170776123c287854b213a403491e87250e521bb43988fcb20ea0624225815904ee09e40498095029d2a0e06a802f01a6008c04680890036022c354913722724ea42ec944b04a60ae45418c2918a630c432587c89507309c412884715061f3a613c08b184d512e06980c70112022c13882bb0605429634683711849317e3488c258496176c33c83629827022c8eb48b7a01a429483a47c98f9222dc13a881e97672ecc60982a5184931261bd8c4898ab233c5fb808b1856023462a80d501a6034435491390ae6156c62f8615289617f4448549b81aa034ca4cc6a90c81525e12582fd292b09aca49d2cb05795246274855ca91f0ac41c5548d87b62bc2a45c28b29130c741c5548781160234895548585161fec15d948381fe02caa40c21f056951fe2539108847b07cc11e466b8cd60c8aa3ec4690805429e85392d2a8f707cc161823a815302a415e5479890235ba6c8c0ed25a611c46c8547783f642aaa3ac0290aad26264c4812d12cd28ee513812d127925464a8812d147551ce07f81aaa8e31a441b5546f8b32184aa36c273254d51ae05282bc8b0b16342c2546987220ec28c2c2e92309519e8258036a8cb0d8c1b381c727aa0582a2fc2870715444e00f9112940712b45014ea188322bc2740c45d0ab533361ba826880173a847538e8100163332a10c2cd05920b047415413806a00b4013801f276541e683c9076808b0114a1051df809e477a6e8c599282532aea2f8dd11955518e1b6915ca8c318bc8c3545f832e32aaa2ecf050b7a3a125bacb7512a214745a8545b859e08fa847c5bd059e423aa2cc60d0529372e24b8dcaa5e3039c0394ea985c20a6a74fc49d082934ce6998e9f0b723aa2699c5bd0b763d82697cd2f190d34966468d25032634ca697cd2f03263482655ccb9032232aa6e8c1951ba1305e173864097b34bc40bd816f1b45220e5ec817b11052f6660b817117b1515e01d8098a8ab0b8c1355453822e0562a28d04b0281513e08b8188a89b081c149544b98b6152c62a54498a92129495e41e3836205bc0f1544787860fcaa22c6410bad41e683c82eea8870fcc0198140a88316f4356543f8862448aa1ec03b00e150e600e9438a87707240b2470d83ea0a7c386543980660fcaa1bc03500660c7c86f543582d2320a4bac8d703be25d29d0c10321154e669d09398a8670da40e081a4a863011c0a3542f820607b2a16c16502c6032c00e807ca857128c1e28416a853466c20093ff801e4fde00a9000a7db4fb448781d712f54fb60ef81db11b911a623486268c5b126431653e7a596099a9f1c45d0ab94f4e02b8232a77b0dcc11393bca78f19e42d9533d861e) (ReplayFast.packedGroup 6 0x1efc224818303ae375a3c9cc130ada023404487930f76025c3e8876d103a11240eb8cbe8fa315b4044818304ea32840eb878c8f77204413a885c8f27304c045878910221dd40c181d71b9d1e2604680890116025c66b8ca70892060c40e47799826022404587810f56216c3e180970122075c65b47738fd21e6c3ee87f108921de2299c6890ada002c34a80890056006c29987670f36050429b86f30ee61fac1f383dd0a8d1dce344800b0be21f641ed87e124c649a2299c08d011214cc24147618a821bca299c00b098e14cc25887610ee64d043d147618016131c29984b10ada1a542f585f10ec21eb49a087848ec30224015801b07ce050c2a386f311761ec2379c7611a491a2634483210ada002c015801b0f264994379818f02821de43dd878907ce0f6c3c285f10ee51eee379812900161a243c9801b00560c840c781410ada1de46ac92650016523429b87898016022c3c0877508921e34a4387888ef302340448d310ef2375c0cb8cb08de715b400586f31bba1d8c29387a88de715b400580890fa21eec0d18f910de6083497a87b08fa31a242b680890fa2068c3ddc1250f751f46005808901161eb49bb8f910f32112e106844a8f270c8400d802b028e15b404481a324c60c94184830716f2204c0c587fc8f131e146e885e30f111df600588b50bc622a23bcc08d011234c469146898ada002c34487790642006c01581470112068c9318d588ef3002c3bc85f30d121e4c9d29265290e1f446ac87d302521e343b983dd0efa1dd494390b28fa7521c3d187b307ba1e942248f890f511f463d587810f9f04a46ac47938d12002c3bc85ed0ada1e146ac8089024a04a40d187ac8d13002c34a87930d1232723c9c00b0ef217cc2f687930f0a149c439479387c2501a3bcc00b0f1e1e4c2b687bb011204940d187788f77356400547b780161fcc2f685f30fd60f743ec479d8016224c2f6888a8f27149c43d47798f1e04a43da4279803600b413c476f801620dc2f6883e8d5f002c40c85ed103d1a26293853110c9153693280890056006c28cc1a70285002e00588ce84f30bf4119427781aa0344046940a8017002c06a802f082e002c06a802f081e01fc13b8279011a022406a80d10056058406381ed0a76145434680d30036022c0d3814306e615cc354855b226e44e47f98331066e146433c85d704a652043e7854d0ec61ea4942879c8a9b211c6544519a512474443887a9151e219213cc68d21e109de03f868d0056006c13c92650a761a9c13b83db274a050428183e10cee175c12c8089011600b415c93d310c509e603f851901a2031c0f6801b0056051c04481a324c609e42a683090f36076c654837d1a2d15363e9881510264b743b645198faa20cc410876e84f3034406381ed0112006c01581470346498c19287e523da1f8213bc0d501a6023404586a9227101fe017801b1161008e1b6830d2355002e03f800b119e0c341b680d501a60344063868f04f240b41b2400b80fe304c412807f0046002c03582770ef2210213bc02301a600b4128807f18264934005806b01a20e8c3dd8779100e0c2c1c886af0a9a1e4c34485190b7a09dc6d5468980fe03440638089065a07b40d18dd30f6d1536403868901a6034403f8c130746008c0168251249a002c035808d04da367c11388a30b16153444b866f09b615723bcc0d3005a094406387788f77034c03f8023005a0944005806b018e22bc3bcc37304da09bc10f86a90605008e03f8c13001601ac2da88cf06e6008c12586a9226e512c10f88c1104a034c06883ab24b21de413a87ce8ef302240458cd30076039c046808b1d9e464c766407f801601fc467473ba2721852302ce2102de366a1c0c16b1a8909de0aa887e80ff09dc1c093a501a2034c06381e50756006c015814101a2059c03f879702d605d46b5407f811a022403f860518ee348c68f8d211a2e039c01d82cb0366109424790868d5f37dc2de8de2870309dc03580d501a60234045868f06e21aa413c818b184a44e4a258615118e22d42f087f7104a2304454830904460e043e74277a74a09da2b6c0d1018e07b213bc0d1018e079400d802b0282035406980d1018e1abc931902d24ca02243bc853b04ee1cec3b1856d0ee51cee046816b02ea217c6bd8d790a961cea3bcc06b0f2e05e49fc46af803600ac0a086af0f2e1eec0688089005634940b9817b1a0e34ac1b881668d5f006c0158141011a02243578bb31a6210943e887730a761df48f687788fa30344044802b101605843f28eab1a0e0dc40aa87d09017109440588290a7620cc410d2dd105d202e0698089005a075463c8d2b01ce00ec1b891930b6a16f41288d268d5f006c01581410f361abc3cf818b24ea1e72357c37701a60344015880b02ce0e8c357480b81160dc413c8d3d06f6351239dc42510a11abe302837b0d5d18160458ca91a52181468546af8112374c6968d0f0c0b05bc3b1456d884a2eca28cc05b011a022403f808b1cf2378c6658e971b1a3a5472b81f501ce00ec08b842507761aba13bc0d501a249942b640238d1a1aa413b400b9042202c302802301aa0344467868f06e21aa43538573031622d4a438519011a1cdc3e780d5018e135406980d10752002c31f8089011622445d0873b0b720b4c6158edb1d76335476c82570c9203b48fc8e5c8e77)) (q (ReplayFast.packedGroup 6 0x4b5a409c813102f324c0e8880a9027040c3f98489100a10041ff85bd0a12141463e8c75191e0b940e084ad20592016005810300c61cac8028805095a20462bb8c8e90173204403c265190520162bb8c8f038a038c15f82e105ca31fc63e81f70b7a08ea3fec1d119211fce20f841b175a3ee464647f1853e0bc23f6c34d19051cce1dd90410e6640dc8fd84250fd73eac5d647e995d2321a3f2c34719051f867e28c868fbb017c36c90010e72005422847d5810a4bfa3e9c5c1092e40dc38184010fa300542a147c988f64c623e3cfbf0f8b002c64847bd891e12246448c8b011a42ba312c0b90b7640c438487210c4a17f43de8c888c4b192c2dd82c30c491f0e19c83aa8f83192c2dd83830f7f020c63b43838586017c80086d71ffa07c40fb8743053a31fc3138fdf0bf60e0c4e447738b761ecc3b947bd835a030404e84b10f6e486c63c87bb835e31da3dbc4a300d2192c2dd82c3241631fc81887090e42189c2fd847b26cd1cfe1318c82813b030464581d1190e027439f47b5836e31da39fc3c50946192c592846d08de17ec25f912f0e861cfa04ecc8b03a2321c1e280690b7603040d6800b058631dc0da81b918ea323c2aa942b02c2059400e833927ca08fc2cc8709079a1d04237809c8f67000c00691668f63021c24386ce8e9b071425485728acf31d490e909483a31d348b485b9083a0b1c326848903a2159c20041d18c9a0b1c2dc841d0912074420185678e561d0c31541d18c9a0b1c2dc848903a21d4431541d1802a0024007864d058e03e43a682f1053a16e420e848900c21aec381874900e608ec2fc8bad18fa095c63d829f18fe13642fd90830e421b640e885670a4216023a6c5b9058e193424487150e9a18aa3d5cc81058e03e420f8dcb18fa1eac3d6c25519051eae6408c910b72107c32680f918f600fc03990e50d7e1bf48db85f88f53122424b8c8b19263efc95584cb22fd1e9e0d681648f4b150c64347a3801619243258c8b19020b6462e47a18566438a3cfc32f1fe6014c0a1479d85fa52023cdccab1a391e6656c8aa907222a023c9ca7d15aa0e44553478f938e26ec1c889be8f1b23f4924890e8f1318f413847859c4e30040b98d748efb05cc0bc817b1a111de63bc82a3053e326a3bccc970542361a3bac7651265052602a81488ee70b44367427984f20aea366c6cd097d1dbe31793008ed7004c1ff476791ae261409689628ecb4c6c86889688ec719e43058bba8ec3041c68046af94da2a641c88ac28d132a845398391159515360828533809601f228cc01f006a0fd20cec13d24e50246125826e8017002c044856d0d1202443579487033a14cc28c87e90fe61fc42a685e703461fb43cd859119524b6c13a87bc8a33067435780910ada002c28c854d0ec2224c2f392f511191466357822d0a660ddca4380910ada14640054533833a15b42998c13102e37743cf877d101914ce0ce86890ada002c3f4854d034a1d9a0cec56d0056006c2a4819d0ec637740a0419d833a1abc048800b1826207c2f388bb103506762a4819d0a661d8e2b6808903461abca4380910d121edc3b945338ada06741bb86af290e0244005822d0a331dac2f388bb0112068c3d888ab1a361f120cec0910ada02240ce8519034e1ed228cc19d0d5e1a242b6800b011200ac00d85f30a6614623b0c2270d5d14ce29983e10fb114ce09e83e10f45067609283770d5e00ac00d818f030605040a1822d07ce06742998775012e1d92299c3e70a92521c3c28533045a1f02357c09100161de460986af0ec21e743b185ed0f1e4e943da81830ede049441f878583aa06623b7c0910ec21e743bc8c130d5e002c3b185ed274a1ed40c1878f0ada1dbc0ea925307660db41c888048ec7002c93d87848ec302442b6800b011249942a681a30ec61e242f687ad0ec21e123c4c0890a9a068c3c787610f691de6048868900161fcc2f687ea8ed702240d187b50f9232a23b1c00b10d217b443340918ada37742b68689001602443b187678f3649943f087610ecd1d8e2b680910a9a002c60987630ef21dac3c0c36d1fe51d862a692650d2a02243b0477d801615b4609854d0ed64994409876d025607541b68d2a8ed71534932869501121dac40987610ed91dae2a680d301a20e8c92392650d2a02241c887fd0ed61d8629887608ef3024493287a70016472c3d447638f4232a4609880d0ec6521c116883d04ea1f023b1cc13101a022c3c987d10f82374413a883c8a6720f441a882b0f122032048c5330ec61de43be80910f26304c3e0883d106a20ac41b925d101902462b685330ec61de43be8c13011a1e4c3cc8091139e1f1c3e187650fa61efa048c78101221f523c0c08b10b620443ba87bb030607546e740918112025c04887a50f1a20740ea818319410246044808b0f0202440ea8cb68f4b025c046808924ba11243b681d5197d1e663d5879f0f5a1e943d9925d0f311f56046888b10321e1445087d3830607542248dd68f1309d43c447d1801620dc2f1883a8f27022404592548efb022c6e8877c8ef31d8c29986890ada002c015801b011605043f587730bc637443f647638a661a242b6802b0036521c3b181410ee51d8ea4385330ada02340458c13045a1de43c987630f3e1e943d9879904ea112470981df0f411e4e609856d011a1e4c4e787c70eca) (q (ReplayFast.packedGroup 6 0x1c561cb816f18ea320c1a6825518f600fc63b808304b232040e38c85058a0724647887f192603bc0d680df019615ec64587151a2a412463f86471f163e6c26b85b5190e106424a86b08e2b016c0d687190e2a1aec91a807319121ede20c847b14450e5e54783970ad303d4078839b98f2003c5d6439797ca06b406e8c8304ba09545d68c9118f6016c5ee89990d7e323c38e8569190a0b1491a8c89072e31d40e08c79075e3454863898518fe0a74649820128b10e5e641825d0ad232141628bad17ba1afc38e8c911332323c35d805b176e095463d8be50dd61b7c3db839b192631e41cb920905de2f3414f8c871f3631fa2b4cbe50dbe2edc0d681c7179631d49048c870f6e056464988131ecd0e5e0d681c103862ef463a8c77241232141cb839102b2020c0c6856920752f2e0d681c7039631d49048bcb191d2f9635b8bdd15412616163898497bb324454780df01e201dc216842510752f566fc8c86976f1eb45db4bd180de01d40798425191615bc6434bb798f62edc5474bbd838231d480b8c76976f22bc5d6803f067203c4641834d18ea437463b4bb38386071c63c871f18e92ec63f28c84954f122c84349998392072c0e28c75073631e244bcc8d243a05ec0e08c7890ff225c43f8c90912f12645d08c8f0392487243fc1ad01be032c43f8c7d05a216ec44b8c75243a05bc63c81c5038631dc9048c8f190a020c19d823f20461c1438480f31f961c846458d7f0c56321c32390c2912f0b440d681c118f203bc553877290ff016c03581ad0f6e21fc44b8c75190a070463b8c79010603bc3a78c830e2a26625d0c497091a124c6438c8b19122de621b8fc4954f1064212842b190e448c64548c18a1e100a3dbc8c1038631e43db816f154322bc5d648c1915e1efc5d68c8505a606b4460816f190631e412c8255038a32046488c7b191e03c4325803f09324adc8438743084a10ac3158c871916271e2da856e91832eb464282d3138e31e40e28c77191e1264550803f18f6094c46080f119012a860e28c8f09320b4c02e81ad203603c4547c9bb1901271e1cd8c908f6f22bc0e58c8f093231dc04180df175a03bc43f87b6873726ec1cd471fa16a31da1cdc9c719262eb40778c85035a037464089ed067240ac38f871d0736431c1bb829d1e4631fc1bd8c7693db2eb464283af058a03bc3d68c7b007e41e414e829f18fe08047cd8f8b052a321c2da860d232632224e3cbad01de32144dd8c810c96412438c87ad0d7641dc63d49bb84b2320a4ccc25919020ebc4c2c64b05e5230604181ad118241ca44bc0df0386071c0e58c7918ea31dc64780ef02de020c3dbd3f30f6e321a43fc0df0196035c5d680bb059a0b4c1638c7f190a320495081c7039631e463a9209191e05bc1298c7b007e01bc35b86df0ebe2f34283883b9122321a3dbc8270a0e2242312c0690016038c90582bf05c60b6463f8c7d190202140fb8897047603c496b87090c4a1c84215912f191617f43db8c889027080463f81f918f600b4013883b0ba202fc4098c869077080463f81f918f600d40168027118e321c2878c8f095a3efc0e5887f218220ec08749638ba2231e2558416918300fc42d4875884a16f443a48b5821242e2458c25b0ffa3202457c25d1905003e7dc8c8d00963244081807d1f5610d4645800f190d22ae34a85449143106420a4897801616f42dd8c8721e6324a3ddc2dd18fe021416b8c8105ca324c02e82bf01f21234326926c8dcb0dec0c6424184821b9495c42f198ea0d6464240bf810a174464380611922039406780cb019a031c05f8bad020e040c4208c8b18f23204244864f05820a7c3dd8ffc817f17446438c910b6a0394067803f084a01cc8c986b70d7e322438580bf0e3a3204160829f23fa0bc42fd864f077e322c2e7c47b08cd02fe0868c8b017e12242468c870ba2324a05fc10918f2043464580e501961b7c391803f0b6a021444b8c8721ca1d6c00988a1017e0b2c1668c85192617242e788ab18ea05bc2878157191e0ce488348ab86b2059c451c11f279d228602d87bb0e9d225e0848c79021a322c067857d112337e4646488da00e01ca43fc10d191622340728105175a0434645810918f221fc63e8085019e033444b8c871122094480e82cb190a0d4c1ad8ae8912f042463c8105175a043464580e5019e032c808850f112715cc6474891806a033c20b488d890e1224445cc892856321a43fc08502de06c41649161203a359c19c848b091a32146479107192521ee0b7881690e7143c40b48718e461f947cd8f8b190e16d42018869884a3242433c41901ca322c90d8107086e31e45d68c8d10cb05ec03b4863891a322a42fc1cb10bb183488e485b9906095463d48518bf60a6a423c73f18f52106031810501c520fe04282cb207520f616182c91902428c63f483b894215ca41bd21b0e9b12242458c870e9a323a41ad0df240d20ce641834d18e920be3548544905710746484829880220862de8c90903b06e463b481b8206486c5d687f3007e201240cc03f2325205e0b38c7490273efc4cc47bd892a1ef46474811802208e2402c0f300e5003e005810300c6204c00780150776322440b8805094e20642de8c7d05ca038c0e288109033040c3f980630912100c284850518ea323c0e0902d14063efc63b82e5190232140db8c7d01f2) (ReplayFast.packedGroup 6 0x32442da86f5190e030c05d86e91f961cb435e887f083a2304449487f9916486c0838c79175a05bc212807690330b244dd8c81058a2ec2093cc8704a2094c2da812718f62eb440c8c908deb0b2431f835f192518fe019896286bf0d7c16440bf859202fc649835f858e2a3a1acd0751911056e1af815a817f0b2415f8111006202fc25084ab095a129c6458c87191e322431f8251067220ac1ac8c750a1e35fc1afcfcd25a50d6601882c9057e18fc128812106be0d64642918110fd18fe05f84ab190e129c64483bb095a323c2508c8b018604442da8c91083a100439286ed0c7e0ddc83a8c768c7f02fc2da84a7191212b464784ab190e0b2415f8111006208dc14d8c7f059632141d68fc10672427463a40bf85920afc012802b006208dc07186f5053631fc1608c810c7e02fc42d463f860218fa37ac02b057e00941648033003a4e3c37a8645105317245e246f580660ddc16482bf022208dc09084eb18ea11b463b8c890c8a16d42e88c87116e15d62ba8c8e85930afc012802b006208dc63e82d105860b246498c8118fe20a407186f5052a409490046f598fa0b2463f82cf190a20a41688c93046e1bd4647885f90be13ac2ba46f598fa0b2463f82d11926183464485fb059e32145de8c7706ee0b0c640823700560afc4148841175a00948388c7901860444019854b20ea1bbc37a86bb0e72114400483bb190e37e49c98c8d08320e5a5decc7d046e0b3c64282c9237e31fa414cc7d059e321415f823707520b4464984a7191212ac64383bb095a323c012883d1916030c088837718ee41d43779037105620a241ec2d1192608dc250883c976708dc90e90351905225e11b8160804f00c411b88170b6a009c1228c7c804f225c1cd81f1005a009c11b82d1176602140438c7f19120b540fd84a318f621040718bad021231e411d816f202a1adc83b4bb385a212341cd81f12001225e0168027037a06c40dd8c8f18f23214254907084830b4428785c10481224624684970926322c6438c89011a317243fc2cb18fd1d7e24682d320751c5616d9050872f03bc0bd8070868b021414f8ffc846f0d145d6823708321c541cb8c86868b08dc1a28c8b0e2a321c06f8429112108de1a28c8b073608dc2458c8f10fe1d7c5d6487f868a322c11b848719121c54643887f191a10ec7e2487f868a322c11b848b191e07142be8c78846f0d14645889718f208dc64281cb100d0e5e06f80cb176508de1a28c8b073608dc44b8c79072e21fc63a4bb3881e008403e4397872e31f41a28c8b07361efc0d682cf216d2de60b88c8c912f0d14645839b046e0e5c63e81ad001e070c5d68c77190a020c16786ce873703cc07b839a846f16d438a8c87068a322c11b8bad001e31e444b843b133315f464648978e2a321c06f8414846f16d438a8c8701be08dc44b8414846f0e5c63e82cf046e32145f58bb71765225e5de8c8d112e32445bc800313312ef638a8433190d1c561a28c8b0e2a31d40e08c7910ff0724403c57b191d1c561a28c8b09120e5c63e805f035a21fc6468bbd18f203dc403850f191e072c6428c7724120b3c19d808320764084381816f175a11041cb8c7d0196012438a4807868a322c5de8c7901ee12241cb8c7d00be06b463b80831796201c81d90371056100a403c39718fa0b0c640834519162ef463c848901ee40444034bcb872e208463e4bbd868a322c244839718fa003c0e281c3175a31dc6478c8501e6143c83f487f868a322c244839718fa142443f8c79001e070c5d68c77190a03cc83f487f868a15f46454807900e2eb23f5c415190d0d161a287ea8e2b307c63d434599220e5c63e834501de31e40e081c318ea31dc642833b0e2a2ef482f86e71f96001c80286bd17a216d4a2d4715872e31f438a834501de31e40e08c75038a323c0e18c851796321c0788c8101be032c43f8897192610dc5ee4bcb867616f4212850f211e005481943458e2a0e5c63e81ad068a321c2de842528520b3c6428beb17962ede8048076868b0e5c63e8715035a2a9c6448087176e2f9443f889719262fac6428bf518ea4e4c019834519052fd6167833b204616d487b4beb8386071c63c816f18e92f965538c89010e1c5406f8b7911212f7632e84d696f30e5c63e875f191e10b45bc4bb7954e3224043839718fa1d7c6478715083210dc646889716f301dc35b86bb0dbe45ec64281c718ea31dc28392091b112a9e2188fc49333225c1cb8c7d00be06b43df901a8ee70b443b947b7840e0a6a38cc5990c1a175a38ac0bd0ebe323c2488c890f6e1c6464980bd0ebe323c24a8c870e2a1adc2488c8900ee2de444b475f872e31f40d681c90396071463a899919091c6605e80c3072e31f40d684991742323c0e481cb0ace321238ad0150dd61b7c061839718fa1c542da9031047608fc63f81f100221c6463a833b190a070c0e58c79191e1d7c248850719123f1421b8c8c8e3306b406f80dd039231dc647849119120f14306829b08da0ddc8a44715817a0e5c63e81ad0e32321438a8c8f0392071463a89999a7e31e238cc1cb191e1c56248942b19110e5e0d683970e2a31e400781c1038a070c5d6921d18ee323c642887f0106324c641825904aa32446408c7b01e20b1401f8719102710ac55347158e2a2a8238ccc8b0e32321c2128495210d1c662e884371d3d)))) (q (q (ReplayFast.packedGroup 6 0xd741d545bf846e047c09081d9190a08fc1a48c890b6a171c25b8c868693182430683490cf908fe0158025046e074c07180e503b2321405f8c7d0242047c05d803320ce19042da85c70c8e321c64884b719121ccc233846f0996441c64583390912107425f873d047d12de0158025046e074c07180e503b2321405f8c7d18ee02ec2478451035e31e4007921b0fe61ab45d644518106408c19c90fe889b017c04181b92046031419c86f1075a0df61bb907486bf17ec2cc875286930d745dd41d3817e31f40e9834918fe07dc2428c77010602ec1af8c87095212ac6478c9303721c94800435f86be322c05f8c7d03a60d2463f81f7090a017c63b8083017604442268c93095a129c6478c89037220ac062903b20021bc481b85bf0b8641d4969837d0a1511360fb848518ee02ec00e85430b821c243ea872d0372113464783bb094a32221afc1d3069231fc24280cf03b2321405f8c7d18ee02ec015849d21a6127c6438c93191e17040dc87d483a702fc0908237073618b4645849f0936157c0e98bad01de411463c41d398ee0e6c645849b1912127c647854b093a324c00781a30bb2003c63c8c7d0736322c24e8c870b8226540e9894086930764642835f19060d243d3435f890a02fc63e805f18ee020c05d801d018a1b5c81d86d90de2401481b873905e6324c1af84a30936321c64585c10fa2113624280cf08021d6c226435f98ee020c05d8485017e31f402f80c50de21b6439c82f3192640ec81b80cf03b23214088801d006232241af829b06ee41d464784a9093e321c64585c107764224200844d975a106403e435f9912324c24280830176017c36c873920761aec81b86d70e8617ec8e4835f0a96323c254849f190e322c2e083bb0c4e100425b844c86bf1214019801d08a2113c1dd846f190e0fcc20c843508662eb45d9807685e712140888031095612b42538c87191e32242a5907507760d7a0ecc0bf18fa017c63b8083023e02ec0888031071e06dc0ec862d05e61bc43228485095612b425386d9190e323c64487390a9641d41dd837b0dd21142322c2f30de207643168c77036e0e3c05f8c7d0106048408f80bb006208dc32285b50b8e321c38d8c7f0ba61b942fd860d191e322424a854b0fb91c6e0db80bb022200cc0fb837b0faa40c40c6848f0e021524644903f08da17ec14046e590ba174a322c2f30de207643168c77036e0e3c05f8c7d023e044401980310e221cd43228c890e36174c7e18c7f0a921b92322c03303b21cd44638c870c5a31dc04180bb036e02fc63e805f0e221b6439c83bb0c8a08dc2fd8759a2de114239ac1d90c5a31dc04180bb036e02fc63e805f0066047c09087110db21ce417986f1071e04440188c8f0e6a32242a5907506f631fc2e985fb0ea711441dd87048e6b31dc38d87338ab211b238dc05f0bf618346cc8c7e8e231ac464784950e0b231c64346b1846e15ca179c1d90c5a31dc0db80bf18fa017c0418121023e02ec06282f30912121c6438c890b8e50aa179c033023e04840ec86bd18ee06dc04180bb017e31f402f862d018a00ac0128237090a038c3888c8f0e361c141c780311916486c8588c7919020ebc17986470d62321c2478c890c8616d48188c7f0c1a174a388c48b092a321c358c5c710ce4b1a316c025005608dc072839b01c6128464541d998ee06dc1c780bf18fa047c05d8111004a00ac018823719261ac4072839b01c6322c24e849f0936321c6478c890b82152c0ec87530e6a18b482086e98bf6174c63f41d98736322c24f8c8f093632242a586f10312063c0ec8fd118f11ac664986e90d611bd69fb84048d6331dc04180bb036e02fc63e805f0dea1b5c3a18711191e1ac4392c5bb19211ac605d862d0bf61ac2388c6f5006644c4643943b017e31f42e08c77010602ec0db87588deb125c249888a8dd308dc374869102c91ac663b81b7071e02fc63e805f023e02ec01886b08dd316d46498c77036e0e3c05f8c7d00be048408f80bb006219f42cc86b18ba631fc0fb837b0d620a042fe8c890faa00cc012802b046e1214246849708ce322c64384c122411ac604180bb02221c4481f86f10da2063424b84930a92321c5918c888ba70e1c14d40bf8fda02fa164c49711622eb420f86b10b72324205fc121023e00c412880bf190e049e2e585d30cf902fe090811f006209444148c930b6a31dc05d83fb017e22bc5d686e9059206e464784a5093e322464581270f551ba624b811100620e6c645849b093e32246478c910776152c21284010e661c9463f86ed0e6241d41afc45106ee2142164c829115e2eb464984970b6a020c16440bf8242047c01882511052324c012802b046e038c05f8bad1162041c64540bf8056009411b80e301ca048408f803104a220a464984970b6a31dc04180bb017e0b2643486b0817f00ac012823701c606e40d78c8f18f2486c91687aa817700c415f82c906be324c40c8251017631d408f8121105102ee01582bf004a08dc05f835f192600c4164881904a218dc0718c910c5e16d437a8c870186044405d86e912c62eb42128bb102aa05bc2018c8318f21cb412a86c1103631ea5d8c237179a224a4b1c00f04ba096c083807b18f2320464594350c9e107448f46e9846e35fc44940bb80560afc0128237017e0d7c649803105922064128863701c6) (ReplayFast.packedGroup 6 0x31d404181b5022202ec02e86d10dda45141bd818f211a07a463c444d8172321c02f8c75004a00ac11b81d905ca18b422684850912038c645921b10fe04340838c790d6e32045d686df216a05bc19c89ec889b017c05c81d905ca18b42da805f18ea06d404180b9190e02ec641825d21022eb20ecc84f1ad2175433b81228173017c63a805d017611342da81d9017231f42e88c93192231dc04181b50d9e1b5c3a189bb1902192c31546cf889a02e463e8249004a00ac11b80e50736038c24e8c8a8173017c63a80b90c8b06d463b40b980be31d405c833b190a02ec22685b503b208fc19c8237075508fe16c82df190231fc2b487d483b307645d680b900be31d411f8c85067618964578c7c847f07645d68485006600940158237047e038c1738c931f4e218a11fc07b020e449c645848b191d076624280b90672017c63a8025005600c411b81d9243a05bc5d08c7919263d9c63e833b190a0b9c41b80e283b3076405e8485006608fa0ecc0b90672017c63a8625191612342458c93191e076463e863f8676441c64246258066121408880c100be31d435b86df02b2103c11b8437191a141c4494609990a482c63f444d8066113420b45bf976e056225bc6bd00ed113605c833900be31d405d8111006600c407084850952128c24e84ab04a2323c6448c8b192631f40de8087073612dc393841318ea10642268349175912de02f8c750952323c0198507082610cc64640b980be31d405d8111006602e424284a9094612746478c89191606f4043839b208e141c64684b70866104a25bc0b90952323c02f8c75090a06f424e8c8b073602ec2518c89010e017436b87430956324c2da8c910c9218aa05cc033081e017c20c84b71f961af43048bad0b7e31f405c8c810c4a10cc90e46258ad201da0ecc48d03b102e611b80b905ae22440ec45bf8c122eb425b8fcb0d7a1b9c80284190176170c2df8c81017a02e2304c00f087210ec63c8999191516fe20c80bb0b7e01ca2e1c8570b7f001c11c44b780be31d425b81bd0d62323a25bc05f18ea04440ab844d175a37e490e44518f66408a226c00f08762de463c40b980be31d402e80bb022200cc22682db05ae0b6416a8c9318fa321463f81bb010a02e481d839b1916103c21b8c910b76338480284390dce2eb490e9178889b017c63a80bb02220094015823701c6317442080e50212322c5d68c7902de06c40ab90211f96000c35e807106bb10ac64841e5937631f20ecc63f1925074e0848c7902de402a05cc70321fa338204ec6ef0e0607dc19d823880bf00cc0e98c9303ca1c1404e81d319260b9463e82e118fe07dc05d805f104208ea02fc09d03a6324c1728c7d00be31dc1738c8505c231fc1bd81f705b632042b480b901c2020c05d811100661c04381903f0dda40ec140818d091e17ec0ec41e5813a074c64982e518fa0b8463f81f705b632042b482e7190a038463b8121023e02ec2da85c7190e1c6c383823a83a702740e98c8105aa0b5c63f8c7d03ca1c041ae85b520610d760f28701013a074c64082d718fa0b5463f81f70f4a02740708033082d079663b809d03a6320416c8c8505aa31fc1bd82d718fa07dc05c80e101760444019903f0dda0a040c685fb0bfa07662a4846d1911074e0ec8c8703a631f404e80e10066092420b41d983a631f40ec8bad00b631dc04e82e3190a0b7463f85690172033404180bb022208dc24b86d7201e1c740c7835d075e079463c435d8ad2261464841d998ee02740e98c7d05c6321416e8c7f06f632140078c79075e15a4386825718f5074e2b480b918ee020c0e98c8f093207645d687250ad20d721afc5690b820d76849884686931dcc648423f80ee106420741d383a6123424b8c8b255a321a0e9c05f0ad202e463b808301761b5c38e81d3190a07645d6800f18f241243258c9083b302e463b8083017602740708033046e076464385c122b6408a0ecc417081e16d420c86ce83a715a43e08c908173027407080cd18ee02ec012802b017203040dc81af036e323c63c8c851f7e003c1718c93175a31f405f8c8710d2372a05fc2370c4a324204ec033004a00ac11b80bf18fa074c07180e5047e324c1a48c8906ba321c1af8c79021622d464081d9081e106404e8c9083b300ac012823703a6038c1af8c79243608fc64988b51902193424680e503b2321405f8c7d18ee020c226838286bf0d74643823f192600ac012823703a6038c019835f093212346478c8b22421304266910a889b0d746438349089a32221afcc77035e0d74643834919120d7c226c5b528550d7e05f8c7d00be31dc04180bb0056009411b81d301c6039436b8743018a1bc41ae8c870692322411f8c9303b23214088803320460ce41d68377031a152423685fb0c4e1e8c648435d847e324c0158025046e074c07180e503b2321405f8c7d18ee02ec2e0849706ba31e40d7845086bb0394007921b0fe6372c5d643498692321c11f8c930926111c0158025046e074c07180e503b2321405f8c7d18ee048405d81110066105c2da844d223a323a1a4c23f192602fc63e85c1096d08fe0158025046e074c07180e503b2321405f8c7d00be31dc0418121023e02ec019823f0bf60d2464485bf06ba1c4433e860b0ec631fc19c81f71ffe1c04381903f0e6240ec140818506bd0d7611b81d9190a)) (q (ReplayFast.packedGroup 6 0x3c5d68425007e121402f8237232601cc64486b7094a1c8c6478403118220cc43946d18592324c0078bad046e0b441cd909f18fe15d481890150d6e1b4464384970c491b46450800f175a01dc1af921d077a10cc208439b85a2002c0078bad046e0384242839b0c4a321c62e84a90946322c6478c89085620743d84625884a1ab21cdc00f0ae90b26005800f175a08dc16482db1916038c1cd84850956129c2568c871912323c84480870e5640dc8029193007e31ec1298c7d001e2eb411b917b10ea1f0c64245ff877a00da2e2c2c72075003e007880a8a1b0ce419d8816801f003c7d58c8a801f189402f82370c7e1efc0078c7903621cfc0078c790afa32342bd8c8f0ad2324463d81f30a1a3584643450d891216f496b43459926129c64484ad191e20ac1dd808700c20e6c242823503f2080463d8c7f058220741a286d72076193c389903723fa0ffc20085ff0a1a1712367cc810c9e15a425584a31926322436781f9040231ec90c8c7e8d9f128c64484a9191e12ac649856900be09441788aa10d6310ac35842f1837a06fc17846b1810e0b1c242908700720ef47e345438952440a00ad0150e46150c00a91fa85ab0b0c2b4805f046e1aec38180770b860b5490e456798ea06ec2b3463f82c231d2316c43d09a115d61ac8bac86bf017c44b435981de31e41cd8c8b046e4112179c42523f50b5619c81668593043438a423f9ace31f20ecc4850d61017e02f8c76830f12b486040bb8c1a3aa204ec5c1013902e6410809da3364ffc202405f8172321c02f8c7500ba02ec04181b503b231f411f8c81059215a42da809d191e143c24a86d90e5a1bd204ec187190a00ac11f80250592076402f884f0172321c04e848f19121ea42ed409d830e3214015823f1902027401282370ad20b54071805f18ea06d4041805d0176044436886ed05e60ce41d68377031a15247eb42f38106076463e805f18ea06d411f8c810ad20b242da80bb2045061e11f8c8103b231f402f8c750676061a11fc23f1926076463e805f18ea06d404180b9190e02ec0888025005608dc16d862d05aa038c4208109021a2eb463c8c8b02de12249f99021191e0ce431f42d5847e324c02f8c75036a020c05c8c8700ba02ec24284a7095a128436c8c89191e322c39682d4859308fc649805f18ea06d404180b9190e017405d8c810ad20bcc36c872d0592129c25684a11912323c64582d58776143c41583fe8593320402f8c7503b231f4164833b190a0ce404e8033003a0094015823705aa017c63a8237047e324c640809d05920ce40ec8c7d067632141af8c8f005600940718569036a02ec041805d05e61b44376811106b11136306846c86b308dc96083ad0c1a0ddc1ac435f805600940718033003a4b041d6938f10be0e2a179c05f18ea076463e82c90676321419c8c81013a08fc64980b9190e00cc00e8025005608dc242848f01c63224960860d05ab0eb49c78bba8593320404e81d918fa02e4643805f18ea00940158237030e3214164848509121ef4071921b175a1d7463c42c9990215a411f8c9300be31d40da80830172321c05d8111046e411c2878c8f048312b42b94187813a15a411f8c9303b231f402f8c75036a020c05c8c8700ba02ec018823704821b4483f86cf030e1bb4398850f18fe0ddc64782f3053617ec3068c8907761d62120c0b9190e017c63a8025005608dc242848901c6322c083921b175a20e463c409d8ad208fc64981d918fa017c63a81b50172321c05d8111046e038417382e1190a31fc19d837b013a1b3c0c684950a9215d211fc1d918fa017c63a81b50172321c05d85c1092e0b241208c810ad21b9419d823f1909090616480e10172321c0ec8c7d00be31d40da8111046e0b5416c8c7f190a07dc1bd833b048240bc64787010dda45bc0c642c98172321c0ec8c7d0b82017c63a8111004a00ac11b844d06be03941cd82c901c6322c19d849f093632146478c8921d222da1afc0b9190e125c0ec8c7d0b82017c63a81b50106017405d86d70db2401439686e50dd232041af8543175a0054003840502aa406a374c05f18ea076463e8c830172321c24b81b50176020c02e86d7200a170412f92cf18f51b9605c8c87092e017c63a81b50176020c0ec8c7d0b82408a226c0b9190e125c0ec8c7d0b82017c63a81b5010602ec19c9023059302e4643805f18ea0444012802b046e03941cd80e31916127c24d8c8f213a32220ecc0b9190e017c63a8111004a00ac018823703b20b24072839b0ad2322c64082d721321c5485882510936324c6478339191232442dc909c85930764164805f18ea06d404180b9190e02ec2268c93190609746488bad0b724202226c08300be31d40da80bb00ba076416480c51f9602e46438111006208dc172825106720c646bf8123191e13ac82742c98172321c02f8025005600c411b8485092e12546498c8f05ca09440718319024613ac7eb41d980be02e40ec82c91916113417186e500be31d405c8c87022200940158237094231ac64880e318f221fc08386b7175a1b7c0b78bb08593092c22682e30dca16d402f8c75036a020c05c8c8700ba02ec24482c90db2324c3968c91083a1b9e4609107191d1b9605c805f0c5a0762226c44d1921061e02f8c75010606d408880bb00ba1b44376908d030e431463c46cf80be) (q (ReplayFast.packedGroup 6 0x1efc3a786b700be08dc80d887b18f2061490d4003990a000c63e87bf017106160078bad004e03941ae807282b7055c804907681730ce41af8c750376009c072800f175a016c81d86e3017202fe1af8c75004e003c5d6921b0e3e31e205cc35f18ea06ec0078bad004e039406480c700be320c1a1834f001a31ec01f835d210d00360fc883480070d7c63a8c850376009c072800f175a359c19c835f18ea32140dd802701ca033c0078bad243a05bc63c921b021232046fc8c87083e0744001800d22be215a04ec42910c901a601380e50171009e013835f0c8a31d2013c1f718fe022c0ec809d190e01a4013815b18fa0b0c0078bad0ad2016c11b83bd017e40ec0438c890946038c1708c93030a16d43d9828188323f120c2c15b18fa1c9445940bf813a321c0c2840f030a02fc64581d9013a321c013815b18fa15a425584a3192632243268087082616d41a28383190907de05f8c8b03b20274643802702b631f4161800f175a15a402d80850faa490481d85b50e860ef40c291e3258e322464985fd0c9a18a20c2c00f175a009c0ad8c7d013a321c20c843305a902fe0ec809d190e01a4013815b18fa0b0c2b48237093a02fc648800b01c60b8463f8185138e1f520c2c0bf013a321c034849d046e324400580e305ce1ed464240bf85de02746438349017e3224649809d190e127411b806905de0d64178920b18fe17f40ad8c7d03ee076401382c320621c04384903f0e621c8414086270c8e134c237844f030a31da1acc0bf1912021c04e8c87093a0764034802702b631f41618569046e0d643ea83450c110d6604e8c8705de0d262da8e9e868b0764013815b18fa0b0c2b4805f046e143481142f1990a127411b81bf11250bbe649809d190e0764013815b18fa0b0c0078bad083210dc16a8c910ea2192c2dd862a817f056c0138c93017e32140ec8c7d001e2eb42b482ef08321ed41a442ef813a1f8205fc09d190e12740ec800f017e2eb20ecc1d905e2322a0ecc2ef191e009c0ad8c7d058615a40078bad06be07642b38c85013a321c034848d090e324c644808d1f7d0bc604e8c8705e2324c2498aa719110bc61778c8f004e056c63e82c30ad2003c5d6835f03b2159c642809d190e01a43e342ef804e056c63e82c30ad2003c5d6835f03b2159c642809d190e01a411b848b093212446458c9319120b9c81341d9890a02746438069046e2e8464981d9191e122c2488c8b191210dc81391e30c6a135a04ec05f046e0bbc06081610139054619c805f046e054440b42ef801e2eb4013856902b631f416188210c4a32420a9c05f046e054c31f409d804e056c63e82c3001e2eb42b4809d0b6a324431282c9892a093e0ec8c8e813b31d4013815b18fa0b0c0078bad0ad2016c1278c930b82125c04e88b32002408c3a7800702aa1fe2127c24f1916009c0ad8c7d0586003c5d68569192212842de8425210a32241648c7f2062405435b8077243a10f416ec47b09a10b2632c8cfe849f009c0ad8c7d0586003c5d68569083e122441086ac83a3016c3a7903b210e425c35b8703000e01dc0aa823882b7009c174800f175a056c1728c930592322c0e887ab190d0746127815b05ca324c01382c919160b8c64282dd18fe0afc2b4800f175a324421582ef049231ec8f181d0849f056c1728c93004e0b2464582dd18fe02141718c85057e034c0338569001e2eb402f823708320bbc63d81f90ffa321c64882f1191e150c2da824f02ce31d40dd87ba85e3003c5d6805f037e204c01c85fe85df021402d803f053e07d403986b70d7e1c2c38e91fd20b20d6417783950c3e1d3a164c15b05ba31fc1728c93004e15a4648864b0f5a31ec82185fb0bfa1f2464441d183f2003c5d6815b05ba31fc1728c9301a6019c02f8c890bfa015c01b83bd0786321c30c84250b720924580415b80ce08dc0ad8c8b204e322416481d1190d0b260ad8c8b00ce08dc24e82c883a3056c6458067046e0744647849f05931f1407141d182b6322c0338c91004e003c5d682370016038c2508c930b720b1c40e908482b7019c01382e9001e2eb411b8c91001610ac07182c90d9e321c0e88c93068a12b42538251191e322419c82f11066143c0ad92d3000a1cb436081e48593003c5d68c91004e15a402f82370736321c2e884a90946324c6478c89049609140b382c90d610e6e013823703a2324c2568c8f0af607b463c435985821fc2164c1bd18e9009e0138c8083cb107c402402799220794013800b046e16ec2de8c93190e0b6c64f4027801e2eb4013806500ce01a463a835918fa321c21282c90736200c19d8c851906097c63d81f3007e01cc35b8723202a005411d8c9301861b9a1cdc027001e2eb40348c87084a019c63e835906720e6c63d825f19050e6e11e803f11190b26641802700d2019c541825f066a0062013c2c91926002c0078bad046e1b440138c7d0bb20b441cd909f01c631fc2ba82d9010a40c46428703202a1adc36b807706be31d490e81bb06762e8422846d7801e2eb42168c8d1ac22e848bd8c8e804f1b441648c930016003c5d682372132009c643825318f60d6436b402785ae002c02f823718ba12a4206840b1916323c36c80391f8e093401346d9801e2eb416b800b046e3174645842b0c92201435f86fd0bf21a542bb854519191b4636881e48daf) (ReplayFast.packedGroup 6 0x150e0d085428f5b110c3b047ab820251e23d4c06122c51e9e2528e5e8f4b0c649ea47a38d1a175a3c4c01d21d91e160b68c0a8ef30c5c92547739f8a448c24147678f1209ba3b1c0fd1add1d76218911e8eb7014c7f64759836a514a3a9c03302c51c0e3718703102245e23a6c2a128ad1d0e02883bf08fe0fca39fc0eb2052026239ec6731a751ce60df926c89a719c433c84d28e6b04ec09a892a8e5b0ef480c472587221c92395c64d1c591c9e88184448e4b0c2c19f4551a55e057c281418383061542390c4ad0c811c7e2f78f8e8e3b137452f471b8bca3a9238ac2e504dd1c4e36b8f8b07091c465d28bab0c3a2ea2302c60518711c362508bdc855b025c156470b8b32167414d4709823e0c7a383c3dd07391c165a08531127d1c0630b86110dfb0b8432146f58a0218aa314c6290ef23262374c36d02891b9e99a8f0a8a57055429546e58522082a36cce071b1605bc60d46d785c609421b7c36f22b9195e25c86568cd719ac2d546d582a21b4633b93e28d9f030c2eb46bf88820fba358c5ef0bda2c4a356c489202119160ba91148c7f0c6418b92968c57015498b83f48c53023c3bc8d85054a3652312c08f0542334230fc3c9081d186600f80310285182601880352796470c1fa45ff8ece17fc095812f11e117fe4968129142d17161c88ab08b87126c232457580a6013c0d445698daa419c1c2456786e6052a2a1c0fd009a02ca295c12902fd14361b78ff289a70f24209449189d613a47d24451a7da07a4713444fa6e219f221bc6170576129c95f406980d2319c21b85f10bd62e3a21bcc671732169463389d4873700d4149829905c222b21c1c28b057508ae09c822a86bf0884997435d8272017a1acc4e528490d3e34786a680b318bc02c434b8c6644d21a4cf0f1d960dec6fa4345843e518a115c22b00bd0d0e33e9471024205821a0c03300420502178c2f1025604b44b242f1930e04a450d42ef8a6e0b0216ac52b16750b2604684a524550b06291852d167d093e6d08d4b02d630fa11fc23f1efe192c77d423f8c921934781423d8ac62dfa11cc2391262145c49e423b909608ec686817917bd08ee0b9816d178d08e62959236846f19cc33d836483ef020416082a11ff907ce2f0865083e34724a238610801b019c00641e5821a3eda0eccbd90f0904ce189813323a9074e18a818483a33ac419d8dc4837710f42814187a69a0af20c2c5590aba38649dc415b8516185a0a9c34b0755054622e8616821f08ac09f8334818719e43388362817f051497740b980c6110497c409d81ea1712036c2db22a501a657c8b0315f62c3a013c051267d003e31d8643094e185a003c0ef2311000e001800718fa003c64282c5151d003e003806918f9001e6418003059e32141688c93004e032441e8c8b000e31e40079107100d003e0018c9106be31d40078bad000e31e40b7802701ca01b463d90770d6e40541678c850186033c19c834b068208f443a85b50fd101b600182c304be3202003c003004e042464082c5190a0b0463f82c719260b0c63e80c306be31d40078bad000e321c03686b710e2143c0c38c8e80db009c0848c81000e321c00182c318fa206c42d400780060b1464282c118fe0b1c64982c318fa1f947cd4003804e000c41b8003001e001c013810f00da32241648aa7190d01b6248824e800f01b400180c106be31d401380e5019a003c5d68237021a04244488c8b18f2324c245800702de323c63e91071ace3212036c00301820d7c63a802701ca003c5d6833900da31f40e98003067201b463e809d0962009c007874d021d02761af8c75004e003c5d68c8b2436043463c875d190101b619c80c106be31d401380e5001e2eb43d68c7b000e486c63c816f2412056a003c2c9190e122c2468c8f192617442a14003800e31f40018069804e320c1a38a2c80bf0c3c19a4007801e2eb40038c7b03e6009c072805f0d6e405411c806904760d7c63a87bf0c8a36da034c00718f607cc02f86b7202a08e401380e5001e2eb402d81510f7e1d3a02fc00718f6003c5d6803f06be31d401380e5019e01bc90e816f18f2486c0f28bd4800f009c064805f00da027435b80070e121c0c802872d00d202140438c7f28ee3222034c00f175a009c1af8c7502de31e490d921d01ca016c81d92b702a6323c6b08c87083e44440f24007804e0d7c63a800f175a01b40b78c792436027435b8057000e04246408003243a039411d82390b6a05440aa80691922321c3e083bd08664b1c6494007801e2eb401380c9018e017c0f88007006e07941de8c86813b003c5d6835f18ea009c072805b0f7e19143a7406d86be31d43df864500da32041af8c75004e0394067800f175a016c3a7903b2036341435b8703000e01dc11d841907fa16d43f5406d8f7e0d7c63a8027021231e40d8810d19160394067800f175a016c3a786b700ee027420f883a80070d7c63a802701ca003c5d68c850376000c640810918f205bc11f8a8f0007009c072800f175a016c1af8c75190a06ec3df903b0e061b8c3a786b7019e000c63e833b1ace408c2e180bf0b6a01b40f29103190d000e001835f18ea32140dd800f175a02e401c803f18f607e401380cd0192031c0078bad00be09442da8037267e0ef46448c87210a324205cc00306be31d464281bb001e2eb402d802701ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3156175824b0d22002c186834506c60d9c88c81c703d60ea482d82e7012209a499086ff087614bc08c86f298a704641b34c4d861249c449b4c4ba36e2a6a624cae30bce2dae8db8b6695c746dc5b546638cc62b8a115c30f1a6e08ac0e591e894174f445054c2d985a2c4a618c4630c2130b653188211f2920a609e819d1051309e05781a6905320a42814a5194c649f4358caff0d622c4231cc6370c72038a2e2cc270b8a2942545c2ef0d35171661385c5151530ae8e58914985318dc96184a3230d309e549839114c530966d68c4d02de38ca60fc2070531307609485371ab114ae0eb85230a5530665038502982b076c8c5864f076d302e0918bfd87d200da5fcc0f32325220e4418bf91c0a05cc6b84bf991062ff2415c54b10552fde9c48dcc97eb158c2c14beb8ac64a0a10cc219140d2bf699c8afc97cb04f4a004bdfa86e0fca5eec3bd15052f661368bd904d11536136854d04d12f66082807c8e2b0b6c38a43598cee0d625eac9ed26c11d6e30c8334803300643ad485f8032217a449c0191125224600c88908fdb00643f64829803220a2401c019100520e600c8838900f0064403473580321cd25e8c0191bf518fe00c863e8923006424842c980320b22304c0190c1124ae00c892a889f0064227434b80320d2a013c019004d20d600c8834979700648554bc980324f925e3c01923712f1600c93b2940700645014bbf803233625dec01927452eee00c93e8976f006499f4231803208c25d9c01925f12ec600c9370975f00649894bad80324d2a260c019098114be00c852e974300649c74b9980324ea25bcc01923852cee00c8bc8965f006494b4b0380324a82580c01924152bee00c907095f300648124af38032465a553c01923192a8600c910c951f00647df4a5f803244f250ec0191f49038e00c80e2806f006401b4a0780323e4a4fcd1cb140d27b6097812b11d1275686c9275041a04944e3d1e1165e47c24ddc6cb2351187e186861e8a7b166429e466b841e19aa4d9c3911fd1266605782ba8ca746143294995811e068a451c3e9114526265e984e30aba11848ba4941a81203fc18148af803222bc2ac81391281232e00c889125ee00da457c05f061e3a042ba91cd2799228e9f183f28d970064865422b84561b2a43ec01913652086416882090db0a1c05783c10032507c01b46cb803237242ac8287112109ee2a181a107b6051204cc043054607d404c86cb04f5210e00c813927212026145815b0cf20e2a3fac8a302c11e562a084448ef704f43bd91ae8f233f2c66f477b8cf6140a314cbaf198e05cc31446858a921192031c0b503450066031801906e61fd446540db843e46ba06cc227234d035e7ab8e9d0b7a3d02064c391282a3e32033c8af1b5d018e03180670f2246dc3bd406380c60062032c86d1b45018e06b80c903da019c42180db01ae019403192e503be35d406c887d0a1e15cc68940d980ca018c0ec851501b2468c97140d98d0a1a6a033d2e91086036406b80c900ce019403183ab10121e540f681df0db2181419d8d74930b4b9c33b91c692df143c6e34963915e36b24a0c67b112224c6148838a8fff0a2c8e683890cf20c540e590db23511a1634186850ffd242e308861705c2513247bcf571e8e17f476a475ba09613fc3ad45978b2e07e42d94025806600943c0910d28c5001e7998f1b092a3c6c7158f291b4e001c62248c3918633ac07c8cdc918703ac0768ee8918339442be8f7e853f0a7c66148b39c56193c70a45558102021c65843cb8aaa12941e548b181a2304c1d441939c3a33940c98dea85df1a0c9a3423985de08e2457c8af0a1e141c79d48af9e7a14247a748a1881235a244bc061092e40e2449c67d112313ac27480368e571cac70a47ed8cee1fb2446c489091a121c7b0488b9ca639042e08e0e9017164c405870090ff3e5c598487b8a8a4e2243ac0cf019615ca439c43323c516fe0b985be90e305cc727486982e6382a1c0c381187101ce03987bb007a000a433c28b05712196253905c90c713ac091485f811636ca42ec0cb01be135a3f5c7eb12e1216e2b18af490a300a48da484b9096391c2bb8f7c909f018c0239466909715e47be484780960fda13ecf3704fa3a4241ec2f111b204bc47a483b974a2eac2f08b9c90730e949c791e8906f0e947844833821a135a416caf10a462482415c7c321424b4a414c67b09ca139c29791ae90432bc449e853515e5207628285071b55206e33a86790bad1e1e3c3848290330a242d0926e902f0a242d0820a90270e447f547fd81da1ff2408c4a708c91dd60b88bbe8ecb1d943ba898b0252287a405c639230d201e9bc9296900b27e44b8812f153101a60348f2e9007084c11080368fd71fac4bd47fd88e2121c80f47f9883201ca3f9c7f3131204ac0948a1c8fe724c446d812f11ed1fc6a0789f88fdb048c49547eb872225ba3f4c7e91c36192c72447e98c9e192470f47e59a8a38840b48d9a85970b3c1658e768fc3242c0ed88d88fbb3e2c12882e511311ede33a867b0f6d1f5633c86750cf6081c9598ea90bad1f463458a888c8b06bc32247c788b252423e2c1c503d91b260db86c88f87123c416470d821a1c32036c10d00d91f060e090448f7f022484d47bd81ce50f23ddc03b25e11cbe24d872e8f6b129c46147b382da4b823d8c19123ed) (ReplayFast.packedGroup 6 0xa42ad4ab79c3247a254dc2390d35286e0058a1a943b23b450dc2271779285e45e83b285ab0b542f1866490c70c74431461f843a187a4fcc13d066227961f183d11761270e55b8391152924e64d58225042a24e24d5c32f066e04e45d8493990862ec4198492d843a1a6a39cc5370f19126624c8738922709d470848f5861e3ebc7e4475b86221d6a478c9070cc123ae5de85b30cf223b2470c79d043e0bf47c5949491572e640d4838b034a02949628b0290f30bf411188ab057921be09e83d90ef6140c2738a1c90ab0f6418886b09093040415c46f3a78230fc2128f148d9f4dcc5c246678252244a30fc025151517ce2d886f28a37033c181434397ce09aa199d04b028508662c892df077a4e5a012c333004a0f8410c85f30bce0ccc01283d9284e2c1a10cc21911c221e434d4333804a199c1a191a7044e287c1998531004a0d0c8d382270cce270a1a1c6670432009428d85e70be6187c0118a170686281230fc0250046146c2f38667147a146c33385f3004a08641a189f88a37009401182190cce291a199c667004a0ccc8d3822711d6146c43783338432187c199892f0bce24b2199c61f004a199c36785e711e20b5449c836d044e0ccc26e8b5e8d9f08644ad461f8cce0864012869104964e6c1a192df0956187c3678a1b0be62812367c02504320d0c42a8219004a4e6c348824b25be12ac30f88f50ccf009419086cf0bce2a6c8d3820d10920b543334849804a2a6c8d38229041a4dfc2c992db13561b3c005869104964e6c61492df1bf250fc1de89e5175a50945e485cd0f4a224c1ee834d0242097c592947122560e3c1398b2710922f3c0e783b315852c9e09685311abe193c6a14a9b93561b3c2f38b2705aa2a6a593c219004a1a442c8824b06864b7c1de9424935724cc3678b2710df26ac01291a70452164c96d800b0d22092c96f83bd13ca2eb45e4812106d60e3c473921f121d212634a886f1f0e2122593c6cf10aa26ae9ca91ad0bce24e242ac219004a26ac1a1c24b001621541a149ab8be630aa367c9ab04321b3c28d49aba7b6146e10c892f043226ac28d893a935708644d54b199122155a54dd1bd16a527960058915a5ea102e9bf8229006d0d0e2c8869125be175c205834291d304749f846678cce1a6a31fc0cd01c213521a1c6910bbe305c1a14219804a08641f0863f0d2a08e44f248ab8f5623a231fc219004a002c34a863f25ea0834113920309b608e427888aa8ccf199c3408323147923a66b780ff1cb522ae7c88a1e869b10d412b92de8433009434a839d04320d345788a9b1156248c58386811f4522f60ed8974915717ac4d0936916591bce27d867c8dd34f7c01445218f5619821a8c00b0b660fb45e3434d84321a54012839d11562bc41f3937f07d607a458c80330632104c474836d0dd222f42908bcf02ba04841a683510cfa1bcc2d8826a8de7002c18082f905fa02c426586f30eae25fa290c26300fa097413291a725821482474c0250d2a0e744558af108a122f647485eb11ae24b447888bd127123a646988e9122a22f44894b1980162b1a571cc411a9a05d47134ac787ae00da562c00b15430f5c5bc44cb8996130c0714a9b95b217ac5584219804a002c34892f50b22015c54d83d904324e5a54dc02519c600942c883d7284924967f1904a91c72354492809711c527ee5e8826a804b009434089fb1f46252a51ac8750f0d00964fd8025172527ee01285e312a614dc4f2d3950d3527661e88bb29337443c30a424d933e279404b8b26843309344a3410f821e08624c9c4e30cf9251e5038bc8920f131426680e291df0a1c15a439f873e0e8407148818cee166c28186b1827e1ac243ec6770e6a140a3c5cda102de30fa051c4830aae028c448470580aa140a290c6611f5609aa1e4c057279106fe382851b0a4e24ca012c695037e0f242a28af10f160094290478b941a17c451c43c9837e08748db8a29004a0db41e48c55132514861b68450837f46740df821d8a424e7a0dfc21d0f1646cc49f88851102191c0df487789c621f21b1c1cb01c506fe0ef81be843b08742f185ed06c646dc5b947cf895a0b6c0714363843a21dc47785ed1276075c12588790d222b1c3e78a25061a0db4875836291df08742f688ee90ef087443b85ed131e23be43c91b290ef08742f6887910ee46cc5634877804a08742f6887910ee4eba43cc5370a4224ea43bc21d0bda23bc0ef91b310f221dc0dfd3770b02161c1db83b3037e122c90848efa36e24ea367cf9916791ac609b80368a270d8c289836685d71a441754513838e058408c8ff285d70b6416d86ce804b1a44186800b004a0db41259176843b2b8c10e85130bce17cc005878128c60494550813d05d62d1c5b385e724c22512175c2eb0d6121f602b90fa8a272b1410e851310fa42b447791b7126e077c9288b19076e0ba417691e113b123be10691b7209a2a6a358c6950d6121f656a831512963fac1c78386843b08744cd88ef10fa2e3c3408fa3128d21f643e8a3506da0f2243ecc1d128d08764cf88ef0bce08741b683c916d5087643e91b7043921f64fd8c1d120d087610e8c1487933f241128345062a002c348824b06ce1e2443e892b0792508a477c99f18922b8c477836d0d22092c1868363071e3fa4562d1b7158923be62591b7189a27ec47785371829)) (q (ReplayFast.packedGroup 6 0x89410a8a0711be167c2f683d50d5214f466a8261020e1984317891d11a9252699d894891ab00cc2cf88d48a7b17b4354845f044a085446f83d50b3e281c29e830f0cfa1a4ca30862f078a269451191e88a7b17b4354845f042a089446f8033140e07a468681630a79246e9d8861091ab2edc9d881f08bdb117c10a822511be167c50382270bda0c3c33e88d519aa236606591e891ab281c68681e923d2037442e88d30e1e1a343b3470f8066058c410854503b229441ea8caa8bdb00cc0b1859f044a089c10a85fb03d20e9446a8cd504c2095c06682930bda1c3c34685db1f8a242a387c59f19ad17b6410854524d601943878a5b14b217b452b48d58066058c0f488d50e3f0f5497780b70e3d23561d2803302c6167c0f4832b1a2219f42b5853d11aa1e348e893ed1c692356346856b1a26343c5c3453d874a20842a281d90f1a14f2469c0dd01960c0a468d0f5070d1c7e3c683a503d2239c65688d111a6236446a89270e3d15c645e890888bf117c63d453d8ad647447a7445f865e0cdc42a832f066e3f2418886b11a2204fc33c86750cf615c4485845f08b62c9429e90c90ad607345e88841019a18cc48d86131e46099a420c25117b115c6197833702363f2418886b11a2204fc1d286791962033406580cf0526059c2b88c4b016e21048e888e70f1a33ec76982a31cdd210609f80b71f920a4c3588d11074a07a428081d91082257c7dd800e92bf07a46168821198e49ac4af8d57138108f611e8c9f14ea3e245384d159c2e193c7184cb1865e0cdc7e483110d6234441d28cb10f1a15ac8e88f0c9963246c19783371f920c443588d1103d243242b58d13039a08f431c86cf8d9e2e1a31cc6391962206a58acb1509e534462318dcc989719e46848bb08f8f1f1c13b80368bcf312c2f385ed1725343e367823c9a1b118c2ae4d0b9752488c5ce4ce98ad633a2684c45b0c2d341e25286149a0b18745c94d03888209ba67fc07b04dd28ae515855899d3336c7964ce599c627ba160c2c112b9338e4d48c8f25522cda667cccf170f3114715816f1b4d1b3e5c385e10d9d2e1e5c38ce18ac62dda66fc23d1a26256a66dcb8d0ac62e0266ccf6b1d5e415c73a4cd78526003a387ceb11dc63714700870f1ea13356024807d008e0cda1c0c3811b3516fe08b85be98cb152c6324cd3a0124ff2649d2bd0e0106760ce8c9298c7067409e8c6295cb20a41f7496d961e12e4572491f8cbe09c229ec62f0a7907467a881d127e9244648f84b912211db64b6876d150932ae2b5892723a23dea45bcf2d1b463c5c7988f21116e37c24efccab1835257e4ef89bd13b61be44af491d8d264cf2034c82100d122e645c891c9043334c41048df9762237a493c4b50976249a669caf11279333e8e88f32998b12ec11e4cc39d1a05cc6c54cbf87de0fd41df88ad0066167c30b82e10526050ca004a5194a2248265bccb70b7616f478e4cb79d0e16e47494cb18c7209248c3845f01c522de2e088b699573a1c20f8e8a801f003c3094ca985c20a4a652c6130c2a02343654c6f9c9a31bc0b78dc4994701541fa4ca181ce03bc65c4c9f9e1a369419d8e8e993b00cc010814299370abc9ad485b90b62bda64cc03d0076000a611cc23162122e645c891e992f09549cb491b809201f409f83368de71bcc48d4c938a02318e1ea8c62927b14d428f893c99230f9c267491b988a3ca420f8f1a91bf1ac419848b99236237c45c8918928b17a44a24c8f92ba32360eb89a896e324f40eb8990966712d4599423d847a2e2a5b4c10b09a929fe197833100a607ba4a6c94d14fe05545b84b4996d22d225bdcb550a2e2dea645cfd1260d31ee63d8336902b4c142d4476d89764d02293c8150a4e1db2643c4e3190e0efc2ae4697a5461a5a13cc08b011209e415c4c899a322be4a3580e290f33b1c43c48ef806a0bf440188ee98c7318c1984c8789c64fac5e9492f9f8600a2492cbb7251923ae4928142907b4fb4726413382662382178c83d05e224ba116c227045a23aa5eac9ed17aa2582642c2d704a12ef64768bbc80c7059486480cb0382018a099cb5f045a04cc4034c83940e0a1c96a4baf844e2eba640c2b5057a3e2c9f3497783be25da4b9c97303b64b32175c2d705d5294634a8a50915f04f48e947d1a51622ba341c6830fa11d36073874c8c1300b430446ad81de1ab24fcc19d13f121be0ce886e91d313fc474480182161f122aac0830aa910de21b861283ef493440040eb81d607da3cfc30d0f3d02e602580b898ff1094a20462585d21892304c01f0c112f161688dca93574e9c5e24231846226aa63ed0c9286525ce4b981df11a931ee02a913a975f06745d74c79857a0aec17a829a98ef437c63ac05507ed22c606988b098d7089402a833698cf1ac4297833698c70fa45d845138496144a62ec61f0d3931561778698841709141054c4d8ac24a0a625cb9b0bc62e8a624c2b323e531060b190c909ce140a105c28704150ab617682ac9857002c33987db140d30766cd817318713056250864097cf1a4c82541cd874a07a40e64b8f804a0bbc8d8492d85de24b25bcc5e30f312dce32c85d896d73e2c15a4b6788724e0245bc117116d0d7e055835e814302841af434385fa0d0c3ce4b5f9d8e0f7443c43439f16087c1a14b478aba156c33d8e18967b00cc00e8b98964f) (q (ReplayFast.packedGroup 6 0xc3c7d74105808e04140fb876d044e08340f480b7074a08f419883130d52058c0e687e4847b1aa411382250286047464e820d047a15642b09131074a0734787863b087607a49f6829b1c5e16e471c423d874a15ac3a981cd8e3e17b42918b7e808f04140fb80470eda0894113821f042a083405b81cd061e0aec3898e19070e0e2c3549401193a037c20b8143221208f4519824d03d24fb414d8cb711150a6e2918b76849b3cbc6878f2c847b037c884829b11a609cca008c9d082e049428a823d1d02093417a8cb723d50bd627c8b4f13a63e1c55e423d8886145464e8417024a07a411e897317362e4c3f4888a847b07a417a93ed0b56343c3f4823d1c190bd6334858b09e62d4a126c973049a067c4cf423d9f0a2e8a0e6c10503ee1db41128227043e083405b83a5039a0cc433d86750cf243c435480930a2a2ec417a890b08c614c20e6c10503ee1db405b86a9044a050c08e90c9074a089c10f8215041a07a40e690f103b219c412b8cd701ba038451585730e02111c11e87530bdb1e4c7ce8798839b0e941068515039a0bd451585318ad61d4a0e6c515219207342b0843ba7da160217ac7eb0f261e642c585ab0bc218e2082c1f7008e1db4112821f03d202dc3468fbb0d520bd421d832b1f5e041221dc3310626058c977825708762a0a082c3a5044e1454112820d03d2432419985890e3e181413084430b5a041217ac599226e0ccc19883131762058c20492ef04ae2a0a0fbc76d044a02dc0fb830f28020aec0a18e1905ea14c216ac2d50d3114c62a082391e5a28cc8e842f583ee0c3c05b876d28021aac10f8faf07160aec70c80df11a2304c1bb8047042a07a417a87130a8208e40f481d9193a1a4c20b884f0c16183c45b8e8c85eb18bc2a081d904c22d9c33041f785ea02dc298878d074a07da298c76d043e0e9411381e9016e0bd42f681d90472098412b926b00ca294c4b5871d14a904ae9f086af0a621fac9f0853d0d5e04ac34b476d816e31ea38fc7eb0d121c74357463996fe1c7454b8abf0e4a29a217dd0c90ad6073217ac0b70a8107de11c8f0a832719dc0498a06816f0bec10a8047032607dc198871f008e0bec05b8193042a1aa40fb83310e1e002c1d282f48a7b1e4c5bc93e083ef19ec19585028327064c28094008327011c2808331088214f205bc1e905f6089c10a8047016e095c0fb83310e3e0e9402382fb043e089c0f480b704ae07dc19882610dfe0854387800b1e1e1fac3c792590326207c176880c83ef0834187832b074a279400585af03ed02de17d8215008e18e419880b70e3f304c38740b7816e1c3e1e886b08c730c3c29ec0b713c911460ed890c85f7011c1978a511f9219d487883a513ca002c17acf0f18aa4f8205bc3a5016d0aee18791e8853703744698766852f3d0c76885fd1ea5011e02380c7182622c466a80b7a49a07a43cb860524b22092023c047029619d405b84510a7e02de023814b043e0c3c31c8eeb06224a4417d81e9027e1ac405b885507aa2fdc14b8fbb19020bd4a41829b05750a5e1ea84cf0e1d02de02385012521011e17d88f5016e0a5c02383310cea11463538450808f14f4023913b0286089c01983f488a34914228453d874a07a486481d90f1a14a41d3d3ed1c650a5e05b853e820b0e940f4897317361e4c68a8e36816f0bec47a853d05f607a41d2871f0d52041419b8331044a0c141898bb107aa1db405b816310422352082c53d0e3e1aa41d282fb125a07a409b813f020a1bfc05883a7019a059c14b81d90f1a239446d88ff121a255413a81db1c21041609b853d0e3e1aa417d81e9020a1d8445c852f07aa20bc42048b98ec2247a417ca2302ce0762082c13f026e049429e871f0d520e9417d892d03d2041410a832b0a5e281c61683d51082058c4e081d91e12335413086611e1e4b04213841d0b8e3cea082c53d0e3e1aa417d83a5065e20bc33d867510aa33540828c1f10ea2f4c4af4841925a23fc47d830b0ed920be09f8137024a0e9449681e9065e0c145d886a907aa1db44e081d922ae4e623b6c92d0f1a239447f837f12a91c7e417853d85f623d4420820d042a089c1128a0711be00cc38f8cd504ae032c0b388b90eda032c43a8a2b074a14f23b6c3a5125a3eec6168959104201943b648b98e3e33540658841042a089417d920104ae281c113820d074a1404198881b10ea28ac29ec7530f26171429e85ae8ea73c3c6878f0c8e3f210410a822511be0bec38f8033042a089411383a503d21d4c0ec878d11711c7e4208215044a237c11381e91362140438f4a578d1a15124d8c75311bd21061d282fb125a07a419b832f253604fc33d86750622319c60f8a5110aa26c452b8cd5020a033442092cb1f762084663926b1389295e86481d893631e341d288b992b23eec45c8bb707aa373426789270ad626c24acc78d125a239446d8959121a076c1da4a518a020cda4e0cce30f1d26c68e88f4a88bf038428d42fb88be087c17d8c7a8c733354965810505790bee22f814b06260c3c33d8311252204fc46f8d0d043e058c2b58bd9039a0beca49827085f70c4417a82fb0c7209424d2c5c51e1514f63cc85e50f25117e22f8225044e085429e8cbe923b3744a30862f25b1235619886750cf650049778cd504c2095c066926b00ca513473289b08bdb1e240b1453d88be) (ReplayFast.packedGroup 6 0x1aaa1bfd1b523a10cc67318ed4865f07042a8432b88820c2a095c12b0f190c0664e8ca285773dd451a42a1a516052e4488558814f3cbc71581711b4d011e51689d0807f011c01f8c1312720c3c0a581e1014e0e6a14dc4e91a190a5e070932c814f029c354803f061e0a5c05b8386852f029c023803f182624e4187868d21bd029e053803f008e304c49c83cf007e0c3c0a58fc9008e078460986ab014e110c3198297069634dc0e1822513a10a5e03d83010ecd029e023803f061e052c5f280a70d520aec0328cd50a3502de88482e72659029e01f830f008e052c0f08fc9042a304c49c86ab08861c4c05b845b0cb2196c24180a713e102de01f804717ca3f2411383ee807f011c298803f008e0a6c14b82a1016e087c17e879d256609a205bc29b052e0f4c3548047074a00fc14b829b054200d414c832b016e24b46ae8b9d077e0ef41e79243065e2e942c585a90b5a16e479c8ecd19ea17f415189ea865f0e9431b40b7925a27e4019840911420efc2ec832f04ae08e40b18541016d0cae14d892d0d524f82150cd5d004200cc01a88ad194a0a840a5821f05fa0a14450825104d10a8605a829301ba3fe214bc29b007e011c150829702961e743ea88e0852f011c14d86a9073a30b401f82a1125a4f8401a83a505320efc1de83c3052e0c4e5ce871b17490a5e01985d91ad217541978a5704ae24f40b180b7816e0a5c4aa42a18b3e0a84308814b076a2382150c021006600d44568ca50526033406e80b51ff10a6e01f8047053622b415083d718c60f3c189837f0656308c19885ef0bca2e8a189c7990f260c4c2f285c486570cac5cd437f874a3c42198c5e70a522052195cd05172d0c4e3c98ea50f310a8614d83cf007e24b41d282a1185a4f841de85d91ad20cbc129893d0a8a3bc47a98f510c962eaa150c59b077a4c7214dc3bd006a00fc0238407054218e414d83130296087c33a830b088243c2189c2a1008e00fc2038639053600cc01a802f165e27e41df83a505320c4c8788675065e0cc41068163024a0cac1bf843b087e09843298b9b169223dc6828f4d0c9e3bca329d22316f510ee21d844486ff3d447a98dad052e3cec2dc894c86571abc344878d0a3a0dfa189c033006a0a840178b2f080e011c01f8639053627e435f830b06261a7c86f43138656195214dc033006a00bc59789f9125a0e949f087110536087c1858441062518e62038033006a0a840178b2f078624b401f931d11420cbc1068d0a8b9316ec2dc8e94887718fc21d876685430e940238407125a00fc1e1863905422ebc9de93e10e22172231cd31d0d5518de9e28ed68b93151c9228f5289e31784329431384723d4a14dd3e106260a6a203c03f0737167c19bc3bf0c2100fe023803f0a610aee29f8fba807f0ef401f419d8812101a01fc047007e1c7c0ce86a90cb2120c0448c6312720f3c15d8c2c86234a7c27842bba596151c3ab419d808e14c4023803f0e3e1aac15d863b1f7606741e7853e857731ac298803500660f0c1e782bb043e249438691e080c724e42cf839b1a1100fe03186a900c64ef438f8047062227e463583f7217600d401783c1078600fc10f85c9043e1a342ed8b3b05ca3c8c485832b227248049629243034500fe0318311277a011c4fc871f074a42ec0b18c6b07ee0f0c1e08035066e0cbc09286750d4e1454220843d061609b413885b505ca1a5c31b86410e424b142ab837f0c0a47447a58c4f1e8a3cf47aa8e6f007e2fe231bc515024a0e9431b861705621c540d390c10aba3c348e8863909f22b0c536872515311c56092837e8d2f242c90083028b9318ec38080e119ad14c69d289388623018c9de82a1808e31ac1f7813d25224f32032c0cd019e190a031c0630296087c18886ab05fa1e74a0e91e480c7011c3b688290e3e14c434b879700f2011421f8063042a089c13083f7101a24b414c93e104720e942e48ef119f20a8476840638f2e011c3b68531074a1c7c34b843f008a01e441483370fca049412d892d00c608e40328714901b167c48d4797808e1db429886970cb2111234bc829073a0fba298c0470eda20a438f86970a6201e4022807b087e0b6c3f2820d044e095c1fb83c304720e9440687971e863d247a88b2119f11e5e29e8796901b011c41483a51506176c03183310cfe0194092869b0e291f960238829047217241348f23198d0b6e16d83028b930e943c78f431e9233e423889ce8a631c7c222851b00da18fc2988c1504e248942e486168d2f011c3b68829248a133c34b875707de335411391a724011e5e2d787928e2b13e4535451b8e2a190c28d87668edb011c2a289f90a811d4e12b86f28e3f011c04683bf12711c7630682988d2f0e944d2463996ca17745a045ed9c3215ca2f3cb5916962d52298c5d900da09ba221c62f11e910ee0868302880f0f142038700876b0f146b4437f89f21aba189c92d17520414952430b84e23214136429b954a29ec5ca830b05350bd64b88a95012e26fa15dc6171952184214dcaa506fe278a126c4bb12d908f6569879883ef2e045ad871d135104162f3883a816f30747854047816e1db410f8047020a0c3c15d8e191f5e089ca008225028607dc74090ba83ef47440e6d3ed126624fc28b8580820b1db402381f7043e1aa43c6890f27da239c1da895a808f1db410f8047020a)))) (q (q (ReplayFast.packedGroup 6 0xdcc026937f008e089c8d38299125a4f841d2805f1fd607a44e28adb151a101c489405f925a2572026c03f06e6011c026892d0736017c06d82730f3a4f1202fc03f06e624b4570404d807e0dcc0238531007e0dcc023805f073601343ce827315c2036e5558f8d1511017e10e937b1f2a3fac47e404d807e0dcc0238531007e0dcc994804d007e0dcc02f8515105208e202fd35d008e0e6c6e894611e46468c38c404d807e0dcc023839b009a017c9f08ae127da0eca02fc05f0fde036c29e869881b71fbc1d2935d252a036c34c85e3142e2b6206dc1e912e632ec29b88e280bf3744a308f230e3219fc02f8fa30f19017ea30805f0c5e374479185d9164a1c6433f81e9074a1a6c28a823923b20f8c3968435219219842a882e9076246dc482405f985a247418987ef185a4e0c180869a809b00fc1b9804d00be0f6c06d804702560b0401f837307b6011c2a081e9074a0e9a06dc04d00be0f6c21d405f807e0dcc4108047007e0dcc616805f173a01341d293e10a8a07a47198f51080e179445e405f807e0dcc616805f1d4217c4023804d007e0dcc1d2823d0a8a3d4202fc30114dd01361cd80471ba251843179137123a3c8c22b845d098e357440d87d7244a038c17d8334808f0e6c02381f10d7e04cc0f886bf125a011c1cd879d1f16087c17e805f0e3600fc1878c1306e6013411580db10860ee48f4838701be38648338209083209ac33087ad087208e466d8cd91f0501360f8839b008e0d0c02683db041307c41cd804711c101360f8821f00be0e6c17e82bd009a1c6c35f8047007e0dcc64e81430b462f9a0f8c30f182607c450e81f1061e082409e93ac841300fc1b9823904110b5658181a684130b5401f837316b62e7427c812500be083418841f1808e07c419680d904110cb6187856901be47a2180cafd0a722522177c12519c908260f8830f0716182c104830f07160a440238c13007e0dcc177805f044a18e216ac04726b90826023803f06e60c0402f820d04120b545ba914f17390b563f782d484130c0402f803f06e6083419680470fde08243c18fa312a50826180805f04122db401f8263061e194c1b9854106b908261cd820903e20c3c1c5860d098e23643c3432d96b60c445ce4301807e04941b9845b19ca00fc196839b041207c4187838b0c1a011c7c584c70cb60c0222dc04708750c0613586ff09050826023830f007e194c1b981e9248a151c180805f04c62f3c4ae924526b907c60f88209044e469c1f0859a84130e6c0f88c13007e0dcc10483db0e2a049402f8215044a097c50381bb0cc10826104830f0d4600fc196859a841307c4023803f18260e6c1b98209041a0cb410a822504be198422d8a070375116e21d8b5b173a0c448a78b7488771fbc16a869a86bb07a44b9866519822f3c4714209807e0dcc1cd805f05de082470184b10472146a177c047007e0dcc34b420980be049401f839b03e20dcc6ae8047061e0e2c104851505de4d7467242ef898e18dc3c3860f00aa0ccc33f845a8413017c023830f0eb61c4c1359003193a07c41cd8c75098e4a7439341f1808e0c3c609839b007e124c0f88227234e4dfc1ae41f1807e0dcc496839b03e2097c33084b1162624b44ae939d15c107c601f837303e20e6c2498047061e304c1ae875b08760e2c1048035003e0bbc349899285df24b4177443b9f160e2a1aec71308760d744fd449384c6380c3b0805e83e30e6c01f830f0ca6304c249832d042a089412f86610a5e170c5038fa90c2207c42cf8c0a8a5f089460988630a5e1b2c61845c387de22b41fa4493807e0dcc023830f1826017c249929b027e329436582910c221ac43498a3089270c0402f42efa3d2037c23682ee880f24340eb8978808f00fc187865318260dcc4968493008e08ac06d8541047215ac66d84071b85011e249804703c1124e01f8373061e304c24985c3043e1c6c02f870f125a1c3238ac92d19c9170e18780471f5e00fc1b98047125a124c02f81250b360f6c4f7892d19c5166e187875b1391124e496803f061e194c1b988210a8a166a1aec0dd052a0e2a177c545104207a432991e90ad6336c0658eaf1eee3e0c7258e751b8601f416880870926407463640478736304c01f8dd128c218bc148828f008e0d7402f870f007e0e6ca30862f1ba20a3c023835d0b860bbc1b9830f0e1b194c2a082390b35170e01f839b28c218bc6e8828f008e0d7402f83bf0e290d761878c1304be095433085d9098e241c20485c31c3228cc29742ef8736011c6e882911826017c38782ef007e0dcc54d40478e4200fc1b9839b0c5e51849ba82591ba20a4412a871f0a8e4914330849b00be016406c830f06021c341ae87150f4e22b466d90d51b82011c77f4721807e0dcc1cd862f28c24dd46e8829104aa1c7c9228a8a8e3f017c94d813f176d1c6e14391d68b1f163c3014715861e304c49888428e1b0c3c55b87d08d7f0c3c8e64697861e304c09b813f0d960e2c14886388ca747a40e383868c73281c9a7463788ba2d1c8f441f7970225745ad851d03ee25722cdc1e927da101c6be45518aa205ec0b88be08aa3300c0b98d768a634f84545873927c1146e9f6858688b71a6ca0244518a020c02221d1e321ee184221dc0e1052e4a3a203cb8112ba055454443cf88a2236a1dac5030ce626d21cdc03f06e6) (ReplayFast.packedGroup 6 0x1a3c125841308de13bc123824304e20c0c07f810d10ea1bcc1f484fb006e04443cf870f10b6310c6a78e2902ea353c67788891c511e9e2b584cf047a4744793479f86323f923cec5bd24ad1e5e0128f2e8f07310c7148e8f1e6a3c640778bc48e3319cc38c43499e363ccc6d38349197a143c54e47819d0e1254747476f8ad618ec611885b1e691db68df905b057119363f48e471ca6193470e4761955e2b047ee8ac88e3b4de401b822f1541177e38685de878f44b4a158413078e155a2c7cba9278a163c5d243eba6fe0fac563460b9f3e182c38e93d88eb7158451993b48e7b251448c47398d1e4bd42c8824b25be1e941de840a8e431a3c2e093d286db1a3c2e082331ce60db2023c691008d177e347824b06c23bd406185d70bbe058238fc24b00461b9490a943104d91a8e3d28036862f0c5c35143319dea1f9a06cc24b01b20cc438dc68f0e3319dc33d94648e2b036401194330dca4594452433386660dba06cc24b26663fd41b0873d01b2206a387c4e327c51c363478fbb049616642eb9423095637e2381c3d507d22eca372c31902321992368c31523491b3e4e5820f14191afe03282da849b09345998b0e8d6313d401b46a38426206234dc80319051a5e1f484c08cd3471c22e812a8ccb092c7fa405380a608ca023c0471fe9194e1368271048e18e61818fb528e518de32f84828c2b12b433045f1850e504a2f1c80317ba20d22e1c0ab06d917060188317048645da11fc07f174208fc1c543f580960fd22d5c23303f64412095c12b0c2109069f186770481168e519843a8b3722b43098291006d090622e92e71d022d1c1204567870e0c7445245479e7e170474d453d863a200a1c1c28b0ff60e0c2798089015a2e84a47453985160e2229bc58b130514be22e86d102b513de18d84f68a4f16645e445138a922c92286c58b041e16aa27cc5030e0a510a27bc5a10dc913d601688ee8417167410542cf86760b3a279c59f1a11031e0118ccc8147031c05144c1804643ea24cc2d30931082e18d820a89271674440445b811621b221dd28b119510e6070880a886f158442542cf859e1c0a05cc3d101710ee64b4809714250d161f08344874f49942718bc887372edc58c437386e60f8434a823918b90dce5788c5c86df138c515436d827606a21a2c6910496086219ac05128190cce0e48bd2861f0f941e98b98861b2e845d98501115508fe1488bba844f0f841ce4225895a472210fc28b086d085634485c507fa1e62104d48500a20e0a0fbc56915f219820f8c0cb111d07360528dba81b7437c06d419387b61f8c503413fa3c64b1c30a4139888e1d52099cab515b6112456740db83fe45ca02fc5752799013e0278c48809b19e43f64047823245da011c023009a011c18686910a25008e06d837300be304c18780470d1e008c86f89388047036c02f83731f920c3c2b38faf0266036c02386a900be1a3c1b994011f920894187856718264ef4011819304121e7c53f833303d2091c1298257023a0d941c593e307423d6c2b584c119be04e411f81cc82731b3c8e84133808e036c1b9805f027e500202fc0db06e64ef40118133008e0d145d386a90d1e1e041b781250272083410a93a500be24e4353863b0a2a0e6c0e685e709ea13cc26f89a7170a3e745ae41cd8ad63cdc6878f34826704cc02381f1027e036c347830d06e64ef4104821f044d04fe06d868f06e61404353413381b60dcc9de8047061a1aa4099813f043e4d0c2b581e914fe11046678d0f1a26073209fc133008e082406d4133808e036c09981378a764d0a099c02301b6011c34786a9061a0dcc3f181f1026e04fc09941f181b6143402340db83e2008c0fb80db008e0db43c09463024a04e410a93a5047224e419a839b912211642ae41f783e2036c0fb431387fa24820f8c02303e208541128313026e1f1c01183db008e0db406d88210a8a33a21c8d41716250d760ae8122844f327430c82268623240c39340d985ce06fa01fc0c700f9008e02680db01b200fc18680230f020c44a314335962a2d6a188c20d024a0cd418840d981b2013499380468687095c1b0421f807e0c3434793430a7629fc3cf8ff306ce0d9408e821e866315640e48a2a85df2cfc5a883fd15d9064e01f830d14fe0d9a06cc04d007e03641898193277a1a3c17788eb003a1e7a177c04d007e064c18985012685064e06d804d007e0d14177831281b3013401f830d01b2064c1898331066b1a3c63b433181b603640c98313024a07c4106831186222e72104c53f2685064e06d804d007e0d141868313027e04dc10486cb03261a3c1774313809a0c4a0c9d4650cfa090c0c9432d8486091c66b43139fe600fa188c5ad0cd2162c27b8b5086030e444de42fb8c2618542cf84648583096415e423d924e244206dc0db004624b2115c69104961dba113c5a32621087e12381bf9d7a156206dc0db008e009402681bf0116304c29388b1069106fe0f88215041a036c023804d037e00947f9870f0b5e4cea104c0d11162024c0b0930c83e3518c02341bf837e036a099c6cb0cfa51941218a06825712b438040db808e018e012869c80bf4e94031404d86da011e023804d044e0e6c8d388bb0265011e01f8373008e013411391a7125a4f842d9867926fe0e9414c805f044e2ef44768a1b01120cc43e5405f807e)) (q (ReplayFast.packedGroup 6 0x33f2161c5c50f324bf49f0422f82960f1c33092ab0b66129c1df886508ce18bc02b83f10d5226ac024808d045e0dd411c82c30f32340c7978e8d0b7a09bc681930e85873c2c7728e851e123c3c4398441058603e47828c39091231fa117c5b300ae1aa424881d18d26113a024c14b078e198495585b300ae0efc25386a910ca104c0248023011a26ac1068467080e08ba024c14b078e198425392ab077e1aa4233862f082616cca158bd307c20ccc43a90c10a8a01243ab81d1004a2c4a117c55910ea430411781a71dda02d2209c6a910420f8411c422f882608bc194441394523f6c50f422f900a4ad48268a292396292210dc22f043600da206c1130db90f3664c8070878f0f341e385b2879b164c1e643c78cb60f1a1dcc3b9135d0f1e1df808d078e12942ac840789d6102a1e3c4670b26184c02b8b99244d07f60fe870882974c641e3849b257a469c02b808d042e052a1e7cea30a0e363a1e3cf750cb203748d38057077e164c3098b9925b648921b6c061010e123c81d41d783ae25d21aec1d712ed0d6e61e8c430a962fca187c36d02a6015c1ee834082a7054c1ae42d580460dd20a9c36d02a6477c26684c506b60b54187436f82e205cc607435b82a6477c0fd834900ae4fbc7d485a31002069a0a9c36d03f6054c18792270c1619820a9c34906da022c0fd82df06de2cbc02b859300be196c82581530196070c4e84153a1b60d2c0a9835b19fd0dbe330804f22a2069a1b6c6a9073a0d760fd802327a50d5e2ba834086930784a01434183f6008c1194331a25610e491242dd8c3a13c2129c20f004627ca00ad1a70bf6169471691c904a600547114253a3920efc8d3889903f6015c2c98e2b0016094c5d6833084a7472425183bf113238b42c985a51c560b742078e2b1c5a0f8421884331c4a389c7dd864904a6198443f42dd8bf63e2c221856f1c0e106471282d10b76192424686270bea1d243a84253a392469c16e8e230946094c88191c90b264dd43d183e1086608e4713433189463f14a1583dd0d22224c95e42dda39238b48d385fb0b4a005624b8e2b002a300412b8e0704c2385489787510fa6106420e8e25020e126c16e40158b72109400a85f50c96192470a8e2504a61e847038ca1178900562dc84970e8a1d2c39186c10802002400a8e0704ae094c60088571c290be636f87230a1e12543b58bcc85df4b14032916d0c850b9e5e7877d05ce1e140bb8bd685cf1df43ba8bc285b315446124067903a019a121c6290f1d074ea0c838681b74b1498340d9819a452a034c0e32172070c11b405380b6018461d40478626090c02980690d223eec2e0882119d21c6406c86e5008e0c54315870501b503667dd882119d247646a687150fe501a6029824301b20b64410806919d21c640e9862b06721c141998361037e446406e82f900fa07b453042d980a64d0a06dc33307363fc41b040d9a686208467482ef078e3c5a029c2430a8a1a3c35480530e1a177c06c80db008e19e4541881b272e103460b40db8d1e170438d854d0e42178c019831928720d7406d826f13e24b2c7d580cf0fbd036e610905a80a7014c12182d92596151438d868f0a9a098402480cb06621db418a886701b50b662a287210a99014e12180530dea50cc1b08267a7560da2029c2430a8a1c6c347853f05ce0b641a0805304da200c5958c5280a71a3c2e086a900a6099c4698331217a1da482d42e786660d848ee8b631fe2156216cc2d903d2090c2a2871b06ae1a3c2e086a90a7e15ac1b683d507d200dc5d68ef50f3e0d9c0e391cd22320ea407082e709ae0d2216cc2430a8a1c6c1ab86a90d1e14fc16c887704ce234c1b7435789a610545b180e101be0ea419842d98ad607a42a2868f0b82090c38d86a90a7e0db41ea83e90d2e00dc1338ef505b21afc181810d06930d2442d87828487090c189c6950a8a2bc43cb4247904215140f482471c4e2b8c1e7424790421514189834108263c5a121c2470d5220842a28ce90496090c20383ef09c621ec2ae42efa3b235341ab82ee880f20842a283c71e2e0c4c38182ef06ae18ac6a64357941625441fe8a3a862720842a281e91c4e101c5b881df062622f2123c2470ca6092c034934306ae114437a824b00d24d0c26794330e1e0f1c379853f28661c3c27184fb258a43042ac445180d24d0c29f845103d2133c3d38333078e4bbc37989228f4f28641b6470f899e15ac3d3824f25e6331442d436d83d2133c2b587a70692216c6218d4f02ea38a21abc24b00d24d0c1b683568ca7096c12b949286db1bd48e94357849601a49a1853f07aa07a412183570ad61f1a1abc0690d1e1c3c271879f17f90d260f493ed1ab5091e1258069048e090c1b693430ca64b2c3e5853f08a207a496580690d1e2864025943907e601f45db90df0786033c43a80650e0246d418a835306ae1edc3b787ad06921e6c4b985e512e9194e125806926861f4437a824327a6194a3e8c7d106824e123e8c24b048607a42678a1928724f4c379827111a6058427dd2ef12450db6125806926860db496584fb0f971bd40d444fb849601a49a1853f07aa07a41b692cb0d1e090c0258fab09f601f401b848310ea1e7c22e87c7a7da1eb67158d0f1c510db61258069268614fc3d686f506da194a034c54500d11eb69a1845107aa07a412193d32686) (q (ReplayFast.packedGroup 6 0xe6419c837707463a120f7c43500f903ae3de80e722b1026e04d8499083203ac04c843d087e10c47468e8703de362c28482611d124b4c1a7c7291f960d22130cc1b1d0e3a346c5850904c2042424d84d50d5208e20f7c499013603ac21e8e8d04720d3c864409b81363a34745857d1c0e07bc74781c507ff04240f641598e461b7c1ff801302b112de74682318aee3a2a0f7ce8b013615dc746409d821202741628e93151e3a120a1cc1b0132439a04dce8b0136381c0a181ef09e2362a0f7c49908663a1c2208c1b01ee106404c86ad0a1e3a3c25b856b0a9206c40c786f1289e37820a1c0eb09f5026e7458499083203ac04c810900aa11042198c1b1d0e026c7d6814303de3a3c0888d8b0a1e1e445e6409b9d22002c7458c1b01e63a1c04c818f034233246f0803b0f7a1adc35c86eb0d8a026c90b846f1d120efc9588231055e134c0888d8b036a0be40c494491d1d126624c80eb0a523a3224cc0eb0a7d098604c848108f633241308e8881d7140474680eb1d16122e084857d0aee381c226c7c51d1d03ae07581090a021d747468e87089a106421f8e9109163ea43e4849b09aa12642a88bd3035a306c7468de1038a07247038d8b01de16fa2a8c6470bf6002c743810901c60d2c15f8e93196e125ca3e44998a1214146c58e8f03923dd2245c44d087e306c07581090eba3a1c2808e8d09fe3a2424593151d1d122e04c85050af2098470385431991113607581090eba133c26884a11d221aa42ec8cb70c3e2e92130c42304c10d263ac8de0861f108c2848261a14e1ef20bcc8271b1504762108e9081d704240758e070a023a347d5848107b611ec60d8cc91d1200ec08e8e87093a318208ec10908460eec24783970af21adc74787231f6e0ffc354882c81d70f6c04c850108f63a34744880109fe155c7478de10a96245c28f893481331544703811d183605e404c8e8b21c2154470380991d16047460d80eb1a71047604c8fab1d1503ae0b587c11b15026604c855103d2381a04cc0990aa2381c08481a11a7203ac60d816b2116362a075c1090132154470381a11a7203ac6c5816d0ae903ae2a893a11c0d02e63548b10813303ac18780df0132306c6618df919921544703830f1bc207147478e87013212c44ef80eb1b16143c2268e891836330c0b58d390a02015408b81c31d0a02e4068848b01be017407680811d220d2408e818f201e196c469931f1ced04767428de1028a050c30c8c9d1a6e047439980bb0bf61ea473b40998aa2381c18781c31d0a07147478de101be03ac6c5805d01723324076808102123ee4025826100fa3a3474880231caa106421a816d0a0e3a1c1a48d3911d202640a283db17a64af4744844d88e220aa04cc04301be03b40c785591b2202647448e77077e11321a4ce93196e192424c430f817215448b88e0681d7154470381c122ca042488040b99cfe332407680810aa2381c08480230ade09bc7dc804b1d1a3a444f882690c9e10d47438061091217146c5816d1a7202e40a0814500620f846f093d3036a0a747fe82c522863a1205cc5511c0e3ee4746816d1a7210d47438509091201840848e910c9e002c0118cc9031e37840da80eb1cee07ec05c9317061e211c2378b290b450c3e01188e90b624b6c1ee830f06923e5c0f68b3101be07142ac8fbb1925171608485512116381a2d1c0ed0d9a026a0bcce8d198605e48b28d388adf042420c89f0891b3f646c5448b891a122c7498a031d1d15460848551183615bc6c581710ae915be2a88c1b021215bc69c81770aeb3a342b8c44100962f6413089f08adf0464835855118363a3c7d584a28aa301ac0e7817b1d1a05d469c84f10db113ee011814489e3008c269c119055d128e2bd8e8a8923047c7ec44658afa3a2a084c87508ca3a2c747857b1c0e040c084826e88d710947484465820e043413744518c763cda203c28b080d10e6448855c848309040f0441386ba1f820ebc1d70ae10f5e6138eed0ee24b1420983d70871104e946810b082510e63b887370e3a4b1423692c5218228ca209d28d07ba135a0cfcfbd033d101e3ff8dc8879b1c1c9fd43c7a09a08341d8946d22350ee614182b886eb46941458679001d0d8e23d84ce86670ccc4b089ed14090cce5ea866712f9019e0338962862724a425c895a85eb127c1b142c38cee19e409142af8a024fc2101c2030715090e12182d8848f02148a6422f87f608bc12d8261196e39ac74890571e6d08be62385b91889087e18785b2841304ac2ab41518b262d5c145821f02a208220fcc5910d1a325a0e8c59317c641320a9c5050a1e37120a5c41f079901260d481e8801b1394339867707c24e5c273867b001a4bd201fc01b007d00560a583bf009211ac23291a7094e4fec33082af02a63f4412f93ed002901261df814b078e198425392ab0d52119c2d9862f00ae012412b942b03a21e541f841d182960f1c33092ab0b6601240fc83bf094e119c31787dd04ae095435483e1073a008c18982468093052c1e38661255616cc02b83bf094e119c31786a9011a012411784e303a2052c1e386a90cc24aac11783e1073a0efc43284a708ce18bc09f80490b66015c4d592db07c2083494a82c306660bd47f489a885eb1fbc34c82f5199633dc67a841d0b7a2c1a17ac3b9209a0bd2199cad912f62b849be8ab10bd6) (ReplayFast.packedGroup 6 0x10470381c5079501866c580990691005e04c834e8003362c0008e8b08de00447448e87091e0104703809b1a7202646f081b5002e39fc7d58c1b007a03c40308e8d087a4bb426740618846142403881590d6d005e32f8894800311bc04d8d39022600447448e87077601840208e07010e0264084847119921d8c921818f1bc206d403680f301f2306c73f8fb905620acc7468e771caa142400081f5002d01b60da809b1a72044c74380411c0e0044744806d0dc21b8c376836d03120afc2a58e8f038a2bcc2568e93058e0b3473f82b11ced01b60da84b1013634e408980111d123a1c24780610082381c043809927fa2f342848e8f1d1a07147dc8c1b13be00f403882610d6d0106020806d0945022665b8e9080db01b47d58c1b02963a42036cde100820044744809b1a72152c32284f0808300447448e8f0082123c2438e87255a3a2a020c0891d1a010420c8e8f224e0472020c0411d26044474281b301123a340088e89010e026c69c809d183600f40778397035e1ae435e82c505961b1437d8e7f00da33242be82b121c63a2a04ecfab01ed01b60d9809b1a7202640cb80eb20c613ec14e806d1cfd01060888e85036602247468e8f00223a24043809b1a72026430d82d3013a332402080e9032e03ac0a181af255a3a1c03083bb112e466411786f709f639fa0d7c05b035d050e04e8cc901d602247468e8f255a047608e8e86813b022474781090286106404e8e8b093e2ee20a1c1111d0a0b4c0d980891d1a00447448087013634e40a18c1b00b600f407781af9ff60e5a0a1c0891d1a3a3c084857d1d16127c240843f09a1044674781cb021203dc24f8b011cee022474680111d124ab474383bb1d22002c2108a8f14be3a4c9499421196e39fc8fd864b08d103de04484651d19027674684190836449c74340899d1e04240448d611d0e15c42358c1a81133a3c07b809b1a720264084857b183600f407780710d721b14044849f09a211bc24085a28113026404d8d391d1e15ec60d803d01de01c436087410d6e1bac36f86bb00223a246b08e87091e01840438e8b01d63324028809d1b16044c0d881570e9e02240e58de11d0a0e64866409d9d1e03ac66480511d1635847438099013634e42bd8c1b007a03bc03886b70d821d0435d81c9011206bc6f0408981120044744848f07761c8c2008061010e04243a782bf013a038c73f84ad1d26091c3108e77022212fa075c09b1a72065c07540f7883200447448d611d0e0eec2478061013634e404c8109087a11047458c1b1d2203dc01e80710016050c35b86ef0e461b7c2008cb7151e3a140d9883f1cee217c0e48de11b1604540c890cd03c63e340ab42118016042432786491cfe1f3c74941b98a9211b20dbc4a52181044623792308167026c69c811102261232008c09b1a720044664848b037206da008c3bf036e026c69c8099021211fc02880b3031e08c460d803d0022106421e8e8b01e601c435c86db04220fdc27785c502610846084847f24864de40138211036e004420c843d1d1608c424c8e87183603cc0a1875109123a4423f84a5094e28cc7498cb7271619242fd8622842306dc008810908fe490c9bc80270132026c69c8231183600f420c843d1d1603cc03886b700a202cc1df92bf08ce0a145194011821211fc0088e8b09361342008c10908fe490c02880b3077e0fc43a185a509de026c69c8231183600f40c781b709323a1c14e808d0132107c07980710d721b6c35981310222004410d82111ca908c60848571036f0bec7478e8d036e026c2ba8230836f0bec74781b71992111c0848c1b08060a040788e8b1cfe126c23e865f09a90f2e08481ea85f706dc664847f0add0a162fd818f079612946f0808d013604240d282c9038a0a1473b91471d0a2a3c51582fa8adf12940db8cc9013604246b790c1034915465d0838a8503306c0798402836f37840db8e07013634e40cb856f01d506de746808d013634e404c855118360a0474384230f7a37840ca81b70a5203aa140c5511836378404d8d39032a0a042df4551813615d404d8d39091703ac0ca8de088073a3474482310ac23a3404d8d39183600f404c8109093611ec26884d5083201c435b87230dbe1ecc6c587c90eba3a1c3c08e910a0a154420181ad038e32dc3698e850c1a0b2a17cc8f30ab1052e212943f1d0d03b615282c70c961cfa075c09b1a72171474580eb09163a32075ce8b01da026c69c8041013215ec60d80eb1d12483490b40eb8af6306c28a8e8b01da026c69c8041011e026424c8e8713be052c07586b70d721bac36d81310bbe1264743851505f216022efc09b1a7217743d88de08b8b04546f045bf811a026c69c804101321ef4075846f164a15240db8de08af704242b842f9813215ec17c8e070b8a362a24cc4331f8906e623d85be836f026c69c8195022a1adc35c86eb0d8a062404d8d39032a04240dc81b71d1e3a142528b0315f612622e2c46f013634e46f08195013212d49d08c1b1fc20a740e0809b021205840f3801d279916fe24d81090c5915be04d8e8d0ade15d460d45a3978233222bac3bf009610fc3bf456f813634e42be8e8b0af23a3c9568fa91d0e152421186448a5315247d444fb81ea42a20f7c04b03dd13c67d58c1a893339dc3a68e7e84c306d404c86df0dd61d3c80b920f057e))))) (q (q (q (ReplayFast.packedGroup 6 0x187c10e869c810302048d0884481031ee404088cc810750ac075408181021aa446287cd05522112040c081059a0b2a040c2cd058e0a2404380811ac60b4a040c0870106020404280df194e0a2c4c642d3858e0b341448087010602040428ca7196a309c0d4828b16460154657845b05a6433c64a850f11090b4e5b192c52611021e1eb8809010d0b3614483d7058e155422e8087810e0214453919f117d0a2635482888597226c0418087010a154c8e08822858f1aa40578289810e0204462847510c105ae27384e309ca0a242e1803681ab35046cb816b185d034e045808d01a6035439d42bf9302076c55a42b1877a4e120adc6cb02b60ac215dcfb900fa03ec0d5415b877e056a15bd06905790ace016802b05090a2601a85a105110a3e045828e85130a2414742b1806e2e84a2f42a784c60d0a147c6131022185a142c037274a0502140d04d11f1091e637836f048d09f67738f05075e388a13bc5f103c109d60a2800b24c63542130c6831701094e28f85231245091e5f6817b1b01090647c9055120108ce50c875684632fa4636850f18b108be2f085e51621086e15b92b304d50846018811b1391082e2c181cf0356023c23c406180c235ca0facc1110e2360a02bc057098107be1b88023026e011a07fc0ff0dd1078e0d984fa83a30d3497a41b582164cda04dc681013506be01884f4833b084c1054193a75e29120bcc1930a0505662cf819c82933bb45af407394c62bfc039815881e32bd48db8b1280e705e418a868f268601cc8d385f30a7d01ce1b883151cb21ce4354807307ce321c3b7407381e20a740d785b30d520dc418a8e590e72308c228863b2686145419080731f660f5c0a280f1035e1aa41b893430a2a0c5472c8739184618ec22885b3053a01cc7d983d706420742039cbc7158a00e402880550096133c6798c471e5601cc91c866281e306bc3548371062a396439c8c230c760c840f081b501e205240e8c3331aa506d6611845101e20d420d7c6a906e22c44347822316c20e3c558921f139505e60bc8158832f4dfc1b8868f0b26521c77691a701461ce41968331077e1a8a0bcd3430a2a0dc40bc8b1110b22ac439c8b07032e248c0ef925107ce2b9a0cbca9306124dfc57781d1161a4eec9818325209a09d44bf8125041a272c4e3833518f105e6354815986e62c4a0a5d37f0446282417e8c791d5214820a1c59302b6522c5e54131873e1b4208ec3710e71045617b83b8822326e418089c480e7039c8308072813b02744dc4109821214ec4ae4109971e2b3207fc099125d03de7a38db118a233f479f830f1ea103a627191ce815b0e7c49640a380ae16ca020c3391e5231147978cf11d960004214804081371a1c5c04003800635443d78d490f3a351a04cc09904ee026c1ea84e307ce0f6c45183e917420904011885101d2386415d409b8132090404d845d014604248718a3481371aa4011827702222d1c07b80ff003e0f7c02884830c6e12c426583c91bb60924389867b0136158405640ff81ee03fc18d838a81ff0264088827701e2224498a839a81ef044413b809901e20fac12084d9022a0d0407f84c70c1203dc1cd40ff89061e1c37f80ff04d5045626c801f00ae012c6c941118046026413b84550f9203a4014801f00ae012c4e48315022229041c4411183960eac5e89454821309dc22e86d5168e120c14784ca81ef2d1c04c8241057503c601882a681d732dc13e40e9805209dc22a8459016745d45d08386814709dc22e86d5130a2d1c148865901460d2a056d1c728e902761298a7a813749142bf4099813209dc04d80ad0aba19eca2f889081330bf404c8459011a200c15e82b5015a0a1c01b40998132116422a801d22ea2e6204cc09914664a2c2ab84e9013602b4358409b968e120c31b83b9099502662978023005102265118f7480e310fc3b3406f806a0084119406d81560ae2030c86917fd016ea1d82f8808343e43dd4017886e23047be4011a8ba3c3a000c1090132026c69c80111d1201047038001002e306c01e805b083210c41de8e8b1d2203cc00580710d721b6c036846f08e233249218763031e01446f08115026213bc1fb806126f23a3c21c806e80c3000402d843100c212da037c0411c0e01b4237800100b610c474580111d1211c466487630132005c60d8419013634e401e80f300e21ae436d818f1bc204540988e910016121c0308e8d0212071425480e31faa0afc28b817880db026400b8c1b00b6106404d8d39007a00042188e8b01e601c4360874100223a242438e9100c23a340208e07097e15dc74781c50421018602d84330001016e00083bd081e12a4747943f1d164e4c00b8c1b0082381c0088e89013202cc02d87170e3237842af854b1d2210ac48b405b800250fc745800109523a3c6c581bd002e306c0798e9301be038402d80111d12021c04d8d390132018435b86bb0dbe1bac3af840d1d0a0ce41d1837d1bc1018600b8c1b01e6026c69c803d013201ba00bc001021207ba000c0411c0e00040e083fe80033a1c0208e070212362c000850f0899000600080111d123a1c03086e10e621f0c00b8e8f0a96378200bcd8b00c21b84376801700da063c6f080411c0e0714084885f1cee026c69c8113013241bc8a2837721de3a1200bce8700223a241dd848f1b16005c044840480db) (ReplayFast.packedGroup 6 0x4dfc09380e900b6164c0518bb7262a10ea02dc12701d215642c9844300e6049c8d3805b04ae0224379405b8b26028c09380e9032e016c8f7806524bd016e02d812722ea00542ae4197824e3ecc2c98611032e262400a41978b26028c2218073099e1bcc43a807c80b71184112404180c6010476391a70b26028c093805b07b20e9ca43840b0272247400886aa8273521c5d08138824f164c051948726fe22449f1405b8b264f72020c0630b26028c8d3948707a601049bf92db177e016c09385d91ad251bc12481392449049e008862f0d55016e4488023041a10cc21a81270b8e17345d081fd0476016a093c89128de065c0938ba11e45065ea37826f1036489c09cca331732386441c40839e36054c799401181060044a43859301464dfc4488023234e08345df83d30272016e14089008023521c2c980a326fe224477686a901060f745df83d30272065c02d80110d1a074482582888023164c051937f290e22440418bbf07a604e43548197074a016c0088eed04120a0ca158b7719ae1e64a04941b0fba3c146cd8d030a1249aa09ccb9914662d8c0ce4083a90e164c051937f11221aa4039829f0cd2082422184cf176e1bcc03e887514650046a43859301464dfc44886a9002204e414f866901050a7ea43859301464dfc44886a90d1a3eec6148073234e4f8c10c8df9099e1d4a09cc90f00223bb40118593290e0f841ee8bbf158604e4346811d03a2412c02d8289a5de19540f4413993fa4b745bb408384122b5c09c8ab280231aa42c9948701464dfc44885b5041216d4a15828308c2118ca43859301464dfc4488eed0d52020ca3f864317320b940cb878d00210a0e23084630b261aa4a4380a326fe22442da86691dda0a0ca15808300ca0bbca3f8fb10c861bf405a8b9901ba0b940cb816500020044681878f176a029a041c5b50b26020c30987dd16c63c8a141c5b50d52164c05191a700e6110c26786f300fa095c032808284ff0dc409b93a5008d08be2f4807283ef14d403941dd96ae00920a8c59303ed050e2c485a881f303e40ee858681e32cf435840b98b722dda040c0ef010101ce13f822f01e22ab4117807301e22a4405c892326a23faa078c073028603c405c815103de062c4074073828602e419c80f1209a08341b880730b4a0a0c1258bd9003607ba0a1c023028628320a8c5a500460ce4078811d00e61f6205ccab1004603c405c8a0d14c60c1c1918a0d02a225fc14f828915fe298c4ea86ce853f28340a8897f14c62b9c25c9275024a0a7c0a1c14312450a7e105856117a6216a144ca63060e0a0c98592f482a305445314283960e08be491822f0512298c0118a0d060e2ac41418b0d01e21aa458893bb064609cc10692a727ad0a2619c8023141a0a24039428385062bfc144c0f10d524cac58842839dda08be141822f0b4a008c50691a7133a01ca141c0f1045e1aa45888ab113960bb4141802314c628340a8897f03c251a454942838b4a0ce40118073141908be57f80f104fe08bc4e5427f80462832117c50d0d5208ba0a8d2771245050e9198aee815b4de401180ad02860542041c083239108e666882a3053e337210fcf791f02152c70041f7843e0f320a5c50512dd035e0338b7705f2035a0a4d2c52171031e012814a815b009450482fd04464acc0634025815a00940a78e191d8e282417e822305060af40a4861503ed052624f8c890f5502b633c92da8153227c13f4025a5b602b40a480ad0cf20094354887905fa088c1f38099063602a42a282bd06021eac00b861f0ec2336c77f40ad804a16541af8b98804b02b414b80df019e19dc01486a90aae0a2411c839d03d61514410832d004a20f2196ccdb191e392a11cc4ab0cee155c14b859106e62e9466d83e1047215047968f6b1f020d1c5854289805202b4144849d16090a2635484af098a130c1ce8878815b19e472c85910ce219dc01493790ad22ba43548557015a2be43308289073e04042d882bc851324b414440ad8ad2396406583a1015a0a26389828886370f9c922430f813203fc01484531cbd0c060f581d307420e1a054c2ff01510bee2c9948b051644ac40391da85f317242a340c583660b140f186fb01890bde0118a1e85c70c141c64081810241ca062c08101890b4e040874e824302047fe404fa5de2572020c591146e1a4497a834d07a6010400583e5175a480c012859108663eec090840a8083164451b939b0b221a4420485d10f4a0104a43891480834e6c2e883dd086210cc21a826d0122013c64d804082430484825823b12b90b360f481d8833b0a5c8ba406396ca018c57b82cd07c20b8c56882d314ee008c517889d0ad60bdc17c89e11286055429587250a46265c55183e318fa27646e18dc5033a343a17cc06315ee0b341f08b85004628bc1698abb14ed0bde42986a917190b364a18b4500460b3451742e3804628bc1698a7710a62e340318af70a761802169c853171a018c57b82d3026e2d12031c2f7171a0b8c7ca806314ed0bde4a18ad10d522e2c17181df25750b8e4a1852516c90b4e1698023145d0b4e4a182cda5ba2d92151ccd10c4a0a8c73042cb85963bbc3278f2a859719243258ee8858f3ea450a42a9824a474a14dc1e10536164c051821f0aa10a2666d8eb3174908760fa817102f62fba043c36705c60d92040c081010b)) (q (ReplayFast.packedGroup 6 0x191c005853b045e0a1c26783e703de29e20cfc647033e08bc14384cf07ce2e4a0cfc3390c8e12c41ed843d07c60f841e881f10c7e0eac0cf85e115b22cb40118a3d055a08745549055249e26cc23c8125039e26544d042ad973e1d5493a8449024a08fe07a8502843b2b64323823f06ea26844f4820f0559067e0cf8ad483eb08740fa8dc702de31c20cfc339033e414a1e7c2bf02aa36d417d8be887830e8c141808487330c9c7944383838a45ba1b9c56306350d46116827880eb106403a4077883201da1a7c41907310d3620c8400869310641a44073885e01ca1a5c41d00e50cf625e80728663106c0394327883e01ca191c42300e50bfe215807285f7109403942f9884e01ca17ac42100e50b9625d807285bf10a403942c7885a01ca15fc52500e50a861fe8072850f17bc03940638ab2018a13cc55b00c508ce2ae8062845b1174031422788c6018a101c4eb00c5043e437810e8293506c0a4418b8402080a098c18b0261082624d85ce81db010c07641ed878208220f5c6a9044d072e9f783308127024c2cd415380460b320a5c14b02a6072c6dc41538b72054a0a5c14b1b72141c7b741cb879e141c2dd8f6c822308cc03940ad86120c1c17240a585f20c2416381110679022e1a5834d053635941a7408986de083c1b94025804a022401181868113022c89f808b004a022414b8407257a2022044cdd107460f6c05280730706022410680ad16120212052c2ff23fd0096045802526bd026625a8072804b02640458025014a521c17d40a59ba20e8c042858b03950096106802305260094052413386460b32052d2230109026601180a5184e02641498025010a163409981cb841a16b2099c08b26bd02661c1809907ba09e404584f30a7a0e2a04cc0730132018c1c781ca81170bf4145829304e6008c01280850116018c704919f0c36111c3308b472821022e14581eb00460094042808b052609cc1c78133027e0fba099c327026507ae0458073051602941c78c270046026403181850397153c9ac4133857e0ecc1a8408b8046022a07ec3411fd20a7a045c28b052609cc01280850b1a022c263840281170a2c1498025010a163416f808b04e603f4149838f0c06181c30d8661099a0bd459380630266112415f83b281fb0d7c1458293004a02142c6828704e603f40e582a100c6496c19940fd85160a4c01280850b1a0b7c0458273212223c2052c2fd014a070c75b40a5845a02140e180a510ce0ae414982730b1a07b40858402814b03f40e180a503d903f60e181eb021603f2116c40503d2077611681dc880b070c82290ef0cc103f607e82b910ce09cc0118293004a02142c684039966180a1cec56110a20e720c3c185190e061a1ffc515134604221e6c293018e02149989222830f0e7418d8063079a0a4a0c2c0c70526021409f80990ad600a40c287ab2446083417e858d0cc2463c15a41858c6e061a09fc0c704f2061405783ff013215ac0148637056e04fa1ffc18507e30cb40e882cc868f14c416683c706590616199818506360d1c5e985611fce0eba1a3c29300c60e748594185830a098414980c7010a16341a7834715960c1c643935500c50fae149928107d506161668293018e02142c68185024e0ccc191820d05fa0ad4139925b07d7321c03143e583be0eba0c2c29306360c540c28063073a0f362708fa10665031e11380c68797089c35543bb96860eba042c085173904e60428138824f0214093409d810a02721dcc085191903a604280e881670214059404f810a013a1d7c08512b909860428260857f021415f4111810a04421d3c085191d0e8e0428ba4873f02142c74133810a04ca1c8c08507210936042824c873b021466d439b810a1c421ccc0850bed0e5e04288ce871b0214464437d810a2df21b9c08513990dbe0428a1086db021458d4351810a2ad21a7c08513fd0d3604289f6869702144f94349810a17e21a3c08514b50d0e04289ee868302145704335810a2eaa199c085166d0cb60428aaa863702145c0430d810a2a22180c08516b50be604289bc85cb021452642cd810a2922163c08513710aa60428a84854702144bc429f810a26a214dc08513590a4e0428ba8851f02144b34289810a2642141c5e500e50896519806281eb138c03140c581ea03120b5c4e309ca19dc147816a830b138c0c2413f87aa0892044c18b00b20a2c098808909e604fc22b8631098612ba140c55700c508ee5e9806282a30a6c0a8419f871e2e643c9413d83aa04a40cf40c981924132087c13d0ef6140c32a8ae513ca043a112c3e90619082627f8ca283fb291c4ad8b7f03f74b745ac41d1855241520dfc3a501ae1a243cc85631d65065e16a82cc813b027410785a715ba276a09cc96713ee1be4513412794920c2455540e985aa323c0f48e28816713b4564408983161b441458131151e341a02dc773093a4daa020c5451765005610b822304525184317891d077e2edc7e28139058d00460318041024e00442c980890c22016c00a86aa80b7016c1e991a70b26022430981fb0c22118416f94870b26028c44881bf01660a82044c5930146521c044937f112203a43189175054103a6a3f82088113016c1e981270b26028c8d38089002a18cc89581fb17323bb4149408980b60f4c2c980a3290e4dfc96d88911732335c06e8a2a80b7) (q (ReplayFast.packedGroup 6 0x38e01880350b42038a059c0850166213416640e9811a08ca071c0370522329430b84a70d0903668d38084816700841a140ad82a20782036c0e30592070c02cd36500c50086056808500da008419986ab004a0164149858d016611249c640b38d5602b406c808480db01b4010833280db02cc1d180ad010a036419a80a500da0e6c0f940d9804a0e241c38273051619ec1498a3f046502ce0598293051601b4012838880db02b40108333072e0cd405281050516522432886570c360ba403689ba8043008435540b3874602b404280b30666008416e8334816717ec23780b307d60c6a059c30109be0dcc7d040ad83ba1aaa052c4b90669006600c8f1e8053235c7f4890880431aa40128d370d52009429c827700fe02940578115015a0c3c01480ff063a00844928aa7184d02b605783d70906131c31581a8814b1aa40128539115e0612050c2cd025e0a7a04ecc7318ca2fea045c08b1c7a391c17d8c088117022c193834b181d022e60282ff1c81017e6758ee9054a39a2020cda102d2389200ccf270a9637ba006c00b023a0064005800d0b221a341f383d907da0f8400a81e90432091401b867d20962e8408f92f5074a07e412b92ef047a1e3478440199d8e164434683e707b2002c97a801900bd005600a80410d520872020c015009e01045d3827e80830054027804101e2002ca1f808b01be128498e81650e6a0132045c015009e010404580f1001602744958735037650e424086a9260e06aa04ec015009e010404580f10d1a002c2ed82050d5202741e883d5099d027601b8bb3209614ec06d94390902068a045c0f1002a1a340058a07287e1f6a027c04101e2013c2188c2b009e03c400a843d08623eec34686a907b618fc0f887ab1f56002c0dd8125217a225404584a125864c742ec8d690b3a124c12a934310d609648f485d304360272045c04f087a005407881bb008210c434686a907b607c41e887ab1f56002c85e808b014a166405040a5889e5142050c1f110d648ec5b481251f7618fc0058c15263a17646b4859d0926095415e8b990ba60276121824081170054027843d2685013e027849f002a1aa442e8572809f50fc0f4808b009e0222045cfab047614a4045809d05f638ec2a58dd4813b2fc42a58c068117303417d8e3e811325cc1438412809f1aa400a4041802a0f8c1f486a9099d005600a8041099e0fa423d821d010a0a1c07884b1287e0df4615825304664efc1be404188620f8c0788c2b06360054020843107a20f8c21e843f01e2013c1ed910b0475013e1ed8b6903e212c4005916f009e0a4c29383db03e2158c1d781650a46370c93f8230809f0f6c9e18332808303c424e84a10bb2092c24e80df002a087404283af1f560104280815f009e0a1c15483cf06f9013e1e880df0082057c28080551f5603c424e84a10bb2002c1228bb3009d01067d583af01e2127425085d901be002c020808907c605941738fd1048a2762044c01501e2133c12283e902f1010621e8544802b065c020808b002a007402580550112033c06f8167075e15140f382e6811300541f6808507d20084020819701e2288c2688f750142008c258821301ea0a04223813108e6022200ac0f1287e30ac04e808b00821eac0cb80230962288c06c8f75002a0eb405280852872444c5db831f28c20a042e982930b1a008c0d7844b0b5902960208374802b02740cb8a231eea03c4a1f8c2b011601043d580230962029404292f5002a0e74045804101d1029601185a52872444c5db946105020a4c1e681ae813b022c020802301e20f9c23d808528c20a4c2c6943f18564c5414085ad014a061418d84e1013a0b32052c261027202b433784e10635013e1d781e905aa0764280804e811703c4115819700820d6404580a500160f545d687c904961a44a1f9315284a1764140892b0c6a132c0ae836b071e0e9c1d783b3016502961258691001650fc10c8a8328722cea045c24b287e022a020c04107d204ec1af86548117176432e83c88083002c0cb802301e2067c11a82490496091414786750cfe01041df9461052604fc14a838b03d602142c6808b25d60292147c0f1033e09140cb800b287e010432c83c30ba9067ea1f8b7301e1065e078800b087a0f8c218819713b209145b9419787c20f6c0cf80f107c610c46158023010a13141e8843d087e12c40058213037608cc3e4822b1062091401b8119032e0eba109c68528c20a4c0d7c58d0b5a4f0c044419f887e03c417e819f04d609c412582d4833f03c41f1843118560f8404283d1087a10fc005820d1006084c4ec81bb02320ebc0f4922303b20a4c11582d482630fe41b7829b23ea0a3a078c19f01e2087408240f18046067c16683a300160d0407881eb0782021421e83e30b1604c497583428263276401181af062e0d1a078c19f0682008c16683a300160e9c14f8375078202141f183d102620c345c8924f06860cb401280f08263008c166813107df0eec1964375853e008c25883e7018e0ccc8fa834282630b3414184c5099a04c45c88342826304c40c3431793b20c5c09f40c79dda031a0cfc6a9033d0ab6516829709ad067e0cf84b115be2dfc4ad8523237508761f08c90833f067c10e82ad0bc24d0c54042ad843a067c15683e1268629f2156c21d033e191c11784cf07ce4d0c53c421d833e) (ReplayFast.packedGroup 6 0x50b40f781a30d52047420981d7045e3ca202fc021023250c429d90bd01963402021c02100723894792817102ee36846a59343219100e601080390d1e040c01186a9258a506ca1793a101a207140e1806906c20d94153824b04b64f1c1778f2903de0b2c5ac80631bbe291a01cc1e92742368401c81a11a9605b47dc8f2480730084a1781c51e4e4e846d0810319d6017c01c804300fa39a4220843504ae3ca47928fbb1e2a000428385bd16ed017e67593a11b420174a1781c31e1207147938def035a07a40c781390002095c12d8f291cd23ba4461805f217e03b416286c90e7e1b0c7958ec50c8e0b4c17785d10f6a3d6209cd42f03863c240e28f272742368419d8fb91e4a141c539413380d605d43c590c91a9504c61728b34824f449c093412983be0b940fb8586822b07dc129893e82130b942c3410581f2291c5148a0111f204141ed8a130972148c8c54105945223e415f80f9148e0b9428d40ff81fe29b45a089330a560bda07fcac303b600841b88023028a07a43b28d2a81fb0dc401040ad85e202b207cc6a9004103de10789e70a6e26da074c21b1eba0e1c33d823281b341f452740c981ce1fe2063c5bb259e02ee4438348801b0084354800c81670a1c39e4097830a025c78d40ad804607a420981451a5502966d48f350a0e3cc204dcf310af23cd204bc2ff1e29025631d8159118d023e29185631c9502161298f1680ff3d947bd832318d10116123878d01ed008601186ab035601140638020808b008c1a0808f008a01fc199831b053e094c04c918a80ff06ac1f08020808b008402291a700fe023c0d5802101ea0f640124045835600841ec81ab004201fc07a80e903d6023c04285b1020a025401882250466009425290c10346011455c80cd0196446466b80ad075e0b542988178812b06ac010807f01ea03a42054085835601fc07a80e9035604d4205802080ff0214047802103560dcc03f809506da0a240ed858307c2026204ac08500fe06ac010829f268a0f84129408f80420f9c0d54085868600840d5832d010a0c6c1b981eb09c2060c14f4085865a00840d582cd01924134186834501b20e6c1cf402181fa06ac18d8333010a0e9c04780a5066a02cc5fa83430042008c19681f302120b32047c1ab012e0d0c010832d010a0a7c18d80fd06661be407a83410cda0ba41d383b307260e541c680ff013603e40478095022a066409281bb047e198428a8433056e0ae42c381e901761ff471d4115868203f41998085053e025c1a18021065a06ac18d86f901ea03e41d383b3032a0de4192815281f3067c23b4097853a02141d380fd0682025c1d940b3825202161a080b3065a021407e833306360e3408a8395072604c41db83af0a4646ec07c92510966054c426812082630f941a04115875e3fac1a040ff868203f404280ff06360ccc129809900460b342c383a70166045419640ff827a04c405981330782021414380fd06660d0c07f8335053e089c09c4131826204f609983c1010a0a1c010817f0a6104ce0998373013602142d4831b04a61442099c0850266008407f85ae8267021409e8133027e3a941d1413f813608aca308531074a3f1479f413d81fa06ac126833308e6111c10c4133810a4a9414941279f8a082a08ac3f9078e03fa07ec02301fa008408a82cc81fb054c07e8341053e3fa40d5831b07b6094c07e83a7065a0a7c1c68341022a0a743558647072a0e4c2c0866d2316159419e8120822b0214426834281fb054c0598321010a0cb409381d117120d0a04dc0fd0166054c099809b06420fc204dc0fd0166026c298813d02a641540d7834081370c6c0d580fd0266054c19086ab027e08ac09981ab01fa054c190813f068206ac1d1809b010a162c09980fd02d6054c09e83090666142c08a413d81fa02cc196413381fa02cc098c32d068604c40a940fd81fa008401182cd07de0a7a094c34100460a7c1d781d50d8e04f40c940fd81fa04a404bc29f06860ccc04b80ff06820e3c155827303360dec011832d05c604ca07fc34301fe0212113d461088e4dba094c22702520d0c042866b02a5089e0d583db05ea0d2c28d417f80460b3419a9497041a0fe2094c021065a008c166812907760a8a094c3fb0042089c1d18023059a06ac1ed822d071e14c418d829f0496460c1d7814d0252075415f817e845b008c1e382cc844f06ac1ed83908437079c164421981ea4c5410542139eba3c9a105c0f5050107ce18d833307720294291858683cf03747f741dd845a120a095c22d06a208cc33b812a835f04949a983b283570c04264831a8213042482a419f888e08ca039c2a1045e01ca0cbc28710290366106820f01b1042609280f5047e1454084824d08e6111c6268280803313f400c8280830f0d6c1938f191bda152c789405b80b6133a0c2c18505f60d2c61f418587323112050c6790cea175c2558a82804b08cc9ef806280431aac0c28025004234dc0c340218d5600840128d37059a0e1c18280a10649061635580250a710286050830082f3388461c860502ea057c6a241699b423c940b98171187e3f3c71241519c8a390c2a58dd88273488c14941319ce2021208ac325024a082c28183ff013102b607a87790d2216641f6890b044e251a03fc6ab004201fc05680b2820b0f2c05940ff841e054a059c0230165)))) (q (q (ReplayFast.packedGroup 6 0x44b414040a390ba3dd426b849b0501024e05e80190cea074a037d2c500ee506c05e80f91f6a008c02282ef0e2e430400c867503d21d9c08190d7070e01bc1348251006a105c10086730d6a01f40c781cf00ca09ec28180d70766019c565406580ca08e43c78ee480df01bc31e84170059019611c878f1cce3c3c78880ed19cd011605e80190cea19c49bf80a3008a396404983d3165e01949628b99291228b45814065817a006404980f900ee19c496d83dd00e200141f080a30046039435f8065016a069c05693ed1165039605e809301f201dc00c867125b60f74038800507c24dfc33a80450e26028c01180e5145a0a5c8b580b52206069c07580ad03ae1caa072c0190cea0e1c0224093803219d40228093070d02660f083371731024e03b80f9017a0ab40888a2d0a6501c631f8a0f00e1011605e83a500ee03e404983e107ce286410e8005008a026408b4093803219c496d937f017a01dc07c80930c760a6407280e90d12132435740e9874a008c00c86710b6608347888ec11e0e17f4521904d21b2292a072c0f900ee024c31d80bd074a50ac3e4800501ae3c147878f1101c319242dc8ba281af1a243cc86af0a2e3cc478b85b91e5d024e05e83a5003219c496d85b326fe01dc07c80110396335c1df942b0a520384342800507ba011407282151e2d011678283311e1500b61d2802c80731fc4500401f806a007c5cc400f801e011401a80ef07e9003e0078038805b035c3cc868902963aca007d37f2226033c0228107019645bc01a840f01f6033401884830372003c131816101d202f412e84f70c8606fa007c0cf006a0114083911301f6120c0dc840f003e00b401886cb019e032c8b780cd00ee0064321800f00ba024c1008167037d011602280bd006a007c0168ba111b1011607c8113019e044408080352232104408580cb0062058408c851906c603c405e80448233044401a8031005a0464077840b01e2469c1048044823300d4016801f00ba2eb42cb836a822f270c5324113819e00d420780e880ff01fc0898c5b066231b2089c2df064e3daa085c10b0206033c01a840f01d20442077c2170c1103a602087da81cf2b2c538893b10262a7a072d23f0d5d03267bd81711b7d00863d18020818b07e401040c1823a008205ed343004101e669a802080ef3eec01040758d420082034c69f00410176347802080831a34010403b8a76008200cc6a70041004e3528020801303fc4c340058012008c00c801300f200ec962942f274207a486081c3044a08ec0a380630cf608dc9d680050f1a20da01dc03b0032008c11d8041044a229201dce250076004c00c8023000a23e48ba85731e1206b40e48def1b42045c02e878d06ee063437786eb0dc60b3c37b815700020c1c12d8ee903c60644192405d8042002402e8012807700840098009007601762209342807737bc00282971e121e341bb803b1a96037c0b28da1022601740d98485002600640c681910dde03141678ee904b6000201dc009002601e400c8005004601a414b8f090f1a01d40a380f5007608ea03ac033173101a601081372862080c112803b894a08ca009c02100120064011800d0a76004c0208225114a004c0048019001a3c9c112803b067230fc0028fd91b42017c6a5803d081a402403a405f80460aba009c01320ca3892009c021008200240f3803b0d520ce400c800d0a7630fc7948005004603bc03b86b70e461b7c02f871f262e41b48f391311b423cac78a81b102ae004c179405f8672352ca198f631b4100ee01080090032003429d8023000a00ec0ce8f090f1a0104021c87501d2159a01dc00900763c5400c800d187e00140118f27044a0abc0b18d4b1b4200f40de850f19a601d2020c1e927da389201dc009003210cc006c0211f761a9c22283110ce650ac140400980123c940068f1505ea3ca2006ca1900423eec004c53f001a002478a8185003214cc01cc8750475003601092290d523ca400c800d024e3c540c292cb1f7206a40448e24803300148ca821280133f14002912d06fe3c9a002c039187e00140048fc5012d00260048e25000a00ec01c824f02d214fc96284fd00320e0c119403b801238940e08039187e00140b08033258a103c04b4009804600e461f817b02ea1e2c0048f24800b00e461f8f290016001401d80411b4205cc2198f2480830084a0d92c50e2e22d4347809109222ba201dc021004600e461f8e2502ea1e2c0998d4b026e04644528144800b008c01c8c3f088a001471281750f1600262698d4a800b008478a8f29000a16e479585b50d520bba002c0210072111429d80411e2a3ca40058c3f007616941ee834f0e8a1d2c39186c1000a0d3400480c90ff233ac07280ef2486389440392db0292150c161400580423ca401c84450a76010401d85a5069e1d2c36087470dda063c78a8c3f018202f424a87f91e4e00147ae81891bdd01060118039187e07a40a28e2502ea352a01dc039088a008c794800b187e00ec6d084d31a9605d471292c52836430438b8fd9116a3c9c112809119c100ee010818f0072111429d8023187e05340b7824f1c4a068498b92b119d611bc073803b22b2032201cc0430882010c01c805f008248a46a5405f8046010c02f8d4b0072389403481df158604b450040698042008c021805f0072389429d803f2596) (q (ReplayFast.packedGroup 6 0x34054811f21fe037c47980690cfa00f438590c90e2e31f42c885990c82013c06580190b960194037806c80cb00240b1803302ca00344798c7d003a0374054943b00c6145401d85dd15861abc9ab404f8066007400480dd0152032c47988d3016251343c4879b00c900f6004816300660074018816501ba0034054806921fe037c08f81ad0e2e432400c82510c862ba400080eb0f323c4461c8d451e0a388424b82d1007a05d40404019801a0024220942c80130064027800d007608340118441001207a405f88f911ba0ca409780fe8013002400c800d009e00ec2d883d300e20f740398069209501ce1118229279901c6011840b27e249cc13a406d830a025c076404f801a14fc004804581f2011200cc00925ea013c9bf830b00321532027c00925ea00349bf832a808b0f9c022401984a20334299400b83ae34aa004c04f0032002c004807303be01e4150807114fa0a0c715806d1e3501e602780f9001601cc0ef800d0a2a04245bf4073927e013c00c800d0a2a03e44ad82e500e501de28a8fda80e30a840aa8d9d1aea01b69628414809f0064011804f11f228a451c89f502aa369c2f080f9148d013e006803b0032013c499894b11fa24fc26e8536809f003401d8077001a00ec02792dd14d9013e006803b0032055496e8da701f2021200cc009001a008c00c803b16ee2d4c4a992dd1479006600c800912a50066005800915022ddc0ef800d02aa14fc6ba90651b4a158c11d400b9596243c52e8009004605540068ad9140216dc96e8ac3007603d415080b51b3900260068023001200ec00c800b009e2802005c023003201c40068009007603e403b800b14da4b744fa400b83be003401d81551b4e35d4a0d81e920ca4b140498da51b36158c1a886411b52002c96e86af13aa0782005c00b0046291c01c864904f2078400281cd00d901de0118b4114522bac539401980e2002403b84b10046003447c803b01f2145447e893f1266252c34584dd23da1614092876512ae0a342cc81dd088202bc4a0801880ef01dc00640718012003401180f9007601c403bc43d000901c60fe83130972284c58b92dd1639013e56592dd1585002607c8009008b133c0988004801300340048045009e02bc9a4404f801a03e41f4804f00fa006422f830322aa0b5c5c1404f87d2003407c80cd0a020aec31c8019804609bc138824527a5002607c800d0a2a008c038804f003200247ed8a252472263a00cc0f9009e003428a801915aa161c0ed899e809f0014645807700f225cc0274079850e4fb471540779916104c027c04f1c5501c617281e9082638ac1a582ff1c463004965877280df20cc42484d6808b14fc0064019801a14540cb80ff1315003603c80190ce602f4006800500de01dc07c843f086201147ba816503b201c40418f2c80e34654038872f0501020e6d28f190a1224fa038c43112a64654140849b08f6038491d82b900e1011603c800d000a10fc02284ef003219cc07c80bd00de01dc01180dd019607c43b3846f08f612041819315053a309c0a28079003219cc140806f06b61e6c64c8ca10ff21ae4362809f19da32e42bc8cee808b0034002804500ee03e404d8f2f0146020c04a40a381e22d0204dc079001a0014037807701f2026c5a083db01e2442c71585791e65026e00c8675017a0034002806f008a01dc07c808301362d4c0428f33093e06742f686af1e1d026e2bc8e2b012b2d4c042cb590bc22d32041c079003219cc05e800d000a011407c83db03761c140f8910b0e5a057c00a808280f302f403c807715b201e456582a1001a001403c8acb00ee3a7c0424079812a28b40068005052e01e204ac00d000a01dc74f806f012a09f493582f514cd025600680051f560034002810d012a01bc022807701f20064339885d03ca028c0b281d901664654799409580ee286407c807717462dfc12982a11e2d019e0828964801b03e405e84b1001a019c04a806f00ee005c9cc82972212029400085bb013638b2052c3a503161b5a04ac0bd09620674006806f0dcd019e00680f9017a01bc03b8ba3012a019c0ce80fb1e1e1924788409598fa43fc0eb8e2080cf03e403b80ef017a2e8c5bb800d014e029404a80b700cd029e037807701f202e432480a6817312c44a78649002d00360378077001a3d7405c8ce11e5a15f471440b9801a3d7405e84b100de011405c81010f26178400b410181de0e3c00c8675017a01dc07c8100817300341c780ef003219d405e807701f202e4080c3851f16040421a910304de4c7c22f4101817a01dc7c584b1008a03e40119363088a01ec07080eb0c760b8440485ab060609a205ccf5d16fe1e342b185231e59003607780190ce612c400684350172018a070cf8b0f6a03aa05cc0f900ee03ec05c8f171e5e038479840b9817a50ec07c807701f601bc080857d1c4638b46ba8509017104062be8e2a81f7079c8f340ef80ee286407782f906623c6a077c07714323c5c1a58f2e81db14cc61d40d789ce139434d81e0812728b486b406f80ee03e40118019017a19cc037809305de1c5c0f4941b258a430403180d7260e22541ed80af03521ddc98b8251082e06fa06bc07701ae03a608880e5820614ca06bc077003219cc96290c100c602f438b80f905de024c037872701ae10d40df40d784ae096c5b540b59f8a) (ReplayFast.packedGroup 6 0x133c008885d1eea016c00a800c8067004407c8a19022221742678f7501e2003623d800d041500be07c8011000a036c074400187c24bd41ec8000803f3a647a48f511cda3bc479d85bd28f6193c05d4009801203e41f183d1000a007c177823f258a0f6c07c8895005e070c0e08b99070600140018727005206fa017c0f907b62254a178444803f0f44002801e80130f440028009003f4b1420b400987a2459427f83e3000a002401481030006008c01781e9026a3d7414290d7003e06fc07c82ee805f08ec0db823280030314000402984ba0002013c0750001007613280008037097c000401384c60002008c0130001002600483db07a20f8495880f91129002600483e71f9e001400d8111036a14a4008401b800a08ec4008110801300147e78009022100662b1807e801300247e784ff08f60054400800d046500267e784ff270e08cc00481b500230054006c21f013a0c8c00c40099f9e00140884007808245f2002c001002601040f493a5258a506c00280f9000e21f400485030092139405580af176605ac12294448013001c01181e9274a00140d0813b026a0024006828510062f6a006c009000e01040f48135027600147638023274a000c01a83d513b2056c5ef4009808207a400381a1258a4e9443e941b000a03e432093b7077a0042003c0051d8e008c00680030126001c004931718e9004600080412096175c40182c0801307a4002800301261c5c00680071d8e06a405593a5009a0fdc020800500464b1400180f9006a00cc0139437077a20249db4007a83607a4057928d077e06a401193a500aa00240038998801b07a49d280030126506c00280f901b622541ed80af0352008c98b800913320f7c003d3170082001c0a340098002010412f822110064a64003cb990e16412a002c00101fa03e4003832f258a4304a0d8fb503d215b4004800507b6043c0064009a6da277447385230011003607c8007008207a4a0d8fb5000a15b41ed83e313b2091404992c5003e21f42eb87db2182195411d851322724894135806b024a09040e7817d0302036482a800b8a4628a2002c32f258a430408a80db01ca00140058acb121e297456f815505ca36f2005c2ed12b62a1c5bf81550013499c11d400781f2073c0038ac316b21b1c4eb400780061c5c01180f928363ed40e780070012239c363895a801300240058aeb1451002e29692dd02aa291c58f89ae801327d496e8a72800f008c4878a0125ba2b2a002c005000e3bf41638c32800f0b7c17c8c36800b30d477c82ff1e01000e07e80018006000407c80090496024413682eb000a0d8433293330632206c54180a122320ea491382db227203441e28802800b0024000824b000a000c13680910016001c82d913306aa1664610400b81f2002401180d1038e057446980c118be200c2048046800f002402e836101861fd2002c7190011000e006844100020024011803f0182011a000c01b01f2003401d8011004600042699433015a4cac0f480230bfe002a000c009001a006c22080f900760044011800111d208dc1c78267004607a405680bf265600a2000c009003600342208433087a03e401d801100460004a0d81e7000e000c1828319055e4bbc47c88a5015a17842ff83248007002402e80868003000400d800d088200ec07c8011004607a405680bf005d0006001800106d1000e0008009001a006c2208433087a017407c803b002216940118145262e4fc408d904b18ea1e7c095836706ca3d741d49141239a3d6c3078357095e120c3df827080030024006801b00ba03e401d80110b4a008c06e80df0c86000418c879f21760d940e183a10246051461381a708fe266a000c00900ba006c07c800d0882170406e80df0c8606b4068843300a610f4002803b0022169402f8001000609c41068057106a2f2c14e8679062a0d4c98a888d05021c04809835b003a03cc06a838125e60b146708f9d0241000e006801b0076002402e80f90882170402f80110046000c01381a903d202b4977802fa656254a001c0cb0012006c07c80dd0606003422080df0c8610cc21e803b00224c541408003251a06a49d5805124624b4400e92f319c2158c75285e116fd00768ca89011be63c341bd8ec88007001401181e9015a4bbc00391950c923cd2000c0dd0012008c000826f01d609b41b082e918ae08345e593ab0bfe000a00dc0f9008a001400885a50012017401185c1003a011c01e801b005600bc046803f2592061a022c0110b4a002401184cf0fc6011a008c00d002214fc022804e8023019407c801112b603e4006803b004607ec523401180ca0044006803b00ee24ca008c04f00ca03e40118069140228f43fb81df002218ec521861d1c5a419479a875b177d0046011800d0076287c28a85dd002101a6006803b01f24b74034800d007614541ee801117d62c5a034cac303be003428a863b0bce3cdc2c3864f27ad01960068515004624fc514806524422d02032cacb127e03e45bf800d007604a2027c00d0a2a008c027803b00ca24dc59c922114410196006804f0076008c4a58b4d25ba28e2027c009004622a4023403d801a08ec29f401d8012008c0a78046801303e400440199ebe3dc42a58dfc801300240b1816501be047c06e800d11e601a433e803d0b3219045c1800902c600cc00e816501ba))) (q (ReplayFast.packedGroup 5 0x287c9308a28800f000493a8007000629b2003c0070a3a48ba003d275000629ca000c003001a0e94003800100220024620802307b603e400a823f024a003c12082d90026007456581df1c6e3454073401385b2148c009801d005210d400f400f802203e4001800107b631040048007001a005411f812501ea003c06983d107c6008c1f080270f1a1a243c980390a4608ec2b0884d1fee1e3c3f58bb3040a07fc8e28816802b0e947ae8014801f000c0068007000200440048c4107b6003c7ae80f900220e9400ad3990f1a1a2408b808f0ac603240ef84b915bd003e00083db07a203d4012400d801a00a400e8013000e00041e883e30022002401183e1004e03e400780d30ff613dc5d08c1913b2281c33e81250b320e2c7ad80170032484c033400f8002003421a8029003a004c1e883e30046009c07c8011001e005428184db0cee19ec2ed8e590c76320c06b8019800e0004008800900460f8400180f9002e2e6c03380f707f1005e32681d7265625ca00ac02711d20a140a08207056a0782007c001001a01ec00e801307c60f6c0088031005630644ec82111ade0af2006c00700020f441f180110012000c620802307c2009c07c8445001a0e3c14b819d2206003c28182b317422cec33e8fd30b8e04d42c4859904761ccc00a820d0036005c9f6864c802f16b45cd401584d60ba400a8247110607d400b864927da054200bc35d018e018200ac3b1121d003e008800700021114001800d052e440c1e883e307b603e433b867b09ce03d472c803701c6062c60b8020801b00041e883e31731001e00083d107c60044004800318820f6c07c81f1221618fc7d580150756091c0038b990f19001e7aa8e370af23d42000c007001a4b2c014801114321dcc00082b10769001e0068013003a4b2c15e802900060044620802701f214cc02580cd019e28b443a800f2252001c0168019002e0f648d38295135500661ea8b98802f004407c800d0a66003c01f804b140e000c5168013003a4b2c15e802307e613e41e18098801b000c0088c41005e00cc000800d002e00ec01e82e7048e4e1c0f6931501f2004411d8019006900f601d80f9002208f4020807f007a46549c3823e808300447ae80f5047e4e1c119403b8006004462080f91f8a00ec11e9127007b004410591951efe3dec1638c68807700bc00882b105cd00d65b7828716fd005e0068003006600040088c41005e03e41ea83e9006a445c0939125052e005c01d82d917321a240fb856318da0bfc7bd403b92960a1c4ad4035801a0fa407c87e300220f540198001005e009c04587db0e0600dc60c89730112050c825400d81f2) (q (ReplayFast.packedGroup 2 0x1d945618725067e2a641c7852303be4bec0064005800a001c001800100160e3c0928765007228a450081df034a4bec96290c100b10016009800f06720014005809305de291c50080111ea200247a940138002001c3b281250349003e00189f4801b00041c3867b0086018a004c6492375001e01180070002) (ReplayFast.packedGroup 0 0x3e400180011266132449f40038046000c0008007000a04b45368b41060e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35779 : (runProg 6 (evenMask 217) (s35779,get4 s35779 0) p35779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h77 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4348,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5351 u63 63) u96 96) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z6783 u28 28),Z1788,Z1788⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7393 u77 77) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4617 u63 63) u107 107) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R Z5502 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u98 Z1963 98),Z6890,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z3020 57),Z7581,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),Z5698,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 Z2177 98),Z7018,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3500,(R Z7728 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5010,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7200 u116 116),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4020 u76 76),(R Z7849 u116 116),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4416,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R Z5384 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1826,Z6815,Z1826,Z1826⟩,⟨Z2832,(R Z7444 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z285,Z4680,Z285,Z285⟩,⟨Z1079,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z6917 u77 77),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 Z3104 128),Z7613,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4847 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5738,Z1288,Z1288⟩,⟨(R u48 Z2248 48),(R Z7061 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3613,(R Z7755 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z689,(R (R Z5050 u63 63) u127 127),Z689,Z689⟩,⟨Z1591,Z5866,Z1591,Z1591⟩,⟨(R u121 Z2551 121),(R Z7252 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4464 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,Z5413,Z943,Z943⟩,⟨(R u98 Z1859 98),(R Z6844 u28 28),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2875 u127 127),(R Z7472 u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4720 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5615 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,Z6942,Z2057,Z2057⟩,⟨Z3359,(R Z7643 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z487 u76 76),(R Z4878 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1368,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1368,Z1368⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7118 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3696,Z7781,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z736 71),(R Z5241 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6732 u77 77),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2632,(R Z7285 u116 116),Z2632,Z2632⟩,(R Z4204 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4551 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z5452,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1911,Z6870,Z1911,Z1911⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7512 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4775 u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5652 u63 63) u96 96) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z6985,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3424,Z7681,Z3424,Z3424⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4940,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1388,(R Z5793 u107 107),Z1388,Z1388⟩,⟨Z2401,(R Z7165 u116 116),Z2401,Z2401⟩,⟨(R Z3974 u76 76),Z7822,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u48 Z778 48),(R (R Z5291 u63 63) u127 127),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u98 Z1752 98),Z6755,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2667,(R (R Z7322 u28 28) u77 77),Z2667,Z2667⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4366 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5360,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z6788,Z1794,Z1794⟩,⟨Z2757,Z7416,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4626,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,(R (R Z5508 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z6895,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R Z7591 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4833 u76 76) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),Z5702,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z7038,Z2198,Z2198⟩,⟨Z3506,(R Z7736 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z621,Z5019,Z621,Z621⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R Z5834 u63 63) u127 127),(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨Z2507,Z7211,Z2507,Z2507⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4424 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1836,Z6820,Z1836,Z1836⟩,⟨(R Z2849 u63 63),(R Z7450 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z289,(R (R Z4692 u63 63) u127 127),Z289,Z289⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5580 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),(R Z6921 u77 77),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7622,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z452,(R (R (R Z4858 u63 63) u76 76) u127 127),Z452,Z452⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5744,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2253 48),Z7070,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3647,(R (R Z7761 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R (R Z5056 u63 63) u127 127),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5871 u63 63) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z7256 u28 28),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4470,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R (R Z5417 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1879,Z6849,Z1879,Z1879⟩,⟨Z2884,Z7482,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4729 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R Z5623 u96 96) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,(R Z6961 u28 28),Z2069,Z2069⟩,⟨Z3376,(R Z7649 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z491,(R Z4892 u76 76),Z491,Z491⟩,⟨Z1373,Z5775,Z1373,Z1373⟩,⟨Z2295,(R Z7131 u28 28),Z2295,Z2295⟩,⟨Z3795,Z7787,Z3795,Z3795⟩⟩,⟨⟨(R u71 Z749 71),Z5253,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z6741,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,(R Z7290 u116 116),Z2652,Z2652⟩,Z4244⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4580,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5470,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1921,Z6875,Z1921,Z1921⟩,⟨(R u57 Z2945 57),(R Z7526 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4787 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5663 u107 107),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z6994 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R Z7692 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z547,(R (R Z4951 u63 63) u127 127),Z547,Z547⟩,⟨Z1392,(R Z5803 u107 107),Z1392,Z1392⟩,⟨Z2412,(R Z7172 u116 116),Z2412,Z2412⟩,⟨(R Z3990 u76 76),Z7826,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z5306 u63 63) u127 127),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u98 Z1756 98),Z6760,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2672,(R Z7342 u77 77),Z2672,Z2672⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z5371,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1814,Z6792,Z1814,Z1814⟩,⟨(R (R Z2766 u118 118) u125 125),Z7425,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z261,Z4636,Z261,Z261⟩,⟨Z1067,Z5527,Z1067,Z1067⟩,⟨(R u7 Z1992 7),(R Z6899 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R (R Z7595 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R Z4838 u76 76),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5706 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u171 171),Z7049,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3522,(R Z7740 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z653,(R Z5027 u107 107),Z653,Z653⟩,⟨Z1554,Z5855,Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z7224,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4434 u96 96) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,Z5403,Z910,Z910⟩,⟨(R u98 Z1845 98),Z6830,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2854,Z7456,Z2854,Z2854⟩⟩,⟨⟨Z294,(R (R Z4706 u63 63) u127 127),Z294,Z294⟩,⟨Z1105,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1105,Z1105⟩,⟨Z2030,(R Z6926 u77 77),Z2030,Z2030⟩,⟨Z3322,(R Z7628 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z462,(R Z4866 u76 76),Z462,Z462⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5749 u63 63) u127 127),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2258,Z7076,Z2258,Z2258⟩,⟨Z3663,(R Z7765 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z710 7),(R Z5209 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6717,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u98 Z2596 98),(R Z7263 u116 116),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z4104⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4484,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z969,(R Z5431 u96 96),Z969,Z969⟩,⟨Z1897,(R Z6854 u116 116),Z1897,Z1897⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7486 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4738 u76 76) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5631 u63 63) u96 96) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u112 112),(R Z6972 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3384,Z7656,Z3384,Z3384⟩⟩,⟨⟨Z499,(R Z4896 u76 76),Z499,Z499⟩,⟨Z1377,Z5781,Z1377,Z1377⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7135 u28 28) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3821,(R Z7792 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R u48 Z768 48),(R Z5268 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u98 Z1740 98),Z6745,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2658,(R (R Z7297 u28 28) u77 77),Z2658,Z2658⟩,Z4256⟩⟩,⟨⟨⟨Z163,(R Z4592 u107 107),Z163,Z163⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5478 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1928,Z6880,Z1928,Z1928⟩,⟨(R u121 Z2955 121),(R Z7537 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4794 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5676 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R Z6999 u28 28) u116 116),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3446,Z7701,Z3446,Z3446⟩⟩,⟨⟨Z553,(R (R Z4978 u63 63) u127 127),Z553,Z553⟩,⟨(R u84 Z1429 84),(R Z5807 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7188,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨(R Z4002 u76 76),(R Z7830 u116 116),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨Z811,Z5323,Z811,Z811⟩,⟨(R u98 Z1760 98),(R Z6764 u77 77),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2680,(R (R Z7358 u28 28) u77 77),Z2680,Z2680⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4400,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,Z5378,Z895,Z895⟩,⟨Z1818,Z6803,Z1818,Z1818⟩,⟨(R Z2771 u125 125),Z7437,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z268,(R (R Z4646 u63 63) u127 127),Z268,Z268⟩,⟨Z1074,(R (R Z5550 u63 63) u127 127),Z1074,Z1074⟩,⟨(R u7 Z1997 7),Z6905,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7601,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4843 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5719 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,(R Z7055 u77 77),Z2244,Z2244⟩,⟨Z3547,(R Z7751 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5043,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1564,Z5860,Z1564,Z1564⟩,⟨(R u121 Z2544 121),Z7244,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4056⟩⟩,⟨⟨⟨Z35,(R Z4450 u96 96),Z35,Z35⟩,⟨(R Z938 u20 20),(R (R Z5407 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1851,(R Z6839 u28 28),Z1851,Z1851⟩,⟨Z2864,Z7460,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z304 7),Z4714,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5608 u96 96) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u48 Z2044 48),(R Z6936 u28 28),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3352,Z7634,Z3352,Z3352⟩⟩,⟨⟨Z483,(R (R Z4871 u76 76) u107 107),Z483,Z483⟩,⟨Z1341,(R Z5755 u107 107),Z1341,Z1341⟩,⟨Z2262,(R Z7097 u28 28),Z2262,Z2262⟩,⟨Z3670,Z7776,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),Z5220,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z6724,Z1659,Z1659⟩,⟨Z2619,(R Z7276 u116 116),Z2619,Z2619⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4512 u63 63) u127 127),Z88,Z88⟩,⟨(R u84 Z1001 84),(R Z5440 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1902,Z6865,Z1902,Z1902⟩,⟨(R u128 Z2912 128),(R Z7502 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4748 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5646 u63 63) u96 96) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u112 112),Z6978,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3390,Z7667,Z3390,Z3390⟩⟩,⟨⟨Z515,(R Z4901 u76 76),Z515,Z515⟩,⟨Z1384,(R (R Z5787 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z7155,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨Z3825,Z7818,Z3825,Z3825⟩⟩,⟨⟨(R u48 Z773 48),(R Z5279 u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u98 Z1746 98),Z6750,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2662 u116 116),(R Z7302 u77 77),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4268⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4611 u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1041,Z5494,Z1041,Z1041⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z6886,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),Z7569,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4798 u63 63) u76 76) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1215 84),Z5693,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z7005,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3471,Z7723,Z3471,Z3471⟩⟩,⟨⟨Z561,(R Z4989 u96 96),Z561,Z561⟩,⟨Z1459,(R Z5812 u107 107),Z1459,Z1459⟩,⟨(R u48 Z2461 48),Z7195,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R Z4012 u76 76),(R Z7838 u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5339 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1764 98),(R Z6776 u77 77),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R Z2691 u20 20),(R Z7367 u77 77),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4318 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4350,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z5352,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z6784,Z1790,Z1790⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7404,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R (R Z5505 u63 63) u127 127),Z1051,Z1051⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6891 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),Z7587,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4828 u76 76) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1232 u96 96),Z5699,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7021,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3501,(R Z7730 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z609,Z5015,Z609,Z609⟩,⟨Z1484,Z5824,Z1484,Z1484⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7201,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4026 u76 76),Z7850,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4419 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z903 84),(R Z5386 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,(R Z6816 u116 116),Z1827,Z1827⟩,⟨(R Z2846 u63 63),(R Z7446 u28 28),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z286,Z4688,Z286,Z286⟩,⟨Z1082,(R (R Z5565 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z6918 u77 77),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3107,Z7614,Z3107,Z3107⟩⟩,⟨⟨(R Z436 u77 77),(R (R (R Z4848 u63 63) u76 76) u127 127),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5740,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2249 48),(R Z7062 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3642,(R (R Z7757 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z5052,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R Z1600 u96 96),(R (R Z5867 u63 63) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2556,(R Z7253 u28 28),Z2556,Z2556⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4466 u63 63) u96 96) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R (R Z5414 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1862,(R Z6845 u28 28),Z1862,Z1862⟩,⟨(R Z2876 u127 127),Z7474,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4726 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5616 u63 63) u96 96) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,(R Z6949 u28 28),Z2059,Z2059⟩,⟨Z3372,(R Z7645 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4882 u63 63) u76 76) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1369,Z5764,Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u107 107),Z7124,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3756,Z7783,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z739 71),(R Z5242 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6733,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2633,Z7287,Z2633,Z2633⟩,Z4224⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4552 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5453 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1914,Z6871,Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z7513,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4778 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z5653,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6988,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,(R Z7683 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4947,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1389,(R Z5794 u107 107),Z1389,Z1389⟩,⟨(R u48 Z2402 48),Z7167,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3976 u76 76),Z7823,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z779,Z5301,Z779,Z779⟩,⟨(R u98 Z1753 98),Z6757,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2668,(R Z7323 u77 77),Z2668,Z2668⟩,(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4368 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,Z5361,Z859,Z859⟩,⟨Z1797,Z6789,Z1797,Z1797⟩,⟨Z2758,Z7419,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4628,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R Z5509 u96 96),Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z6896,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R Z7592 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4835 u76 76) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z5703,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z7041,Z2200,Z2200⟩,⟨Z3517,(R Z7737 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z623,(R (R Z5020 u63 63) u127 127),Z623,Z623⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R Z5836 u63 63) u127 127),(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z7217 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4428 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,Z5393,Z907,Z907⟩,⟨Z1837,Z6822,Z1837,Z1837⟩,⟨(R Z2850 u63 63),(R (R Z7451 u28 28) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z290,Z4696,Z290,Z290⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5586 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),(R (R Z6922 u28 28) u77 77),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),Z7624,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨Z453,(R (R Z4859 u76 76) u107 107),Z453,Z453⟩,⟨Z1322,Z5745,Z1322,Z1322⟩,⟨(R u48 Z2254 48),(R Z7072 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3649,(R Z7762 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5204,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5872 u63 63) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7258,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4092⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4474,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z952 84),Z5427,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,Z6850,Z1893,Z1893⟩,⟨Z2885,Z7483,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4730 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z6962,Z2072,Z2072⟩,⟨Z3378,(R (R Z7650 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1374,Z5777,Z1374,Z1374⟩,⟨Z2310,(R Z7132 u28 28),Z2310,Z2310⟩,⟨Z3799,Z7788,Z3799,Z3799⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5257 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z6742,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z7292 u116 116),Z2655,Z2655⟩,Z4248⟩⟩,⟨⟨⟨Z141,(R (R Z4585 u63 63) u127 127),Z141,Z141⟩,⟨(R (R u84 Z1019 84) u116 116),Z5471,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1922,(R Z6876 u116 116),Z1922,Z1922⟩,⟨(R u57 Z2946 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4789 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z5669,Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R Z6996 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,(R Z7693 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z548,(R Z4953 u96 96),Z548,Z548⟩,⟨Z1393,(R Z5804 u107 107),Z1393,Z1393⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7173 u77 77),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨(R Z3992 u76 76),Z7827,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5308,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u98 Z1757 98),Z6761,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2674,(R (R Z7351 u77 77) u116 116),Z2674,Z2674⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R (R Z5372 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1815 u107 107),Z6794,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7428,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z262,Z4640,Z262,Z262⟩,⟨Z1070,(R (R Z5531 u63 63) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z6900,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7596 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4839 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R Z5707 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u171 171),Z7050,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3524,(R Z7748 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z654,(R (R (R Z5028 u63 63) u107 107) u127 127),Z654,Z654⟩,⟨Z1555,(R (R Z5856 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u121 Z2538 121),(R Z7225 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4436 u96 96) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,Z5404,Z915,Z915⟩,⟨(R u98 Z1846 98),Z6834,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2855,Z7457,Z2855,Z2855⟩⟩,⟨⟨Z295,(R (R Z4707 u63 63) u127 127),Z295,Z295⟩,⟨Z1114,(R Z5603 u96 96),Z1114,Z1114⟩,⟨(R u48 Z2032 48),(R Z6928 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3323,(R Z7630 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z472,(R (R (R Z4867 u63 63) u76 76) u127 127),Z472,Z472⟩,⟨(R Z1338 u122 122),Z5750,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u48 Z2259 48),Z7078,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3665,(R (R Z7766 u28 28) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z713 7),(R Z5213 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6719,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7273,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),(R Z5433 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1898,Z6855,Z1898,Z1898⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7488 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4739 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5641 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2079,Z6973,Z2079,Z2079⟩,⟨Z3385,Z7657,Z3385,Z3385⟩⟩,⟨⟨Z500,(R (R (R Z4897 u63 63) u76 76) u127 127),Z500,Z500⟩,⟨Z1378,(R (R Z5782 u63 63) u127 127),Z1378,Z1378⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7136 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3822,Z7793,Z3822,Z3822⟩⟩,⟨⟨Z769,Z5272,Z769,Z769⟩,⟨(R u98 Z1741 98),(R Z6746 u116 116),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2659,(R Z7298 u77 77),Z2659,Z2659⟩,Z4260⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4600 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1023,Z1023⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R Z6881 u116 116),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),Z7548,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4795 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R Z5678 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7000 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3447,Z7704,Z3447,Z3447⟩⟩,⟨⟨Z555,(R Z4985 u96 96),Z555,Z555⟩,⟨(R u84 Z1435 84),(R Z5808 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7189,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨(R Z4004 u76 76),Z7831,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R u1 Z814 1),Z5325,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1761 98),(R (R Z6769 u28 28) u77 77),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2683,(R (R Z7359 u28 28) u77 77),Z2683,Z2683⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4404,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5379,Z897,Z897⟩,⟨Z1823,(R Z6808 u28 28),Z1823,Z1823⟩,⟨Z2825,Z7439,Z2825,Z2825⟩⟩,⟨⟨Z269,(R (R Z4647 u63 63) u127 127),Z269,Z269⟩,⟨Z1075,(R Z5553 u107 107),Z1075,Z1075⟩,⟨(R u71 Z2007 71),Z6906,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7603 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4844 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z5723 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z7056 u77 77),Z2245,Z2245⟩,⟨Z3548,(R (R Z7752 u28 28) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5044,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1574,(R (R Z5861 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u121 Z2547 121),(R Z7248 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4452 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z5410,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1853,(R Z6841 u28 28),Z1853,Z1853⟩,⟨(R Z2872 u127 127),Z7468,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4716,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5611 u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u48 Z2047 48),Z6937,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3353,Z7636,Z3353,Z3353⟩⟩,⟨⟨Z484,(R (R Z4873 u76 76) u107 107),Z484,Z484⟩,⟨Z1358,(R Z5756 u107 107),Z1358,Z1358⟩,⟨Z2282,(R Z7105 u116 116),Z2282,Z2282⟩,⟨Z3689,Z7778,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5221 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z6727,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z7277,Z2620,Z2620⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5441 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1903,Z6866,Z1903,Z1903⟩,⟨(R u128 Z2913 128),Z7503,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4749 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5648 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6981,Z2083,Z2083⟩,⟨Z3413,Z7668,Z3413,Z3413⟩⟩,⟨⟨Z519,(R (R (R Z4902 u63 63) u76 76) u127 127),Z519,Z519⟩,⟨Z1385,(R (R Z5788 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),(R Z7156 u116 116),(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,⟨Z3854,Z7819,Z3854,Z3854⟩⟩,⟨⟨(R u48 Z774 48),(R Z5283 u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u98 Z1749 98),Z6751,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2663 u116 116),(R Z7303 u77 77),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4270⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4612 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1044,Z5497,Z1044,Z1044⟩,⟨(R u98 Z1951 98),Z6887,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2963 121),Z7571,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4811 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),Z5695,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u98 Z2164 98),Z7006,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3472,Z7724,Z3472,Z3472⟩⟩,⟨⟨Z564,(R (R (R Z4990 u63 63) u96 96) u127 127),Z564,Z564⟩,⟨Z1461,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1461,Z1461⟩,⟨(R u48 Z2463 48),Z7196,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7843,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5346 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R (R Z6777 u77 77) u116 116),Z1765,Z1765⟩,⟨Z2719,(R Z7378 u77 77),Z2719,Z2719⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4360,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z5353,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z6786,Z1791,Z1791⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7407,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,Z5506,Z1053,Z1053⟩,⟨Z1977,Z6892,Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R Z7588 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5700,Z1235,Z1235⟩,⟨Z2194,(R Z7032 u116 116),Z2194,Z2194⟩,⟨Z3503,(R Z7734 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z615,Z5016,Z615,Z615⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5827 u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),Z7203,(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,⟨(R Z4028 u76 76),(R Z7852 u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4420 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),(R Z5387 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1828,Z6818,Z1828,Z1828⟩,⟨(R Z2847 u63 63),(R Z7448 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z287,(R (R Z4690 u63 63) u127 127),Z287,Z287⟩,⟨Z1088,Z5575,Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z6919 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 Z3116 128),Z7615,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z440,(R Z4853 u76 76),Z440,Z440⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5741,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2251,(R Z7064 u77 77),Z2251,Z2251⟩,⟨Z3644,(R Z7759 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R Z5053 u63 63) u127 127),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5868 u63 63) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2560,(R Z7254 u28 28),Z2560,Z2560⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4467 u63 63) u96 96) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),Z5415,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1869 u116 116),(R (R Z6846 u28 28) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2877 u127 127),Z7480,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4727 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R Z5619 u96 96) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2062,Z6950,Z2062,Z2062⟩,⟨Z3373,(R Z7647 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z489 u76 76),(R Z4889 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1370,(R (R Z5767 u63 63) u127 127),Z1370,Z1370⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z7128 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3793,Z7784,Z3793,Z3793⟩⟩,⟨⟨(R u71 Z740 71),(R Z5245 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z6735,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u179 179),(R Z7288 u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4556 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5463 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1919,(R Z6872 u116 116),Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z7518,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4782 u76 76),Z334,Z334⟩,⟨(R u71 Z1174 71),Z5661,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z6990 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,(R Z7688 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4949,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1390,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1390,Z1390⟩,⟨(R u48 Z2406 48),(R Z7168 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3984 u76 76),Z7824,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5302 u63 63) u127 127),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u98 Z1754 98),Z6758,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2669,(R Z7325 u77 77),Z2669,Z2669⟩,(R Z4280 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4372 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5362 u63 63) u127 127),Z864,Z864⟩,⟨Z1803,Z6790,Z1803,Z1803⟩,⟨Z2761,Z7420,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4632,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R Z5519 u96 96),Z1060,Z1060⟩,⟨(R u7 Z1987 7),Z6897,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R Z7593 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4836 u76 76) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R (R Z5704 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2206,(R Z7043 u28 28),Z2206,Z2206⟩,⟨Z3519,(R Z7738 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z625,(R Z5023 u107 107),Z625,Z625⟩,⟨(R (R Z1499 u77 77) u125 125),(R (R Z5837 u63 63) u127 127),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u57 Z2512 57),Z7218,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4430 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,Z5395,Z908,Z908⟩,⟨Z1838,Z6826,Z1838,Z1838⟩,⟨(R Z2851 u63 63),(R Z7452 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z292,Z4702,Z292,Z292⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5593 u96 96),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),(R Z6923 u77 77),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,Z7626,Z3318,Z3318⟩⟩,⟨⟨Z456,(R Z4863 u76 76),Z456,Z456⟩,⟨Z1328,(R (R Z5746 u63 63) u127 127),Z1328,Z1328⟩,⟨(R u48 Z2255 48),Z7073,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3651,(R Z7763 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z705,Z5206,Z705,Z705⟩,⟨(R Z1605 u127 127),Z6713,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),Z7261,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4478 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,Z5429,Z958,Z958⟩,⟨Z1894,Z6852,Z1894,Z1894⟩,⟨Z2888,(R Z7484 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4731 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5628 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2075,Z6964,Z2075,Z2075⟩,⟨Z3380,Z7653,Z3380,Z3380⟩⟩,⟨⟨Z493,(R Z4894 u76 76),Z493,Z493⟩,⟨Z1375,(R (R Z5778 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2313,(R Z7133 u28 28),Z2313,Z2313⟩,⟨Z3800,Z7790,Z3800,Z3800⟩⟩,⟨⟨(R Z754 u77 77),Z5266,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u65 Z1704 65),Z6743,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z7294 u77 77),Z2656,Z2656⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨Z156,(R (R Z4586 u63 63) u127 127),Z156,Z156⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5472 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1923,Z6878,Z1923,Z1923⟩,⟨(R u57 Z2947 57),Z7535,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4790 u76 76) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,Z5670,Z1197,Z1197⟩,⟨(R Z2131 u107 107),(R Z6997 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3443,(R (R Z7695 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z550,Z4964,Z550,Z550⟩,⟨(R u84 Z1422 84),(R Z5805 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7179 u77 77),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨(R Z3996 u76 76),(R Z7828 u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5309 u63 63) u127 127),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u98 Z1758 98),(R Z6762 u116 116),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2677,(R (R Z7355 u28 28) u77 77),Z2677,Z2677⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4388 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),Z5376,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1816 u107 107),Z6795,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7434 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z265,Z4642,Z265,Z265⟩,⟨Z1072,(R (R Z5541 u63 63) u127 127),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R Z6901 u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z7598,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4840 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5713,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,(R Z7051 u116 116),Z2242,Z2242⟩,⟨Z3545,(R Z7749 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z657,Z5031,Z657,Z657⟩,⟨Z1556,Z5858,Z1556,Z1556⟩,⟨(R u121 Z2541 121),Z7227,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4440 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5405,Z917,Z917⟩,⟨(R u98 Z1848 98),Z6835,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2858,Z7458,Z2858,Z2858⟩⟩,⟨⟨Z296,(R (R Z4708 u63 63) u127 127),Z296,Z296⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5606 u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u48 Z2041 48),(R Z6929 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3326,Z7631,Z3326,Z3326⟩⟩,⟨⟨Z473,(R (R Z4868 u76 76) u107 107),Z473,Z473⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5751 u63 63) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u48 Z2260 48),Z7079,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3666,(R Z7767 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z716 7),Z5218,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6720,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2613,Z7274,Z2613,Z2613⟩,Z4112⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4506,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z998 84),(R (R Z5434 u96 96) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,Z6863,Z1899,Z1899⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7491 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4745 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5642 u63 63) u96 96) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u112 112),Z6975,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3386,(R Z7658 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z503,(R Z4899 u76 76),Z503,Z503⟩,⟨Z1379,(R (R Z5785 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2332,Z7153,Z2332,Z2332⟩,⟨Z3823,(R Z7794 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z770,Z5273,Z770,Z770⟩,⟨(R u98 Z1743 98),(R Z6748 u77 77),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2660 u116 116),(R Z7300 u77 77),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4264 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4602 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1032,Z5485,Z1032,Z1032⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6884,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),Z7561,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4796 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),Z7002,(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,⟨Z3449,Z7714,Z3449,Z3449⟩⟩,⟨⟨Z557,(R Z4986 u96 96),Z557,Z557⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5809 u107 107),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7192 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z4008 u76 76),Z7834,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5326 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1762 98),(R Z6770 u77 77),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R Z2689 u20 20),(R (R (R Z7360 u28 28) u77 77) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4408,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,Z5380,Z899,Z899⟩,⟨Z1824,Z6809,Z1824,Z1824⟩,⟨Z2826,(R Z7442 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z270,(R (R Z4648 u63 63) u127 127),Z270,Z270⟩,⟨Z1076,(R Z5555 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6910,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7604,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4845 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2246,(R (R Z7058 u28 28) u77 77),Z2246,Z2246⟩,⟨Z3550,(R Z7753 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5045,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1579 u63 63),(R (R Z5862 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2548 121),(R Z7250 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4456 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R (R Z5411 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u98 Z1855 98),(R Z6842 u28 28),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2873 u127 127),Z7469,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4718 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5612 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u48 Z2048 48),Z6939,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3355,Z7639,Z3355,Z3355⟩⟩,⟨⟨Z485,(R (R Z4874 u76 76) u107 107),Z485,Z485⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5758 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7108 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3691,Z7779,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z723 7),Z5233,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6728,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2623,Z7283,Z2623,Z2623⟩,Z4192⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4540,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1905,(R Z6867 u116 116),Z1905,Z1905⟩,⟨Z2914,Z7505,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5649 u63 63) u96 96) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R Z6982 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3415,Z7672,Z3415,Z3415⟩⟩,⟨⟨Z531,(R (R (R Z4903 u63 63) u76 76) u127 127),Z531,Z531⟩,⟨Z1386,(R Z5791 u107 107),Z1386,Z1386⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),(R Z7161 u116 116),(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,⟨Z3866,Z7820,Z3866,Z3866⟩⟩,⟨⟨(R u48 Z776 48),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u98 Z1750 98),Z6752,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2664 u116 116),(R Z7308 u77 77),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4272⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4614 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1046,(R (R Z5498 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1954,Z6888,Z1954,Z1954⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7577,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),Z5696,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2166,(R Z7007 u116 116),Z2166,Z2166⟩,⟨Z3489,(R Z7725 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4992,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,⟨Z1464,(R Z5814 u107 107),Z1464,Z1464⟩,⟨(R u48 Z2472 48),Z7198,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7844 u116 116),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5347 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z6779,Z1773,Z1773⟩,⟨Z2735,(R (R Z7381 u77 77) u116 116),Z2735,Z2735⟩,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4364,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5354 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1792,Z6787,Z1792,Z1792⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7413 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R (R Z5507 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z6894,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z7590 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4832 u76 76) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R Z5701 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z7037 u77 77),Z2196,Z2196⟩,⟨Z3505,(R Z7735 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z620,Z5018,Z620,Z620⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R Z5831 u63 63) u127 127),(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z7204,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4422 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),(R Z5388 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1835,(R Z6819 u28 28),Z1835,Z1835⟩,⟨Z2848,(R Z7449 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z288,(R (R Z4691 u63 63) u127 127),Z288,Z288⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5576 u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),(R Z6920 u77 77),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7617,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z450,(R Z4856 u76 76),Z450,Z450⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5742 u63 63) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2252,Z7069,Z2252,Z2252⟩,⟨Z3645,(R Z7760 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R (R Z5055 u63 63) u127 127),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5870 u63 63) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2564,(R (R Z7255 u28 28) u116 116),Z2564,Z2564⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4468 u63 63) u96 96) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R (R Z5416 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R Z6847 u28 28),Z1871,Z1871⟩,⟨Z2878,(R Z7481 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4728 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R (R Z5622 u96 96) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2068,Z6955,Z2068,Z2068⟩,⟨Z3375,(R Z7648 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z490 u76 76),(R Z4891 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1372,Z5774,Z1372,Z1372⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7130 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3794,(R Z7785 u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z6738 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z7289,Z2651,Z2651⟩,Z4240⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4568,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),Z5469,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1920,Z6874,Z1920,Z1920⟩,⟨(R u57 Z2941 57),(R Z7522 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z5662 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z6992 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,(R Z7690 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z545 u107 107),Z4950,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,(R Z5802 u107 107),Z1391,Z1391⟩,⟨(R u48 Z2408 48),(R Z7170 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R Z3988 u76 76),(R Z7825 u116 116),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5304,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u98 Z1755 98),Z6759,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2671,(R Z7331 u77 77),Z2671,Z2671⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4376,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,Z5369,Z882,Z882⟩,⟨(R Z1813 u107 107),(R Z6791 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2764,(R Z7421 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z247,Z4634,Z247,Z247⟩,⟨Z1064,Z5522,Z1064,Z1064⟩,⟨(R u7 Z1990 7),Z6898,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z7594 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z386,(R (R (R (R Z4837 u63 63) u76 76) u96 96) u127 127),Z386,Z386⟩,⟨(R u121 Z1268 121),Z5705,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z7044,Z2207,Z2207⟩,⟨Z3521,(R (R Z7739 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z652,(R Z5026 u107 107),Z652,Z652⟩,⟨Z1553,Z5854,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z7220,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4040 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4432 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R (R Z5396 u63 63) u127 127),Z909,Z909⟩,⟨(R (R Z1839 u34 34) u164 164),(R Z6829 u28 28),(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,⟨Z2852,Z7454,Z2852,Z2852⟩⟩,⟨⟨Z293,Z4704,Z293,Z293⟩,⟨Z1103,(R Z5596 u96 96),Z1103,Z1103⟩,⟨Z2024,(R Z6925 u77 77),Z2024,Z2024⟩,⟨Z3319,Z7627,Z3319,Z3319⟩⟩,⟨⟨Z459,(R Z4865 u76 76),Z459,Z459⟩,⟨(R (R Z1336 u94 94) u122 122),Z5748,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2256,Z7075,Z2256,Z2256⟩,⟨Z3661,(R (R Z7764 u28 28) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5207 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z6714,Z1614,Z1614⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),Z7262,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4482,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R (R Z5430 u63 63) u127 127),Z961,Z961⟩,⟨Z1895,Z6853,Z1895,Z1895⟩,⟨Z2897,Z7485,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4732 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5630 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u112 112),Z6970,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3382,Z7654,Z3382,Z3382⟩⟩,⟨⟨Z496,(R Z4895 u76 76),Z496,Z496⟩,⟨Z1376,Z5780,Z1376,Z1376⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7134 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3818,Z7791,Z3818,Z3818⟩⟩,⟨⟨Z758,(R (R Z5267 u63 63) u127 127),Z758,Z758⟩,⟨(R u98 Z1739 98),Z6744,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2657,(R Z7295 u77 77),Z2657,Z2657⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4587 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5475 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1924,(R Z6879 u116 116),Z1924,Z1924⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7536,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4793 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R (R Z5671 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,(R Z6998 u28 28),Z2136,Z2136⟩,⟨Z3445,(R Z7696 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z551,(R (R Z4965 u63 63) u127 127),Z551,Z551⟩,⟨Z1424,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1424,Z1424⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7185 u77 77),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨(R (R Z4000 u76 76) u96 96),Z7829,(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5312 u63 63) u127 127),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u98 Z1759 98),Z6763,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2678,(R (R Z7357 u28 28) u77 77),Z2678,Z2678⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4392,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z5377,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),Z6802,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7435,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z267,Z4644,Z267,Z267⟩,⟨Z1073,Z5548,Z1073,Z1073⟩,⟨(R u7 Z1996 7),Z6903,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7599,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4841 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5716 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2243 48),(R Z7053 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3546,(R Z7750 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z663,(R (R Z5035 u63 63) u127 127),Z663,Z663⟩,⟨Z1558,(R (R Z5859 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u121 Z2542 121),(R Z7238 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4448 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,Z5406,Z935,Z935⟩,⟨Z1849,(R Z6837 u116 116),Z1849,Z1849⟩,⟨Z2863,(R Z7459 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z298,Z4712,Z298,Z298⟩,⟨(R Z1125 u118 118),(R (R (R Z5607 u63 63) u96 96) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2042,Z6934,Z2042,Z2042⟩,⟨Z3351,(R Z7633 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z476,(R (R Z4870 u76 76) u107 107),Z476,Z476⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5752 u63 63) u127 127),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u48 Z2261 48),(R Z7085 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3668,(R (R Z7768 u28 28) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z719 7),Z5219,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6722,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2614,Z7275,Z2614,Z2614⟩,Z4116⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4510 u63 63) u127 127),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z999 84),(R Z5437 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1900,Z6864,Z1900,Z1900⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7492,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4746 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5644 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u112 112),Z6976,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3388,Z7659,Z3388,Z3388⟩⟩,⟨⟨Z514,(R (R (R Z4900 u63 63) u76 76) u127 127),Z514,Z514⟩,⟨Z1381,Z5786,Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),Z7154,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3824,(R Z7796 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u48 Z771 48),(R (R Z5276 u63 63) u127 127),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u98 Z1744 98),Z6749,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2661 u116 116),(R Z7301 u77 77),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4266⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4609 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1038,(R (R Z5487 u63 63) u127 127),Z1038,Z1038⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R Z6885 u77 77),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R Z7568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4797 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1212,(R (R Z5686 u63 63) u127 127),Z1212,Z1212⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z7004,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3469,Z7717,Z3469,Z3469⟩⟩,⟨⟨Z559,(R Z4988 u96 96),Z559,Z559⟩,⟨Z1447,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1447,Z1447⟩,⟨(R u48 Z2459 48),Z7193,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R Z4010 u76 76),Z7837,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R u1 Z823 1),Z5338,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1763 98),(R Z6772 u77 77),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2690 u20 20),(R Z7363 u77 77),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),(R (R Z5381 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,Z6814,Z1825,Z1825⟩,⟨Z2828,Z7443,Z2828,Z2828⟩⟩,⟨⟨Z271,Z4674,Z271,Z271⟩,⟨Z1077,(R Z5556 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R Z6915 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 Z3103 128),Z7612,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4846 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1282,(R (R Z5731 u63 63) u127 127),Z1282,Z1282⟩,⟨(R u48 Z2247 48),(R Z7059 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3611,(R Z7754 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5046 u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1590,(R (R Z5865 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u121 Z2550 121),(R Z7251 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4460 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z5412,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u98 Z1857 98),(R Z6843 u28 28),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2874,Z7471,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4719 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5614 u96 96),Z1129,Z1129⟩,⟨Z2053,Z6940,Z2053,Z2053⟩,⟨Z3357,Z7642,Z3357,Z3357⟩⟩,⟨⟨Z486,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z486,Z486⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5759 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7116 u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3694,(R Z7780 u116 116),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5234 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6731,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2629,Z7284,Z2629,Z2629⟩,Z4200⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4550 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),Z5444,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1909,Z6868,Z1909,Z1909⟩,⟨(R u128 Z2924 128),Z7508,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4772 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5651 u63 63) u96 96) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6983,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,Z7677,Z3422,Z3422⟩⟩,⟨⟨(R Z540 u76 76),Z4935,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1387,(R Z5792 u107 107),Z1387,Z1387⟩,⟨(R (R Z2347 u77 77) u125 125),Z7163,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,⟨Z3868,(R Z7821 u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u48 Z777 48),Z5290,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u98 Z1751 98),(R Z6754 u28 28),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2665,(R Z7309 u77 77),Z2665,Z2665⟩,Z4274⟩⟩,⟨⟨⟨Z194,(R Z4616 u107 107),Z194,Z194⟩,⟨Z1047,Z5499,Z1047,Z1047⟩,⟨(R u98 Z1957 98),Z6889,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3018,(R Z7578 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4824 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,(R (R Z5697 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u98 Z2171 98),Z7016,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3498,Z7727,Z3498,Z3498⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R Z5001 u63 63) u127 127),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z5815 u63 63) u107 107) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z7199,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4018 u76 76),(R Z7846 u116 116),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5350 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z6780,Z1787,Z1787⟩,⟨Z2738,(R Z7382 u77 77),Z2738,Z2738⟩,(R Z4334 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35779 ok35779)
