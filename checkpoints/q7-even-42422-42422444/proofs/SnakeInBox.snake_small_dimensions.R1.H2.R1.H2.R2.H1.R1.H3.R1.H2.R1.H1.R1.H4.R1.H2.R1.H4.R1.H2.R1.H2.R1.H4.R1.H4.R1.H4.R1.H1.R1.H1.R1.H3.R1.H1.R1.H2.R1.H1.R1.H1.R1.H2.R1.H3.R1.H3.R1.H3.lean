import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s42111 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864774700399067160) (lf 828753601907441700) (lf 90117)) (node (lf 4228112407) (lf 1117018062383251484) (lf 4228112407) (lf 4228112407)) (node (lf 4362592315) (lf 8855392030659290234956) (lf 4362592315) (lf 4362592315)) (node (lf 7181475939) (lf 1103500669249847366) (lf 7181475939) (lf 7181475939))) (node (node (lf 9740205143287027277830) (lf 126452897726522) (lf 972878686393663536) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 7822239241346715402292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 1130507969201946632) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906480301) (lf 7969759126551875895304) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187981) (lf 136355548889099) (lf 8191327255104513048646) (lf 1187981)) (node (lf 792728653582860428) (lf 8486367065097252634678) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 138001058545686) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 828755799320117260) (lf 16577781943) (lf 16577781943))) (node (node (lf 711652314142883974) (lf 1080947480969412632) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12282388627) (lf 136354743484474) (lf 12282388627) (lf 12282388627)) (node (lf 46734747664404) (lf 134702523826218) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293463) (lf 8191291198819703324692) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 85770967253020) (lf 7969849213937586257956) (lf 1204359)) (node (lf 1302681) (lf 819749695013699628) (lf 1302681) (lf 1302681)) (node (lf 1581121) (lf 8855419056655101018196) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1103512765085892696) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 112159514787912) (lf 891817192172601406) (lf 81000833945388945089052676)) (node (lf 1368229) (lf 8486367063997741006900) (lf 1368229) (lf 1368229)) (node (lf 113263053914246) (lf 1130484879725854732) (lf 113263053914246) (lf 113263053914246)) (node (lf 131957436235950) (lf 7674701293364533772296) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10403094675) (lf 8486276976612030644248) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 8043735279319965663286) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 138001058578458) (lf 5302214727) (lf 5302214727)) (node (lf 7449862207) (lf 7969849200743446724620) (lf 7449862207) (lf 7449862207))) (node (node (lf 12416393367) (lf 8486529178191163850776) (lf 12416393367) (lf 12416393367)) (node (lf 34638307680295) (lf 8855355995265201438784) (lf 34638307680295) (lf 34638307680295)) (node (lf 51682952757270) (lf 1130511270421233712) (lf 51682952757270) (lf 51682952757270)) (node (lf 3162411) (lf 828755799991205910) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 1026915282369413164) (lf 972878685722574886) (lf 2483134469)) (node (lf 6644129827) (lf 8855301941074556616748) (lf 6644129827) (lf 6644129827)) (node (lf 5033730115) (lf 8855473103149164445786) (lf 5033730115) (lf 5033730115)) (node (lf 15503777959) (lf 7231790284410349322248) (lf 15503777959) (lf 15503777959))) (node (node (lf 385041) (lf 1080976069815566412) (lf 1071965575314260038) (lf 385041)) (node (lf 828759099600830600) (lf 8412670159695316156468) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 396360752573218824) (lf 1130512367516958732) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 16175177937) (lf 8781623031379431981064) (lf 16175177937) (lf 16175177937))) (node (node (lf 46732801187861) (lf 7084369463003828371480) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672337) (lf 1080963973644107830) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297862) (lf 1130507971080994852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260675) (lf 7674521155976508391444) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 8043591149838238384156) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651826838) (lf 8855473088855513284672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51683154083914) (lf 138001998348358) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211591) (lf 7969849206241004863510) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 1080962874132037643) (lf 891813892698193962) (lf 1105927)) (node (lf 10773132750418740527108) (lf 8855392013067104190508) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530236715075) (lf 1103463281693196296) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040037) (lf 7969687068957837836296) (lf 2040037) (lf 2040037))) (node (node (lf 1695883) (lf 1035953265466703883) (lf 7969903271426765963326) (lf 1695883)) (node (lf 26941055131685) (lf 136351522308148) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982156300426) (lf 1130507970007253012) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023651) (lf 6051207673089068548108) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 136349642866712) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460881) (lf 7114129466) (lf 12953460881) (lf 12953460881)) (node (lf 16174948497) (lf 134702523793446) (lf 16174948497) (lf 16174948497)) (node (lf 3326221) (lf 891813891221798932) (lf 3326221) (lf 3326221))) (node (node (lf 981871590588432522) (lf 954848888547246108) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622837) (lf 1026940568519524424) (lf 16711622837) (lf 16711622837)) (node (lf 14967070927) (lf 1130522266477199422) (lf 14967070927) (lf 14967070927)) (node (lf 3244399) (lf 8781587010278994346006) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286727) (lf 1026904286984699928) (lf 7969759141945038684196) (lf 286727)) (node (lf 1302679) (lf 1080949679992946716) (lf 1302679) (lf 1302679)) (node (lf 34638576148527) (lf 8486529206778466173004) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 1130534361642156102) (lf 15369789635) (lf 15369789635))) (node (node (lf 1138699) (lf 7114014731) (lf 7305766433879904206896) (lf 1138699)) (node (lf 10847144907794593103878) (lf 819754095341912116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276495052932) (lf 1130512367248523272) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211051) (lf 7969786148149640167432) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879456905) (lf 702645108646051864) (lf 8191327260602071187536) (lf 11879456905)) (node (lf 1062946280693858444) (lf 918834384642572342) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 1130512368188047382) (lf 130306155323533) (lf 130306155323533)) (node (lf 17249018073) (lf 828759097855049740) (lf 17249018073) (lf 17249018073))) (node (node (lf 1253401) (lf 8486421091800106762264) (lf 1253401) (lf 1253401)) (node (lf 3557179428) (lf 131948912394298) (lf 3557179428) (lf 3557179428)) (node (lf 117112149942421) (lf 1130511270018580522) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277083) (lf 7010456384819777716246) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 85771235967004) (lf 7969885242734605287460) (lf 1335435)) (node (lf 1286289) (lf 864785690750566444) (lf 1286289) (lf 1286289)) (node (lf 4362584112) (lf 8855464092651374805076) (lf 4362584112) (lf 4362584112)) (node (lf 1892455) (lf 5534653800828964536328) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 126452897726536) (lf 999903583229689918) (lf 112711552868493)) (node (lf 12416508041) (lf 918833285130944564) (lf 12416508041) (lf 12416508041)) (node (lf 1035941177349128326) (lf 1130493675819008012) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407076245678) (lf 7969876220142187741192) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 810731499703140376) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 8855392018564662329398) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 1130514567479771162) (lf 7449731143) (lf 7449731143)) (node (lf 17249018097) (lf 7453376395475658784780) (lf 17249018097) (lf 17249018097))) (node (node (lf 119309428007063) (lf 1117019161626460184) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091735) (lf 954868681233039424) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385289) (lf 1103496269726875696) (lf 5973385289) (lf 5973385289)) (node (lf 3309867) (lf 7674638250666331865110) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 7969849215037097885734) (lf 4630814725)) (node (lf 11476983971) (lf 1026915279751938092) (lf 11476983971) (lf 11476983971)) (node (lf 6644392003) (lf 1035953265735155812) (lf 6644392003) (lf 6644392003)) (node (lf 135805726941383) (lf 8191020976244990836744) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253959) (lf 116557561544788) (lf 972891881070067792) (lf 253959)) (node (lf 58827831877675) (lf 1117009267900710964) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 1103500665357533196) (lf 58829979639883) (lf 58829979639883)) (node (lf 16174948529) (lf 6124985642184786214924) (lf 16174948529) (lf 16174948529))) (node (node (lf 99516071190675) (lf 8486322012608304431128) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 918839882200645690) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 1130512369127571492) (lf 62127843418185) (lf 62127843418185)) (node (lf 3350935) (lf 6272631656766815633428) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 8855247889082935050268) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107974297) (lf 1117024661869035584) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245001371) (lf 138002669437008) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162443) (lf 7453367393773962166294) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 918834388870463542) (lf 1071957877793341482) (lf 581639)) (node (lf 12148056227) (lf 8855419034664868462636) (lf 12148056227) (lf 12148056227)) (node (lf 55531042054213) (lf 1130488177992351752) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076801067) (lf 7305649318299359805448) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433759) (lf 1080989262411497483) (lf 7674737355146901635140) (lf 1433759)) (node (lf 26391299309604) (lf 918834384642457654) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535388921925) (lf 1130514567077117972) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 7231799293808627335180) (lf 2056403) (lf 2056403))) (node (node (lf 7822230218758660702340) (lf 8043645190834743672856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 1026932871938015290) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1130511269750145062) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 999900282278887444) (lf 3260687) (lf 3260687))) (node (node (lf 1946370060) (lf 136349911416860) (lf 1946370060) (lf 1946370060)) (node (lf 16711622809) (lf 1080989262411497544) (lf 16711622809) (lf 16711622809)) (node (lf 17248805081) (lf 1130512371275055172) (lf 17248805081) (lf 17248805081)) (node (lf 3187075) (lf 6494019610548032061466) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 1080947482513244184) (lf 855785095276511268) (lf 548899)) (node (lf 12819095707) (lf 7527082324569524437036) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372719) (lf 1035940071595622476) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 1130525565817438282) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 614411) (lf 105562176553024) (lf 7674737344151785357360) (lf 614411)) (node (lf 12282355879) (lf 981883680853540916) (lf 12282355879) (lf 12282355879)) (node (lf 4899528771) (lf 1130517864806744072) (lf 4899528771) (lf 4899528771)) (node (lf 7449960551) (lf 891813890416492552) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027202705) (lf 8412417942723020161048) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 1035927976699035702) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697804) (lf 1103500666028621846) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445854497302812229816) (lf 882806691430170636) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945329673) (lf 8486457120597125791768) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517816152213) (lf 954868679756546112) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 1103500667370799146) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195173) (lf 6493992586751244533782) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 94567328596012) (lf 828755801064947750) (lf 1597603)) (node (lf 1581201) (lf 981879282807029804) (lf 1581201) (lf 1581201)) (node (lf 12953575601) (lf 1117019165652992084) (lf 12953575601) (lf 12953575601)) (node (lf 60480052543558) (lf 6493884492663606050824) (lf 60480052543558) (lf 60480052543558))) (node (node (lf 112711552966797) (lf 9329000520) (lf 936856486981271620) (lf 112711552966797)) (node (lf 1450149) (lf 98963160629300) (lf 1450149) (lf 1450149)) (node (lf 48933703852103) (lf 1103478675124649996) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584202800) (lf 7969885227341442498568) (lf 7584202800) (lf 7584202800))) (node (node (lf 7748434236364146507923) (lf 7822230218754297856024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 981884781439172662) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1130534358689366042) (lf 14966989007) (lf 14966989007)) (node (lf 17248952513) (lf 7969903243938975268876) (lf 17248952513) (lf 17248952513))) (node (node (lf 101715094446217) (lf 6641602571436743295004) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642742935) (lf 8486484164185122619456) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1130525564072607792) (lf 16711885013) (lf 16711885013)) (node (lf 3309873) (lf 891813891356016662) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 98965106786356) (lf 8191246172719034187814) (lf 13221568645)) (node (lf 15235113123) (lf 136350985158700) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 136354743533668) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 828744803935240200) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 1035947767908483083) (lf 1071975470918910040) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 1117012566435643444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 1130488178797658132) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 7010429357724455305228) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 83567716024344) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 1035933474257109050) (lf 11879702701) (lf 11879702701)) (node (lf 12396716465226540220432) (lf 1103500666968145956) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 8412535038512355262492) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136902151184567) (lf 112157300195400) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126020317460381850) (lf 138003608961118) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3342667) (lf 7453376400973216923670) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 100062672109579) (lf 7305793452179133595690) (lf 1630343)) (node (lf 12148121765) (lf 1035922479409578028) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 1130494775062216712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 60480320978986) (lf 828753600028393480) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1187857) (lf 1080990363466727526) (lf 8191291225207982391364) (lf 1187857)) (node (lf 97318390292645) (lf 1035927976698921014) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985633099844) (lf 1130534358286712852) (lf 43985633099844) (lf 43985633099844)) (node (lf 1728691) (lf 8191029985643268849676) (lf 1728691) (lf 1728691))) (node (node (lf 1677910035) (lf 8855301930079440338968) (lf 1677910035) (lf 1677910035)) (node (lf 3557187603) (lf 1080980466318344250) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 1103496269055787046) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 7969876226739257507860) (lf 3195157) (lf 3195157))) (node (node (lf 10537361549) (lf 8412670146501176623132) (lf 10537361549) (lf 10537361549)) (node (lf 34638576050203) (lf 136354877718600) (lf 34638576050203) (lf 34638576050203)) (node (lf 2105567) (lf 1103500669115629636) (lf 2105567) (lf 2105567)) (node (lf 9060286475) (lf 855785094605422618) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 1204357) (lf 774704907143184412) (lf 999900283352629284) (lf 1204357)) (node (lf 14966841503) (lf 8855247897879028072492) (lf 14966841503) (lf 14966841503)) (node (lf 105565935550622) (lf 136353132920908) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778798116) (lf 1130525566220091472) (lf 6778798116) (lf 6778798116))) (node (node (lf 1663115) (lf 105560230330379) (lf 8191291214212866113584) (lf 1663115)) (node (lf 8486322024707295297670) (lf 136351521914932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912794691) (lf 1130525561388253192) (lf 6912794691) (lf 6912794691)) (node (lf 110620845065368920025317422) (lf 999900281473581064) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812127763) (lf 6641602569237720039448) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 7822338321638029361206) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1130493676758532122) (lf 5436465227) (lf 5436465227)) (node (lf 2105589) (lf 972878683977744396) (lf 2105589) (lf 2105589))) (node (node (lf 84122774184073) (lf 8412697165899917639704) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002839869819446395028) (lf 1080969471201968192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973270551) (lf 134702523875376) (lf 5973270551) (lf 5973270551)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 954857688062918700) (lf 882806693175001126) (lf 1409359877)) (node (lf 2885984291) (lf 136350985044012) (lf 2885984291) (lf 2885984291)) (node (lf 17248559281) (lf 8486529214475047567450) (lf 17248559281) (lf 17248559281)) (node (lf 16577847527) (lf 7969624018563054534664) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582794) (lf 1026932871938015243) (lf 909835988728627270) (lf 7527046286980976582794)) (node (lf 12416589961) (lf 8486421107193269551156) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 1130507969470382092) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248952559) (lf 7969930263337716285448) (lf 17248952559) (lf 17248952559))) (node (node (lf 29139004497941) (lf 810731502924365848) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 1026920777712959542) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 1103478676735262756) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 5682272796012252938260) (lf 3195139) (lf 3195139))) (node (node (lf 14563877001) (lf 1116987276057215004) (lf 14563877001) (lf 14563877001)) (node (lf 7010591510958326464662) (lf 1026926275271098432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 138001461477438) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 999900282413105174) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 954862086109429812) (lf 828759099868315690) (lf 11074183301)) (node (lf 55528894275619) (lf 8486421102795223040044) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 1117024664419172454) (lf 14161633475) (lf 14161633475)) (node (lf 16712081639) (lf 7674521149379438624776) (lf 16712081639) (lf 16712081639))) (node (node (lf 1433745) (lf 119856096428122) (lf 7969876249829001691198) (lf 1433745)) (node (lf 95669055742090) (lf 1035926877456089140) (lf 95669055742090) (lf 95669055742090)) (node (lf 120410282221763) (lf 1103478675661520916) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 7674512144379207122956) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 1026904284635545624) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686289) (lf 112155286896698) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 1130534359360454692) (lf 16174948559) (lf 16174948559)) (node (lf 3195149) (lf 828759098391920660) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 136349911302172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953526453) (lf 1035944469373550664) (lf 12953526453) (lf 12953526453)) (node (lf 6376087583) (lf 1130512370872401982) (lf 6376087583) (lf 6376087583)) (node (lf 3293521) (lf 8781541974282720559126) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9739988966106397196292) (lf 112159514787898) (lf 8781541985277836836906) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 136350985437228) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 1130500272620437512) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177933) (lf 7969741112153366380552) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473609) (lf 131948912394251) (lf 8191264204709729747014) (lf 3288473609)) (node (lf 130303739125901) (lf 7527136373262611120182) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 1130494776001740822) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007253) (lf 7305649320498383061004) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 981868287690866712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 119853881704506) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1130525563401519142) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162391) (lf 8191246162823429537812) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 8486484144393913319452) (lf 1302559) (lf 1302559)) (node (lf 34088820228122) (lf 8043735291414593568844) (lf 34088820228122) (lf 34088820228122)) (node (lf 2105553) (lf 1130534361507938372) (lf 2105553) (lf 2105553)) (node (lf 774702707851493400) (lf 999900282681540634) (lf 774702707851493400) (lf 774702707851493400)))))) (node (node (node (node (node (lf 155653) (lf 83571943997464) (lf 7305658340891777351716) (lf 155653)) (node (lf 6375596055) (lf 1035913683316555804) (lf 6375596055) (lf 6375596055)) (node (lf 4362592311) (lf 1117009269511323724) (lf 4362592311) (lf 4362592311)) (node (lf 6778806339) (lf 1130522267014070342) (lf 6778806339) (lf 6778806339))) (node (node (lf 9731907717) (lf 126453166161978) (lf 999900284157935664) (lf 9731907717)) (node (lf 1368103) (lf 8043600170231632674868) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839618) (lf 1103489669972656136) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1080994217999302828) (lf 828759097586614280) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11879456909) (lf 136355549110384) (lf 8781623065464292442182) (lf 11879456909)) (node (lf 1062946280693907620) (lf 864791191127326774) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 1130507970141470742) (lf 130305886871693) (lf 130305886871693)) (node (lf 136356019617974) (lf 7305676342096147333132) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 819738705199775878) (lf 136349642981400) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 819754100241744018) (lf 126450951569466) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48384216432660) (lf 138001058709546) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162395) (lf 8191327227616722354196) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 85771235688476) (lf 8781505953182282924068) (lf 1335431)) (node (lf 1581215) (lf 8486322023603420708908) (lf 1581215) (lf 1581215)) (node (lf 4362584112) (lf 1117012568583127124) (lf 4362584112) (lf 4362584112)) (node (lf 15906676901) (lf 1130534362850115672) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 116557292929096) (lf 909831590682116158) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 864790091615698996) (lf 12416589991) (lf 12416589991)) (node (lf 1035941177349128326) (lf 1130485979237498892) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317645164718) (lf 7969849198544423469064) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013707411) (lf 8855211858086892765208) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 8412670160794827784246) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1130507970409906202) (lf 6375989323) (lf 6375989323)) (node (lf 901214) (lf 8781505939988143390732) (lf 901214) (lf 901214))) (node (node (lf 14563877015) (lf 1026904285038542872) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 1117004870659440704) (lf 34638307581975) (lf 34638307581975)) (node (lf 48384015122454) (lf 1103490772168654896) (lf 48384015122454) (lf 48384015122454)) (node (lf 3195179) (lf 7305676347593705472022) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 1035922479140667403) (lf 999900283486847014) (lf 4630618117)) (node (lf 11208532131) (lf 1116998272247398444) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 1080983764853407834) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 7305577260705321746440) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 1080976068271767563) (lf 936859785516154954) (lf 647185)) (node (lf 1400875) (lf 8486457135990288580660) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1130514566540247052) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 5534689831825006821388) (lf 16175177905) (lf 16175177905))) (node (node (lf 83417800140907063963435012) (lf 7822239225953552613400) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446929) (lf 136351656525878) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 1103489671851704356) (lf 1712209) (lf 1712209)) (node (lf 3285391) (lf 7969669061156398088212) (lf 3285391) (lf 3285391))) (node (node (lf 50029725442067) (lf 8412526031313100505116) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653868811560468630) (lf 1117019164310814784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51683154083866) (lf 134703731900490) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227975) (lf 8191210135125922136086) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 136351522578484) (lf 936849888971980842) (lf 73735)) (node (lf 10773348923200854310916) (lf 1117009267363840044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505150531) (lf 1130484879457419272) (lf 55530505150531) (lf 55530505150531)) (node (lf 2040049) (lf 6272631650169745866760) (lf 2040049) (lf 2040049))) (node (node (lf 1302663) (lf 125353386131556) (lf 7969930293024530235454) (lf 1302663)) (node (lf 26941055131661) (lf 1117024661063729204) (lf 26941055131661) (lf 26941055131661)) (node (lf 981896882577490058) (lf 1103489670777962516) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023635) (lf 6272568601973985820684) (lf 2023635) (lf 2023635))) (node (node (lf 6641530511650192507012) (lf 864774696171208728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174817457) (lf 16643588154) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360118928) (lf 138001058676774) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3162383) (lf 909828289731313684) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 1026906483658915868) (lf 1286173) (lf 1286173)) (node (lf 136901614280857) (lf 136354072313928) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967070879) (lf 1130525565012131902) (lf 14967070879) (lf 14967070879)) (node (lf 3285391) (lf 6272631660065350516762) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 1035911486239457304) (lf 828759099465662500) (lf 286731)) (node (lf 1564831) (lf 136349911695388) (lf 1564831) (lf 1564831)) (node (lf 4228341815) (lf 1026932872340865100) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 1130517869235929162) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 9329000506) (lf 7969849220534656024624) (lf 106507)) (node (lf 10847144912193109417990) (lf 8855256909476329340980) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172895966150788) (lf 1103492968507588616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584211047) (lf 8191147077034557440008) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940553) (lf 7084252369413516525592) (lf 8781623070961850581072) (lf 14026940553)) (node (lf 1433647) (lf 954863182198407222) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1130514567211335702) (lf 130305886822541) (lf 130305886822541)) (node (lf 17249018041) (lf 7305703363693911605260) (lf 17249018041) (lf 17249018041))) (node (node (lf 13745439023113) (lf 1117004867975086104) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557179412) (lf 16643866682) (lf 3557179412) (lf 3557179412)) (node (lf 119311307415701) (lf 1130512369530224682) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293467) (lf 7305604289999667413014) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 136349911965724) (lf 7969930278730879074340) (lf 1597579)) (node (lf 1581213) (lf 94562832302124) (lf 1581213) (lf 1581213)) (node (lf 532528) (lf 1117018066141347924) (lf 532528) (lf 532528)) (node (lf 61029808365607) (lf 6051162634893771505672) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95118293049477) (lf 126450682888203) (lf 1071961177267748926) (lf 95118293049477)) (node (lf 1515687) (lf 954862082686779444) (lf 1515687) (lf 1515687)) (node (lf 44535120453701) (lf 1103473177566429196) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 8191237149027105013768) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 7084360455804573614104) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 1117009268034928694) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1130517866014703642) (lf 7449862223) (lf 7449862223)) (node (lf 2105593) (lf 7674737324360576057356) (lf 2105593) (lf 2105593))) (node (node (lf 10268876937) (lf 1080947480969691160) (lf 10268876937) (lf 10268876937)) (node (lf 101717107859607) (lf 8855392024062220468288) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 1130517867491098672) (lf 5973385241) (lf 5973385241)) (node (lf 3178801) (lf 7969786155846221561878) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 1080958477897957420) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 12013854883) (lf 1035922479140896812) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 8855473108646722584676) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 5682272789415183171592) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 1080980467862077524) (lf 999913478834339920) (lf 385055)) (node (lf 58827831861283) (lf 8486484157588052852788) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979607107) (lf 1130525561656688652) (lf 58829979607107) (lf 58829979607107)) (node (lf 9445818464107209818288) (lf 6272559594774731063308) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117108257235091) (lf 8855256894083166552088) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494649641645491191824) (lf 954868679756480570) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843385361) (lf 1130514568150859812) (lf 62127843385361) (lf 62127843385361)) (node (lf 3178761) (lf 6493992585651732906004) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707987) (lf 1116991674103791644) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297269) (lf 954875276826345544) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967331868874) (lf 134704671424600) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195211) (lf 7674728322658879438870) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 981884783653765174) (lf 7231979454286396899370) (lf 1122439)) (node (lf 15369281699) (lf 1117012565898772524) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 1103472077786349576) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 7969732104954111623176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 136354743484427) (lf 7969885260326791331908) (lf 1695903)) (node (lf 26391299309580) (lf 954863182198292534) (lf 26391299309580) (lf 26391299309580)) (node (lf 44535388921869) (lf 1103496267847827476) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056371) (lf 7305586270103599759372) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957683957892) (lf 8412580072309605793816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 112157300195386) (lf 3691421747) (lf 3691421747)) (node (lf 745555) (lf 1103490771497566246) (lf 745555) (lf 745555)) (node (lf 3293455) (lf 1071957876316946452) (lf 3293455) (lf 3293455))) (node (node (lf 15944663597068) (lf 8412634117704157593628) (lf 15944663597068) (lf 15944663597068)) (node (lf 9150449853405433594008) (lf 136354743484488) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1827033) (lf 1130514570298343492) (lf 1827033) (lf 1827033)) (node (lf 3219847) (lf 828755800259641370) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080947482781679640) (lf 891813892295540772) (lf 77978150488493595035746308)) (node (lf 14966579355) (lf 7822230229749414133804) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 8855473095452583051340) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 1130534361910591562) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 954868683179196480) (lf 7969885249331675054128) (lf 1155211)) (node (lf 15503581351) (lf 1026919677798334516) (lf 15503581351) (lf 15503581351)) (node (lf 5302198343) (lf 1103500665089097736) (lf 5302198343) (lf 5302198343)) (node (lf 61030076833871) (lf 909828288926007304) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1204243) (lf 8486204919017992585240) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 100062672257078) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 1130522263792844822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056411) (lf 891813890684928012) (lf 2056411) (lf 2056411))) (node (node (lf 48380189523988) (lf 954846691000483864) (lf 48380189523988) (lf 48380189523988)) (node (lf 101716973625493) (lf 1026926274868215872) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070629994644) (lf 1130522265135022122) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227941) (lf 828752501456273430) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 94562832187399) (lf 828759099599880230) (lf 7158066364012550996100)) (node (lf 864778000343957648) (lf 1035922479140782124) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 17248559295) (lf 1080980466318524500) (lf 17248559295) (lf 17248559295)) (node (lf 60480052543526) (lf 828739306377019400) (lf 60480052543526) (lf 60480052543526))) (node (node (lf 6346382602072256233604) (lf 131950455947336) (lf 972885284000301124) (lf 6346382602072256233604)) (node (lf 12416491657) (lf 1080962874132201524) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 1130500272888872972) (lf 44535120453641) (lf 44535120453641)) (node (lf 7583957040) (lf 8191246156226359771144) (lf 7583957040) (lf 7583957040))) (node (node (lf 1220629) (lf 8043591147639215128600) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 8855419040162426601526) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 1103473179177041956) (lf 16040730831) (lf 16040730831)) (node (lf 2105537) (lf 7969930265536739541004) (lf 2105537) (lf 2105537))) (node (node (lf 119307280490633) (lf 774704902646890524) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322663) (lf 981890278997311552) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 1103512762401538096) (lf 14564368537) (lf 14564368537)) (node (lf 3211583) (lf 909828289865531414) (lf 3211583) (lf 3211583)))) (node (node (node (lf 10000375941) (lf 98960878764043) (lf 7969930279830390702118) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 7822338316140471222316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1117024664284954724) (lf 13624729795) (lf 13624729795)) (node (lf 16175128805) (lf 7010438362724686807048) (lf 16175128805) (lf 16175128805))) (node (node (lf 1187979) (lf 1035947770391609434) (lf 1071978769453793374) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 8486529193584326639668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 1103472078591655956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6577340466) (lf 7231790286609372577804) (lf 6577340466) (lf 6577340466))) (node (node (lf 99516339658901) (lf 918817891968040984) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 105560230330426) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540187664) (lf 1103503965503078436) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3293449) (lf 7305658332095684329492) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 8486322014807327686684) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639129) (lf 1080976068271767624) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 134706147819630) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178833) (lf 7674737329858134196246) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 100064887128118) (lf 7969876238833885413418) (lf 1122313)) (node (lf 11611185285) (lf 8855473077860397006892) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943860034904068) (lf 1103475376321282056) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 60480320782378) (lf 7231871349203642138632) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1140957193) (lf 1080990361923141643) (lf 8191327254005001420868) (lf 1140957193)) (node (lf 97318390292621) (lf 100062672142390) (lf 97318390292621) (lf 97318390292621)) (node (lf 43985633099788) (lf 1130488178931875862) (lf 43985633099788) (lf 43985633099788)) (node (lf 9224480056518695862450) (lf 6051225687487578062860) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 30238650343447) (lf 1116998270905221144) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 136353669611578) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1130517866820010022) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 7453376399873705295892) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 131948912394312) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248755921) (lf 1130522266879852612) (lf 17248755921) (lf 17248755921)) (node (lf 126452897726475) (lf 891813891624452122) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 1335429) (lf 810733703893778460) (lf 1071957877390688292) (lf 1335429)) (node (lf 12953313437) (lf 1116991675177533484) (lf 12953313437) (lf 12953313437)) (node (lf 105565935485086) (lf 1117024662674341964) (lf 105565935485086) (lf 105565935485086)) (node (lf 55531914428452) (lf 1130534362313244752) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1155085) (lf 105562445267008) (lf 8191327243009885143088) (lf 1155085)) (node (lf 11879637157) (lf 864790089333997620) (lf 11879637157) (lf 11879637157)) (node (lf 6912860231) (lf 1103512759717183496) (lf 6912860231) (lf 6912860231)) (node (lf 132507192058063) (lf 1071957875511640072) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422773267) (lf 774702703623634968) (lf 3422773267) (lf 3422773267)) (node (lf 4228243495) (lf 8043699250522946633782) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1130494776270176282) (lf 5436465223) (lf 5436465223)) (node (lf 2105581) (lf 999900281742016524) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462613) (lf 8486484142194890063896) (lf 101715094462613) (lf 101715094462613)) (node (lf 1098977826827436180) (lf 136352327336000) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376022087) (lf 138001058758704) (lf 6376022087) (lf 6376022087)) (node (lf 3260711) (lf 7305658333195195957270) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 954857688331354156) (lf 891813892429758502) (lf 2483101701)) (node (lf 2886000675) (lf 864785691287486508) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231119024) (lf 1026940568922259546) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911047) (lf 8190984947447971807240) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 1035940073541779532) (lf 936857586492899398) (lf 7527046286980775231620)) (node (lf 1515697) (lf 918833287144243252) (lf 1515697) (lf 1515697)) (node (lf 48933166948361) (lf 1103489670241091596) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194321) (lf 8191291192222633558024) (lf 16175194321) (lf 16175194321))) (node (node (lf 46731190542357) (lf 8855247886883911794712) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 8855464076158700388406) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 1130500274499485732) (lf 14966972615) (lf 14966972615)) (node (lf 3219847) (lf 828744804740546580) (lf 3219847) (lf 3219847))) (node (node (lf 14564139161) (lf 6715425576528734748700) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925158) (lf 8855464081656258527296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 134703329247300) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260741) (lf 1071957876451164182) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 1026919677798285323) (lf 7305703380186586021930) (lf 13221666949)) (node (lf 55528894341157) (lf 1117004869317263404) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 136355548889194) (lf 15235375299) (lf 15235375299)) (node (lf 1974503) (lf 7969669054559328321544) (lf 1974503) (lf 1974503))) (node (node (lf 1695889) (lf 1080983766665396314) (lf 7674737351848366751806) (lf 1695889)) (node (lf 94569476931722) (lf 8855473082258443518004) (lf 94569476931722) (lf 94569476931722)) (node (lf 120410416439491) (lf 1130500273425743892) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007251) (lf 7969660049559096819724) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 1035911484024504344) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686381) (lf 119852807815226) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 1130496976098770982) (lf 16174948557) (lf 16174948557)) (node (lf 3244301) (lf 7305703368091958116372) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 7822284264148849655836) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288703129) (lf 116555346772040) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376087631) (lf 1130514569895690302) (lf 6376087631) (lf 6376087631)) (node (lf 3342673) (lf 7674755344256643710998) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 116557561364538) (lf 855785096081817648) (lf 79791760533807327459983364)) (node (lf 15369281669) (lf 1117024660526858284) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 134702523547656) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177901) (lf 6494019600652427411464) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957257) (lf 16643866635) (lf 7969930297422576746566) (lf 5435957257)) (node (lf 97318390243469) (lf 7822284278442500816950) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 1130496975025029142) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007221) (lf 7969732107153134878732) (lf 2007221) (lf 2007221))) (node (node (lf 100615582834835) (lf 1026904284635660312) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 1080983764853276730) (lf 12148170915) (lf 12148170915)) (node (lf 48384216547396) (lf 1103512761730449446) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211543) (lf 8781541973183208931348) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 981870487788011548) (lf 2080595991) (lf 2080595991)) (node (lf 32438948806682) (lf 8412670172889455689804) (lf 32438948806682) (lf 32438948806682)) (node (lf 140752388292816) (lf 1130514570432561222) (lf 140752388292816) (lf 140752388292816)) (node (lf 774702708119928856) (lf 1071957876719599642) (lf 774702708119928856) (lf 774702708119928856)))))) (node (node (node (node (node (lf 286725) (lf 918817895927611416) (lf 828755800930730020) (lf 286725)) (node (lf 6375858207) (lf 8855473069064303984668) (lf 6375858207) (lf 6375858207)) (node (lf 4362592303) (lf 981896876067078220) (lf 4362592303) (lf 4362592303)) (node (lf 6778806307) (lf 1103503967784779846) (lf 6778806307) (lf 6778806307))) (node (node (lf 10268778629) (lf 7114014727) (lf 1071957878195994672) (lf 10268778629)) (node (lf 56628540203047) (lf 8412535051706494795828) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284410613892) (lf 1130511267736879112) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1957999) (lf 7305703361494888349704) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 6346382606463792283672) (lf 8191291228506517274698) (lf 14026940557)) (node (lf 1062946280693907596) (lf 8855301946572114755638) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 1130511268676403222) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130777) (lf 7453250294686092181516) (lf 16712130777) (lf 16712130777))) (node (node (lf 819742003801809030) (lf 7822338305145354944536) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1482805) (lf 1080990361923141690) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1130507971483648042) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195163) (lf 6272586621870053474326) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 954848891969896476) (lf 7305793448880598712356) (lf 1597575)) (node (lf 1286297) (lf 819749697295401004) (lf 1286297) (lf 1286297)) (node (lf 4362584112) (lf 8486529211176512684116) (lf 4362584112) (lf 4362584112)) (node (lf 15369543845) (lf 1130534363252768862) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 119856096297032) (lf 936853188446388286) (lf 95118293082253)) (node (lf 11879637129) (lf 8855301945472603127860) (lf 11879637129) (lf 11879637129)) (node (lf 126457193447558) (lf 1130488178260787212) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957436039342) (lf 7305793433487435923464) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14161191059) (lf 1116987275788779544) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 8486457137089800208438) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1130511268944838682) (lf 7449731147) (lf 7449731147)) (node (lf 901182) (lf 7305793435686459179020) (lf 901182) (lf 901182))) (node (node (lf 101715094462601) (lf 8855464059666025971736) (lf 101715094462601) (lf 101715094462601)) (node (lf 34088551858198) (lf 8412670166292385923136) (lf 34088551858198) (lf 34088551858198)) (node (lf 51682952658966) (lf 1130512369932877872) (lf 51682952658966) (lf 51682952658966)) (node (lf 3244331) (lf 828759098526138390) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 1035922481624170540) (lf 1071957877524906022) (lf 2483200005)) (node (lf 11476967587) (lf 918828887084433452) (lf 11476967587) (lf 11476967587)) (node (lf 5570617411) (lf 136354072445018) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526567) (lf 7674512142180183867400) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253963) (lf 136353133191244) (lf 972888582535184458) (lf 253963)) (node (lf 32438747504683) (lf 954862084163272756) (lf 32438747504683) (lf 32438747504683)) (node (lf 50032947060803) (lf 1103496267310956556) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507057660081) (lf 5682263784414951669772) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83418980732527781374738436) (lf 8043600154838469885976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215908654132681342992) (lf 1117024661197946934) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535523156041) (lf 1130511269615927332) (lf 44535523156041) (lf 44535523156041)) (node (lf 3293443) (lf 828747003763834900) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 8486313007608072929308) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 1080969471202246720) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033282596890) (lf 138002266783818) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293511) (lf 8781505945485701529622) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 100064886734902) (lf 972878685991010346) (lf 188423)) (node (lf 10773348927598900822020) (lf 8486484153190006341676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 1103464381204840456) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355549855972) (lf 6493992579054663139336) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1433735) (lf 125351439925259) (lf 8191327250706466537534) (lf 1433735)) (node (lf 24741897609229) (lf 864791188308705334) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982089117834) (lf 1103490770289606676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 6493929530858903093260) (lf 2023603) (lf 2023603))) (node (node (lf 7822122132367603810436) (lf 7527136356769936703512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686353) (lf 954875276826345530) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 1130507971215212582) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 936849887495585812) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 85769021095964) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 1035953265466703944) (lf 12953526425) (lf 12953526425)) (node (lf 122610177917086) (lf 1130534361105285182) (lf 122610177917086) (lf 122610177917086)) (node (lf 3342703) (lf 6493992588950267789338) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 1035911486507892760) (lf 7305703376888051138596) (lf 286739)) (node (lf 1826975) (lf 1117024659453116444) (lf 1826975) (lf 1826975)) (node (lf 4228341791) (lf 8855464088253328293964) (lf 4228341791) (lf 4228341791)) (node (lf 15504007363) (lf 1103500669518282826) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 16643473415) (lf 7305793455477668479024) (lf 221195)) (node (lf 88859811120685952352403462) (lf 864790088797077556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964839556) (lf 1130514566271811592) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856897071) (lf 855785093397463048) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1450129) (lf 702645109585575960) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 981884780365283382) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697860) (lf 1103496267982045206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303956054201) (lf 7969786150348663422988) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48929945346069) (lf 8043735262827291246616) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557064724) (lf 136355548889146) (lf 3557064724) (lf 3557064724)) (node (lf 1098997070630109380) (lf 1130514568553513002) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326235) (lf 8191048005539336503318) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335443) (lf 819749699509993516) (lf 8191291207615796346916) (lf 1335443)) (node (lf 1253521) (lf 918828887084318764) (lf 1253521) (lf 1253521)) (node (lf 106115691389105) (lf 1035944469642133588) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 6124949611188743929864) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112710479093893) (lf 9060565064) (lf 891820490707484740) (lf 112710479093893)) (node (lf 1368201) (lf 1026919677798449204) (lf 1368201) (lf 1368201)) (node (lf 48933166964805) (lf 1130494775330652172) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856716849) (lf 7453376393276635529224) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 810731500642664472) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 8412697182392592056374) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1130522264061280282) (lf 14027448523) (lf 14027448523)) (node (lf 17249018049) (lf 7969885229540465754124) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416393365) (lf 136349643259928) (lf 12416393365) (lf 12416393365)) (node (lf 105015642841255) (lf 1117009268706017344) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973286937) (lf 1103500667773452336) (lf 5973286937) (lf 5973286937)) (node (lf 3211569) (lf 855785094336987158) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 136350985674796) (lf 7674737338654227218470) (lf 10000343173)) (node (lf 15235080355) (lf 94565114118188) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 1117019166726733924) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 6051207670890045292552) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 136353670062164) (lf 1071971072872398928) (lf 647199)) (node (lf 90067113590792198824411146) (lf 981883681927544884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 1130534357749841932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 6493920523659648335884) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 1116992773347000344) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678096) (lf 981890277923356730) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396576851988690042896) (lf 1103496268921569316) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211529) (lf 828752501322055700) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 7822239228152575868956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 981896874993221704) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967331868826) (lf 138003206307928) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244363) (lf 7969876227838769135638) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 1026920779659116598) (lf 7969849217236121141290) (lf 1237127)) (node (lf 125905692565667) (lf 8486529189186280128556) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150469) (lf 1130493675550572552) (lf 55530505150469) (lf 55530505150469)) (node (lf 58830516477995) (lf 6272640657369000624136) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695919) (lf 126450951569415) (lf 8191246189211708604484) (lf 1695919)) (node (lf 24741830492172) (lf 981884780365168694) (lf 24741830492172) (lf 24741830492172)) (node (lf 42336231399437) (lf 1130517865612050452) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 7453160222693544607756) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957885309060) (lf 8486367048604578218008) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 136353132675130) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 1130512369261789222) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 7305766418486741418004) (lf 3326223) (lf 3326223))) (node (node (lf 1946320908) (lf 1117004868243521564) (lf 1946320908) (lf 1946320908)) (node (lf 34638576115755) (lf 126450951569480) (lf 34638576115755) (lf 34638576115755)) (node (lf 17248805073) (lf 1103496271069052996) (lf 17248805073) (lf 17248805073)) (node (lf 83571943604235) (lf 7453250302382673575962) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1106053) (lf 136349643497496) (lf 936849888569327652) (lf 1106053)) (node (lf 12819095703) (lf 8486313016404165951532) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 1117019165116121164) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 55531981545509) (lf 1103500669920936016) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1269899) (lf 981890277923356679) (lf 8191246178216592326704) (lf 1269899)) (node (lf 15503646887) (lf 1035926877187293236) (lf 15503646887) (lf 15503646887)) (node (lf 56630151028807) (lf 1130522262853320712) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960527) (lf 936849886690279432) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 8855139800492854706200) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 1080963973643829302) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027648652) (lf 1130525562327777302) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2105595) (lf 909828289194442764) (lf 2105595) (lf 2105595))) (node (node (lf 48380189523976) (lf 8855392002071987912728) (lf 48380189523976) (lf 48380189523976)) (node (lf 1098979476296319140) (lf 1035933474257174592) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376071239) (lf 1130525563669954602) (lf 6376071239) (lf 6376071239)) (node (lf 3162407) (lf 7305649325995941199894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 94567060275244) (lf 7305703377987562766374) (lf 1089541)) (node (lf 1335331) (lf 94565114003500) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 136353669791828) (lf 12953526449) (lf 12953526449)) (node (lf 16040911075) (lf 7305541231908302716936) (lf 16040911075) (lf 16040911075))) (node (node (lf 7526974222789667537028) (lf 16644104264) (lf 999906881764573252) (lf 7526974222789667537028)) (node (lf 1515685) (lf 136351522029620) (lf 1515685) (lf 1515685)) (node (lf 48933166964745) (lf 134702523580428) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194349) (lf 8781541966586139164680) (lf 16175194349) (lf 16175194349))) (node (node (lf 29138736029715) (lf 8412526029114077249560) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 1117012566569861174) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 1130494776941264932) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 8191291194421656813580) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007061) (lf 7822194192156302082076) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505322647) (lf 8855419045659984740416) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711884953) (lf 1130534360165761072) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 918833285130780683) (lf 8191291208715307974694) (lf 11074117765)) (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1080990361923174502) (lf 14161600707) (lf 14161600707)) (node (lf 16711999717) (lf 7231799291609604079624) (lf 16711999717) (lf 16711999717))) (node (node (lf 1187975) (lf 119853881704455) (lf 7305793463174249873470) (lf 1187975)) (node (lf 783720904639398026) (lf 8855464075059188760628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113813212455107) (lf 1130494775867523092) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023669) (lf 7305577262904345001996) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190661) (lf 954846689523875864) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460911) (lf 1080969471201902650) (lf 12953460911) (lf 12953460911)) (node (lf 14027448525) (lf 1130525563267301412) (lf 14027448525) (lf 14027448525)) (node (lf 3326217) (lf 6494019607249497178132) (lf 3326217) (lf 3326217))) (node (node (lf 120407194837147) (lf 8855256896282189807644) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 136353132675144) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 138004682702958) (lf 1826911) (lf 1826911)) (node (lf 3211601) (lf 7969885235038023893014) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40133852209157) (lf 136351656796214) (lf 7674737340853250474026) (lf 40133852209157)) (node (lf 15369347237) (lf 1117019162968637484) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289283) (lf 1130496974085505032) (lf 117111747289283) (lf 117111747289283)) (node (lf 58830449360938) (lf 7305658325498614562824) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 3288473613) (lf 136354877718539) (lf 7674755370644922777670) (lf 3288473613)) (node (lf 130304007577771) (lf 136351656132662) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336164282380) (lf 1103472078725873686) (lf 42336164282380) (lf 42336164282380)) (node (lf 2040053) (lf 6272586616372495335436) (lf 2040053) (lf 2040053))) (node (node (lf 2080579607) (lf 918817891968155672) (lf 2080579607) (lf 2080579607)) (node (lf 3959840803) (lf 1026940568519524410) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 1103500667102363686) (lf 14698569875) (lf 14698569875)) (node (lf 3277077) (lf 7674737328758622568468) (lf 3277077) (lf 3277077))) (node (node (lf 10537312397) (lf 8855392004271011168284) (lf 10537312397) (lf 10537312397)) (node (lf 34088820293674) (lf 16643866696) (lf 34088820293674) (lf 34088820293674)) (node (lf 1777873) (lf 1130525565414785092) (lf 1777873) (lf 1777873)) (node (lf 16644104203) (lf 936849887898239002) (lf 16644104203) (lf 16644104203))))) (node (node (node (node (lf 1597573) (lf 819740903416971292) (lf 7231979450987862016036) (lf 1597573)) (node (lf 1302685) (lf 819749694074175532) (lf 1302685) (lf 1302685)) (node (lf 864796144030826654) (lf 8486484175180238897236) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778552356) (lf 1103503968992739416) (lf 6778552356) (lf 6778552356))) (node (node (lf 42334217805837) (lf 136352327852096) (lf 8781623053369664536624) (lf 42334217805837)) (node (lf 12416508069) (lf 8043645206227906461748) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 1130534357481406472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058031) (lf 7231979435594699227144) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570256915) (lf 7822194189957278826520) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 8855355989767643299894) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1130496975293464602) (lf 6376005711) (lf 6376005711)) (node (lf 2007277) (lf 1071957875780075532) (lf 2007277) (lf 2007277))) (node (node (lf 119307280507029) (lf 981868288764755992) (lf 119307280507029) (lf 119307280507029)) (node (lf 1098979476296204436) (lf 7822338327135587500096) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6375923735) (lf 1130507971886301232) (lf 6375923735) (lf 6375923735)) (node (lf 3309863) (lf 7674593214670058078230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 909828290939273254) (lf 4630585349)) (node (lf 3422871587) (lf 8412580083304722071596) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 1117018066544001114) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 5534689829625983565832) (lf 16040911015) (lf 16040911015))) (node (node (lf 139275) (lf 1035940071326973963) (lf 972886383511928902) (lf 139275)) (node (lf 1450121) (lf 1117004869854134324) (lf 1450121) (lf 1450121)) (node (lf 48933703852041) (lf 1130511268005314572) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194289) (lf 8781587002582412951560) (lf 16175194289) (lf 16175194289))) (node (node (lf 29138736029701) (lf 1116991673835356184) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737416605713) (lf 1117018064128081974) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 134702523777060) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 7305586274501646270484) (lf 3227907) (lf 3227907))) (node (node (lf 7969822186296669536392) (lf 7084360458003596869660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925142) (lf 1117018064799170624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 138001864130628) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342661) (lf 7231979443291280621590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 1035926877187244043) (lf 7969786166841337839658) (lf 13221798021)) (node (lf 55528357404677) (lf 8412670155297269645356) (lf 55528357404677) (lf 55528357404677)) (node (lf 8338874188302428700867) (lf 1103458883646619656) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 8191029983444245594120) (lf 2040039) (lf 2040039))) (node (node (lf 1302667) (lf 136354072715354) (lf 7969885257028256448574) (lf 1302667)) (node (lf 95668988559498) (lf 1117019163505508404) (lf 95668988559498) (lf 95668988559498)) (node (lf 8043708269824413548682) (lf 134702523645972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 8191020978444014092300) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 83569997725720) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607917) (lf 125351037042746) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027432081) (lf 1103478676869480486) (lf 14027432081) (lf 14027432081)) (node (lf 3260685) (lf 855785094202769428) (lf 3260685) (lf 3260685))) (node (node (lf 981871590655615114) (lf 864776897476165660) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 136902151184565) (lf 1080980466318344264) (lf 136902151184565) (lf 136902151184565)) (node (lf 6376087583) (lf 1130517868430622782) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 8781559988681230073878) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 119855827861562) (lf 891813893100847152) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 819754092120686644) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 138001058430984) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676941) (lf 828755799051681800) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 16644137066) (lf 8191291226307494019142) (lf 5436219409)) (node (lf 130304007577741) (lf 8043645207327418089526) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 1130500273559961622) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985504407) (lf 1035911484024619032) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170899) (lf 136354072313914) (lf 12148170899) (lf 12148170899)) (node (lf 48384216547348) (lf 1130534359494672422) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227927) (lf 7674755343157132083220) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 1117012564825030684) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 8486457149184428113996) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1103496271203270726) (lf 1859683) (lf 1859683)) (node (lf 810731504870522904) (lf 8191210137324945391642) (lf 810731504870522904) (lf 810731504870522904)))))) (node (node (node (node (node (lf 548869) (lf 954846692946640920) (lf 7305676355290286866468) (lf 548869)) (node (lf 1302683) (lf 1117019161894895644) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 1117012568046256204) (lf 4362592287) (lf 4362592287)) (node (lf 7181492323) (lf 1130525565549002822) (lf 7181492323) (lf 7181492323))) (node (node (lf 684626317392527492) (lf 9060565050) (lf 7231979457584931782704) (lf 684626317392527492)) (node (lf 10846928735012479320070) (lf 8486322028001467220020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026932878448541828) (lf 1103490769484300296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856929895) (lf 7453277314084833198088) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187977) (lf 6715317487938654404632) (lf 8191327257303536304202) (lf 1187977)) (node (lf 1062944631225090188) (lf 1116998272918487094) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1103490770423824406) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130745) (lf 7969759128750899150860) (lf 16712130745) (lf 16712130745))) (node (node (lf 819742003734659206) (lf 8412634115505134338072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 29140413874196) (lf 136354877718586) (lf 29140413874196) (lf 29140413874196)) (node (lf 119311307530389) (lf 1103489672254357546) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244315) (lf 828747003898052630) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 981870490002604060) (lf 7674737337554715590692) (lf 1204363)) (node (lf 12953297041) (lf 8855256905078282829868) (lf 12953297041) (lf 12953297041)) (node (lf 532542) (lf 1026937270387376212) (lf 532542) (lf 532542)) (node (lf 9003074083391570215076) (lf 5460866824533992112136) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479126669) (lf 125353386082376) (lf 972881985465417790) (lf 112710479126669)) (node (lf 1450151) (lf 1116998272784269364) (lf 1450151) (lf 1450151)) (node (lf 126457663250566) (lf 1103472078054785036) (lf 126457663250566) (lf 126457663250566)) (node (lf 1080995317645164718) (lf 7674728314962298044424) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403111059) (lf 6715425574329711493144) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 954863183674900534) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1130512368456482842) (lf 6375989319) (lf 6375989319)) (node (lf 770110) (lf 8191237151226128269324) (lf 770110) (lf 770110))) (node (node (lf 119307280507017) (lf 1117018062114816024) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091751) (lf 8486457142587358347328) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1130514568956166192) (lf 1777753) (lf 1777753)) (node (lf 3260715) (lf 7305703369191469744150) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 94565113888779) (lf 7231979452087373643814) (lf 4630683653)) (node (lf 12013838499) (lf 954857684640268332) (lf 12013838499) (lf 12013838499)) (node (lf 5570650179) (lf 1117024663613866074) (lf 5570650179) (lf 5570650179)) (node (lf 127008828350631) (lf 7969660047360073564168) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385035) (lf 1035944469373550603) (lf 999910180299456586) (lf 385035)) (node (lf 58827026571307) (lf 8855392017465150701620) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979623499) (lf 1130517865075179532) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248952529) (lf 6051198665889813790732) (lf 17248952529) (lf 17248952529))) (node (node (lf 83418980840614172431630340) (lf 8412535036313332006936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124835161333678124) (lf 105557948629050) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62127843434569) (lf 1103490771363348516) (lf 62127843434569) (lf 62127843434569)) (node (lf 3318163) (lf 7305604288900155785236) (lf 3318163) (lf 3318163))) (node (node (lf 50029859659795) (lf 810733701947621404) (lf 50029859659795) (lf 50029859659795)) (node (lf 12416639157) (lf 136352327614528) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 134704134553680) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342663) (lf 7305793441184017317910) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 100064618414134) (lf 999900283755282474) (lf 319495)) (node (lf 11611185315) (lf 981879283881033772) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 1130485978969063432) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076801099) (lf 828752500516749320) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695879) (lf 1080989263955099748) (lf 8781623061066245931070) (lf 1695879)) (node (lf 26941055082509) (lf 100060390441014) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1130512368053829652) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 828744804203675660) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309074) (lf 7822284261949826400280) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8855301943827497320592) (lf 981896874993221690) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 696403) (lf 1103489671985922086) (lf 696403) (lf 696403)) (node (lf 3244303) (lf 972878684514615316) (lf 3244303) (lf 3244303))) (node (node (lf 1946370068) (lf 1080949679992668188) (lf 1946370068) (lf 1946370068)) (node (lf 16711688377) (lf 125351439925320) (lf 16711688377) (lf 16711688377)) (node (lf 14967054545) (lf 1103490773510832196) (lf 14967054545) (lf 14967054545)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 83572212711448) (lf 7969786163542802956324) (lf 548883)) (node (lf 10671579287) (lf 810742495758942252) (lf 10671579287) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 1117018065604477004) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 1130522267282505802) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 16644137018) (lf 7969876242132420296752) (lf 352267)) (node (lf 12282290339) (lf 954862082686664756) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 1103496267042521096) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 882806691161735176) (lf 7584211023) (lf 7584211023))) (node (node (lf 1712273) (lf 8043483061248158040088) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 1026920777310076982) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 1130517865746268182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16711884985) (lf 855785093665898508) (lf 16711884985) (lf 16711884985))) (node (node (lf 48929945346057) (lf 8412670144302153367576) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973740181) (lf 918839882200711232) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070630109332) (lf 1130517867088445482) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178789) (lf 6272631657866327261206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 94561892663303) (lf 8191327236412815376420) (lf 1597587)) (node (lf 1581209) (lf 954857684640153644) (lf 1581209) (lf 1581209)) (node (lf 12953575609) (lf 8855473099850629562452) (lf 12953575609) (lf 12953575609)) (node (lf 61029808136231) (lf 6272523563778688778248) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552835717) (lf 7114129419) (lf 909834889216999492) (lf 112711552835717)) (node (lf 11879620745) (lf 1035926877187407924) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 1130496974353940492) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584202832) (lf 7674737322161552801800) (lf 7584202832) (lf 7584202832))) (node (node (lf 14161240211) (lf 7527082313574408159256) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 8486484158687564480566) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1130525562596212762) (lf 14027448519) (lf 14027448519)) (node (lf 2105585) (lf 8191246158425383026700) (lf 2105585) (lf 2105585))) (node (node (lf 14563877013) (lf 1117024659184680984) (lf 14563877013) (lf 14563877013)) (node (lf 105015642841239) (lf 8412697187890150195264) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 1130522265537675312) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244337) (lf 882806692101259286) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 136350985707564) (lf 7969885243834116915238) (lf 11074084997)) (node (lf 12013887651) (lf 1080958476085690412) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1080989262411546724) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 6493929528659879837704) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 1035947770123173978) (lf 999917876880851032) (lf 647215)) (node (lf 90068884478223274941366282) (lf 8855419039062914973748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 1130485979774369812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 828743704692031500) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 864774695634288664) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333661712) (lf 1026926274868150330) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901283135817486237712) (lf 1130517866685792292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227913) (lf 7305649324896429572116) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 8043600157037493141532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719513) (lf 1035940071326974024) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967331803290) (lf 134705074077790) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293515) (lf 8781532967083465801750) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 100064618692662) (lf 8781505956480817807402) (lf 1368199)) (node (lf 125906229436579) (lf 1117018063456993324) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 1103473177297993736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 60480320979018) (lf 6494001586253917896712) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 7600842271574581133446) (lf 126450951569419) (lf 7969930296323065118788) (lf 7600842271574581133446)) (node (lf 26391299260428) (lf 1026920777309962294) (lf 26391299260428) (lf 26391299260428)) (node (lf 44535388872717) (lf 1130525562193559572) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 7674521151578461880332) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 864774698452910104) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 1026937269984591930) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 1130514568285077542) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 7305793440084505690132) (lf 3178773) (lf 3178773))) (node (node (lf 10537361557) (lf 8043735265026314502172) (lf 10537361557) (lf 10537361557)) (node (lf 34638576115739) (lf 1080990361923141704) (lf 34638576115739) (lf 34638576115739)) (node (lf 1827025) (lf 1130517868833275972) (lf 1827025) (lf 1827025)) (node (lf 100064618266635) (lf 7305703371390492999706) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 1138821) (lf 136349643530264) (lf 972878685588357156) (lf 1138821)) (node (lf 14966579351) (lf 810742498040643628) (lf 14966579351) (lf 14966579351)) (node (lf 105565935550638) (lf 1080976068272013388) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778798148) (lf 1130522267685158992) (lf 6778798148) (lf 6778798148))) (node (node (lf 1400971) (lf 1035933474257109003) (lf 7969930285327948841008) (lf 1400971)) (node (lf 127005875298467) (lf 98963160514612) (lf 127005875298467) (lf 127005875298467)) (node (lf 6912811079) (lf 1103503963624030216) (lf 6912811079) (lf 6912811079)) (node (lf 7449927759) (lf 972878683709308936) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 1116978479695626264) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 136351656247350) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 1130534358420930582) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 936849886958714892) (lf 2056429) (lf 2056429))) (node (node (lf 10268893333) (lf 1117009266021662744) (lf 10268893333) (lf 10268893333)) (node (lf 1098979476296319124) (lf 105560230395968) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376071191) (lf 1130534359763107882) (lf 6376071191) (lf 6376071191)) (node (lf 3211559) (lf 7674584207470803320854) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 94567328710700) (lf 855785095410728998) (lf 872488965)) (node (lf 2617548835) (lf 1080958476085575724) (lf 2617548835) (lf 2617548835)) (node (lf 17248559289) (lf 1117024663211212884) (lf 17248559289) (lf 17248559289)) (node (lf 15504007367) (lf 7453115184498247565320) (lf 15504007367) (lf 15504007367))) (node (node (lf 7527046280383705464964) (lf 981896878281670732) (lf 1071964475802632260) (lf 7527046280383705464964)) (node (lf 1351817) (lf 8412634130898297126964) (lf 1351817) (lf 1351817)) (node (lf 48933703852101) (lf 138001058463756) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192107185) (lf 7969903241739952013320) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29139004465171) (lf 8486313005409049673752) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 8486529194683838267446) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1130496975964553252) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 8191327223218675843084) (lf 3187075) (lf 3187075))) (node (node (lf 12416393353) (lf 8486276978811053899804) (lf 12416393353) (lf 12416393353)) (node (lf 135801968320663) (lf 1117012567240949824) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006204568) (lf 134702926594110) (lf 136354006204568) (lf 136354006204568)) (node (lf 3195205) (lf 972878684648833046) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 918833289358835764) (lf 8191327237512327004198) (lf 13221601413)) (node (lf 55528357404707) (lf 8412634126500250615852) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 136354877751398) (lf 15235342531) (lf 15235342531)) (node (lf 1892581) (lf 7305586267904576503816) (lf 1892581) (lf 1892581))) (node (node (lf 1302673) (lf 119855827992666) (lf 7674728344649111994430) (lf 1302673)) (node (lf 783720904639398026) (lf 1117018063993864244) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410416455883) (lf 1130496974890811412) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056437) (lf 7453151215494289850380) (lf 2056437) (lf 2056437))) (node (node (lf 117108257235077) (lf 981868287690752024) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460909) (lf 136352327270458) (lf 12953460909) (lf 12953460909)) (node (lf 132505178595533) (lf 1103512761596231716) (lf 132505178595533) (lf 132505178595533)) (node (lf 3178765) (lf 828755799856988180) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 954848888547131420) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297241) (lf 1026937269984591944) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 1130511271360757822) (lf 778331) (lf 778331)) (node (lf 3244369) (lf 8191246163922941165590) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852274697) (lf 9328721978) (lf 7969885246033140170794) (lf 40133852274697)) (node (lf 12148056197) (lf 1080958476085968940) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311491) (lf 1103478674856214536) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177957) (lf 7674593206973476683784) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 131948912394247) (lf 7969903275824812474438) (lf 5435957261)) (node (lf 95119232770189) (lf 864791188845625398) (lf 95119232770189) (lf 95119232770189)) (node (lf 43985633050636) (lf 1130493676490096662) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007269) (lf 828752500785184780) (lf 2007269) (lf 2007269))) (node (node (lf 3691192343) (lf 954846689523990552) (lf 3691192343) (lf 3691192343)) (node (lf 3959840787) (lf 1035947767908483130) (lf 3959840787) (lf 3959840787)) (node (lf 1744981) (lf 1130522264866586662) (lf 1744981) (lf 1744981)) (node (lf 3326229) (lf 7969885233938512265236) (lf 3326229) (lf 3326229))) (node (node (lf 86321998758028) (lf 1117009266290098204) (lf 86321998758028) (lf 86321998758028)) (node (lf 34088820293658) (lf 136355548889160) (lf 34088820293658) (lf 34088820293658)) (node (lf 2105561) (lf 1103512763743715396) (lf 2105561) (lf 2105561)) (node (lf 702645113813434392) (lf 972878684917268506) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 1138823) (lf 85771235573788) (lf 7305766427282834440228) (lf 1138823)) (node (lf 12953313433) (lf 7084369473998944649260) (lf 12953313433) (lf 12953313433)) (node (lf 105015575691422) (lf 981901274113589332) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789637) (lf 1130525566756962392) (lf 15369789637) (lf 15369789637))) (node (node (lf 80999653353768227677749252) (lf 136352327884864) (lf 882809992917844030) (lf 80999653353768227677749252)) (node (lf 11208532105) (lf 8412580087702768582708) (lf 11208532105) (lf 11208532105)) (node (lf 127007486173379) (lf 1103463281961631756) (lf 127007486173379) (lf 127007486173379)) (node (lf 131957436235982) (lf 7305766411889671651336) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10134659219) (lf 8412490000317058220056) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 1117004869988352054) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1130500273828397082) (lf 7449747535) (lf 7449747535)) (node (lf 140754267570412) (lf 7231979437793722482700) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10268893321) (lf 1117012564556595224) (lf 10268893321) (lf 10268893321)) (node (lf 1499191) (lf 8412634137495366893632) (lf 1499191) (lf 1499191)) (node (lf 51682952757318) (lf 1103489672657010736) (lf 51682952757318) (lf 51682952757318)) (node (lf 3326247) (lf 6494019608349008805910) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 1026915282100977708) (lf 936849888703545382) (lf 1409392645)) (node (lf 3422904355) (lf 864785693569187884) (lf 3422904355) (lf 3422904355)) (node (lf 4765294659) (lf 1035947768177016922) (lf 4765294659) (lf 4765294659)) (node (lf 16577781959) (lf 828743704423596040) (lf 16577781959) (lf 16577781959))) (node (node (lf 253969) (lf 112157300195339) (lf 999907981276201030) (lf 253969)) (node (lf 1515657) (lf 8043735278220454035508) (lf 1515657) (lf 1515657)) (node (lf 396360752573235268) (lf 1103490769752735756) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 132507191877809) (lf 8191327221019652587528) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801155093) (lf 819738698957897752) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446957) (lf 1035927976967716918) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 138001058660388) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 7453160227091591118868) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 810733699665920028) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1035933474525855808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 134703463465030) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162439) (lf 7305766419586253045782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7231862348606289805445) (lf 98963160465419) (lf 855785095679164458) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 8486457131592242069548) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613893) (lf 1130480481410842632) (lf 1613893) (lf 1613893)) (node (lf 1974501) (lf 828747002958528520) (lf 1974501) (lf 1974501))) (node (node (lf 1433739) (lf 1035953267681312868) (lf 8191246185913173721150) (lf 1433739)) (node (lf 1417261) (lf 1080962874132480052) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 138001058529300) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 8781316788803793485836) (lf 2056439) (lf 2056439))) (node (node (lf 117110136348821) (lf 1080947480969297944) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833297) (lf 126450682888250) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 1130500274633703462) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293453) (lf 882806691967041556) (lf 3293453) (lf 3293453))) (node (node (lf 981870491076804746) (lf 1116998271173656604) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12416622745) (lf 136353669611592) (lf 12416622745) (lf 12416622745)) (node (lf 778319) (lf 1103500668712976446) (lf 778319) (lf 778319)) (node (lf 3211631) (lf 7969930271034297679894) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9740205143286557491204) (lf 119856096297018) (lf 936849889374634032) (lf 9740205143286557491204)) (node (lf 125905692565637) (lf 7084369478396991160372) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 1103486371437723656) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 7305676339897124077576) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 136355549077616) (lf 8781587036667273412678) (lf 9731940489)) (node (lf 130303739076749) (lf 8412580088802280210486) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 134702523662358) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130743) (lf 7305658327697637818380) (lf 16712130743) (lf 16712130743))) (node (node (lf 6715326495144419672198) (lf 83569997840408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 1035953265466703930) (lf 12282388643) (lf 12282388643)) (node (lf 396363501956268052) (lf 1130500274902138922) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3277079) (lf 7969930269934786052116) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 8486529180390187106332) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 954875278302806092) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 1130517868967493702) (lf 6913040483) (lf 6913040483)) (node (lf 83572212318232) (lf 7969885237237047148570) (lf 83572212318232) (lf 83572212318232)))))))
set_option maxRecDepth 524288 in
private def p42111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30fa929c0930dd61b7c19582d905ee106c20f82dd079a006c0118101077e0b04928c19f010d493e046808f1a3e35fc8c2832b249b00b416e524ba48a0c7403380d10ece1cfc3cc92412493019c14391a3046a35fc19582dca4830e7c9205219a3ee4862923c713233e347c0ff85e51b61479e8f39241882e10bc6cd523580a2021a8f3ca772376082c91a8dab1abe47b48d58d7f04760c74033839f050e1e6439f87670f2e1cec3e58cb30116491437586df23ce03440798c7924820afc1df52458e26149429492439b4e457c6d25241a33e347c03691ed235635fc659808b0bde043c6d8852b01a203cc63c819f247a490420880ef004e0602920c19f233e01b48a181f7023e060291ec52b0a5a14bc6d38da50cd6110c2de84d2a3cf479c8cf8d1f03fe17bc6d852359abe47b48d58d7f04760c74033839f050e1e6439f87671966022c07b851f01a207e48f3919f1a3e07fc91a8db0a33f02548cf523580ce022c28f831d0f321cfc3b380f701a207e43cb873b0f96482429b853b1b4e369433584eb0886133a904c7130bc9479e0fc8cfd2432080c8e991e71b6129de8dd832f241247b491e924303f2106c20f83cd07620a546cd842103f202fc18c808f00de32dc1719241068a1eac3d687370e761e843ac8a770bde043c91080ef23a607bc29681e3013e001401f82cf0cd633a253bc1f90e2e1c543658a730d5a343c0fd82a11a56353c8e981e3246929ce539869114ed490e8dd923d241247b48d5832f00de082c8e6841b083e0ec414a8d9b196e108417180090a2e490411880eea483212434888448013023c17180f5001148fe8af8e06a47b48248f691ab241948ee08981192392347291ccd2722be34a291bc079000605e2912c0fd0a3e48921a5c34b01a148d607a80412467027c1a292318eb248be3f587aca45b026429680eea44f489c0684bc58fce1df25e0cbc50d222f02915c77d24531f9c3b352278ed245468a88178a4130a84904522581a21ab41a5c76b0696488e3a387b0a443487c697820319e5487e0fd81ff1a294876003849c80130c4c3898345233a1eac004806500d21cdc67d8d090f42457c167866b1a15486e046808f1a39484e07e80f9192148261978093240a01bc8dd87170dd61ba418192090416106c20f8421074e0ec408080ef23ee464c09892131b0634046cd8d21063207ec046851701261ba43738065233a03f407c8dc918fa012c296852f016e452c283845ca42b485490b82e12433347c0fd8cfca42f34740fd8cfaa42b33dc0fd8d18a427366c9098d3ea327024c0fa9192a4270b846c152118f96133a3bcc7e90ef1483e03c80d1232f465c3a5520d8556360a905c7e30f114826197828f240f082c20f4d459a8a31b42578d48a40b092416e5203885a48061d38416a3ff0e7c21091f4a3fb0c3c03380d1233a1d9c210873f082e1e641cf8286a3f7468c210839f082d46fe8df8794a32b46548ce8e1b232246a28fcc1fb02f147de0f891d2a3eb0d148ac8286a3e71fa43ca51f1a3b247b28f7c7eb0f0947b638b91eb860a0c2404b832b23d3091416e51e784161c4c2f280ed0456106a8f2c5370bc9478e3f487bea3c3146c03481ff23bf03443b187370fa615328eec78523b71fac3b251d98416475e19291d58862106a8e9c71323a302540ee518d8dd61b7c036806f077e46328e7c7370e9601e28e6c20b239710bc20d51c9842246128e3c11f02fd47163bf87e30f35470e0bc807923831de48dfc7e90e9546f63f58770a3770ff439251b989ce13328d5c097235546de27e84e0a36b03b42f251478132451a8d9c78104760a1c8d8c7470f3946be300866ea35b1e7406887470ed5467e389919ea3570cac16c51a98bde38928d3c3a9234b10bc20b40c9819603248d1c23b050d46862f28e24a33f049c0f0519d868a466e06891998f56465e3f48762a32b1c4c07e83450f561cdc3b180d10a32146c8c7519380a602ca8c8c7130a4e148c8c7ce0922be384a8c6c0e301ca107a8c5c0d701b2107a8c4c58b02d1461e13c915ca30b1c4c8c1c09503c1106629d85e4882f10640748416a3030ccc354824d81d6106a125c24b049a1bca1c3c13304aa0e1a053c0a70a2945fe0e281e6a2ef1bec8bb517d866e10928bdc5670af945e624b859ea2ef0de41cb51758dfe1bd439683d10e2145ce0bb83a4a2e31cb437a83e70e2145be8b586f2a2db1ad438f516b805a00bc30842d586560b528b4c3430855459e33e847b0a1945962d491638ace15ea8b0c3910246058a897c453225d457e04c853508a613928aec6fb07b20e528adc34922b31e548abc7e90f55455603884a0a2a701ac08381ab010d45463f1877ea29f128c8a6c6370c7e1bca8a5c0e101ce00ca8a4c0710a6a12828a3c53709c94516035810f2271450e0838209033e08ca8a0c53f01dd44fe28c8550a27b041c89dc06b227306e404351378bde44a289ac11f02c944ce0868366a2631efc3f487d2a25f026429a84dca25b17e438f512b8bda1c7a894cc8d0b7a3262893c233224b1ccc38f511d8132113488e51238a5e4486038844b0945447e035810b010d447627c852d09b9446e29784a0a233131c2e0511784920b5236dc6e90db64456340871e825f04bc0ed51138ade15c40195111867e1aca887c37307fe0fd2886c24906520a62174c33f05d1) (q (ReplayFast.packedGroup 6 0xc4c53b87170e2a1b9c36f86510382469c04980a505be0b8434782cb0d96197c08291b70fbe19ac1648dfb1a962d7c02a82b7016e323428384af1bd51f7e938808f24ae2fb434c8c490fbe1f8439d873f0f961e648f38d6d1ade110c26784670c391a3e17082df011e495c18987130d5a49ec1a082c9187e280c3478105236e28cc06881c90bba17bc6974a338126023c92b87650ece1cec39f87cb0f32479c6b68d6f1a6a110c26780552481280e04792571ae637fc69591e70a5249bc3cc42cba48e3152052d1a70382023c53b92570dbe1b9c3288215233e46ec3a183130e2e1c540528d1b0476479c3ca87970e6e1cec3d587a3059e19ac69491b70d9634ac07e86ad24b5029638b81c105860b2c181825504ea469c0478a7724ae1b7c373865123761d0c189871514661b2c5019137014a1ab46b9823b23ce1e5c39d87a30d120b3a052c093042a467c189871324f231546208b85014a49dc0588695242613840769254a26f023c3898e0b24e235bc07e86ad047647f462081c9170928ce38b81c105860b2c181825504ea469c0478a7724ae1b7c3738651042a467c8dd8743062604148db9137140635bc11d91e70f2e1cec3d182cf0d1249e493b8a3294071c4c3358bed170630fc62481c50c3a280c23380b1182144de38b82c306060c4c3558663056e28cc3358c56946735bc64691e701f2456a165d1a70382023c53b86df0dce194410a919f0e8646ec38b87150e2629945198a7124da0b2c33586950d9604148db8d6f1a5207240e291fd136e03e493b9136a34f08543a191bb24a6469c28f852b0a5237fc2f78e06a4a701b407880f901ea317c0cf8087003206028d3c215234e0364118841aa34f47b40e08a770dbe1b9c3288215233e1d0c8dd87170e2a469c365925324da0b8c6608ca5198e1ab4259927924ee317a936ca7114e71a2453951a7a34e495c10a919f06261c5436f86d70bde499c17185f50e2229d2933c08f195a3294665926d23cd070653b925723761d0c18981c124ca356c6c58c750a5203e49338caf250249ca943c0d101424a0e3b187e90ead499e94181c114ee499463a8d8b0126499c25984af1b1e36240828507250b015c05b5283838229dc9328c751b1647b49339281896612d46c785f51b25499604b832b05b249948f641c180da070404b832b05b20b748f6801b246b03fc92841c194ee495c36f86e70ca208548cf91bb0e860c4c38b921b1ab634746c58529246a042c93b81c1056e0c0c69b823705121e5439b87ab24fa32bc93fc0f505ce0d2293ec093009602ca0e0c3130e2e1c4c15b83031a6e08dc14487990e7e1d9c93d81c10d12280a0e0c1c1038a03441a08a64a4f71a245c152798e2631045c281c5140949de036925124eb012c02681f6a46b46ec6c58529042a467c90d8a7724ae1b7c373865100da1d0c18987170e2a1c4c3658d8f01fa1ab46208b8517de495425884ab01b2364c6c481a7246949ce01b921d00fa0a243a580110e6e1efc24e51b78a5a46da938c5250a5237ea937c73f039249a23a4c7c701a21d243b6521d8f2a1e7439b87470e961f1490e526794ee499404992570dbe1b9c3288215233e46ec3a183131ab6362c63a852901f2499c082926f01da46dc6c68443093a1efc3e287370e8e1d2c3ce807d000a0a22937c215233e347490d806d083e03bc1cf853105163654936c79903fe49ae39f92698ece0342933c7170e2a1b2c93152658126085419582d9083e0bdc1d482c0a4c7484c1898713243634746c58d8f18ea14a43568c41170a0724930c0d10ec61d9c39b873f0e961f0c90ed21d00f9497e3f387c2a4bb0cac6c15255842a467c20d841f08420e7c1a687ab0e6e1d8c3ca80d10516495292cc2f705b1494e04792570dbe1b9c32883130e2e1c54365925324b2479c3ca87990e6e1cfc3d5876724b61ab46ff8d2b1c3214a40ff80d0a4b731545c282c90691496604783131ae6346c6bc851f0d5a07fc62a8b8501a20b243b592230691495e03380691ad9494e04783130e26494c28f86ad18aa31045c282c906921eac39b87630f2a03448f392558392346a929c7131ae637fc8f385290f3a1d1c3e2849d08864794705524f851248f611a82dca433469c6e851e784760a223a1ca772376479c90c80f10e8601b491e924b80964942922c39f030948f66af821524a635fc11d919f1a3e01b407880bd01260c740338c7901f636ac8d385ef058236c402a923d0e761e5c9248289073e18a4317841f1b4a03b4253523d812649143d187cb247a46dc6d3866b0b7a0b3c26882df2483139c05b51b781261c4c8db4743a43203c405f91e7237629dc6af831d00ce33f410592531afe08ec9258c7923ee490468f828702321e6c3a1877f02f206240c58d9b19b610bc0fa8232a4970afc6cd524785922e1290cc20b23ce024c53b8d5f2376493c9298d7f24aa039407692472432492a923c23b248a0c740338713233e347c92b82890c5218bc6d2915f248e369c068866b0eca1cec3e592091b6216f4269843d0945495e8cf8d1f248a0c7403387990e7e1d9c06881ff241236c292aca771abe46ec8f392531afe08ec049924f248a0c7403387130dd61b9c36f841b083e0f341cf918d02020efc14380ef233e1e6468f873f0ece03440ff8db10a7614dc3288da51b4e18bc3358b830392) (ReplayFast.packedGroup 6 0x488462a923b1c0e14ac0044c55858614a40048cb68d1f0c4c9208d090c5e315489b868f05c6328a920c2c30626370469085290c5e07ec0048c55226e1a3c65b523b8e2602648af84e1198213f46ff5211a48210bc9369211247608ec8dd866b2482019c04887430626105c1cf83d523461e5c39d87a3059e0cf45e3526da37648ec335926d2482484429280910e860c4c91481f903f647ec17082e3056a34648fb8ca897832efc3458bc0a3f708ec03382cf0f421e8c39b873b0f561e5c8fd8344a5170f941e98416a453019c18980d10ec61d9c39b873f0f561e648f39229234548ee8dd8743014a02442929211248249b49459293251e46ac91d80670626082c8e6842f01b203b420b83d30466078c94a91f7195e0b9c948529581221c4c90b8d1d01a21d9439d8785039e16f42f28d94a52746ac07880f901ea31d4657806b036e1f7a947d1ab25264a3c90b5293a3fa08dc948c2b51a6d4a3e8d58211230a048466b91d303c6019c189842f23ee105c657839f007e027c3ab87590e6e1cec3ca87ad05161a2c1a4528ba4821c5c945928d856a0c0a945c0a514ee469a936d241242246ec052874314ee49b4944d1a719f549b604883130cd608ec15f82b518ce33dc07c82e1226e0b3c34587a3245e0d22920c0a51a0229dc052820b0dbe1bac1df8417248207ec9368d20a48329dc05288d50656037c36f86eb077e105c210820b231648448dd852501221d0c1898d83001232dc8fb8d21023249042f78dd10b7a4a2407c8c7d009645142cb8dcca51308ec03391fd01a20b7c17087651a7e1cec02a87850166078c0e75241a37629dc05288d50656360c33592110a4a02443a183130e2e1c543658dc901fa1ab4920528185c232a28a9c04d22a5484653b92111ac549e601c8078a4df07ec68d926d8456474a908d1bb14ee1d0c05291a71ab619ac38b842f082e0f5415a83031a6a0b8453c51a78656235637586df041647341df841e814b29dc46a80a4940735bc3178dfa814b029410a919f237629dc90d91a72422492c5018d6f0d22299a92ac7eb0eb1466e8cd834894cf29dc3a1924723761a2c533524781fa03d46b991b71959299e8dd8a770e26457c6b6852924ae1d0c18987170e2a49541a487ab0e6e491c5338c4323da499e8db86caa4ab0b8469a82b51ac5280e8dd8a77042a467c05292112496469c90d87430e2649548af8a0324cb0b846a582b51b8949568dd862f0476019c3a183131bf6495493282cf0f421e8c39b873b0f561e5c8d1839f082e10841a383450d5a03d46ff91b71981499634891baa4ab46ec317874306261c5c38a82e105c6352466082b7236e1b2c6ff92130a3e1ab434892418476019c3898c43171249040e4873701a21eac3b3834d0e7e10843cc841724a70e7c8d1524b8e26346c694862f22be349a908d1a7042a467c052862914ee46ec38b87150e2619ac9088d1b0c5e349c1658d2f0d16492c36585d71885492e036852f094d491e3b187a1059e0b4411c81c91a6a034415b80f918e148461fe92110e4d49063b187a101a2072416952359bfe0b2c70c5211814a46ec8d3866b0e2616f43458c430cc631128d3c215233e486c05291bb0e860c4c53b87131ab63474033862f1b16457c16591a71b1a365429281ff0b7a03443b187650ece1cdc39d873f0f561f2c3cc9211050e48a61cf841708421a2c1a652118e2618bc6c5915f1b1a1494008869109a5456e08281c180aa02ca052c215233e46ec3a1831314ee1c4c052915f0596070446a8d5b1b2a34746c6852b0122469c0338215059636540ff915b01a246743b384210e7e105c3cc839f0515469e03680f101f203d463a924b195d456e10a82cb1b2a16f40ff809100ce467c16f915b01a203c407c80f518ea32bc93b927ca2b70b7c04880670eca1d9c39d873f0f0a1f2c3cc828b05120e7c00680112316107c0e784cd01be078c273809d017232ba46ac09706560b6493291ed00da012c91a41c1842a0294165919f23761d0c1898a770382280c33591371a3623546bc5137811e019c11d91e71bd70b3c3cb8a338fd61e8a46ad1bb14ee1d0c05282150382280c33585250586023c18987170e2607fc2de88d514ce0c0c15a82b7146603443b3873f1ac61e648f34a3381f231f2501c08f042a0b2c389915f233e01b46948d6f1c2207fc11d852b23fa03c407c80f5191a492c66147df8096021a0e0c08f05961c4c8af919f06260b7c17082e303821ab419f83410fbe34a46b78e1103fe019c8f3852b235923b691487988fbf1c4c292866b11da280c03387df11a9280e292866b11da023c3899267012628cc39f879923ce35cc68d8d35020a16f402a8a03176528ce04987130ece03440ff85dd1a3234ac5d98055020a280e11580b291db023c6658d551af23864049805500ce041405b91e709ce141c3cb8df50e76110490841c18596467c18981c10a4a19ac34c87e10e7e1e644768d7911ef019c8f348ed8e2623dc32d88ed140630fa47bc71311ee310c501d1e70fbf16f468d41c185c60b8416f808f05961c4c8af919f0626330c6948d6f1a96384403391e700aa14ac0ff87970f321cec39f87850ece1f84068869901fa0b240e08e0a859714ec90441c181261c4c8af919f1a52041429780b32412078c70881ff039a045c8c98ce8814b08548cf91bb0e86))) (q (ReplayFast.packedGroup 6 0x4a82951c0950e2600dc01c8cb919c24a8609081f303bd4a76161929725324a7494fc20b08354a76690929b879a0f645445299a52e084494a91cb23b2366a94bc333064a029294ac211233e1bac36f8337014a0ccc8e5841f077e47dc1508a66a5270dcc20583f6a52304048c9528f86664a2e29992898d761a92914c7710fd61d3290bc36d07ed481e68e866b1a5144a68948c688bbb145c29c85330a7e17748ce80fd1c32382c2de8d2a8bbb07242ee8d2e9a6f175c53540c3866e029419992072356485c1a38337014a0ccc8c686eb0dbe0e7c1df821508361084061853d0f6318ec35440c3a33e486c3ec92570f6203c406180f501fa34dc92380e10a7214cc29f92131ae6331c6958e191c1637fc8d1804b016e110c2de879d09ce1f743e784cc9a6f32bc6c78093109714cc07747d9861a0c3c6ad47b1a4ae467c1a287af0fce1e643d887d92346358a3ecd2571ab60a1c11b82b71a6d1ec61a287af0fce1e643a7925724361ec414591a3050e18a463a8d8b000a1a8403e86bb0966363a3d8c3450f621f743ec92571a3635b4638884b0d561a9428b853f233a07fc6bc484ba45235cc08786bb0a66212c07752298a3646062598552868f0cdc052833323021084105841f052a0ec435086a90d561aec29e853f05420ab49098347069e1ebc3f3873d24820c3403283330d5214fc29e8539011e48a491082032392381c64c8d551c22044c11c803b2503110c0094347a42633ec18683471a1e34243d78cf718ce12cc03487e700761d3c03e5181882e0a548c047378a4e148c39b5279842a0ea420f526f81fe49f2936c1212391485e90b925d8666472c92dc0eb248f1aa432d86a4a4531a8435486ab0a2e0d2a90bc3370149454608382328f370db41c44697a2a2019c3b4879b01a21a5c146521581a2476c3d14a6794ce4a0465752118e2636348af8d8aa3fb025c19582d905ba0b7c11a91fca34b10841a6513980ce468c145862f1b1535160688d1391da468a682c7e70f3132f667d8cd718ea32a60c5817898ab03e407a8c5e94cf0b9c1718d368e8f1f9c3a747438e2632348af8c888e7f019c93c473b8cd635ba39bcd6f22be35b2347c7130e75029653b91bb0e261d0c05292110d1e35bc67c915f1ada1cdc10591cd01da1cee2ce85e51af11cde389915f1ada14a467c8065248e0c4c37586df077e105c10588d508420cac9378d5b0012023c65680d1236e1d8c6b987370d5a1eac1a6468f814a46ec3a1831314ee1c4c37586df00ce1a3c8c683bf082e462c46a80df01da0cac39d915f09ca0074017843d089a472439f8d091a0a33ec294862f23ce1e743a387c5093a12bc2568c672272344a39fd21b0e26457c21080670626360c6e08d21047614a431781fb051200243cc8cb70e7e46dc3b38dc90fc303f4068473b8d1e48446e2468f856a019c3479211014a46ec3a183130e260afc39d915f1a16352c646823701f200ec5338c5519520d2434382890f2a1cdc3a58079031e1f82654c0670f561cdc3ca8287073e469262ac0f900ce0c4c70586ad06921eac39b87950d220a22533c2df05c246ac6c6473b857e48448dd8743062629dc38b87150dce1b7c328873b1a9635246368a670a5218bc62a86cb1a9e1ab42598bee98ab31b46a480670e2646dc88e8ca91a8a49ca39dd1bb0e864844033831314ee08dc39d8c8d140649c46fd80f90512487425984b51c161f862fa8e0e8e7746ec3a180a524221cec34786910e86299c04c823714ee1b7c37386512516019c8dd83130e2e1c4c14487950e6e1d2c3f08c89007601e40c5818f19ce380c10591cd085e0364076823309ca13840fa85f5177f113428a4a6781f203d490991b718bd1f868dd85290f2a1cdc3d5875701321d0c3898a67177e46dc296911d18be1384642808b05ce010c3f04bbfa3761d0c18987170e2a1b2c64886ad0692496c16f91ab18e9299e3ca87370eae0264389803b243a12cc2578a671bde473422680ed09c9299e04c8713236e14b488e8cbd09c2022c17387e189ce028a39dc06706261c4c6858cf718ce342411b80f90a5218bc144921d096612bc687911d1a091a3e90880a523761d0c1898a770e261bac36f868f082e0efc3f0873b19f2342c8af82b51a1233dc31782e1226d1cee53b8743014a484434787e10586023c36f86eb082e0efc1cf91bb0e2e1c4c3738065177e02648af86510e760ad48e683031a6a03b417084e514e200bc53391c91a351cee53b86df0e2646ec3a192110d1e105c1cf86eb014a0efc3f08065177e457c161808f062608ec8d187970e761e8c16782e105c60afc15a820b1952352463691f70a5203e490a9228977f023c1898d6f0476468c3cb873b0f460b3c17082b51a951f8692e8c5500ca105c1cf91bb06261c4c37386df0132457c328926d01da0cac2728d5b1b1600bc294862f23922efc477828b242e1e6439f87670fc203441a18698a4db1c4c8af809924da106a92ec7131a1633ec04c832b05ba106c01880eb09c91a3e0528a770d1e4a243479211014a29dc62a86eb0dbe10bc1df925d0e26457c04c841f24db03ac10c84e500620b74920cd8b234f16746ca4c55a34e3632347d211085e371453b80a5085e235407680df084246ec3a1871309ca00bc8e48d630dbe1b9c389915f0ca20b0c38b87150d1e1b2c2a191b70bde) (q (ReplayFast.packedGroup 6 0x361418682cf047608e46b28d41053a36e23b8c2dd1b0904f68cf87150e2e04f43b887cf110a10ec10391f7056a0c223b8c5dd0dd61b7c38b83c3077a0a44902829d079a0c0c51f413d8bba1bac36f8717084228fc1fb83c3077a0a449028a24826b0d1c691813d026a0fde210877107ed04d616283471a4604f43e783391a3e0c4438a8717110a10ec09a8d1d243647241818d1b056608ec63482cf01f21e848ab8344826b0ce41a38d23027a04d468f82c506520cb468d8d3100ce4974188840b081a1c844388d2f244a22662f78d2a827b04d419c8d1f068e348c18882c50dd61b7c1cf82911a360eec03383cd027a0cb46988d1f06224974200840d0e4234bc2f78d2b1132489292ecd311a3e1c5438b87211a5e17bc69586cb1bd71ab45c44b6b86da0fea51fca35080228fa09ec0671a3a486c11d8deb234504d61a38339058a2dac68d8135044604f25b5cd230bba1c5490291c916d628d42008a3f23f70f3421d4b6b8e2e2daa8e4cd230e2e1f3c5b5c303053a3482442c77116a51f3e4428a34827b0b1419c85dd068e1c541418135084210ec1e683e50279177638b809701260c14424413d80ce0ce468f83471a460c441628713027a1f3c43788711662472c3ca87e90f560d1407880fd01de34ac2ee85ef111334c4443c7211a5d1f3e09e83470816348a09ec339068e348c1628717146a221c57983a319e605fc01682dd251904d668d80670672347c1a38d2306220b14389871723921f3c5bc8a35111622245a9840315e6472c690879d0f320f1c1e987dd0fce2a5c4ae87450f4a0b4468e82dd006208d41228309020208cc0fa80b119a2138c5b5813d026a34a426280128f9f47241a387cf1a360ce468f8d23058a1bac36f877107760f4c8fd80f101f208cc93b8c68a3f71dc41cf8311080247ea8e5c067239547ee033889b068a1ebc3f387992397468c143923d1a3947261a382090f9f346c69186eb0dbe33cc1e183a30ee22bca1a3d297253e0ce416287cf1a3e0d1c68d830f00ce030c8f68093014a4a5c210925d231a0404105841f01de0e7c29c85331a5234ac04880fd23f60d1468e87af05ba1f9c11a8799050d0d1e06191ed01264a5c9028346944b0a7418147cfa52e1bac36f8095233e1f3c10891c9239600b41df82dd068e366a19ec42d1a410ce616291d906721bac36f833d1a4628941ab877105764a72544c2bb0775289619e8d2306721bac36f8401081628fc51283cd253922162058a248ee3102c2008b02867b0aec8cf83390dd61b7c1de833d06ae1dc4512433d8dd61b7c1de8339067a2c0c3b8c40b1b710cf619c84011b710ce637586df146a0d5c5a991d92532467c15d83bd256d0b1616291d906710b1619c82c5067a4a621fbc40315e50dde14d83ba867b1bac36f919f05760ef4579833d255e2d4a19ec88b0e261dc219cc2c50dd61b7c9548a89233e4ae419c8d9d06ee0cf45a9437785be0fb46bf919f19fa367495c83cd15e6081c1fb83a3053a357a19cd2b906722d4c1f38b8a86734ae48cf86eb0dbe0ce419ec40306ee2bca19cc33d06720b7c1f6919f111222146818d85254e0b841718d651a8232e411d82b325420b4c6408ce10f4a4a8c0c587e70e9e01e295cd19f0dd61b7c38a843b077a2d4c95bcaf3255f100c6dc4a899a42347c162888b05be4abc06c8a891a320b841738d1d194a0b6c196801b016e02cc95b8b89067e08ac5a952b78e2a1c5c95ac55b0d952a2616292a91a3e4abc44582df053a0acc63480f91512346c0768d231a3e0c4444488851a3a0cd411d92b385a61e943d187e70fd61e643d691a323ce100c31492b1869a1aac34f52af858a222c16f82d91a3a0b8415a8d18a55b1aac35052a9a52e4aa48e68d20a55708541df52a9a52e0b7c8d58211252a472c6cd52a7853a0a8c6a082e11b394a6e6ed85251bc90fb604a83ec9513091416d47cfa52e1b5e108841e87db0b6c16c802d01d246121bac23505b50b1637586df058a0ff41f683fb06ea0dcc1b687cf233e100495386d7053a4a6c1e18b028daf467c04a86d70e261bac36f83bd15120e5c103812103c14a9e37586df254e4a6c8ae83bd15114a9e36b86eb15462c0c1e383948f9f0b7c3898d1d012e0b6c16c801b0062091412480d901da0c2c190832d09ca346468d8d1f1a6234a41738067050e02442928ca50f3a02dc3ee84e70ed61f3c26784411a4a141c69580fd081a034294ec2a707750fb61f6929d254b0ad4690529d9a320b8468f9299857634821f6c40b07d90fde161843523ee299c65982e51a750fb68cf83ed07fa1bac36f840107ee095494c829d07862c0c1c4929aa533467c37586df0e2a0ef458182b108750fde8cf80950e261bac36f83f7077a2c0c3b8c207045607721fbc6eb07ee0f1c8ae8b0287ef467c1fb8a8907120b8417282bb19660fe610391f687ef1bac36f837785560f0a162c3f707f20ddc1b9836d058a0b0c3b8929d253231a469082b90566347c1708d18a53b0b7c6918c81253a32e407f81f124f94a7617282e31a820abc6ce47718e264a746918095233e340c10381e123ee048465c8ce101e6062c3b8519f841e467a3b8d2a300c60b7c03c874b0e9a1fa43f587950ee2468c6b292a519720b941718d4105363672952c0950e264a84670814303c607740ef80d7003202ca950c0950e26) (ReplayFast.packedGroup 6 0x1c4c29185271bb64b668af8dd8a5af4b5c18e831f1ac94b5e6be831b1bc948fe91f8e10a5ab4b846fa51ad8b7a369a2cdc59b0da546563908d848ee318bc8f344238cd62de4269834b87e60d2a1d0c3a10da507063358b7880130834004820703f203a406e806319e633e468a808d03824b542118cfb05ba00c43b88d17063a465457280f901e64b5c67e519581d6038c314862f095234223b8c009040e33cc1068d1501ba03ac074842319f633e416c92d5038202340fc80630d521a94314877115ca0c3c1ad8cfc95cb46b414444238012083468a92d519f207041038cf3011a07e407580e900c60c542118d170d521a9431482890f3a1f743b580d10ee303e407d8cfd0d7e343a211c009041a3454074872111aa340a1a5c44708921b4a0e0c0e901ba08d411d82dd19f5002637586df02de0d2c211800907fa0e8c1e18771038208341d1919515c94a7e3908d96a32b175c111930095cb37446d8843526024c1457241c18696108c00483a302de1bac36f83fd07861dc418d806301f24a7c0e0820d1c4a023418d91951b2a0fc49848af2a32b07e407580e901ba1c4c16e82d900620b7c272919d0a4a38420e0c06306360e8c07c929f0ee2023410381f901d203740e08721232a4b2416f82d8a53f03ac07486a90d4a18a435591cba5b20a2a3b8c31b040e03ac07480dd25fe472c3ca87e90f561c8469886a50d564c3468f80f90699070638985d715d90026103930f1a460d2c3b8816f01d20834985842300c64a7c6dc80090382379498692d301f24b9a986c0eb01d24b020e0cdb9040e348c046877102de07e429581c105764b4a10dc66b1b09070618e806301f203443b187670fd21f9c3d58799069a0a2435586870c522f02004c2071a4602343b881f901ae03a406e8063043610d496980f9061e4b9c6f2852b233a0b7c16c8d8500120b8465c81c11a814b9e18780eb01d21aa435286290d560a2496cd1590699108e0b7820701d24b64106842311aa348a211c0e902de4b64985834b01d60374987929f08460c3c18a831d261a4b4a211c77100c64c44144879d0fba4b9c6ed852308454b9e38992e6a62303ac07480e30c521aa46f2862f094e3762211c08d03f2018c3b580d101f2108a94fc771011a07e4031871326220a1c3ce87dd0ed61e0494f818f0b3a37846ec915f1bb6148c06880fb262717d46ee531181d603a406e830f062a0c746ce930d9b0a379498682d8a61f05bc07488d4a61b0d6c352530b91aa378a96cc34b02de081c03186eb0dbe0ff418d83a307860fdc96c92ff011a08349838db101f24c260fc80eb01d24c24145879d0fba1dac0688695248e3892984c0eb01d218a434886a91c494c1e15d8dd0a60b023418d80e901ba018c1f881c51b2a0b7416c92c5046a0b7c665828701e600dc04f9197a32e1e72981c23b07e20b7c16652ff841a34ba96cc3a30bae4b621a5c16f040e03a438986eb0dbe346c46a820d078635946bc834b25fa16f46b7915f0b3a35b297ec40325b10d2e1068d790e6e03a40b788d51aca1bac36f83c3040e346c04681f901d60374031871325fa35f435286ab25fe356c16e82d900620b7c2728d6f0b7a4c041ae8d5f01f20c441a553018e262bf42058b4ca5ff08346bc80e902de23546b282071a361c4c1f892ff0bae2d3297fc0e902de23546b2831701d64bf46be86a50d5608346bc873704364bfc6af84351ac54bfe1038d1b011a07e406b80dd00c603e41a582df05c60b8465681c11a694bf61068d7901d205bc46a87211ac94bde03192f6881f0fc420752fb8e8e1eba3b8c0e901ba08d411d87708943112c25052f980c6020297bc03b00f14bd631486a8a5e7365c1788d58a5e3018c90752ef862e0c346ce51cf80c6473a326c64d0d514bb63358e10a54300dc01c8cad2542335239bc7130e6d4bae18f8d96a5d31c4c6ed92e7a2be4b962ce8dd8a5c7356414e8dd4a5c312bc24e52df81d603a496ec63d0d51470e03192370fba1e74143800d000a470a91bc0630ea61e0491b52db8a564642476c8ed05154b66389840115d9473e8e78762a5af4b1465152d58e26148c2938d0b22be3422969cd9d074633f236bc3250dad476e00980d123b61ce2968c76b059a4b3e3ee87a8a3d334ec6bf809723d14b3608f92caa5934b2469842f1848a0bc2965c06d042e0602964c3f11b2d1ee63f387b8a58f091418247c78f6a1f1a962c09305e60b62961c32725831af435252bf8fba1e2a95ed28301a14aee3b280d0a3bb0fc406891dd03994ae66bf83f11b394ade04b824885e3025c17882daa553018c07992a8a55f062c66f52a9813e01ec953c7470eb54a7e08c8178a53b0fc4166528d84220c9420d5277811e0b3292ec4010849489619082dca40b1f8c3d351c98f52465e3ee875e85f7024c08182fb0381455e8ec8d1e8493092419482dc947f1ea40098a258fba1d12442cd150e42345a438c4b30f9f03448cb807a8f431afc35245dd8ed603421a3cd23233e340a19ccd01058b467c690413d86da0e2a09ac2c506720d1c09e813483bb36e415f8c80827b177409e919f1a0601946ce8713040e07840ee91f7005a00bc09081e31972338404580f5007e027c3ac87570fd61fa43b287ad0f421f3c16e80ed06160cb427283491bca376c35685251bba03442f782031bc51f3e65c808b1b3a)))) (q (q (ReplayFast.packedGroup 6 0x4a06705851d198602742a64de18b7a07fc04681cb266a28fe51f92108397382c6c6851d012e092416e8241046a4cba00fc1c90396378400f80e506664a046f1401f803e378c8e68dd0a4c31aac1a6401f87e24a046ca8023003e0b726f0c1c50392023403192611bc2150c9af830b064e0ccc19693111b0a4b846ce80f3006e0b8c9b0d2bd013d4c4e01280ee9bc3498404687130e2e4c4c04c853909c21394273844d0a2a026c9af830b06664c446f09338a6bf4c4c9aec539248d4d2617080c2a62749842de8ddb066647346e252618b7a1c4c1f893130046007c01280e501ce0b749305279a4f237426a2ce19011a14649a48d95062a35129a4ce190a32023404b82d923fa0d5c6d85281811a002438b83f11b2a025c124832d05b24cd416e8d791c2208d4122831b1aaa00ec9408e190a664d22940c06301f6146457280d10c521d9435487eb0a7a1ce49408e06a66f376c1999336a6b3157c0775353820203ba99bd2791b894c4e2de81c9011a002438b83f126264cdc04b8249065a0b6416e8235048a4cd46fd932f0a5e4d2635280ef0d7e4cfe0828308a66b025c19682dd00621c4c29c84e4a65f018c6fd8e0b1ade14f407d851d06361aa4990c62915c94c4e1f885bd038a0724046800900c61c4c2938a3f0a86043c29993091b1a4d1c04c84e101e600dc07784e701420c2c95e4a3f8a4e16f404680090e261c5c12080990a72138427284e70062113428a8a3f02024784077832d1b1d09060318d8d1c16025c124832d01f60902984c533065a4a228f0c08d1bc303ec25991e0947f0c2c18880ef05ba040c6bf424185ba12cc6b782450636352c10fc0d100764cba004c0e901d6081c12080f901e603ec0048d1f194a34ac8db87a12641002612080fb01e603e400480eb01d21c4c105820d147e48ec10f8b53261237846f18e111c4a0fc40e04de1a612087c12080f301f603ac51f923b04161c4c6f08b7926261c8499a531381d203ac004824101f203ec51f8b530412345c70d85970bea388a6f0d309041608241f88d032626165c6f053138416090407d930907e24c4a984c0e901d6002412080f901f628fc5a9820d04164adc9aa51ad8c82129a5a9c6a50c9a369435f8dfe843f090407980fb01d628fc91d820d041603e400480e9267246b499f934b147e083407480eb0012090407c80f301f646b499f92b7266e082c99c83f104124d2437586df0b7a19ac9848e1f031e257410f8b5307ee0ef41eb8b8aa613090407d820d0bea38628d6c6a50c9a46b46ff4a3f841a082c104824101f603cc00492b70e264c2451f935526b20fc45bc935b0cd64d4c9a6535b9c4a167468b53599bc64d5e2ce8d02a6ab361494fd29f1b2928fe984820d0416090407d80f301f24c449a9934d0b7a28fc6d85353a69e1c849a8cccb236e38629a7cccd236e386a9a6ce1326971c847084a3f80124adc12080f301f608349a3820b26220fc4104934902324c2406082072436110c2de8e250cd628fc14d8d54a623378c6ee8cb90b7a4c429a4d341194646dc68753479b2a32bc6c785bd236e36328d6c6bf196636c48db91ac947f018c01d8239147e0b4a9a2cd171bca04641f881d2a5db1c84976476d8eda03429a1c3f1047f19ac2df823ea68334542de8d0aa67f38942de918ea67b4cf418b83191bb219346f2533da56e36146c5864d25d14cee3f3873ca6674ba4999518f8e26463a99cc7131bb2378c8af85bd1bb54cde90885bd1b294cd63358ddaa667361418c8de4a5bf139496f844d1bad221690d933303a604644425333a5920fc498d533181a24cbe3b187e90e9601f2996c4e709c14cae259818b00f54ca6273854c848300241538240a64f018c971532580c600d403e53238b3a342a990c009256e081c98fc135240e34c298cccc3199a16f4975c66b09a54ba618b92eaa5c7034496fc7630fd21d2c03192d5807a12bc03e526189ca3632901d2031ba146463a387d689970c5c1f8800f0022074c26582d28483090400482ab1b35090600492df048114ae03192608483081c00492b7243607e40318a7726164ba41208009256e29dc985919125aa149429552d5841a002453b92b7261609048c88207243607e403180d10ec61fa43d587211b2a374414e92d51aa946461038009256e486c0fc80631b2e0834712919101a21d8c3f487ab25c64b5617083448483002495b8a772616081c90d81f900c61c4c98c82411a624b24104820d1a2e389408c919101a21d943f5878503a616f4709915f0b3a3822120c063040e002453b92b726164c6490d81f904824c84335852b01a21d9c3f387c30a561c84348820d01d6037403187131c22457c2728e07087a113496a452b8e2614ac98f4241a43604d41209321841a4c6e3908d94848307e438983f10e42090498d87a30fd61d94068931f8a52083491f531da2be384298dc2d1067e2e243318b8a84831c4c5bc85250b7e03443b287eb0f4608fe1698241047e1b4a98cd2b7243607e4974c20d1a4637946c28de304124b8468180d102321d943f587850f964ba433585bd09a6111c0e98449262f0fcc3695271a4e238242908e12a62b1d8c0685311a36e376a987c00500f94c2e97783111b094c2696f8008a60b466406840098412002297fc23b15c948e638985230a4e48e28ccd19906994b9e31d8da4a5c3) (q (ReplayFast.packedGroup 6 0x46dc296936319952e2638a87170a861ab4365869117112206389915f1bea389470385290632018c06887630fd21d2c3b387e70f861e641538e250632381c294800900c61b9c36f8d790ca208ec317828d110212741cf83a3000e345403d9285831206121d0c01f0bae389438981c322be381c2948099011a36541248d79063a18bc95983a11bc607f494252b38bae36540e180f925660c846d852859bea1c4c8af852b1c0d37d6389915f1c0e12bc2598df5223a38620e1c5d7038603e49838db0a40719446a2c62f1705131619092c48387175c70881c3098a378a315cd79240629da262c01f0bae02940048325250a106a1d0c00900c6025c124832b235635e416e841f08360b7c18e8235073e108414387950fd21eac1a28d448387007c2eb8e250a4a023403181fd063e03443b287eb0f46070c95b93431b29070e00f85d71c4a149404681fd00c60c7c06887650fd61e8c6bc81c31b2a19ac1f8823b05a5070e2eb8d79003e3894292808d03fa018c18f80d10b7e070c6d883a10d561ab470c84c501b203b42b184e70c55199e33386d28c57149406887650fd61f2c344868b099e004457244c5812e002403182dd106208d42978ae50c5e381a1d0c097063e03443b387e70f32466c16f82db046a2b94143862b0741070e04b87650fd61ce43b187e90eae175c046806306424b1416c82dd19960b7c11a803724f2027c26281c300254d8e1719362a6534ca42715363a65a49e2989c0990e264c4a9afc44d26b3040c28a53138a5a044498984e4a68f0aec6ea4de5a376379296ac0631c124b546fc52b38132002407880f901e603ec9a382dd004603bc2968dab258a331a93cc037014544c6317852a8f4b18ac36941cb80c6468a0e3c7211c25007e046800900c61c4c00f81cb038e02648af853909c24cd42728e0709ce365421e844d1bea00f425791311c3246dc66580f324f20c2c19383311b6235e4171823b059a01f43a387a4a4f3026429c871309ca00949ac86a4a263023403180fb0a3644c418583331bc607f499851318a3603ec35286a90d5618a42a7913124d5071e0e5801f011a018c70881c70a6649e4185832706620ccc1968db11af2378c6ca80f9047607f49af84c925654d7e299935d80c628fc5725279a516071e0e58e110b7e007c04680631c3203ec28c81c706160cc4199832d1af2378c6ca823b03fa03443b287670fd61f9c3d1879905a6468c33683a0838f071c9235159869a45648d151e18a32018c22191e0a4d7018c8f0c4b30939071e0e58e111c32038406d853d1c0e110c259926b1bc6071c6ca91e124f2487a99fd1a30f2a4874940c7e90c521eac93086a0a3c3002420d84b303963844221851901f6007c04680632502127431486a10d5647841868db1250b10b46e851e18a3203443b187650fd21fac3e987a323c14a06708851901f6023403187c30fce1d9c068830d1a8b47646d841c78012107c1cf841b1c3203ec046806304920b746bc8235048a355401d807d0e961fa439a8013038e3512935c1cb0a7a381c259844301b6038428c80fb003e023403181fd1bc2365418b80d10ec61d943b387e90fd61f9c3e987a30f86127431486a10d5647862a784e7098e13a427582d11bea332c16f92849bc3018c12482dd1af2091418d821f1aa928fe31485bb8d761a7a0e5c5bb0a86072c1968331064e0c2c07680df0b7a07fc04687131bc2457c27091b709f2139421e91e125c61aec031869f0c5249ac51f8d6ca4d7018c293926b25014b8e07c80f319654a0603187c30f32127425791e71ad147862de81ff011a018c9a392111b1203cc01b852726b937861968331064e0c2c07680631b1a369c6b780f90d7628fe11d869f0c52176c57245bb83960ccc18580ed01be16f438985bb2672376c6ee84e109ce47822ddc1cb06620c9c18580ed01be16ec2de81ff003e02340318713147e37848af84e109ca139c22692810c521a7c355933f1b5637fc6f780f90a4e4b8a9aec4af26614cfe0ff808d00c603ec28e91e101a237a43b184b90fd24cde3e9854ea50307fc04692811b5637fc6f780f90a4e12bc295528183fe023403180fb0a3a478497f8d6c9bc3018c7058d6f01f6147411d80d115ca1d943b387eb0fce1e8c3cc82d3050e181c1d04a3f83960cb407285bd03fe28fa0e5d247039616f429e85391bf64cdc2ce934083974a2c0e54831812e0b74011933e83974d740e58317106216f40ff801f011a018c9a08e0b023203ec28e80d10ec61d943b387e90fd61f9c3a587d30f0a1e8c3cc81cd1bc21a9435486ab0c524d8c6fd864d1ade0e8c11d828c9bc3382c07d80e101b614f46fd84b3261e4a0416641cb8b7a07fc04687130396378404c8539004a1392418c5bd003e002438b806d26be14cc35286bf267e4d646c68da7021e03bc0498cc3060a0b8c41853598e2602649ac84e0a67f1c5c04b82d905ba03bc122933ea6bf01b400f8de1062e4d742de81ff011a018c70580fb0a3a03443b187670fd21f9c3e9879926be1a9435486ab0c524d8c6fd864d23ce35ba9b1c51d01f646029afc08d0b7a382c07d81ff00c6147406887650fd61e8c3c287630fd21f4c3a5806d0012038406d853d1bf612cc98782cd250207340898003265f01ec988c18903014c3e031930ea503078c38b82df250202cc05c80570a19) (ReplayFast.packedGroup 6 0x4b5c328938b8c5e034461f87630d121fa43e98552a65303b428d801f011a018c29c8ddb08864ca49c491e0a6531f043e187eb0fce1f2c3b384cd01a213ac18a8de1997213146c24d778966146c2478543011a002403181fd1aee4b5c2a080d10ec61d9c3f487e70e961f4c3e18de1265206240cb807b000e00e49358cf10c5e3352994c0e701c21c4c0c0802f2651378604681fd00c603443b287eb0f0a03b4070801f037e22149ad8de105ba167411a8df519f135de0fe80ed01ce038428d808d0012018c9c580d1062e0c6c6bc8d5b0b3a165416e8cf91aee00b49c6c1a303014e2e29c80ed0a361d943b387eb0fce1e143e192e724d64e2631486bd0d414b9e0fe801f011a003c22181d307e218aa8e5c00900c60ccc20d841f0d4a1aa4210839f0d5618a431d92e7239635b29c3c30b0d4a1aec6b9830f1b554e162f78ddca7070ec420f53818bde47646ee537f8e26463604c84e4847f4634077401f847e007c9bec5d50e4d4dee3b387e70f861d8c3f487d3096647843178d5f26f31ab42a94b85a4f62e128c4d375011a018c8c48da70d5a466a9bac313063a357a931c06300e635fc6ad862f24c537be01b84eb01421d643f587d5268508fe00f8009047e03ec6f792038bde480a9a7c3a30cd62bca901c5d5246937ce298853b1bfd37be00f823f01e603ec9ba809301f24dcc9b783f101e2002438986e70dbe123c9019377258637cc9a78651236e13846b985010bd618bc6f78b5ea6ef01bc19180eea407007c29b9202a6eb17bc6634df3a58617bc7058e1b0cd637ca9b9c5ef1b554dbe2f7936b998e13146c753599b2e13146665203847e03ec07980f9003e14c429f93651c1636ac66384c51b1e0fc433582a71be7123c37386df240635ca0cdc0990e2614dc272844d087a00bc01285ef033537be25a84af1be5066e18b808d0012018c6b98def047600f4257807d0e961fa439a87950026468c08b8119073e33b4687817f0336372211fc713003e00248f2823e8f4b12e42a6464d81321c4c272844d004a138438b832326264d64077423f803e0024389823f0a2e1792168c3310c9908fe3d2831703fa007c046800900c61c4c06887650fd61e8c168936f047e4daa9b7c2d1003e00243898e0f0bc94c3e19192c0a5ff018c9904e0f8a7614fc70442d1803e002438982d10bc92e2625a84b31c1e179c70542d18f4a0c5c04681fd00c603443b287eb0f460b4411f92ff0d0a1d9c3f387c30ec61fa43e9874b07e2007c2ea85311c1612cc98782d3054e369c5c486ad093a153c2229118a6d3018c003807ca5ff0b4424787a5062e02340fe806301a21d943f587a3047e35bc8c0ca0325fd08fe1f88317011a08fa168c01f23020b4470993258a7e499619892dca30346043d28317011a07f403180d10eca1fac3d183f126de35bc6d3823b24ca0b328c0c7a5062e02340fe806301a21d8c3f487d3003e4dcc19182d11c2614fc352928b0d56460470542d18f4a0c5c04681fd00c603443b287eb0f461d8c3f487d30e960fc400f80090e264da4259934309ce131c275932511160b442f282df01b614fc05b8ccca6e7007c9b78e1326e314fc961536f8f4a0c5c04681fd00c603443b287eb0f461d8c3f487d307e2007c9b480090e264d0c26382d30bca08ec29f8d7ca6d3002438985e526cb14c429f8e1aa68712cc2a647a5803e4d0c3d253518986484428d9364a6871c4c00491e48f4b007c004888126a24d0c18f81fd003e023400480630e2603443b187e90fa61e9495b936926db4adc9428531054e363c6bf86ad23014a1600492088f4b4d0c00f80090e264d9c94287a526d710646fd47a5803e07f404691b50b7e1e928dac0090e2610646b647a5863e018c06880090e2646d404b80090e260b6416e82df046a091420c87670fce1e643b187e90f1e0c7c0318d4900760984144828706d61e92942c097063e02340fe806301a21d9c3f387990ec61fa43a58009091e46246b78a0305120a2c11a8005073e0e8c16e80791a1603949425189811a018c06880090e26110c9b591b51ad3025c3b287eb0e721d8c3f4878f0e96023403182d905ba0b7c00d802d046a091469a803b002601e4130807d022e06241c284b5095e33546bb91891ad14dae04b806300121c4c31785e501da0b7411a8ae49beb018c6fa5367863e02340fe806301a21d9c3f387c300121c4c6c68d5b26ce4da620c8d8aa6cf18bc8f093658bde363a9a1c01f110200249a19351859649c29a1cd97012e09241fe92d703fa023400480630e2603443b187e90e96496420c8e08a4b3496425a84b31c46179c70d5259812e0024031871300fa00dc01d85e5199a35640769258a5e71d9c3f387990ec61fa43a58d97012e09246be83fd25ae002403192f3064208dc97b82dd050e0624011802d073e0e8c0bf8d16a60f0e8c8e152c5a56637ec6c58519261237fa959c5210a3636349848e0aa49f0c4418d8d5e8f630cb43d8521980c635b46c58097065a493a440c7130012070a315cd8d261209021d0c713038714fc2f2401f8e26007c2eb81c322be381c1d088810a56378c3159219243d18ae712862b063214a40468063047637d63178ae48a57220404681fd07e214aa440c0f301f64d42295ce25063237d4389915f1c0e14a404c806301a21d8c3f48757110236c42958b891c32))) (q (ReplayFast.packedGroup 6 0x18c06884b3003e1c4c5ad934b8e424bca3e0c28d256e007c04680630e2614fc29c853d25b21f046ec8d8b1bf64c761f88317110b2de4068866d0eca1fac3c2888503a54b660fe81ff1bc51f06046806325b203443e0931d062e36e298ec28d256e1f046c152d9896614e4146832311db1d8c22387e90c521f4c469c6a10d56154a3e0c2a30519111e3b387e70f861d943f5878523c249ac9738dda851b4764146442391da03421a9c31523450a3600f80090e26111c1468ddd0222108c28b87a125360d4c96c4423888e0a346ee84230bde378a211c447051a3774088801f011a0024031871303fe1f043d092d71bca03443b287eb0f960d4c6ec807122be376c10d80ef0642108c6c2421b8e26025c10d88d886a737946b287130dce1b7c247862f0ca2233c4698c3f16ee03bc3448321188236141a982c914c91e8619387a08f83111c1468ddd1aca007c38986e70dbe14bc2998dd90ca237943178c3f0d121b24620428d80121c4c14685170bca1f0298bc5ef1bfd1f0638987c125b638942948525263a4c0a3e0c51725850a361468447250a007c38986e70dbe038407685310a7614fc29b93651be635cc70586510c5e30fc5bb866b08021a249b38bb118820d7416c428d851a4b0c9ca81fd011a018c223828d25864b5c068801f0e261f04247915f262e4d2c1f892ed16f14d2e038800926871c8470c8d95022235da98bc1fd011a018c06887650fd61f2c3d18785003e1c4c70d92f3231e04441f8823b0996133443f81d1059a139c04e81e305be02e466647c1803e002438986e70dbe194498187c10c5e233c61f8b7707e21c843448d95262e31023e0c7650fd61e140fe801f011a1c4c97983f103a62ddc08e811b0c5a1b4a146c4470f824b5c14693030a5e48f670c87211c350a3637386df091e19449ca81fd011a018c06887670fce1e6407680e1003e1c4c9a1862f16ee0fc420587211b2a48f4146534383fa023403180d10eca1fac3c2801f0e26389470d92f30a5a071c990c3f122632de470bc1d30cda221608e811b0da51f0607680e703fa111c046800900c61bac36f85390a6614f47058e191ae637fc221831b01a21d9c3f387c32712167424e8d0f096a385c0d182bb07760612223c4470f82145c94247c1910a359422380090e26179400f808d0a7614fc29b8dd91bca376c317844323c24e5c3e08e238fd61f2a442c8850a2e146c28f85192586463a442c44700121c4c44285e49aef025c19080ee99830264270488583fa111c00f808d00c614ec29f853725ae03443b187650fd21fac3e987cb110a35b46b78d7d08864e449a14885811a07f403180d10eca1fac3e587a30ec61fa43ab85370a7603b4070801f110a12cc7078dfb1aee1344266866b000e3302442c08d03fa018c06887650fd61f2c3d187630fd21d2c36f853f0dce14ec328853701ce007c4428dfb1aee4da42664885811a07f403180d10eca1fac3c287630fd21d2c00f80090e2622141f881d316ee044c00181190c5e01ec9888d16910b02340fe806301a244c49794447803e02340318713110a111c9948e231bc635946ec81ff00e2457c6ed92c325ae379406887650fd61f2c9909396a6531c4c28e8519247d388e223888525864b5c98193950e26457c04681fd00c603443b287eb0f96007c99484bd269a4e649a581fd011a007c3b287eb0f0a0fc40e9811300e200249a2938d1c454d36038808d03fa018c990c43d00224c8425153298e26457c3b287eb0f961e143b187e90e9607f400f808d00c64d349cd83f103a2074c0f1800300f606249a58009265237529cdc71322be4e663b287eb0f96007c046939925e54ca60869328a62f0c842244de980c603443b187e90e9601f40028ae48893025c16c835f01dd111e442801f011a018c38980e101da145c6f48de31bb207fc8af853d1bb64b5c6f280d10ec61d943f487eb0eae1e143e59397000e003c223844903a64e6c98b8d84a737131416c8cb905be13ac0515397a5d613346c284eb098a32e26f4c517110a007c04680630e2607f46f492d701a21d943f587cb2606457c9c5939727324d2e975934aa7331c847088d95099a13142758ccaa72f2214031801f1bd2145c04681fd25ae034498193950ece1f9c3cc80e7087a0044252862905114e2e3b287eb0f461e140fe808d231e4bcc265938aa72b35e49c9c7211af94e2e3b287eb0f961e140fe851701b6038400f808d231e4bcc26683f109ce13a427581d11bf233340f1805701694d363b187e90e964da2994c43504654c0e70387211c1137a60fe851701da038404685390a7a37ec6b6831b01a21d8c3b287e90fd61d5c3c287a30f9635dc2668007099633066c584c505b2330416f80a29aef0c6c06d80e1011a139c27484eb1bd2330426280571b164c0c05b4885803e023403187130dce1b7c247851b096635dc96192d70ca222146f18d651bca07fc9c548859aee4b0c96b851b003e02340df800900c61c4c37586df03fa03443b287eb0f0a0434994809909ca009401780ef064222140c3818103420eea994c7670fce1f0c3b287eb0f96123c28d801f011a4ca4935934d140618bc2669391a5d613ac9c7cd5b098a32b29a6c01f09661c4c9798b5b87e22d6a994c443269935de259851b091e007c04680630e261b9c36f8d771bc635940ff93291bca) (q (ReplayFast.packedGroup 6 0xfc41f98de50d5a310c334869124d611143695193803e0234031936891db1c4c95c8db516f2234e3448b7a8e9f150c38a87170d961c4c6c28d7f1b2e1ab462187210d2236548f085371b190a360e580ed001214fc14692d92706487a146c5390a7e072c95b80ed02360024146841f074e0ec41a5874f061a22123a7cdd10e9e4c8a442cdb10b3a33f21a5c48f248233ea146c53901da12cc08d808d00c6221429c81cb256e03b4259811b011a018c6c28d7f06220d2a0e5c4b3091e150c08d801f0dce1b7c38a871703961b2c32888d3051a07f46f291890d5a23b46ce51898e26310c3488c4091db018c6af88ed0c5e4872146c11b0396029408d81cb11a60a34161808d00c6034424786df0dce19442a187150e2e1b2c2599193231235e46b28d7d0a6e0fc49bd8a031709464e161811b11a646249c98d64a313023403180d10eca1fac3c287630fd21d2c00f81bf1bd201f431780031bca4b240e948d3a5ae4dd48dd428d8e2e046c07680e1037e150c25981cb11a60b6416e824506120b7c018848f011a018c06887630fd21d2c3e9828d232615048c49258a32712cc247871309c6139c280854f0d5a4b52469c48f0dbe1b9c32887150e2e1b2c9318d96851b357c8f48db5046e37d20e5c0ed0966046c00480630a7e072c06581ff25b235e46d8841b083e10841cf821f267e365210fc0ed01c20b7416c823505be47d20e5c53f01da046c046800900c6087c20f839f039635e46d8830f01a2344c8c941cb82360a3416181cb0fb21efe18a8d5e83970a3400480ed043e107c1cf8539011a018c06887670fce1e643a781cb1add1d3e0468063069f03443b387e70f861d8c3f487d30966478431488d2851b03b4004821f0836108429c80e10966046c0468063051a0b7416c802d046a091416f919324920c3c6b78d35007601f43a5874f0fd21f9c3df87af23c20d3c940c6292559492607680e70236023400480631b4e47a4221803b00fa1d2c3f48735002616742ca811719fa36bc66d819d0301464e07680e10966002420d8421051a0b6416f806301a21d9c3f38799233a23b600480ed083e0e7c07092491abd0a360318d7f1ab60c3c0688de925021d8a10fc53901da0384259811b011a018c476828d05ba09141208d651b3a3504187821e84831a142a1811b003e0234031924f048203442218765088e1fac3e584d316a7181c33848ed8a7203b4259811b011a018c442d2ef069723b4068428d81b603b408d808d00c635fc6c28d5b062203446f487630c521fa4350874b0f561aac03e8349006e00e416f8caf2326335a08dc01f00121c4c19b828d00de4adc191811b0a2e0d2c4428b53267a3794292864d022203bc34a88d8a67b4b6c00f800924060702442c34b0a2e0c8c24785210c9a4c4c3d092708c9b1934705434b8a2e146c28f8519231e0b443268dfa82370d2c08d81fd23b24e0496c411ba3b2046c1a5828d06464adc0378337003e00246f98b5326da4cf4442934aa6db37746f2811126264db407748858e2622129a5d1951b2d37ce6f9811d25e64c74993c72103814c766ee852f1bb14bce08e8e1b0a5e3822960cd8f0a5e362a08ec5330a7a37fa08dd1d906960a3419192b7003e0234004806302364b0499980d10eca1fac3e5811d27220234031828d256e0c8c1a5811b25824ccc068806f003e0024389934b110b0fc443f872101de044470d411b86960a3495b808d00c6046c0e3933301a222146ee85311bc522163b287eb0f960d2c0e3828d256e007c04692f30a5614c429b936516b6382a0e3c53f0a66386208dc34b051a0c8c95b801f011a00240318885266603443b287eb0f96046c08ecd851bba37949898b5b1bb5046e046806301a21d943f587850696007c389934b07e22de499381d30e4237e408e811b1c3644740e3866d0da5221604687130a7214cc7058ddd263a363a3e0c3f111090d2e00487130f820d2c8ec92df8bca4b621a5d1d90f820a3400492df0696499499e8de3059637629b6c21b1bb54cf695b801f00121c4c987c5e503831c4c7038d951c4a457c1f881c11c210d2e04680630f820a3419192df267a03443b287eb0f964adc00f871326da4e2c1a552df8f820a3495b801f011a002403192df261e4ccc06887650fd61f2c9c88d851bca2d6c3268ddaa7231d943f587cb051a4adc0048713271b1794295c01f011a38946ca852b16b63842987d30f05194b7e3e0828d256e007c04680630e264db499980d10eca1fac3e5938b1b0a37945ad8ddb01324b7a9c5c7c1051a0c8c95b806f003e06fc0048713021a03bc43f8721259122de27588b6a6db0a3419192c10f8347643e0534d8a7a37025adc44325d51f065ad87c103fa4b6429d8dd88f832d6c14692b70f824ccc00f808d00c61c4c06887650fd61f2c9a6834b9b0a37646f2915f1bb619ac9cb834b16f14d3614692b70f824ccc046806301a22d6c00f871327161c849a683f116f219ac3488b770c82381c29b8dfaa69b365429d8d8a96b70a345ad81fd26992d6e14692b70f824ccc00f808d00c603445ad87650fd61f2c9b68de31bca14dc6ed8443272d4db614692b70f824ccc046806301a21d943f587850ec61fa43a58b5b0966007c97983f126d3074c001807ca5e74adc6ca87630fd21f4c9b692f296b71f041468b5b269b0a8c6dc4b5b811a) (ReplayFast.packedGroup 6 0x4b9c352862b01b2132e26684e70ac5128622280811ae6363c6ee831b012e0cb416e82d903fa111e11a82df11d9111608d8445014a1114040811b251e36aa222c11b088a02046d58d030a624a12222c11b010236ac299844506624a22222c081023636ac2998d9d03fa007c04680630e26493c06887650fd61e142228da504821ec46bf92b92261111608d8d9d03fa02046d5801f011a4c246bf92b9088a074c0e884b5095e044c08b811903c636bc6d08cdb19fa067402d858b02c90206040851b0a3e14649948881231d0dd61f883a315d9090638992428103046c12080a50a86046c38a871704821b2c040801f00121c4c22387c106ea4adc33484a10e424c3a250c24106ea4adc999808d00c6007c040854302361c5438b86cb088e19a40fe80d10eca1fac3e587a30f0a1d8c3f4874b037e1c4c26543758f82002438992df04824b5c223854302361c5438b86cb0102007c0468063094237946b286690d5a47a404b862923362b9416f83748943090496b808d00c603443b187e90f56111c2a1811b0e2a1c5c365801f0e2612843568b7b0f7f10041a644a18fb2025c12092d7011a018c06887630fd21d2c00f80810a86046c38a87170d96111c3df80710f82463c6be8d4100fa12e42508df89a83023403180d10eca1fac3e58785003e00d40038003000a00dc26681cf11da333427381e305be02ea3ecc24125ae1c4c3e080090bca1f623e0c4470a86046c38a871704821b2c040801f1a824adc999866903fa1f02334c7131bca37646c286ad22be19a23e0c08d00c603443b287eb0f961e8c3c287630fd21d2c95b854302361c5438b82410d96020400f81bf0e26464c29d87c0a3271c4c7048d8b0d5a0fc45bd4d41888e150c08d87150e2e09043658081003e1efc29d92d90e26007c04082410a86046c38a87170d96111c3df915f25ae03b4070808d00c635046f28ddb0d5a310c8cd866b05be0b646c24d41803e0204120854302361c5438b86cb0f7e14ec07680e10fb20b7416c823505be23b49ca4d138e4235e2476c08d00c603443b387e70f32007c8ce8287073e4bf23ecc08d00c603443b287eb0f961e8c3c287630fd21d2c2a1811b0e2a1c5c12086cb0102007c0df87130f83070439084cba31e365c96484cb23262dec2a484cc8f7f1b9c36f8e090ca247a2223c11b048202046ce8da51b6a1efc94284468f7f046c29d84468483020400482410666107c3df9265074e4d323dfc11b0cda1efc8e587d9061e1ec46b647bf80120ccc20f839f011a018c29f853d1ada381c18781ff23fa03446898d8a8cdb369429e87b105a2472c3df8d7e8483020408d801f011a018c38982410cda4adc932930b0a7e14e429e92d91bf637643e08d8a8cdb020412080090e2619b496f8081048219b400f808d00c61c4c4768dd91aca457c3d8830f1bb63614068823b0eca4bfc3f586a90d3e1e143e580df01b21aac8cd82df05c60b8465c8d4100aa02dc05984e703c6134416481d091db02041208685003e02340318713062203443b287eb0f0a23b41f88b7903a6003490c8b770c0e18c290cc63b25fe35b2476c08d00c60204120831101a21d9c3f387990cda236c6c5828d00e218ec25c84a30896362246dc32d0f621aa431492188cdb007c046806301c203b429f853d25b235b46ec831b01a21d8c3b387e90fce1eac3cc866d0c521a84355919b069a0b7c97e82d9073e468c6c5466d9ada018c8f3921884831a1408d801f011a1c4c6ce8da503fa457c29e87b11b4e0b446bf92b91abe493c11d8b7925fe19b43188b768103150c08d801f0e261b9c36f87150e2e123c12086cb010229dc8dd865123d246246af862f03971a2461f40818396002438992df0482020495b9333003e046c2a187150e2e1b2c47681cb09660234031871301a21d8c3b287e90fd61f4c3e5921f1bca36143568b5b11b6153c9968ddaa43f090404092b72666023403180d10eca1fac3c287630fd21f4c3a5801f0236150c38a87170d9623b4259921f07e2464a90fd3791b2d02062a1811b0e2a1c5c12086cb0396123c00f808d00c61b9c36f92d70ca2020406881fd1bca47a46ce4081891e1b7c373865125ae150c38a87170d9612cc00487130ec61d9c3f487e70e961e642f28d0323d24d6c0368080a3d31ab48c440818012018c6be935b00fa02040028189248a0a1a681cd9d0e9f36d4223c7211b6109060e584b3003e1c4c12083330d4a1aa432c8be28483072c93280090e264b7c0e584b302360234004806304824bbc06887630eca1d9c3f487eb0fce1d2c3c2879923260fc46b28de923460204314839f03121aa40728177030a340a222c08d00c6046c97780d10eca1fac3c287630fd21d2c161801f00121c4c95c887d03a6044c001811900f64c4467e424182360904222924f061e3592222c241039612cc046806301a20a3499a832d25ea111a146c08d00c603443b387e70f321d943f587850ec61fa43d5874b003e356c6c28de900fa18a400180050d3e074c14386ab07fe0d32120c11b1b3a35fc99a82408397150c08d801f0e261c5438b81cb256e0a3453b86cb11da11140fe92d91bca361429b86ad0cd3376c3358c42888b007c08d81cb256e0a3453b85430e2a1c5c36588ed266612cc04680630e2603443b187650ece1fa43f587e70e961e143e1874f2326))))) (q (q (q (ReplayFast.packedGroup 6 0x9248d485290a4a480c222c713247d0a361e983ba8493047496d80810e26386c70c85290a4a4c5c8af8e0a843f047410d821f2422148c4408d94843f149c95993511b29086e28b93350f624b120e0cdab1afe0cb4418411d8236070408e80a48397018c10f411d838202040048333083e086c08e85330d520a540e083330102002420f844503960c3410d811d0a661a94355841b0842023403185ef1af207fc982411d9ae60ec49328d0f023a16740e3421b888a072c186800903820ccc20f839f08361084040808d00c6468c3ce87950fba1fa43b587ab01a20d340ff86ab038e1a920e5c1c106661114040928f0012107c1cf841b0842018c6c78097049246ac16e8d7305be08d418791f483831114040811b003e023400480630e2618ac0e592b7261603443b287eb0f0a1e8c3e5828d088e14ac0e08ddd1bca37648af8ddb043619ac97584d1001e004427381cf059e078c16f82e31972041405c41c19be64c2c315808d0e260fc45bc887f03a607443b8800d022e078c16682df05c60b8491d86690e4219ac0e082cb1bf514ae223828d010218ac0468063088a046c0e592b7261603443b287eb0f961d8c3f48757003e1c4c2958ddd1bca2d6c6ed8099236e14b49b18cb88a57111c14680810c56023403184450236072c95b930b01a21d943f587cb0f461e1400f80090e260fc443f81d303a2003c006811703c60b3416f82e305c21dc429586690e424e32334ccf1199a356402c86688a571c4c00f83f110fe023406d85310a5a14ac98c8721016633c402c8d588ee31c4c5bc87150e2e1b2c4698e1a888f02040e592b7003e111c6f98d8b00de46b2223c44703960a3400492b70e2617949aa444783964adc0408d8f1b0a0a346cb862b011a018c222811b261603443b287eb0f9614c4390852a851b0204315808d00c6111408d81cb256e4c2c06887650fd61e8c3c28331088e1dc41468ddc8ee30cc4040801f011a1c4c1f8887f03a60744006811703c60b3416f82e305c24a2c6768cc71a9e499402c80db0165111e19892b71b1e0a3629992dc839702043158445003e02340318713051a4b5c06887630eca1d9c3f487eb0fce1d2c3d587850f461f2c3cc81cb088e1dc46ee8dd91aca37948af8ddb23ce4bac31484412246375a3b8c01f01020b0c6f992d70c56023438983f116f2074c00682cd05c648ec3b8873b8e7635f23b8c0810c56023400f83f103a6000c089871310fa002403191a323ce01e41cf87bf031205fc9a2444783960204315808d00c60a3496b84450236007c0048713088e37746ec931d1aca3614038915f1062376c06c84a7012e03443b287eb0f9618a4572823500220b6c26682df09ce466c3558562888f072c14684471afa46d4689444783960204315808d00c60a3496b80d10ec61fa43d58445003e1dc422384a101ca03b431487c10f7f1c4c348868b0f7e2de23e0c4a71c111dc60e5828d003e365c90884c326ce4c9a250c09701a21d8c3f487ab08462b941cf823525fa0b6c16f8344888f025c223844483970204315808d00c60a3496b80d10ece1f9c3cc87650fd61e8c3c287630fd21d2c222811b003e123c25081cb0f820fc46b287711bc91f0636f86e70ca2007c046871316f221fc0e981d116ee003408b81e30d220b3467892d505be0b8c02d8ccd0cd3041405941cb8dbe0a34373848f0ca24b5c040862b088a007c04680630e26072c6b28d851bca025c3178c3f15ca08d434484cb85b60b7c8cd41cb803e046c040828d094218ac046806325ae03440e58d7d1ab6132c9428d12899703b42968d69088635ba0e5c01f0236020414684a10dbe1b9c24786510c56023403192d701a21d9c3f387990ec61fa43d58445001219a43e08097106203640e586ab23360d3416f92fd05b60e7c11a828683971b7c373848f0ca2007c38984cb0c5e072c8c444cb803e046c04084a1091e023403180d10eca1fac3e587630fd21d2c38992d5223a384c22184ca8f83123c3898d97227218bc2058b768cd3007c08d8081051a1284315808d00c64b5c06887650fd61f2c22280e101da14c4334844785ba111c16c46699b2e465429544a18dbe1b9c24786510e261c5438b8d730d96386c31781cb18810a36040862b02360234146811d09424bbc33487c11aca08ec9ae47c1811a018c06887650fd61e8c3c28081023a111400f871307e221fc0e981d1001a078c16682df05c60b843e087d980c603443b387e70f321d8c3f487ab23464bfc20192b08cd30204315808d00c6046c25092ef01a21d9c3f387990ec61fa43d5828d023a111400f8d731bba08ec8d192ff073e1a7c97e926089430204315828d023a12846ec87b11b09128625080810c560a3408e8445011a018c18880d10ece1f9c3cc88db2422356c35d808d00c603443b287eb0f96020408e801f0d4a1a7c06c92ff0ac600448dc462b83fa4e1496c428d851a18ac08d92ef088a007c04680630e2603443b287eb0f0a1e8c3348d6507e221fc0e981d1001a078c16682df05c60b843e0ccad22b634d2334c7670fce1e642998063147e479a315c11b25de1114040801f0e261bac36f87151ae6377411d81fd07e223b41708d4f056a0eec21d92fd16990a3622280810236007c04680630e2612842999309270e36140fe80d1051a1d9425787eb1b121e143e586bb223a) (q (ReplayFast.packedGroup 6 0x92400487130bca0304124801f00121c4c46d809909ca00bc8c2888891b70304124801f026a00241a587a106424a7c97688d7a33e4d6a469c0f30ee11e8638987a0919f007c98f4249854e0922326c01f026a00246958d312626481a124c01f04921efc08d80ed01c2030409a80090e264b5c32692f3119e467c0f0802d0226048416e92c10cd6234c8af93131bfd234e44380cd0a5e37ea467cd2b0a5e349a3dfc0ed01c2007c09a80090e2614c49b285371a56382c0f0866b005a0b746c7464d8182092407680090c9a4c4c91e464d803e046c06092d701da038409a80090e2619348cf81e1005a044c09082dd110e03cc94f87710cd647dc661464d8a2e03b4070801f026a34c468d8d29240e024426282dd194a08d40798df484930a9c00f864d0492046c06092d70f7d092607680e1003e04d40048e0f059614dc124866b1bf51efe07d851701da038400480630e261efc8cf81e1005a044c09082dd110e130c8af92111ada3424673808f0746062c91348878a2e007c09a806310fa023c06887670fce1df4440866b1ade342c34b8ce89103018c68b8cf10d2e35f243ec51701da03840318073047e356c67d8091074603449158cbc8f7f03ec28b80ed01c2007c09a80630e26349c698915f240e34a417884c505b2024468c8ca505be034401d84eb2506028a326c0c10c9a0a9c040c0ed01c21c4c00481e1005a0b740908113233e007c09a87bf0a6e02043e0c2011a2e342c39dc66b19f5020697480fb0a2e007c09a806301021d2404780d10ece1f9c3be873b00c618bc68b8cf10d2f0e8c654408181f6145c07680e100c602047098d6f047e342c34b8ce88f7f123c07680e10e2600240f0802d05ba4ba401784b301f6150c28b801f00c6046c2a084e309ce4d5404791de8ee347dc6664697811e08ec1d1818b0d2d1d266cb862f1ab51936153801f1a620c7c25980fb0a2e04d468d862f0c9a481c29b88868c9b007c03184c524e632921a5c01f1111030600f80090e260c9c3b880c12585071e3898717012a024c04c8ca50a2222dc69440c18852007c1a580c1038d0d2e00f853f023614f428b80e10852033419380630492023c18b80d10ec61fa43a587488183007c29f85390c9a1efc95b801f0a7e046c28b80e701c210a4066832700121c4c060919f03c200b43e0862901020c5c1a547c18dd61b7c14c82a3077903063df92b7003e14fc08d851701b6038421480cd064e347418b80c10102139c27484eb0c52349465286a100ae0d6c05b47bf803e14fc29c864d003e14fc08d851701c20c9c00487130f82078401682dd0f7e0c5c418c31b1ab51efe21480cd064e1efa3e0c01f0a7e046c28b8429019a0c9c68d831b0f7f4e2404047719a4602540f080210ee2007c1a3853f0a7a4b946f147a1812a07840108771821a03ba3a4c01f0012018c3898d27233e0784684812119ce1a5601c8669831601e20cdc01f0a7e046c29c8517033619366948e11233e4c8a315d1e30e9510a629987a08383007c00487131a46361404a81c0838f34ac0e3919f0b3a343a124c01f00121c4c69381c11b1508fe00f80090e2634a46c681c1a49a07820cdc01f026a131c060411b8402081468a919f1a5d030604884b300c6020406886290ec61a843f486ab266d020603180910e92478200fc009010203c407c80fb003e03049718dab01260294067c3330a66473411f40c1a3b2007e04080fb01f203040cd82a70236002400f808101f203cc07d80c1019e03c438981c11972379404991b71bb619ac46b821f0a5e03bc1aa84291765087e6b28de50e261b9c36f86511bb218bc61f41c1801202040788713003e046c1f8887f10fa03ec06080f901e6033c10f80ef0dd61b7c0e0421f8e262de437386df0a5e19445bb8691268d046e04080f901f6030408d819ba6e6340a08dc08101e63784153808101e64e3c07d936f01824d64004801f0236066c9818071268507061aa8a89088d066e38986e70dbe123c3178651119e4d0a08dc009003e020407c80f301f6030406787130dce1b7c2978651260618bc61f86890d924622067c7130dce1b7c6d58ddd1c364dac1f8872116f2386433586911c162ddc8af85370c9a1942060c11b0a661e8404080f9001203c497180930e26007c07d81c11b3a0fc443e80ef0662357c38a80c1088e2bb421d80cf25a50306004811b0a661e8404080fb01f207046ce83f1003e1c4c07892e3012621f407783311abe02fc060808d00c61bac36f839f07860eec8d183cd034218ac3ce411b8102033607d80f91b560aec6e440818236020406680a4823b018c8ac40cd823a020428b8333248d020608e801f0e26087c06692db049202041f88b790d2a46a2040c11d019a4b6c0408713253637946f1915f0a524c5a066c19b019a0cc494540cd823a145c0048713019a4b841f2c5e51bc503360cd85ef0cd21c4c00f821f07e221f40cd811d0236002438a8d79019a2bb422383a308763454067c3e5030903361f8801f1af20334067808d0012018c37586df073e0eec8d183cd07a61e743ee878b03a2043c3b5c1e3046519a62ef811c8c571f74119878b03c60742295c2e31461066e10f811d010200243898ddd033637fc8af8e0b0a4648d20cdc11d0a2e499404085210a4e382c0cd8e18888f4bf4980421f823a0204004821f25b6) (ReplayFast.packedGroup 6 0x2c14442498a6e0d2a0cdc71322be007c00480630a724cd49bf802f089a46146928d1f1a4e346c90d8d1d007a12bc07c807d0e961fa43b1879501a2479c28d86290b7634aa066c01f026a03340cd92b7119e467c3e080cd03364adc4678713012a00240f0812101820d3c8cf92e900c609246858ce91b1a00e40c5808f239e034428b92db0bca3842124c0cd03364adc4678713012a00240f0812101820d3c8cf92e900c6024412480d10a2e148c29291a08493007c09a92b70492018c3b187e90e961034335869519ad10363b187e90e96018c34a8cf08337066c06680c1003e002438992d7081a467c26582010236106468444cb818203340cd92d7081a1c4c04a800903c204841a7919f1112033496b80c1033610348cf86eb0dbe0f0c26584e10a46149428c91a91c3513861f680910e26025400481e10242044c1a7919f00c603443b187670fd21f9c3a5877d1102138432692a119f219a466a464d8122018c06887670fce1e643b187e90f561d5c16f801f026a0d248ce868725fa2b9414584c7000a08dc1d180a319ee0bdc65144e180c633f466d86971abd132e3898095001207840908113233e28fc5a6440d803e002469888cf1a3e34a46938d1b0122149420682cb0235103607c8097003e04d403180d10ec61d9c3f487e70e961eac3cc840d19e60e8c21182870d0e08d4265440d81f2025c00f840d005a047c16d8cd105be1cfc1a481910d5a34b42fa8d2a881b01c404b801f00c6103497b80791a3200d401e82450066112c692440d801201c4988419b819a030400f813503364adc467919f069e1f044678713012a00240f08121233e4ba4247927100c610342708d8d1a1633a40478039031603443b187e90e962e2403d44e18e2600242f292e900c6024406887630fd21d2c00f8135233e1c4c04a800903c204848e981e30a621efc2708def0cd61dc2206c8cf233e007c09a87d90492469c335935a84931cec68b419b819a030400f92d70336092408d868f01021efa124c0c1019a4b5c0cd8713012a00240f08121022600b48cf834f081a179406692d70182066c04a919f069e1c4c00481e1005a044c090840d0c9a033406092d70336467c43e834f091e49c4124888507da0b7c39b487d81221f6668587b18b3a384239bc48f0dbe1b9c328806311ae46748cd862f24f60ffc2114249833602548cf834f0e2600240f0802d02260484206848f24e2018c124929f11a6023c8c0440d81da0b74443419b891e1b7c373865124e2007c38a87171a6234a468d862f0336046c2f786cb081a2e120cdc62f0122007c68f80f900c62b9411b92a51a3103360669265019a1a3c06680090e26179406080cd03361ec404a919f00120d3c38981e10242236c196924f00c61f646ad92a119f233546bc808f03161cdc90747d9818203340cd87b1012a467c004834f0e260784010812111b60cb4017924f0fb21f3c254887d0476023c031862925fe479c291879d1a2a33bc3ee83a3031648da46dd24f0d5218ec6b6868f0f9f34243e78ce68fb3335c3e78cfa8f63493c00f80090e2634a468d85e5003e349c3d88d1d0476024468f80f9023634bc91c87d88337033493280cd0336467c34780c1069e1c4c04a800903c204849279247065a0924444cd6f10fb342c67487cf8746062c8e1468f803e002438985e502350d3e00491f725c5092622185210122493c004919f00c603443b187650ece1fa43f587e70e961ce43cc8249069e19363478cf8869f1c4c04a800903c20484089919f00c608ec0098039199e0e8c8d142498e26025400481e10242467c66b8cfb069e356a0cdc0cd003e34a493280c1003e347c00487130bca007c68d9247065a347411d852101220c4407c80630236034457287630ece18a43f487e70d3e1eac3cc86ab069a100c14340cd8182007c00480630e26038407685170a6614fc29e80cd023609248cf81e1005a048416e87a1033637ec6848ce7012200e40c5920e8337030407680e10e26002412481e1005a467c073819b0c7a19323d0d2ef261635fa326c6eb0dbe0a6415583bc89c303340318cd719f6363c01c932a833703b407087130012030412481e1005a0b740908113233e007c29f811b0a66033428b8063249e21f404780d10ec61fa43a5819b019a35cc6878ced069f062c39f419b8182493c29980cd01da0024124919f0dd61b7c1e191d3033608ac2234249803e14fc08d8533019a14f428b80ed00c6347c6948d2b1a4e0c44048834e8183007c09a800900c61c4c06082491a460d1c6f2809503c24a8c017812119c2062c270808f063219ac6ed915f09ca376428b852d0a6e03346ee8de30966080c3e744e1849207041908d848493030400487130e2e092444492b706461e8432688cf0a86026427084e526be4dda444c249003e0024389888911b602648af84e51a4e00bc0f048db9112030496b824900121c4c46d87a10bca2a225a6c0631a2e365c6be8201074646cc4404a898642007c08d88d3147e11163908444947f1c4c04a800903c20484089919f003e04d403180910a4a19ac6ad8cd719f6062c1d181790efe1f8c3b480d101e623b68fb8cae91a7007c08d8713012a00240f081210226467c0318d971c4a220404792db0efe1f8c3b488d301a1236e00f80091a4e233c038809706420b641ac80ee9113))) (q (ReplayFast.packedGroup 6 0x31c0e3c3c307e20af40048c7118ce4d3c64e411d81924c7c37586df018e0f0c3898d851b1a356c67d8d970746047420c931a823b365c38986e70dbe362c328874915e22cbc59f83ef0b7e199a064c6eb0dbe031c1e180090e2e0c9c21480c9026a348c6948c691a3633cc695806b02120e8c113853d01de024c08e81c6844f33cc9b88d270b3a34ba064c0c70192089c038848f0a7a0b2c21483270dd61b7c1e187130e2e072c08480ef0126144411f8ddb2672377445b8cb8847f1c4c1f8886510fe222c43c9341098e0e8c6b742278dd61b7c1e193710396089c15c8db8844f4dc421483f1047e4d0411382418f6237ea11fc713088e2bb421a822f12ae05dc68042278e2e4d042de8d791c0e0e8c57984c70b322ba470f8511009644f20e5c6eb0dbe0f0c004871318e2319c640912906e9032621483270dd61b7c1e180090e261c5c63a8d851b1a356c67d806b02120e8c064853d01de024c439886b023b14442638868819333ec9b89240818f0324063811d263d07061aa80ee823b0af400487130dce1b7c6388c81191a32741f8866b16f244a416586511a8a3222063d2c30012031c0e58c68818f14fc004811d018e072c64c411d8012072c64640c78192031c90d811d0fd61e5c0e081cb833e01b437586df030a0ae41dd41c18a7a495c29f842900da002438a8c710bf6068c9298184823b16f429e853f0a2e10a438a87cb019e04746ee8dd9088613342758cb90096066e89e85fa823b1e142de87132641033e3d187850b7a00246388c8104760fc470b82d28193002463a82b91b05031e0638317062a3592063c8311b09030615e8c80810316f46e8401f859a003411d81d31ade16f46bc400981024764004801f019e0202004c081003e002495b80c105a247dc8f682c7003e02041688a770012030404a832f00de474c20d841f044e03bc29f83b1018e33f41018db08183020400f8009065e107c1d892b7018e488499288ce803f020400487130192026400f919f03c200bc27280ed11a9007e06480990182031c05f80cb0102007c00487131a36347c08e8d1d0656106c20f82dd08420e7c01881cb09c90476060801f1a3e346c0648081014a031c05f80cb0102002419985390836107c3528421073e1aac08e40c9819203040408241014903363f187748193030406380bf0196020400f800900c6346c68f80c9012e46ac19582dd05be106c20f823523fd032600f8d29018e02fc06580810012233c68e83330836107c210839f023a0324355879d0d4a1a843ee85330a7a18a43e28d2b23c2349a063c081018e033416880cf869629da066c0c70132002438980cd03c200bc27280ed0381033606380c10102007c68d8d1f061e066c05240c78102031c12491d9069d031e04080cd00120cbc20f83b108364adc11f82c5012a474c93681e305a229dc8fb822723da033c19c80c7058f4a5406140c7818e020400f813519b635fc659866d1b5600e40c582c709664aa219cccfd061a33ea162c081003e34741869156847f02040668009065e106c03780630e260b1404a91d303c249b4089822701de145c19c80d1011e024411f433981020024197841f074e0e7c03187670fce1df419c92af02f10ce60408009065e107c1d3801f06710b468ec8080858b02040668009065e107c1d3801f1a41033604086eb0dbe0334124919f069e4a3436b842d077d092607c8081003e455a066c081019a0c2c124919f11a9092604080090616106c00f8d1b061e0cf468f42418102467c19988d4819b020406692970383467c46a8080819b030400f8d1f1a52346c06685230a32226469740cd803e34a404880810012018c06891fd0ece233c68e87e706661e64929841e8183020400f80090dd61b7c192841b083e10b416283be8103007c00480630e2603040408d231b3a0d1c04a919f03c20d3c016802f019a376c8af84e509c6376407685170a7214b429b84e703820b749998de51bc6023c10185bb01a1033600f8081068e348c3898095001207840908ce1031603041a792a3026a02440668d65256e36143d0866b1bca09049788203264a378a120c5170a420b446ec40cd8122007c04083471a461c4c04a800903c20484670818b23a6078c060834f25461cfc3a687eb0eb203341018de3270a47dc65c84eb0141033606080811b3a007c1a38d230e26025400481e1024233840c5834f0e7e1d2c3f48763061e024403180d10a2e148c1f240818182007c0048713019a020403792b70f420d2c120871322be0264261801f001209248c78d2703c200bc27285370889092638980990012018c206824903c20d3c017812109ca138c28b852d0a6e139c3a784cb0b760344047808b11d916ee3b187e90fa616ec687859d1c3116ee25984e18d5a153a265c0631b2e345c6788e1b011e00e40c588708493007c004871319e609242ce85e51a5d103600f800900c6467c68f921b1a6203e429480d10ec61fa43a5824926fe00bc2268d25007a12bc997434b8a724992040c713019a007c00480810483479408d40818182493c38980cd22be0264261801f001202041208d271ada03e48cf81e102421f3a040c0c1019a493c0cd8713013200241a581e1005e1394040852d0a6e48f21a5d24f0336130c00f80631a62347c68d924b0a5203e4124937f089a34942578de9243a) (q (ReplayFast.packedGroup 6 0x144210dc4c7038d07761d18d62838f071c57c419b80ca019c67c401f8012007c0cd8c69055234820cdc01f0012066c00f82ad05120fc40ee801f256e002410f822704360a7463e421b801231e4389871718da0c0c10d422780124c94894421f801231e464687150e2e327410f85ef0d96089a144c01f256e48320eec01f054a077211fc20901dd077600482a318f9066e64082a91b71032690a82d2803f007c6908009057e31a2063c051223d007e00f80878012077200fc08d018e00240fe924f003e032410685ef033632346b78da71c26382c033851f01fa1ab406887630fd21eac144823f020e01ac0434289a34a369a0cdc01f018e1c5438b80c90bde1b2c92781fd011a1bac36f819b059a0a2416583bb058e0b441fb8d631b92131c03380fd0d5a09043b187e90fa644fa168c2d116aa102c58242d18d5a3722165c0c7003e0324106819b00120b2c638806b020e06dc043c23324ea021a165c08d03fa031c927801f01920b3414482bf00ce14942f7921301a21d9c3f387c3001217bc64880670a4a08341658c89088618bc24e85eb09623252144c2891b35071e20081c6859b0b446ea419b8e2a17bc92781fd011a108421d819b0a4a0a2415f800918e2484c648806701a21ab48cc4227801231d464883f10cd637aa0cdc4210bde002464e8db51c36041c159851901fa0b340cd8ccd05be08ac93e40c980120324113801f018e002419c872119320afc6e8421f8012087a19cd24f03fa023400486eb0dbe32746be8e2500d6019c2de82c7088e06dc159839f078635641049143046e078c143879d0fba1e2c0e781130301089e38a80c7044e10ea168c009057e3272166cd5901ea0b9c0cd428980120afc63c4227803e0afc113421b85c228c20cdcd7d00ce4672040c0670511007e004801f0102032664682bf1b89007e00f832d24b5020638b80c7003e025c19682d905ba0914184810100460b0c92781fd011a086c07785330a7e14f492b80c903360afc04082c683370cb404b82d905be0024638912924261284940919a819300240cd8c78803f007c07580e9248d007e063924f03fa023400f8d6f1b1a019c11d83f101920024646804b039608fe0db8dc48397041c067c06b010d03266c68da70e261c5c1828cc305c603d451882cd0f461fac3b280d10bb638442f78e0b0a2228b42a28a2a803f031c06485ef021e0cf41a382d1019e01ac025801f058e06dc043401f80960fc408785ef249e07f42de8d7900ce007c3f587970f66072c20191a2839701ac08785ef03fa103c928823e803f02343c287a30672007a067c5ef018e493c0fe808d001231c40e591291932019c11d82c7019e06843f587970f660d2c9298446869701b41f881fd011a0024210840f073e05fc08981d30f121f8c3d382cd05c20ad463642d187e2031c92781fd011a1c4c38b830506960b4417180f5146220bc51a85bd099235e4068823b25a10d2e0048713225214ac62f434787e2043c38985ef00121c5c63c8db100d616f416381b705660c0c69d8a3105ca1f7c659433d8bde36542de82c7001231d40db806b0bde36542fa8d930b2e165467d8d8b030200bc88d42c58ed203420cdc2c51b61032606380c90742066a120c5190fc1066e120804b0e2a066a19cc2df24fa4a440f18cef022e0732162c5bd057e0b1a120c7130e2e0c14288824107e20b441628dab1c320b8c2de8a3085a31c5c18287131966332c2de8a3114ce0acc163c6eb0dbe1c541dd843b088d0b1638984eb145a2d9c17185bd1b61090638b83050e261bac36f8d7f195e36546c785bd09d629545b38a6708160acc1dd8b1a8193493c0fe808d001231c46488c7518f2019c07e851907e208ec06887650fd61e143d182cd05be0b8c1708c5f18da024c02a92910202318c059811703c60732063c0c9018e083412082bd044d090698680c6838f1c4c5798aed098e2ba2064c0090181031e94c80090182023406480c7012e0c8416e802305b20b7c26282f103fa090416282bd0012071c64642c5822214bc07741c7801232742928c7100ce071a124c56b22310906063809706420b7401182f1098a0b6416f80c9011a07f415e927124ae002464681c7044e044429880ee844f002464e821f8e423262064c0c7012e0c8416e8009044e14fc29e80c91a5e349c634821f0b3a33ca064c0c7044e14f429f809706420b7400480c91902378c6ec821f26ad089e04b832105ba008c22486a4819302340648429018e025c19082d905be0b7426282f10586495c9b892c5044e087c12482411a1509269b886df0dd60f0c92b808d098a10a404b832105ba08d416c82df05e2092408c82c50b7a0d5c22342c59c32381c6aa8ccb0886010427580f70146004c99d875a84931c5c28887132682343c65184eb16ce102c58d42278012071c646421f805a008c37586df05720eec0c341c7801231c46488c6d18be0c6c02084eb01ee047695e80a2818f1b9c36f80c701924c7c0fe92d91bb635946c28de5059619ac3288dd9043e18bc0e48b82819303246919371023503269b892d8818f002406380c9263e047411380c10e26071c7098721083238420e3c6eb0dbe071a11fc5bd26820e8c6bc42278012030436f80c90dce194408e931f0dd6031c1e183f1044e35bc6858e1314060e8c5784227823a032498f86eb0dbe) (ReplayFast.packedGroup 6 0x67c0c04af38d02144a35ec6bd06cd2b9609681d8951308041d1817894cf18942434a558242081c0f781d8947f03b42b14a35842a0602516c03b00f92896512851d0a4e43d2512d1050a3643e2324c02f0246049416386438c8619243794a038b72179235bc6b706cd255e105823288af115c22a86f291db023c18b91dc8193023c18b83f10191236e8df808091af0e8c08a8353238a05e20cdc19b214510e621c871e91ab00640c048d3846e4bdc8df8286919f0de41ca48b7806e12e4277807b11334a9c0504889834208ca3dbc3150476023c03392691a0a1eda11fc06d047d221e2ff861a910b03cc01b807886330c6493446c5821a158c362912c910319e438f487d87e207f40e647e984321fa243cc16502da048c1ca4419842a01b420c4871830221a6017915490631e64244482f8a7e1ef21d7c3b5075e1bca3f5c53b058d1fa619991408fcf14ec25347e5813e050c3a7875a8fc7112c3f0c53b22a91f163e281428fbf14bc3e747dd89de02823edc4890cfa14423ecc1a103090f06363810107811b1e36386c10e3d1f4e1b683f48fa3036406b841a85ff0bfc38f47cf889645523e5c031090d1f2638785b68f8b1de43b747c38e924cda3e0c02d05011efe2bc81448f7b0ccc35347b7850e0e7c20a42cf81f20c3404782e3006e0b3a3dac1f704651ece3a3807c8f6304040c4804b019d1eb621f849c8f5714bc16347a98666106a3d3c02d02520e5c14047a5884210523d1c74725f11e863a380788f3b112c244479988a2113c379479580aa0bfc28580b68f2701e48e087108f230ccc20e478986d60e223c2c30f0eff03d402082e70efd1e0e08f818087830f942b1437580a607d41ba43b987721b941e0477f811648ca08ec08b02391df60338ae48847019c211477580e2453a3b9c0692439078618b81e08ee3023c94e476b81f61e923b4c51b24d51d9e04592788ecb0c5489b4763801244a203ec06300f901e6031807880ff018c03f407b80c601ea0e6c08d03990a1e03382868147022c05141cf811a073a0e9c08d03a51276034849c813f022c04f44cf8122133a0e8c08d03a10a2e033828a82f301940bc44cd81221332268c09109a1028604580a085a7023c16944d38122134a39bc7e70e6d1d663f387928e9f1f9c3b947498fd24c5238ac7e90e291d163f487c88e871ed43f247418f6a1f6a39fc7b50f791cd63f587348e7b1fac3db473b8fd61e42009c74500251ce63a080128e6f1cf400947358e72004a38ac73500250d4e03383528e23046403291f885ab025c16a46d780b2458234bc0712235137604c84dc8177024c05d40b7812602da1ccc6fb07310e6e37d839a89bf026426f44e38132138a14cc06f05310b7604b82dc85af025c16b42d9812e0b6234ac097222d0b6e04b82da8b1f1be42c745cd8e2617322e7c7130b9d174638985d08b971c4c2e5417f80da05fa0c3c06d030d02d604980b48167024c05940b9812602e20c0c06d0301189e37b86268b271be42c9458d8df216322c8c6f90b210e5e37d8396873b1bec1ce43958df60e52347c6f50e2104be04a812e83b702540ed41d9812a07620efc09503bd174e38985d2894b01c425244a780e2129a068c4c301a119b604b92248cd300243a1466788a64522326c0512279176e037910c8b7f002464c45bb801232522a2c009192114ae0048c8c89cb002464444cb80123212264c00918f113160048c748953002463644a38012319a250c00918c511260048c5e888b002463444298012320220cc3331095103e33e871e881b01b410481a102fd0fde0368197238d0fbe08f818380da060a1f6c0f90e7d0f96284912c874308240c2c06d03090dd60808093016a02cc1a7c33904650d2e0368209033e05fa1a3c68106050b3e16787a30f521fac3ee87ad0ebe0d1404f84210ed5078604781fd07e207840e6433da45e1e8a19cc73322290b46340850c859b008401784a28437023410d42cb8bee1c7a163c07109510ae610685e4844f0b9c130421b83a6078616992050f1107760878562838f4afc3ce419ba07a0e8c7d941358402470a08dc7b50fa103468ec801e81831fa43c1401f844e371400f82271b71007e00f820723a607bc8fb8091037e1bac36f919f044e0ef409a8715018210ec0e384470992131c06892b70f423404032820102360a7c5338d3f19be32dc02280f50239046e06082271b35034600f81bf0dd61b7c8cf8227077a04d438a80c10876111c26481c70e26025410381e1022600648fb80910e2e066c0ee924f0436144428985ef228a031c08d81891a0205e43bf87e30ed2034415c80f5196d0ae66d885971b5d089e060801f233e00241138c8d1bb6369c68582a90566493c0328d6f1a960e8c11b82870f3a1f743af820723ee474c66181e30513022c07a82e70082027a113c2bf044d09060098a250f39089e0048c81038f024410391d303de078c8fb919f001231e46338c5518be318c1888065040200fc0e3809f0eb21fac3b2824101a2324429185ef1931071e00482df05c60fb463a40c18012030415182a518f9030600f919f00121bac36f83c301820254389820703c200b491291f7037e04d48cf81c7057a087a0e3c4350572071a10dc21b088d07760ee8d00843f002463e41c7888e002438b8c71191a319c63a83a3098e19ac0e38c9d0852)))) (q (q (ReplayFast.packedGroup 6 0x1ff649a89c302762b023fbc7f7100e05043fe481b90b2206c09f882490b304ec09c88589b5707142e14da78dfe36961ea868e9b4311a46cec6010c2d366e1e491769b1f119c30b48db8416334246cc5ff0c2d232638d85150be61632441c689235d21fe1be8151073521ee34080b1060921962018426908b10ec41ec3370d6120ae818903d0cd6411240fc81f0ff520a604980970cfe09f4183481f8126025c1ab881d84e20c023ffc27107391fee3fd87ff111d206646d807c8fff1fec3ff480f8d223eea3ffc8651a7602640138017012a08ac40f880f0b6216d443d81650ffe159c09d81771ae63ce479f85d50b7a173c43f480f87b61cb44328d3b01c2037c34786fd11061aa444586911f7605dc11787fe8ff70f6c69d881d0e6608ac415880f0ff61a3c41488488ff7206404c8027002e02542d885b502ca20ec3fd8567027605dc6b98f391e7e17542de85cf107920a607080df01ba1bf442286a9083e1a4420590aa901f0f6c11580df01ba025c40788290592107c205905e901f0f6c07080dd012a203c2dc81c50bca175c7fc47db8132024c01580170fb6143a407c3db0e66102c6c782c90132025446c88630b9e174446485d50aca1b8c6b9868f0b6a203a6c7c37307e9231609d8816905708ac40e83db01c2037c06e8097109e20ac46288dd1206107c3528d8f11f92316462809d1b360b2447e4d9b8126025c7804d9586e6102c1284d9385ce3c0243ac5490d5d21ce4398eef09d23ba2439c4eb09da3f2a435c40b215120b622191da903b21d41ed886b045620740e28873105921ae39683db0132025443585cf0ba21b8c2f5868e90e7025c04a8feb059221ca6c7c40b1709363623586169b1719dc38f4d898d0a1c921edc3e707b5361609f838a91bb19e446e4d598126025c1ae8d589aff0dac6b24d7d86d60e2a6b7c093012a07da6b2c1390715357e12d879a91bb0264049855b0a21233606f80dd0132107c00f4863813202546b248178ace16ac2be43db911e357c6b7882b038a237443a8373013202542e785d10baa15942b688cd1ae6205c1ed88631af305041c54d7382ee16ac2d04d6f90ea0dcc049809507b2218c0fb8133071535b630082c9098e19d26afcd6d1abe213c21a8093012e02546b788fd05923bd41738fe89adf024c04b80951de63f8c1718fe49adb0f644318d6984aa1e6a6b2c56d0ba1357e0498097086a0c0231ac6350de5356e2a186ae9ab319ec18243fb85920fea6aac6010c31353e37d871e9a9708ec38a4d45806e01ec95387669a830dcc1c54d3f87fe109a69dc02701ba061a69ac5690af934be7b38ff703ca3c62696c057016d094616483f4849f093c12886f29a57023c18685dc9a4b019c11b87149a47024429187489a430c6c10292689a3f08dc1304d1982aa0e72179c10305e602da68bc21103b13456086820b01dd344e27f871e9a1f0434685c20d01dd34267b284b91ebd340e29e84a699fb1b24297856299f710d4217908899f3013c0674cf78c02186a679cedb031e3b0a678c18b03223eaa677c10f02023b62676c03709d60282670c2e319c133a625e84b91f99339e02c816899c3027c8e4927699b719ac2674cd783f604640e64cd58f421d6a3dfc0470f7d334604b832b01dd333e07c8078999b12ec2bc807b24520512665c7350e99331e11c82e524ed32f630687010de532e606d80d90d490cf61868345067a49da652c20f024e061a2e2c5350b893216108832b0829315637f83cb0d1d310604e84f697670bf408180b6970b0b24344906e91eb102c39348f38bfe1862477c153072d2386138839491a305641ed8396918f1cb438f416d824207620b3c16d0032059a394c6890e49022604488f50e52234404680910b622e1446348ab8bc2137a44bc56d0b1921762d88ca28e531c4c048808f11de1ca433988f28e5323d437a87291765171622982c6811322ac0448ca511c21714463884388d245922e2c5c50b1912362b385808113123404488c708f63102044c48d0112210c34088f50dea1cac64288d10fe71c4c38f40899156315422f848d0112459446342eb8e521c7a044c05b0fe6022423d847511c232dc42e815100660dec47a808b011e0bac176825522ba225c331833f11e532de045808f117b096c176448d917a117c048808b09e9120e241801d091932ce280848c995b041405b4ca58cc223d262ac8f50e56329446386f5012202345c288d10e26315438f4ca98dde189a62ac8ab194a231c048808b18aa22f423284f4994b17142c74ca38ada163a64ec56d0b21326623d8590992b09e41ce4c918e6617ea646c72f0e3d322623d86268ce71a2433945c5811a02442b2856d0b89321604680911709320622f861698fb05742c84c798c1618240194c758ada172a2e2c5c511a131c6114821d01dd2ece5d9871e98db057c1cd4c69828207aa633c2790729318e37c871e98bf091416b4c558cfa310647788e1171302440478b88977f0d5c21d4bb38122023c33b88e111de2e263008674970b15a42e24b83812214943a44b7b81264d4a5bcc05701692dde6608bbf23192d9e5bb81fb16cd2dde5bb8f8904063ff25bbc20103fa08147c64b6783fe07f47e1462b893a18ac03e4b5b81ea13b4021811c96ab2d5484984bb21192d5625784b5211d2d3602580b4967f083c09381d8960b) (q (ReplayFast.packedGroup 6 0x42f4886c59d1f6d43b624a807100da01ac8768eb1220b167472d50eda1da125287ec0e701ca00949bf91cd003d43b6038806d00d6165484dc5971cad38f62ce8e3c9c8b01c4722909b1eee12f47ba509b896a12cc7bf4e4580e201ac7228e428a5714ac038806b0576400c84d8e911d2e31ec256905f1d1d426e801852b00e2426c85e8dbf0976417c856509ba00612bc25a8f392166417e47f912ca00701c48918e0f9c1e12d4724c4b32191383e85e8df3897a42ea3fcce010976379a2f6cdfd0972379a24ace49092a1fe425984b51be617b415d90c88bdb12bc25a8f390bda002482f82bb216537ce24a87f91c1e39246f94fe984761df277fc25b071937ce25784b51e7217b477f8df29e7343c46f84eff896a12bc004871f11fe17bc8794df3896a12bc259800900de01b40308025002a414c70a90ef21923f7c84b871f056a03e40d686212056121c01d84e70d02142c79982e7226244323fcce0f1c9212542f6800900e201b401280151be63bfc25d84bd21d242ec7e98dfd056a063c81381ad0e3e0aec3109091090e1a0428587f905ce3caa77fcdf500e200240368061004a005485e8fd521f6380425c80fb21d60ad481481ad00761c7c31082bb090e424c2738d130d02142c18790f71e5a146489b48f7862a23da6f9ce49092a17bc6f94e699e72158a47fc0e701aa141470d856291970cfc3fc489391260cfc465489d91fe0cfc44e4e0581f201c403790031dfe00ec1738cd50ecd37ce2f6800901ce035403891011c0a12ec25e90ed1fd243f22f6c0711be6426c73491050bda0aec84a510580e20aec84884bd2125426e25984b520a217b47f190c8a0a3433c15d909a9be737cc25984b50be217e48844df380e201bc7348df320a217b46fa4e69a17a42fc25e85ed217537ce734830f220a03e40388df3056a40a26f9c18f097a37cc10093069be71cac39980e501c601c46f9841d07a62052734c30f220a03e439980e501c601c4734818f097a234c1cf83a3083a37ca882c07100da3f547eb84bd0bda3f4a734c5f1220137ce86d85ed21bd12567248e0f00e201ac6f99105223e448c24a8eb11bea3abc25b8ea50be201ac03882b51cd201b472b8c871d5e01840128015035a1c7c31082bb090e3a142738d130a161a0407e830f1d5a38d428c8041226f0b9c894d13102391256891806b1be64414037806d00c2009400a91291926396c73c8eb909563aa415a8e6b046e17c40d6871f0c420aec2438e8909ce142c34080fd061e38e402082e7092a44c60ba87f8a25301ac03684b10b323962891c07100d63a4474b84b11d29447e72485ef1be5446e173919aa233005465691178cf61c7a886c30f046e0b9c24ac11d014612543ad910b9a0a0202882c0e701c64822736c06f00d60c3c1868e6ca1f30b8c1738e62a1e3009400a86f90dee122282fc0e701aa3fa6363871f0a0a158a724c5f51c913de62c58fe89c933924707806b1ef217ac75d8e99095606d43878eab0b1616da7f4d05f1fd1423e9a484c4a0bf162c7044ffd9a9e008400a8c6302d114ae073806b004a4dfc068c0d10a553de60358e4900e217ac7594e499ef2392227dc0e701aa1b0427d85629ef312bc25c85f500e217ac87e4e499c1e17ac0048025002a3de425985f71fd606bc2c584891c9212127f5c5f521e13de60388025002a43b485f858b091212140da85f71c9319f47f44df580e201bc8278df52099391e81484bd204d383e723807100d6390c7248f75097a01c47bc85eb1eed2016038806b1c8612f47bb8e0f004a005424284870b6620142a4865f102139260388e470bde3de2723ce47096a12cc72485ef0bd63dfa7c1cca30bc93e0632b84889c933e0c2fa8f809c8f01ac724806b0bd617bc722ce47096239127f4c021002a353c0b44fe586364c1a7f1c2bb212d1e46040839f0f213ece01b920e9f5742ec7c6c4af21613e2666a80a09e7f062c40a4f398cbe121a780c6210e3d3bce34080b10a29376e11b8dda9c33039c0128e189dd3110c2664e418ad215ea712c2bb0d9522ee24b88ba9c3f096c30e4e1b804a005433c8621090d386633c84de9c2f382c748462b802200143154e138ace15fa708c4b91f8d383e0388e0f096612e47b74e0f80e201ac72184ab1c81382e25984b92159382601280150c421222703c4b3217d37fe33f871e9bf704fc2c14df980e201ac75f84b322010a1697b874b050a1d226eec6ff079637726fac07100de01ac25884bd1ce91e46071807100da3f7c87d83a30c5e438c3c8910a9be701c4036806b1d7e39742cc8eb29bdf1a2c3914deb9d323ee40c58f689bcb42fc31790d2903748a403c47f790361fda6f1c80b092e200a6f0c67f04fa32a665483949bbb01bc0368379077d376e187877c8ee71dcc0404dd98dda1bc41294dd7841e069c0c04dd1846e371618e80809b7316340b44db58a9a1ece3d987d69b63012c07f80ce9b5f146427484cd08de1ee43e649f18a7a0b1a3b8c0db01b21aa20e6c501089a1372001c3f105c61dc40e68003001a27c23b8c78b24164b3c3ae8771000a027a670c5bd03a527c61868ce09387019410185dc9223116c379485981aa034c226805b0065065e0cb8180904b04ac0c343418c5e0244335823b0efa02043b2879f06821d0c34c47fd8ffa2094488813f13e1209609c8141131d) (ReplayFast.packedGroup 6 0x8cc1cf81e3050e1e5c92a883f1dd60b2c310850b090d20fe173809e902b1c3c0dd88149073080c0bc47f980e201b47ca901f022a2a223fac0e501c610bc20a46c1859e01c40d786c10fea1c3c0dd8f3f0ff1204619f842a8ff301c40368e111fa51b0615d807100d6139409980e701ca035401187f90bea2d542c98c6114ce1b042b1867d0d020b5c6728811107e20e4449c4690b5243aa408c071112616a44088f2c99cb08bc11583d90fed1fe62fa87f898c301c42fa87f900e201ac272912c9183039406a8025002a386c1b386810cfe121a3fac7f5097a12ec87447f5a1d612e487d47c98aee051235bc07100420c3c18d8d17211113ee047823b0e690b3e0d7806b00e201b472b82cf1d5e13ec7588597096e3acc75285f100e201ac64384e50266039c07185ed8e3e152e7c18e0889f701ac03882cf1d5e01b472b806f1cea3a4464384e501ce009400a84fb02ee05d42fb85eb1d661474387871f0bda1a0433f867b090e137c7528ead0fea13a415d866511823a14314854b061e108a2f6c51d00de01c40358e7501ca03542f687c9061e0c6c18e8e8519f61adc75a47c98f9201bc038806b1cea0394030802324d234141a98d068f930394038806b0046023c68345ed81ca0354038806b002a03dc07e8e351d0a02dc33c843506cd13ee27d806b00e23a443e485b1102913ee035807103763a4224ac67919190b3e035807100da395c2f785f51d66165c75842658dda16420d7c265035e13ec24a80e501c601c4036806b00c2008c1678c610bda33942728ea51cae390c0dd85f504063abc1ba851d1c6a010c07b84ef05763a14187811d05be0b8c683c2d71cfd33962fa859d1449318613281af09f601c40358e911d1e12ac2fa8e9494cf1c6c07380d50a1244642b14551861e1542512c06d00d639542558e58919701b4035859d094517b60358021002a1bec37c8c61036a05a22a8c3151cf50b3e13281af09f601c4037806b1cea39cc25585f51ced099627d807100de154413284b9059e17d482642cf8aa2002427d8071059e17b42f988cb1b7e1c7a465c5f3001201c44658ce50e3d232e00481b51ff917b61678551035e13ec03885ed00120b2a167c2650972154427d807111962894167823b046e299c15a902694cf039c07280d500e2008c3608563056a1a0416b9006944b01c42fa8f749197099425c81af09f601c42fa8faa8e1b1d2c03c42cf89f61c3c0da82b50576099425c855109f601c42fa90272122099425c806d0aa201c427d85f51fa600f424a85d501ce009407c830f059e1c3431480810f2e46c492a87f51386148c51284df09ce140c795880585ce028a167c0e501c60354038801500461b0433c867b0d6a3864167470d81ce039407180d500e2009400a80230cca19f433f856309be1a8c167c2d7016e43d487f9075059e3caa132c49509f606bc2a88071215a3dbc38690e90012379c2fb871f0a3a03ec0368fc7040601bc825826502ee0aec846830f100a0a1c11b82b520492016038806f20960c3c0308d05236249a4695808b20e23c9417c9290859f19ac1674265835e154403884fb215a09947b7470d8aa213ec2a185a7097d154625984af092a06bc03688cb0b3a3f2a132c70f036a20520e6c39f084506be0d784fb039a162c0da87c8839b13ec24a81cd04ca167403685f51e8109960e684b300d612540368e3c839b06bc27d849500e2341c3868f7500e201ac7218f5b0e1e01b479e82030a3a03ec0378f5300c2009400a8805039a49a43b687470eb234143a08265090e139c2a886ab0cca18a415a8081046e3d3a132c6130c4a3d3c01d823725ee09941438189070a0e7c1d183eb085e3db2402c07100d6390c7ad870f00da3cf4101851d01f6139487885d500c206ec7a392691a0a16dc2c285f70b96344c038806d1e7a01bc7a98025002a201453381771e9e3dce11b82869e8f03540388015011602440468ed51ee63d1c0f8850101693d6e03780711ea60c3c15d8f5a839b039c038808b01223b540e68f728e1b01c403584e5035e13ec2c581b51ef21c342db50ed8592443a84dc68b0c6141de3458e4588061c92683c4fb00e201ac27290f111fe2d6e2f9871e835f06bc465c5f509f5200671f8f6109663d920d7c06b043e13ec40081af1ec92006400806b043e13ec25981af1c7d2006035821f09f601c47b081af835e17dc7bc452b895e42ca27dc49500da01ac29584fb1c8a200446591050b2a232e038806b00da426c7584801a00601c40368801119612f42cb8fd2919701c46fa85d500da43ec8498fd501f614741878203056a391c01d80e301aa01c403085fb0e6606b411981e303ea3cb404582e726c1200603684b5096616747ef44fb80da43b400484fb095e12d479c880120be3f32400c4950b3a13ee24a807100de01b427d904f0b2e3e6a27dd0ed001201c403684fb1a0e3f5425d905f1f8d13ee24a852b00e213ec2cb909289f7125410190ed0012039c07280d500e20184011830f1002063c700912d11fe43ac36383c109f6158c5798f2d21ee148c16b8b5b10230b8c83b4801861e43b407c84950406447c8e19307073e165c00480711eee380486e91310e3e06b421788010d82039c06a85630d02232c408513181ca038c399841ca23f43b424a807100da447c25a91238b2e3ec288fc07100da))) (q (ReplayFast.packedGroup 6 0x2403584a300ee018487882ca835f1d6c3ac826282f301dc0048061014606bc01c84b30e1e01b40378f9d21e2009400a82b50bee3e5c11b82bb1f5203e418781791c361884243866509ce142c3148eef0102465c402417980da01ac251871e80c301b451284af09663f2a004c077001201840bc84af096617ac3608fea82f30184004807700d617d42f581790956167475541798bd601ac2ce8eba80c3028c004806102f201dc0d785f5056a0f3c0c587ed0072045403785eb0922167482a902d1a4a1d2c1f682bb21310f3e004806108be169c260406180c201dc2598009014617dc2f583cf0a3643c4037806b0e1e0ad41f58e1b0a1613fc31082bb0cca38b471d8e2b1c6238dc3148203046e03f418780910ef90fae87e871e879f00242fb8025002a121c05190fd21e23c02030c07702f200240d78115014600fc1f58025002a0184243865f0cae22ec2a4849711e101862f580f70136146c259854301ca008c27385110d020b5c045806f00d6018415a82bb09f639bc7458e871cf615441018443079d13ee03580611cda43e489443eb80120094073937f21e217dc689802501ce4dfc87883ea886f17240ed43cf89f64aea1e0c39f190905e600481bb0145002603b8179096612d400481af01463f8c03790530316045407c83ed061e1d2c3bc91f3056a2a2481590e311a608dc2178790801301dc0bc84b5095e3ce40d7818b0012045409985ef078217bc0bc8077095e12d42ce90f28783151c1e0859d00ee06bc01c84b5014601bc82b8f37220e4144045844307da1d2c69282b5205d05e60bc859900ed05e621b80a300ee06bc03585ed1d7212ac28d8ea90e1a0f3c3e4854b022a01ac0308179244e1dec0458091000246f471c8eb70a021dfa2a5c06b00ee17b475c84ab1d5206bc09980e701c6080c6fc854b0f150f3e03580770bda3ae405181af022a10dc28d83cf00de39e407280e3073e0e8c20e8ea28e1b01bc0358e79061e1c323e4c06b01fa1c3615d8e88879f01bc0358e7900c210d42178e891d460c3c07e83a30402489c3f683cf0fdd17b62f680768d83167403b45ed80d617b221bc06b00ee10dc75484ab1d7217b62f7870c886f06bc09980a300d61b0464985bb01ce038c3e484370bda17ea3e4c07700d606bc05181890d823ae428d806f1cf2038c06a8061004a005411981e30f160aec3108e89090e0c3c07e84e70a1638e40ba808b007e4a1a3c5c07700d6324c2dd871f0be21c362ce8ebe8d8301ac64985bb20bd0fae00a8f01090d028e03b806d00d6028c728859d07d51ade2d9823287d7028c03583eb200617ac74c43eb814601dc03585f50bde3a5c2ca8e98878323fc07380d50a0e0bde6468562814701dc259806d0146400c7da85eb0b3a432a051c077096a01b405185f51f6d028e03b84b50bea028a167d0d3218e19ac83340a380ee17bc2ce90ce80ef01c4167807701460bdc70585f521750bde05181af00da01c403b8fb1059e062c01c85f5217603ec3868077059e06bc03680711f62062c08a80a30bea42ec07d85eb217e080c28e83c10bee36fc03584e505ee41f421888c10e3d0bde038806f207601ac0308023066e0c3c3a4808f0116418478982c105ee0b521e0c06d00e23ec4037903b00c20ee4850831b07461fbc91340a3859e01b403880771f62383c85e85ef0b2e42fa03bc2cf035e039c06a807100da009400a82bb0d8201dc0518cf1212612f48488e6900e201ac27283c11e1603cc01c84e707d61d3403c43eb81e601c40368fa700de40d401c802124aa028415a81e303ca40347f786b711a6345c1d19088814701dc36090f1035e0b3c01c807100d61394012801501f20fac0c5811501460f046fa830f07da1d2c3a6875323e646f439d9223056a391c11b80810c521dfc285878b0912184c131871f086e1c2c32f889c8f171dfc07180d5002a15dc23d814503c602cc16f834506921084355823307d219923bfc0d5004a005405a848503c61f222a3c025002a13e488e8ca30909028e1f5818b01f200e403885471bea0fb43a5874d0ef2495439d82b51c8e028c79584bd1e59028e11b8025002a028c17384e704c6184c243454781ce035401280151cd213e4273818b01f200e403c874b0e9a1de492a82b51c0a0c3c05185ef0a8d028e03880230146201416f82e30ff20b54803454780e201847978f290406348a1f5c0f9007201c403584e500da3f5425e81911fa601e43a6875324aa488c1e08eeb07d6139c05182e7056a3e521f5c06d00e201bc7cd830f01ce035401280150ac6121c355862506920b9c7ca43c1a1e2039c1e040778d8243c40d782cf057600e4038806b09ca01b40dd85f50e1e0ad440a818b00ee3f4c7d38f950fea3efc1f58eeb16aa151c0f881171f150fae036807100de062c7cd81bb0072018404582e707d604e42f58d1f1fae1d6428e8d2087d70b9c11b830f0efe20fc210875b0eb2341468f8287070a0e7c1f5454780da01c40378f9b061e01ac27290f10bea3f4c0dd80d500c200545aa81f114ce3e2c3c5920b011a07f491182c50a8e14641a48fd105be140405b4b5581c6035400a8233016a142c8924a6780da01c403584e501ca008c0f181f11f1621f47d182d705f20b2a3fac06d00e201bc7cd806b09ca0ad47ca8237061e06ec87880e301aa009400a842f0fea) (q (ReplayFast.packedGroup 6 0x2f7a898c5a913052c0e581817712dd44ae2b7805d090d44a63958da6915722ac2e8511f8d060b2a88cca5b04b62af288bc44b0949443e0bb8fb6a20f42441ca50f988d643e2678c68719e1393e2ea8e4ea20b390c60c5035a06a05e287ece230fa943e62348bd4a1eb23cc5e150f38d0e4222878c55d0aaa03ba34fc60d0d3d434e3078032a18f11d42c84ebf8e623afa84cc25b20ab0e341c481330d9e41542c8509184d209dc019508d8cf21452844cd550d620b848255075884e2f1a838c27707352f4e235846917a5417e02c87c0a0af0a841df505588be186a2e1c5c30da20e22828c25b209b0e243678618a097180433850358cc61a0a817c4691c8140b609f8d7ca04f04cc692502580a605a280fc5371981400e2968cc09ffb015c0fb4fef8d1239127f5c53709bd3f8e0fb8101016d3f5e23291649fa711dc3134a258cfa02b45124fd18012200a09acfb720823a5c8408f67214e0c6c1d1818b01f204d27e6c18107713f2e305826b0c4d3f1e30386870ce1386670c85129f57113426f4fa98d121c8a7d3c4c71ced3a2e3808e8a9f471a247ca4f9d8d121aba7cdc68b0d5d3e5e17086b09f2b175c3914f8b867e1ac27c1c25b11e53de62a48c409eeb125c84d4f6f889a138a2e0c56b0b813db602980b28c1f1c0430786f29eb7040c0594f53815a11f428a4f4f88ce36727a3c56d0b1a328c7a0c44d1e7f016c2434f39826635f2797c13903cd3cae35b85fa9e53117c099859094cf19ec5334f2588d611a45e84f01820202ca777c46b11c93bae303869119e13afe1b1843a9d771c041df4eb381d208ca756c13f12193aae3318ae09d170a541464e8784b60e22443c25b110d3a1612d8d549cff096c3c4491188b2244273bc6070d2219ba176c09d05d939d604e84f49ce700244334e6f80aa02d2736c255066e0c0a734c52d0bf539760a088e49cb3041405a4e5588b61842727c5430bf5393629685390d95391e12a861c91cb23942c0448d828211ac2464e438ace11ac2bd4e3d84ea0c0a369c36b0ad61b4a71bc3330d9538d64d685ad17e938b632886649c53175c3934e19a31a14b428a4e1181d6107263ec47d18f9383e10381d89c130f341dc4e058242058a6fcc6f90fe537d600488b4912300244484dd7801222b26e2c02d005e0b74076918c9a3f03a40758d1e9b6b084420d4daf837e2daa6cdc02f003a05a26b9c691187134c6099857c82f31bd40bc4d2b8ab634a639785fa9a4f0d6c1844cfd8ab633f247ac5d711e934962d3857c9a43050409e4d1f85ba00c48c64d1d8a721a922e0c5d70b81028e2ff80a29a2b34546194d1b9ed61ab47b24d179a1238fa68ac68b18592fbe344869117dd34463448691185d341e344869115b533f61ad872f0d95242e0a0813f121533ee02e84888f8703f43e142eb8dea0baa2f6c5570a7217b2011c02301ca0b72463c6f5118d33c624b863099cb0d5c1844ce18ef62fca667c1411af932de0a0857c88ff11fc64ac27f0c4d31862d3916296ab1b3c1c54b4d941a050461b4b05845e16da544c68b0e49299e1ae85ec944b11fc28a48518012214247cc009114523c60a0858291db100490b48e9840e03ba472c6d10715235e07d8db486830c341a040038622000a469c1fd11d903260fe80c88f4f047c3d34147808e051a465c4411b5d230e23388d89183019c69048bf84122c1245dc20111ad192629e8648900b010440248b983fe338245bc03b1a3d1f7607b87dc915f044467e489d864a3452430c5671ae5217e07b88b68aa314642a84437842610da0cbc209032d216e0938dd690ab0f6464a476781e61d9a40ac08d0e260244694915f1a4e023c68e92b71a364cd469886e70dbe2052429c71303be00bc8e880eb231a084400f47f981c601ac03884e50e26039c46585e50b7d1fb60a98d9a8d2b0ca434a47c980aa0a0233bccc109be15b422685908ceb18bc3b946738fda1f24045808f0ce623e43fc8677117a2392339c7c90fda19d433948478a7e0cb407746758122023c32d80890c0e19d240ac62f0ca20222339c673108e139c3418091011e19d43038814908f19fc33d8b8911d11fe647c867b108d1fb63e4883f0ce61fe445746738122023c3f686770cfa22fc33988c28fdb1fb445c867911d2239441fc091011e19ca3f6ccb7107e1a043f6484d827e205a41fcb89108d1fbe38d87ee8fdb2e2445f47c98fda1f223fac5b10d1d1fb6048808b10a61fb43fa8860902b195c04447f98122022c3fac54909e51fbe2c686e30d1d1f2642a867d0f911fb633b87c990be2e2442d41478af2051a3c8c6f1077d1dce31587728f1723cc30c860118211dfe2eb82488ef71a2c3448bec8eb308dc18d82868e1b03fc5a646c18ada1732350c21302d91a7e30780328bdb1cc43654551888213a4266454b8c7627c22a3c24f05b913ee3979116898300e466744a38d3e03b435044918e761e5a1f6c05701650fae02880ce879f00748aa40a386d61b4a03bc62f1b89018607380e50cf21a8a004c061001201dc05184b500da12cc7ef84af1f9a23fc688806b094644b2051c06d00d6396c25884ad1cb2395447f80a30b2a39720bcc72b0e3d028e036806b18ca128c89540618bea01b40358009014601dc012801500c205e438782bb1c9e0f3c31084870a161a0415a8e291c9a0b9c42643cf80da) (ReplayFast.packedGroup 6 0x4c1e8488398a60b006c01884889e0b057c6b74ef58cfa4c12445c2c90132024c04b8095013a3c1477a84c7038a222a982c47b23994c0e7b28f4d1eb23d5c07e833ca6030b248254f4b8126025c38d83069ccb0c5c9094e3185ca0b8c7a54e2f83163d72416c521105938ae7178e651c560b847184e6585c60b947324e7b8592364a731c58b09110f6e1e683da9c5f38bc73182e71cf535de2e287ab0a210e0e018802f07050bae33d82ea84cb11ec1328c8880470c1c18480231aed4bfe017857324e7174493985caa5fb135c2f085ca992b19fc2408c94a5eb0c1c979c10301694bbe305826d19114bb61388302826f0dc409b838aa5d71bdc36c86d50dea19941538650a54f4a9c3b352b18d124ac2974c10719f14b9e2598d46920f249c4a18141120d4b966ac87faa5c71bd437c8b04a5c312cc70052df81f603e46d452dda5f60d3211ec237047a0e2296dc6cf07114b6627e81050a5a158a96bc4bb097a37b296ac31d061e36ca969c23725a30c3c04052c9856a31ea962c50709054b0e2838b78a5830a64160521181f6484295fc4eb11ad4af695e8de71b7612d415f8c82a57b12b425d8dbf057e321a95dc6f70df21e7295cc93d04b6269a4fbc9f7027e272a959c17f005a0a62915c04724550f0e38083c2a563102c39252af87b23afa956c3e7177d0ba616482e8a35b0eec1df8215235a0602350c5d10d42172a3e5c01b0f954aa607c92f6a54b11ec2c651e98a7e47a272bc0631cad4a8e1b7838a9caf01940348e56a54349ec97b40ff809603fa94fd1c5089a007a94ec05b0b194a6e3448670a51b14fc946460385ce0044003879724aa1cec40282630c06118c30b5299878e233a8fcc55b0a19460604b832d23f12d46371918096032d442058b008ceb14a433a529581e601f2368c32d05b9168e29784a6874b0e9436885a2a51f043c2fd41af80820b9c0d78804a51b0ccc352528b805a058a944c02b090d4a1e01b809ea50b06240c05283849e0b5a0edc5b903b54676186919ca5031894925527d849e0b5293dd2fb068911164298444a4f300dc03d527781ae03ac2b15275813a2492935c1d9146f00649354a19943204f451b527384260762938c217030949b6047808d1de90cf611c82e1067949ae0178486a4cb00c401783830f31498e047830d05c24672930c629046e020292dd03b0746428292cc73f0ec1083e093820ea4af11347f552539b620b02928c67b060539a62f08e690b95493e0ac839c8aff04fc2bf524d8a32153a925c05d050149268d1803302920e5a923c13b0b05491637685cd0ba2116c7f544498df61122921c6610d05485690a87288bbf177c162524185861f4a91fc68b108a2a2290ac3fd242921161fe8844a47b0f148bb523b878a233a91cc0fd0a3a467291bc05d1e0d138607e84e0a46b11040248738a3ab082c8ea523380c64cc2917c641224141760e7905d00f510de0938436999b00e4666443388661c7a915c43f095a15e42375229a0820e8c853522786e60e92912c0f900f948860df9216a43f40ec90ec59d2085486e738862f1d21332e665807ca4331be437985870735485619b843a848308dc120875895e702c4579447f8d0211fa644c67d1911201607a8804832f047c0cb43d78dfe1cac1eb9202850b019c142521380ca489a35ec3270d79484625c803d00f5483603c80050101482637c92078b6e372a902c04d019d480e2da868ea3ff016c24251fd86fa0e5a8fcc10f109547de2d9858e9acb0db46b245698ad247d609d857ca3d30c9c68751e79ece3a5c0c58fb6a3bf03a407586a4a3bb420480b8f190f0a41028e9c4010e49473604980990a25423e04a80990ba105ee0bd83be81ff03fc05b400381ea000a82ed1ef0e99192e32586f2927f100449f50598432106a807c56d0ae2460a65ec2072305132602d816888930de465e40c38992030c224500588f215bc2c84d93a0b2364c8025009a0ca42041718f189e1b427c85a8721216d3c1e04c91cc9df73bec82e8f0d05ca403a77dcefb05c20b9c7834efb9df60b8c8044a1d8806100450e44a98992007c84784a8951b075c546501186420b62107c20f0301131683d8f0f05ce4042061d1ab01860b8c26247dd80861f728e7c24505b52dae1648b6aa39b113401951cb86ba0c228e4c32b05b9471e8d38a1aa11f46ac84751c5a6fe007a8e0c45909b946fe2c885930dc61bc42b891130b66090c51ac3bf146a0eea8dcc3330d5146de2008426915715d40eb88ab0b96173426f81d7229507560ea85cca33339346605161a2c24662573c40115cd46d622591a2a367422c81082e120d946b61df91a982561bca8d3ca9905922b828cad195219546960a68032a3470dec1be8032a3430dfc1c08032a33f2e1c2008bc2a3332d5c2058b06a32f10043935195a19a1c84852519382be0e728bcc56b0bae45e28c7d1130066053c2c75189816214428c0c6f107752d2e2eb89328f27062c3c94afb9696102c57d51618806100457a515d8dfe45628adc123024a1bca8acc3810775455e2008a888d6715243594a8d8aea173253fca7f08162a328a7d1570b52453a8abcb910b5a259a8a7c5ab12c545062d689aca26f44dc8a051478a222ddc26a9146a28b1bc42c651378b5616a44bf5131a26e16ac8985141932616b45ed51399fde2c2a89bc9970b5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7340d28ed1025604a46508c9f0c6a46e20e6c2a91d9219140e68ecb0476145c0d28ed100ce049c762808d02560a8c0898781058a3b5429d85350a7a3b742e98ed71dbe07fc2de866b0bba1db410d87b72362046c1a984d310aa350456642c588323b641548ec90c8a0734765823b0a2e019c0938ec5011a0a8c089849d1dbe14fc29c8edd1dae07fc162877d241618b445c83f30b35127611d8517024e3b14151801900ee18bc3cf8fe90f8e07fc24e8edd088614dc76b44198c8a0734765851701b6069476882a91d92049c76282a3004e14bc20c85311daa3b7c76e862f03fe3fa2322c6391c4e03e499c449d8a2e036c24e87690962389c69180ce89a7145c017801909a6134422084e7090e3b4a0e6c02d05b906960938ec5022600b40d286472416073429f85390c9e3b720e6c6472416069432281271d8a0aa4764812b025200b46508c9f0d5218a43218ed5039a47560fe82a3022600bc1f88fe91dc3074c29089f18b72463476b46a98d520692327ced711720fc40e6464b93e23b52323c1a50c8a049c76281fd05523b24033808d025604a41518ca1193e0b14323851b0a323b5476b86430b89191e0d281271d8a07f404682a305523b240338645058a009c01087810a2e33bc07746458042009c3c080f126ae03bc2998ed8834b008401387811dbe0694078935701de3b642989348839b0b7476541a59dbe19149a48647005e1fac76a8ecf05523b243178067024e3b1404682a303fa49a43a3925f039a49c40c481a51dc24d3c71341cd85523b2431781271d8a023415181fd0399191e2948525266519163148edf024e3b140fe82a91d920a8c01682dd1d963fa401783ab8a3e14a476c86971da90aa61d5812b025200b46508c9f05320aa476a83a78c8e193c37942a9993e32840958129005a0a643228edf024e3b14151864b0552389c99d83a703fe3b742988ed9054e4bb21d3cc9f194219141548e271dbe14a4034808d074e4752325d343004e00843c080ef01e2327c650812b025200b414c86451dbe14a403481271d8a023415183a70c96475699e920e8c97009c010878101de07fc76e8cef1a1e4bb21d3c78103120612151c30b0c963b7c01691d5054618f414c42a3a3aa0a8c7668311074d192e9a091d48c8b191432551d59d920c3c766831b1da20c2c8ea512f89ce44ba9a5c20303fe3b0c762812725671e046f4d2b303010c7e28f831f24d1212e193884a8f034d346f487811db24d2c76a80eb09724cfa6f4c7811db237a428e820d1db94d6600e80cea6ab1d042a64de98f023b649ab93551f223b240fc8639040e082c7138ec51da2023418d8de8a6af03ec9a653558c524d2c76a80eb094d4d3e03d800709394d2e9a5820d0b3a3b723c0d34d0f02082c76847818f024d2e1048ec28f031e042fa934a8f033e4476483a3269e1e048d88f911d920e8c0fc8fe50eb203e476382b11d994d4e07c934ca6a31f3c76a534f8412081c76187111d890e9e1d38ed0a69b18e4713534b841233ca9a4c7211db94d1e22a8590a68b14a42928ed50cce3b5a9a1c2a91c4d4cee07c933aa6830c4c99d42a385463b3a99fc7cf1da54cf601d932ea6770a9c76642a985523b3a99ccecd266f0aec76747c38d5a1f0a8d4c12923514cce76b85c51da94a860bf8ec28f4b0c3417087a525414ca62ce9328a6631ab41a4532f9d9e0a74763532d896612d476c85e71db549369268edaa5670684767524d83523b3a754ccef0a36146428f8ed51dae3b7c31d85c49a47069c76d43b1a64201a476680fd007601f43a591f307623b241878237262a0a1c76f839f0a7e14e476e8ed71a46080c0ff8ea91d850ec69908ecd01fa00ec03e87550e821d2c8f18517265a18a49768edf0a7e14e476e8ed7012216742ca8ec31db6068c959820f07623b1476881fd24994cb628b80fd23c23b5c29c93791dbd4cae0838cef1c4e4c8401d9322a653061c7615325a64e3b0c1049324a64f16642ce8edb0bd63b72992c19f030200640e5532381f601f2990c4b3096212ac7138edb0c9a3b4a98fc2e106910eae1d58ece874f0e9c767531d8cce3b527f4c08f1fd14c6e6428ec4a633179c76e5317a62a2062008c62f0a52497c682849d002201da98ac0fd063a12cc33a476585c21d922e4c5c922bd08d618780670efa466c11a823b05be0b5476548199c4e0acc76740018002002c40c47d98fb23b3a989c29d1d9d4bb6766831301fa12cc33a90ef9d923e461558ece9dcb06147678ee1834a06a471384b51db51f660fc87d89d5332947624b0180ee3b5231cc2bf1d9d18d631c863495ff2bfc75484b321dd2bfe25584af1d712bc61ca917700b20592514c67b06b64bb250fca1f15fe102c5a74a1f880610045774a1d9602100c2008af0936b287450f840b145126c64d882e505c23b924d8cee105c63e4248ccbad13be05045534905920a24644da813f1361246609c813b1425241648e8905028224627bed3131efa13b476c531389de13a476b524d862248ca3d9c0fb0f664932988c13f156d4c3e10481809ccb023c73252e1a5c23852986c1f5261535160798d44a617014c0b54cb380ae1bdc37c8cb28fab13a4926866b0faa388c26752bb80b605aa926c4e9249927ce02b92ba938b11342444941922627cc09f89c4927f24fc4a0530982164812573c40315cd) (q (ReplayFast.packedGroup 6 0x3b4c01e8ec907463f9421181cd038e18a403a83ab22423b5201ec40d1d863b4410086391c4e018c00080f100221d243a5821b1da63b3c14e803d1d8d0046768840d1d86000406a8011011e02440058ecb1dae07247638245246e3b4c10d874b23e606949898ec88437000431c8e27054633ba0e4c0911dae10347618ed100023e4476483a30eb247cc3a5932b263900f600080db0079071e6778000807b4cac9178ed4800b04347664001838e3b5400080050a764d2c76e4005838e3b5499c8f911d9200040028ec304023b443c081fb1d8a025403882031dba1fa476f81c91db21ab46688ecb061e4d4c01e875324464c7c76782b51d8d00160e48ed9085a071c76a807126723e44764830f0c72389c0088781030e0e7c01e874b23e60d4c143828b1d96001431480970b8a44840778ed71da60cb419e8ede807b072476c81c71daa18e471382a3267d00060e48ed9085a071c76a93391f223b2418786391c4e4d4c11a8ed3007a12e491980010122086a11ac1c71daa112c0e38ed522aa072476c842d038e3b5499c8f911d924d4c29e85351dbe3b5c3568091094a18a419882351da10a8e01e84b92645072615181c71daa166c24e8ed71dbe071c76a852f0f0201c416684d319a23b2c3358f911d9208ec2169339061e004447b87970f3e28cc711874305a61a64355856309ce13442dc81c905510b3624e8ed70122071c76a852f085a01c499c8f911d920c3c9a987810c5a3fa419882cc8c5b071c76a859b8c52168a198c42d26723e44764830f0c72389c9a9806300221e043be8423000a0e7c1d1920f06623b0a269ced1040a17bc76e449d838e4c72216d3451dbe071c76a84198c76340a206c0112565071e00887811bd2071a0b9c39f00221e040c4817325410ca60d18180838f071c76c832905463b7a194c6391c4e4ce47c88ec91d86071c76c830f26a619d425a859d26323b6a0e3c48f26723e44764830f0c72389c9a98781262a071c259851b1dbe1dcc31483291d96025c19680ef00da3b0c20687f100c61d2493492330e96341400292f902ee0a1a206c201081a3b42194cf911d9218e47139339061e146c9a984b30ee618a498a8edf091e071c19491b91da110366508c9f04063b7441783f38d7245b2194cf911d9208ec047851b0c72389c2599339061e4d4c03180110f020fcc3a492690e96341497c828703120e8c19443f38c72389c25993391f223b24187935300221e041008ec307e60a1c8f9874b250a4be21f9c2011d860e7c3ec434985be0d221d8c4f90ac50eae2599322867b150c25c8f7d0f66110499186870e961d142674331831205fa162c51b09561eb20e3ced51d92071c1988ec6838f0c3c03493570a2e00443c093171dbe14e429f8ed71dba024499082c50bba1d248d8874b26520e7c0e38818858b080c1628ec286630cdc0768781264a0ec471342a3a66e3b341518ece865718ec351432983023b0a151c5f51db64d4c35d853306560a8c765874b067a3b241988328854718e4713853300221e042d383ab05464be21d5c4bb096a3b4c76a863b22410cf600891f311ee0d4c314839f081a3b0c1d187bd1da10cae08785330f02025c1969181047e01c47618ed50bea166476d43298c7a1a8a191c44b0a950b1600887810b2a49340c042a9a3063b12151c189030233ca0e9c111109500460088ec303a64c9c76a41d3858a074c3208ec883a70044761802f03a6080c3f08edc83a7004476181d307463b4415182c50c520c8c194839f0f023b3c1548ecd085a1072154c02f0a960a8c9a98323058a18a47f48ecb00223b0c0e983a31da20e7c154823506560234210931a85533b7c01786ad05510cae9a98235069a002c88587ae86530c941958ecd1d964d4c7f44323805e145c8aa42cd9da2334476542c5805e12920e9c02f094a21a429d8edd00223b0c28b82030a5e3b649ab82a30a6a3b5c04880650bba46c4314864105163b220e3c1c700f9073691281c7800a0a1a0d2c3a3050d004601780111dbe071c3258ecf034206940088edf06623b240e6832d1d960d4c1cf8781030907360d280111dbe0cc47648067024e3b141998ed1065a3b2c1f883271d9a4d4c0e680ed011a0a8c089802f0f2e34148f78ee124d1071e0d280111dbe0cc4764832d1d9608ec1938ecd26a60ccc76880ed024e3b1409581290546328464f86290c863b548ea81c7010100460d280111d9a0c841918ecb1d92074c3cb82c50c5223da162c1d30f2e06940088ecd06463b241908ecb04762c040d280ed0599074e0938ec5034a004476683251da20c8476583f106463b2411d81cd01da0a8c089802f146647bc16981d30cd627c2008c2c51daa004476481a501da00bc14982c6858b004476486391c4e018c0938ec5034a0cbc76883291d960fc49a980d902261e0429488d303c60b1421088891d9d0b169a9833d265d004601783ab26a6073403381271d8a02341519269034a03b4017878122aa3b54317801108460e7c77241cd834a03b406c81271d8a04ac09482a3005e008401380bf03fe07f476e8ed10fd218e41978edf1c4e3b240e68ed5265a19d20e6cca1193e1dd20d2c12b025200bc6508c9f039a06943ba8ed485531a5c76c421b9dae18a42e241a5834a3b7c01380210f02073407782a91d920a8c078863919de4c8433a8e26834b) (ReplayFast.packedGroup 6 0x45bc0ec48f188d223c2484cd2713ae04fc4844d27828204e44aa4d25854e4adc1804d23946e49ca18bc31b062e40c20d2c23705120692440c6e50dba1bac378854682af15ac0ab459f8df222020abc5d70b3d052e0a581570065069618d81a49a17136497f44e18a3e13823cfc02d0f3d000e0fe8002993f1484774464f8e62193a3a1c06b0e8506ce0d9920480170444005432984120ca2061d1ed01852bfe33c91f895c303cc93c4adf86ba494256cc037252922ae33d91ca8c8f07d432347c7811649b23d3c10525851e7e00c88aa868314a41a0476980321e9a307c37f0c1d17b633c85ec8a5b112c9a343498cce1f7c288428382022de20d8c1b1261103fe17192868113019410085dc800f02240038f18811308dc03b91f30e9601041d58e9705120af48404007846e01dc3cf87c70c5e0b148598d050f5e0c7412a828301124314280800721020b0407e86ad069203fa044c23700ee1e7c3e3862f01121e5c034844323c23a5c2968db0811308dc03b879f0f8e18bc045809101123c6486286570cb64b6486482c521661cd602b844d0a02121a296d153033e3d9c7db8045022a1cd2003c62f1ba247cc3a58769000e0eac29647698c5e37443cf87c70ed214b615e8e96876314b41d84acd81ea446a562c32d18bd1e463718790853b0a7457f84b5096212b4753429d853a2b1425d84b71d5d2b1687484bd1d490a7614e90ea9577385c85d4ab18b621cac2fd48898e5a222219dc33b0d1a1ac2551c6f71b152a5e12286d08b7f2b8432e85bf0baa3aac56f8def15b1285e2d8858e904b06041eb818687ef20941fb858e938f199c16845bf8b7e1cac5704939852a38222dfcae10cba16fc56c8eab1f362b7a2dfc5430b7e17ec2da8ae08b7f16fc5628543193e17ea0bac17502e2476a2dfc5430bf624e45588abb0b4e16fc67789c68b7f150c57086f50b7e285c7558adf04562a8c19f925d152d16fe3408ef30e3e193438985bf0bae2b32558ceab15be15245584cf38dee37fa677c56723e9339e0bb922699b71a046314ca18cf6449264fc5b115c1321637c8c8c9903117c6204c3b8bfe18c214ec29d21f5300633f83571c790aa639882a897a74a3c2b185fa960341a478e82e3210928ce5198c590d22316a519c6890d16315a4fac67d09b211dc28946038116018c0798fb2851308dc03382e70082022c3cb860324aa1cec39a8289026e09821e4c3c9249205548bb42ef813a0bba4f8c32d0d4d276e3998d4e9393162c3d249b180b6398a04dc09b13623b8a1c1c38308ad15f64e48a210afa3ce450749c98afa0f5c4a78a47141e213448d494f8dfe1cac2d88da48afb198c2be4941882e429a434c2c1105f0cbc14c457d905e04cc4348a470b56159c2be43cb8796233a2bec57d148d24fe1f08fb690d3293c4348a3b105e291c48d83e3127e1cac1eb868f14421bf483b8a4a927f159c8134869905e291c2b381330e5a3494444482f8b6220bc38d886891130f74425486987c2212e1ca86e50d1d20be41786e902f120be3308a490cba292c2ff85b119021632416c5d50d8120662ff8d8c8fe3117c46c454f8a36153a3ecc04308de496405047b797a62f742338c008f6704e409f89da842701c48da41df83b2077c10985ca800b149400247ad90e63f223d2c05b1b36122204dc09b13623e3c1738f9e8f1b026c1718d928f03115c8aa4775803600b40b2477381b23aca3b6c15b029a1a7a3aec05b10611d661c98ce68ea725043a9813b028224da3a9c99102722b0a05cc10101711d0e08388da8d7f045c66646b9812220b2354c2c91f8d1a661ef81590b1e1bc42b78571260d19d61bc844921a5193e33d8df88c97014c72c46478202191602980b4832704e40c94643879645da2f1c457094907562f181d486731b5436f83388c7b00c416d46399ae630ea316c67b04e6349a2cdd1a30735134e23e859089a348ec02c923c87330de41e48155073112761389298885b1a04184437786f248ec1e283770875108e35791af09d23672206c02f003a058a1e0c3c1027604fc4e443c193ea04e456343bd877a27bc09c8abe877b04ec09f89c0870f026429b8d0a86a7283409c8ae2867b01940348f3c86631c6c21d43159f6a3d940c58e9485a7479c1698f3b03223942169c18f031a38fa166c6e30de20ef2154c35d08750a7657f84b91d610a1e045830d05c6466a142c67b0d02158a11ac3151fd1086e36785fd08f632241c38590839b4a5c20d41c98e62353a0e3c45f09862bca0b9c71b0a1a144c08280b282371a048c440f18a023dba062c93f0806102c4a7403d822a0e8c12040118a3a03dc27585bd039e1e34905811b0eba133400380a080170c9c35f8366800b110466d4001a1de3b3c000830f05763b32000c0011d5243bc0028ecf085e18e47138781007a3b1c11b800101e2036400280c50e9647cc143839f00164cdc76687a51d9602042068ec30022321414281fb1d89002e01e8ec7046e03143a591f3050e3b3c002800101e218e4713806302e61d24217800a818b00f476386391c4e00ec00080db19de0a8c1d593511da500f615a8ece8017023c046800b1d963b141e0828680231034761800101e218e4713808f011a03147658ec50782470a002c001000a000407886391c4e018c2068ec31da2080400892691a0a1d243a580db0436))) (q (ReplayFast.packedGroup 6 0x2444e48f980122dea473c00918e11fa600487e881df00240774033801200ca454c0092225229e0a0813b1259228e235897490db05048bd48519f062a6a41ac2c90ce1208634088c690131bec88a48078d0202c418348038cba2fb23fcc1050ac51fde37a86648da72f7c87c8bea80e30024883406f88d62e42036c20703de08ca035c00901264c2c019911300c311d42c640258012056c8d24021805a32f200ad1a903010026004806f1bea00541ee8025073a22242d885a7026645ec45140159bea01bc1f38df50ff21b8c00a8021106a01bc030822b02c6285c036806b05a6201c3fb86fd00e21b4c6f185a91eed1fe66fa806f0e5a1a3c030c0091bea16c441a86d2804b01bc6fa83e70ff201bc4108df50e5a200c40488f91a9e1a3c371858d0c4a117c37e8ddd04aa009400a84871c360184453886d0c3a05dc42888e6914f22a445348f9900616c46fa4809900637d42d8806f1bea1cb434786fd0dc6200c41a82550b1a18944044821900620d40378df50e5a008400a85b10d1e1b8c11581630b1d200e41a88f90012228c2b388a3100601bc11591f510411b4e369880291f301bc6fa83e70ff201bc47c8df50e5a169c41a80210456005434786e5072e05946a786e30b1a0ac447f843b15622b961fe937c9017181c6784809901623cc40448f980de169c1158df50e5a1a3c371883500da01ac010801502c6285c16988070b52200a454c8f31151238e21883b891bf09f418448cb8cfa276a45acae5072d038e071839a9167057c5728c6c90cf2b941cd485180e201b446f88e3092e1a1c7ec4835845e01ba369c18911f201c4036806b004200540b4885105a604fc2f58e648d47057c2c840e79c563bec0c7809a81cb47cc3a5922481c71bc42c840d58cfe318a037c00900de22a432e88b480df3aac3148ea900de002407380e501aa01b401280151bea3f44453866307c20f5415d82b50bfe22cc428886711e6096c12f88351d5e05dc071842d1bae1a8c26f84870ac61a1c7ee8fcf1fc21b4c46540e39d52038c06a82329d5f2144754902d1fa13aae3308df49d5301bc00483e911691eb63d68fc2885b02c42164e738cfe05e2732cf3b1ec216747b44e31a4523eda456c15f11231644378839680df37d444888ad00da01bc00483b907fa01ac330865d114e22a4479825522fa0b02717c5ff08d2185a456c6631ce6224400488b31c8a1a24456486f8dfa1a3a436c86d1b3a21ba6a5c67b1a9d2ff63d68fc09707016c7fe412f8ada04ba468c5b302b22344572c6f10b1d24561508e2c91d31c3445dc2d124dd21f604a88e890e7119455b4847908e3c5c07e8f08908f03d407b907e90370b8477b45c78b8e14dc8e047e58bae27f23e2c0dd08351ce608a87388f87444c2c847ad8f5a16742cb90dc8f5b437c2cc90e48aeb15d42b980328f0f21cc3d68eed09de3f6a3a8c68921cd1ce61008e648c0708342fd4529971a46dc5e444c18ac21b2a0dac1b50b16059a17dce2f1d190bc60c5860285ab025c42342af84222b9214dcbcf17fa11a4604423b94f62a2453a417f878224540a0893a825b147c3e140bd9c62000204fc209030d000e7b280bd013e2cfc7fa806d070a45dc1ce83971a760df4001907f05f60bc414d8f1720c640fc01f81e50476019c096843d212104b608b808d0e6e1ce43c380cd10fa050c8528189042a05fa001c39d04e245dc1cb837d013e000c852821502fe062437286f1073a3d9405e8b3f1fea045c1c28dc71b92130493e8f1720c600fc0f280f505c61f92001c39706fa0e748bb8f65017a027c59f8ff5022e02341c2831103fa1ffc2608f17007e079407a800320c61a5462f903f01d20cb4033817f219a06240a1876f0e9e03043a48b830eb6073c29490c3014216e489790ba813f027c1ce82710981027e1ce82711eca3ed404f907f05e20a6c831903f025a476445d90a4825b0abc18a409f9eca3c5c01f8fb5017a0e1419b809f048a1a5462f82d5207e03a485283a3025a3fd40f287c50ea21ccc21d47c5822a1f14388412d817a2b941cb409f9e2e3d9405e838520c6027c0f28ff51c1e04b41cb47518312454418a409f85c603d47b2803f1f6a045404f875b0e9e050c0c492e90629130605e824780aa3c0205ec39d056e0e5c1be839d03c63d941c28e9500c600e41238fb5062a04540a1876f019a1d4403c807f098202f4079800920fe3c5c178829b0126418c81f8d4b2121091e8bb8ca5072e0df48bb82470312060a123d1771a7601b47b28ff5022e023401c8063072e0df41ce824703c60e140a1876f103603cc07c8f1720fe015414d82f1006640fc8318d4b887a352a40dcf65070a00e40f18ff5022e206c0a1430d811e0c349344007a1a2405c86490bd000e4102753c3c722ed3a96378856f0ae242446364e638b2a165c7df4e598a220fb42864e3d81621a0470c4e37881a19da713c7810ca1385e95286ed191137fe8bf899e939f0f544e74de9900a48c493f4da5802e4a226c5c1c52525361620d83251c6d2a3e013816282d700bc00e816a92530174312879c84cf099c1398032877b0ef44c6814112652426547890912512a3e09c813b151d35ce0e28f2e9a8335044fbc9f7027604e45644d41932e245c0a0893c94fb100c2008a7c86a70d4c4d74d2786da36124ebd0a520f61ab485541d995ca) (q (ReplayFast.packedGroup 6 0xf742d8811f204e17d42b3889b127e25bc0bb897f1086268a4b7cb1310862ce249fcfbb1f6a1ab47d2489b856234c41ce46998ace1a64677857b08d225fa34cc9e5205e27ea08fc3dd247648f41bc86ff15e2047c82b43e3978e0f8c5cb893f113616a434c8ba8927f16b44b743e38e5624fc1f185b50d1e1bf45e088a6927f2774330896f172e2ee449f8ba908d2491a49fc72b0b6231545818f8f127d40161328ef508f619f48028e1900aa002497780b301b604148c691669faf1cbc695855b15fe180c8f24fd3934a202c4d04c8d8ab6451c6954b7f96ba3bac5bf4829885a201c190854688ff11fc414827d1bc20e540aa8c8c8b03185c36685808b37099423d92ef04fe0022183c09701260c1a23fc27d0d020e6c23f86ef1fa511fe13e88290736166c377847e80df119c037435f87be0d7c37588e086bf1bec33d87ff04e20d6c470849502aa0c241af80b49e2b3c542874ec988f63272646c47719a1259e5d28b931fae2e7a485cfc1072d1ece48587b312cd31e60ae814f18f128267798dd702350d7e33d80d906be220418149ab935604ec50449bf989e41dc62443c1981605920bfc17f07822652453c4a321a11f0e45387c3137d322637d8c8c8d473b2435146938c0e1a4c24d86308c13322477a860904c92d3e33d827106b60c243978c85082e007c5a79266a1a72cec59b880b1671431e25284550b193f063788fc089831cbc26040ff81e603fa846c55b211942be39692ac8f3f00bc3cf50a38ade431a848c717061219b4183417580ca05d201ec06700791f5628c87d48483019c1204ccb80c6332a35cc0690d710a1e07a82868ceb1bec33a432b8a7a0caa578c37915e104b6189812c8f1b0cdc3c646bf83221afa008c1ff002141ee0489234999b0644666452b8a563a5a838c05b10f1409e1f791fd03053f6e1ab83d90ffe09c47f288791fa30f643ff816106ae3f6c7e84ffd8cf63212149c29306a20b027f4c2bb08593f96029804d1a4a0b027e8c357168e0f64138919302c23f44692810101693f86403842d1fbb0d4416e4fdb84e20d1c95b8fd09fb3199c00f4fd191c209c41608db1019e207406c88809f9f062c0624edf9db2137c075816d1dbd122e02d848a892312440404fc988d2119c4c24fc78a66158a732c0eb1db52d9673290c700492b36234846716c920c6056805e8ebb1bec3ae907110611f160458acc8753037c3e24215852a0eec1df82150751169639085a49f871bc48638fc096f73b1c5bd839c9f830dec76384d319a13ece34492150d613e7e0bb89929bc70f7c6688de29f270f6437885711f2315bc0384de39bc600b40384f8f83060fbc2b8858e9efb35f459b496b928e100c4b54f699f5a063c7464f3da1423eb42ce90a89e5f429485190a91fe20044787462d815618b2795cb6f1646309c52e90ed17490abe5368b7f1b2a3122108c2af042205b41cb40259e5609dc13480249e570e541ce815b19a100960128cd1072d0d861bd83609e2b00740594e6f9cde0c0a182c1010609352e23c837b1d8d2d3e6a58a29266a007a51eca3d177236545a74f1182ce00025b5c1bf16d53c1e23c8cf09df7036c1b34eeda2b6059246fc57111bd3ba613c92989dcf19fc8924ecf84563b3a46fc27b04d600ca305c67f11bd1826304860b1d8d3b96061801e9dc703ac29f8f2a81a3034400f4ee18b8a143a737ce6f0609157e2408c788aaf157c2ab80ee981745ac8ad4b699812295c60586910c0e19c41648b689dbf1b0429b8ed89dbb065c1dc4edb993a49ac3604ed98ada1a8276bc3a9077d3b5645486f281a303440614ed3809a16421d4c3790752060408f83969d8f0584763414b9da6163c2c6847502953b4e2b788a9029611f42c94ed1a53a163a767c1671ecd3b36164906495ef054457b4ec782a200ca6d5c56b0bae36aa0bdc701052a0f4c0bd86fb073219d20bdc38102f5333e10783c28f53477c3d44b17882603ba1ccc27707312bde5bd923a91eb2bdc58b8ecb1d8e2d8c66788f517c6193c7664ccf93d22f7c7678ccf15693b3e6c58be30e261cc47674d699ad210b2767cd4b1d9b2fd46ca8a509d972d8c5cd8d3f162d3b1e5b182251d8d3b267828e649c6f057c7828e369d8f260c58b8ce78816339a71bce650b1d33961ab925319c92d1e1ec87fe95ef2fdc58b8b6308161ca45fa4ae795ce2bdc573840b168d38ae71b8fea849f093c16d46998b661a6204dc09b031e38aa51fc0d9147d0d661a8835901dd3b1606d80eb04653b0e7738f9305ca3e82757ceaf1d673acc27584e91e213ace85784ef1e293abe78b90c309da42c265eccbd03ed2e0e651858f0b2615c42b78cbd170522ce0af88b30b2644ac2c74eada4ca121a5c1cb83090d3aae09e8ab49d533d1c63a4ea582be3a9a713c6ed0de2389a3e1c8a71d590d863ba839a83830d840e0400980121f0a16ac00905a921f6004887c8aeb00242ba4e6580123a92133c00904cd052e004814a879300241e4469980121a622cdc0090b350e1e00483868d3f002434f476d80121db233ac0090ce9386e004922c9beb002491b41d38012074a63cc00918f1070600481c09bc700249244ddd801247a26ebc0091e0d343e00491be99e300248c74cd18012468a638c00921e131b600491a096f7002484848db8012236a4bac0091a1d23fe0048cd0913b) (ReplayFast.packedGroup 6 0x222e73b8bf084df4234445826e919707fc1018e4a84df09bc1bbceaf183109be4d88eb3059e175c603424397de047c121805d11961fec1378bef11961fec08f824300ba0ddc134823112fa1b3405a8683089a276c00f84310185232e1218625023e090c5f7805d06ee1ccc62a88d1184d182e14a860a86ef162c91e83970ff61bac668890b13b611e43414243823e2fbc5ff858d04861fec7c942438e661634371868f0ade1bb4374889711220e440a8816111a21bec8d683770486104c8a585e517a6232c6134bff823e2fbc448929104f223442d885f5186622441c8815102c21bec332826905622ffc4ea88f498e3175c4cf4c3384f2309e33282a10c152c7e7578b1e90ef21dc8644bff8cce3b9457b426f84de11e43664bef823e23447e8486f97de3382366ccd10d990f8e396886e87bb10841ee83e2979b3a4474c859d1ca12c0e7b08f59262a3daa458d041031e3e62435cb0916b221ac452c5d71799222e33389d490ef12cc85e4361a17a392474b4165a07612cc81f411f82ca047c1ec8622823f08bc0b283612476047c39883d9106f0d8c32d8888863b39ac81584b32051072602d848882cb08bc97483d910ee08bc08f82710cc644c42dd88370e621bec581843b0d8e197c32d82770542072433c86b501720594169831c82cb120c0b2802f094a0a7447a8411046232441c38eaf17a9072608f822f226216ec0e44877845e047c33185b6906f0d8c08f431d86c61aac210831c904722c44508877106e208c44588a4978339e482784b320a52ee607c834d25f601e25d4d0a91f720e8c82149fb986a119460c4699a26e264c34c89a282ab19fc0aa411f88420e1408f89fa933b175c4ce4b7b8a2a33025b7c02f003a05925a3c67d08ee32a259cc49f01dd2cae07c830f068a1ebc3a38d0524192c9e5ad8c710d052c0e813837913c90a36380828c8c170de438083bb08260de43808ed682ab0e740aa86fb08fe182c18180b501b2151a57bc63f1577115c8a5878092f338a44bc4a21807200dc000496f9d023b043358eb6911321a421d45d392de174a224c5ad12490f7608f83dd07b2112242ac6831eb6143a40fccf9019e05841ce444988920adc311d153073911264688fd10df6087c42a85430c46168c34b87df0c7e15bc224852d08ae2aec40f902707223e744d78a7b168a05dc76146238e66087c6a785f50c463a5c85e8683095e141485948558e66087c6a788550c463a5c86486650966222485e48558e66087c6a788d11fa21bec51089d50cce2aec287868310aa461c32b85870dca340c1278a3313623a6c25c90b69577024c7c992910b2128862c5862122ee1a0c3fd890a93ab2aec57b8f8d1d29242e2c58475121526c686690c30cd6418a4becf930b1a163c23a815100e33f040384947928e3a542588e90928f12d46f9491b846e0a24968488991a23f446e686670c7618fc86290d10cd6419440fc0970df63e4c12746758cfa318a1eec8d107ba1cb440f85a70cea1a3a40fc3dd11a216c46e6881e901f1bbc22e46cd9d8e0e5a08fc22f0e66047c2d3913118aa22241ee90270d1e1b9437e8397094601640b2802f094a0adc3668bef1f76166486046cd8d9a2c0c74d46cd8b52344208fc11f164e0f64366811f0b6e1ccc4538657101e0de4380837708260a5476b480fa04e3edc48d880f02ee2caa48dc947132d203e0bb8da11679202e4d890b28d9b047c2db83d9186e26bc506813b1ece1dd47ed8a7b171a0b6c766411f8cba202c40783dd023e409c251877b1f761dec1ee86610d9a246c0bb8a2121122c3a48dc97d123643cc4bd480b9016203a4a3c9d51b42251a4eacda125622562405c65d094619841ee811f204e202c5a386610ace27546d091f513a127560bb86891f75202e1ee865d023e409c4ea8b3902ee202a5a3cda11fa528165b782c914b9202e4058b2493ab25541ee865d0d9a2644354891c901f203c4c089e7118a2f72407c11f168e0f748138b7b175227540bb865d0946203c5024ba9823e2d1c4628b7b8cc236844d24b47932a0f748138b2902ee197459cc4a31a223eea593c9e917be33bc4c14b03897612d485b911721810c768688e972102410478c831d01f24b744424af79c1612ac7474af19c0e432a4fdc3e30b7d27961ca839700b244d2453ca33114d0f8e1f1822f0a5527765fa85a9186926c674b84af217914ae1f1852b1c6a169c1ee872d0d1e44dc33ac6df103d14ae1f1852b07b219d24d5c05b136200bc0b2467591fa19d46e689dd13b6188c7ed8f930d06163c2c6847515ee26aa311c6230c4245141ca49dd941626b46778c34935726b45a19027221d19d647e85b7135648ec91e84d1056e161c0a8821f0cea276c311866493572d0c4d68ce7171525be3f3845c84fb378413e889ba0e20e72366c357168e09c47f288788af711a42bd86cd0c2d14ae39683dd113622246e6868f0dca1bf41cb84a321a2207c2958ce0903f0f74396868f0dca0e5c371888922ea16340a88d4f0c4a207c7e8826916f611d4341452b80b2059401784a5217a198415b84890a55226e2d8889b186626ac8bd489b87ba16c408f90270cc225bc241889b164e2f6c7cf8c2717fe119c7d7496f8cba0f742d8811f204e1cb444d8b2717b63e7c6168d01092e20247d88667094a445c2d182311e29226e32e84a30cc2)))) (q (q (ReplayFast.packedGroup 6 0x11a4607483788ce11a4601480b97020944537427d84fa298a195c4a306551e667b490a68eeb03a406b88d080e3107c038456990de42aa121c177168903764a58a89129101c6001807101a603741194071848601c41cb86e50ad21a66395868e80e3090c0388003082e1a64330865f0cae128c8b08a332262439a34cc07116de000c12181c90ad2197425286991282109c8a74699818a2b9c2d6880a8af74df42fd4569800601c4121841707ff44c44c942fba1c241b433590e684fb30d41288b72848701c400184170b4e090c47082710ffe09f437886eb10f2226c099801d00a63b142fa85eb0bee295440485cd231a0bec32e84a51096105c1ff852a85f715a441b42438b4e01c400184171d8a1dcc2fa85eb04860e741cb825504f21bc41be8e0f0b9a409c2db865d0cc6129c353877508be0bec20b8b030ff61a642bd8fd28eeb198c32e8003082e275417dcae710de25e417d8fc4848701c4121866113561dd400187730cba0a6433085f51d8a105c94887990df621ac24a850f2266395416082770e0a3bb2435c0030bee3b1437d85f5082e4a443cc871f0cc6490a425ceaf10d51c0e287915f0a550ffe50f8a1d0bfe185c4618469159a2c641ff8b9c8d8b4584195ca332155090e2db807180061bec03888e104e21ffc5a786f10dd61b941bd81611d8e090c4ed858d00c2084c1378ecb0cca0a4c76282830a8e1b1420b91610e0509be395884a848701c43ff813311c20df437586f1000616c42c58ec50bea383c2f585f70b9a20243238cc11d5e2aec4f64071848622d41218003082e05440b0826f0b1a01c41958487163e113400f9035082e3b2c45291610b5a429a381c94706ef438c75184b321b90cae6a58c6684df1bc47c8407188ea01c2121c0030b62090c1ce83971122095413c837d08be060c20b91610ff60caa121c5b10006105c0a885870b160fbc76287730bea383c2f592910bee1e642e682d922c2090c55182790cae44cc1ca87030581090e765852b0cce090c28788a504de0dda450c5a311412c7e7a38ed893274584853457b8af635544c94b038c3a287a55dcb6d22fe301a510c8f31439276e3788d4b0b1926c60768efa8c131824751499d856e0a724bec769030525be07480d706cd242e75184af21b923461b392c0919735544798c56914b26b44cf8961134e262c6b689249143400c22e478b9aaa18743c588f308d630b22b4ceaf13da300c2b48c069117080c7fc426f82ee09ba43bc2d31299215625182b1014920de48b8dff12c120be67c80cf009a0e722a3c547060120ae5f68a8917e5207e04c80931d5e22823fdc2fb1f591e663898717003e4a7c5bd4787940230f45c08d8b16791e0632082c083bf077c5a1470386f60a62366c4b31f610b3e1678f328d872fd47ce8bf68c47269423489948c13438c25c90d88a5714ac08fc11f095e12e486d452ba1ae3a7425990d489b7298c2d7892489a300bc244441fa5d2188a1eecfdf19d2396a1ecc9ad134e36844cb43619c6e120a129ce89212e12cc849415b8df605340ad838f0f022aec07682d904a5000e11583d900050d566e88081061e42721a0c6f10ade3b1c1cd411f9d3e12ac7504003823e23440018107103d0cae30e89a6859f12f42598f2c8423448c85f40c3928e0d82001c11f17de1ccc001923b072a0e743fd86eb06f605844ed86cd018611d46a588370d05030e00183950dd6276c06182c10d860d541678d1d17de000c91d87fb023e0e740b0839506f61b3411880c305820d5410882cf0656199c37589db0d864a44378858d0b621bbc37286510cca182480f89d5086221bc43590b71e3a13bc866432b8446136c07742cf8422030c00182c106aa047c1ca86eb13b61b0c5f7839d02c24a44378858d0b4e48ec3fd837b0d9a0b6c37788d110fe1084939845d10aa0cac32b87e70a56143c4d882cf1d660f7445242438a1e2c7a108c003023e0e5437885f50b19077e5058b8b1b163112061c00324761ccc153843b04460cbc20f4003823e2fbc37d824303be1fec13b8269255e0d8c1188f930d9a02cc06182110cc6196c001858f07221c0c3cc400384864abc1b1827717de08c405980c3023e1bec46881df0ff613443638c850d6a198c81382690d9a0844225844d092a00bc11182db04f21aac210858b0bd63b6c2a088f51c1e03bc1858003068205945e68a210f0e12cc5dc899d212905960b28e7086830b3c638882b059e1e1c7418e911d363a4c73e88cb06811e1e2598b030c17062c7d844d1a55e09a432d882e8423047c5f781df0ff63e4c2c685b111ea090c0ef811f17de1fec7c9858d0cb616c4381821084df1e1c4f68b6d14b6301c16481c51f09084608f889107222fbc12181df0ff63e4c2c683630df609a49578277046202cc06185f50d9a115c4ea41df84861aac12a811f0e662fbc468923d09a20544948821108be16242c58c5504de18943e584871b4a0b6c6fa92af06c608c422581df0446065c20880c301de321428b85590d6a182c30e8bea8c17182c8a08e5710ee39847408e391d12242c72d460b928e21dc4b7426f8cf237e46464211823e0de446886fb0422163437186e90dda0a848d64211823e090c9578bef247a4a441b180c3190a17ac10886c10bea09a416d88d10c1616c484686b504de2f5475784c311162fd2485c1fb050d) (q (ReplayFast.packedGroup 6 0x3b2c1bd9131082e4584304407180e2348a113c31d04a62f0411b83550f2e1cec1678041044d0b3e1678e38872b156c28a89c51cb10e464bb88a312f50dee5b781c886c308241fb432b8c0608ca128cec5094d066e128819b12150a4e2d690bc84a3435474e84b521b103862268ec52319037e06f80e104a109f60ef8d9d0f0d09be2db913106ed07560ef87871b4209f20cdc4bb095a3a7a0a9c4831d96105c15785b72262436208fc11f0816100c5a4411f95d2100457c40dd97020b2453740719ede495c7328676804b01c400186fb01ba08943978417023e19e424a88dd0fe61bac00f80250cc60e5c226815f0b6e3f5a08fc07101ba054c13c8271044a25f48e782770006198c20b9161023e057c45688b3072e3f8c3268369037e1fec4b089ad07f624920a9c003082e01c437d80dd044a1cbc1ca91930de21bac37284fb092a2a8c331824f22c2047e2418ecb0b6e44c443540dd80e203740128d6f026600a400b88cd1a76089478280e101a6000c20b811f058e20bc0a9866102f212241b0819b0f160a14295881e83371a0c3ed83ff0bea1e620a9d161082e0caa06ec6fb0bf2198439580dd0ae61fcc0a987ff072e1a0c37284d90d1e17ac2e541538006047c2fc866101ba04cc038815302be0d842b9802f03aa061c018841703362384138878b04de120c0f785eb0ba63cf20cdc5f90cc21bec39580dd0fe601c42b9868309b20f9206ec071044a17e4330802f0006105c08f807103060dec3ff839d072e32f412a86f10dd636c450b817905421a0c14985030a161e0425387e701d6460c3fd80dd1fe2066c5d485bd133223cc4cd437b8006105c03885f90e56107c08f866106f604cc0af836108521bec1c887e708ae168c38285fa872301c42fc837b0006105c395841f023e1984470813302be0e541b0842902f21a0c158803105b6128c15083350722135434786e30dc21174282857a89ab198420f842902be1c143ae85f5094614ac2b4439180561354473437b80e217e4395841f02be00bc0c186610062047c00184170dca0e44347837b0f1618f43ba91830452234407685e50526078c0fa85f50afa1c0c22686a486f717e439586e50d1e01c437786f102be04cc01781830cc2000c08f84830c3222840fa81ef0bd6000c20b81e31e7a0dec352cb671f5a3fc408c8f2e8bf3047c2518003082e1b121b0c941143e2b9c234836087ff204c544880c87cb07bc2e8411f80e2047c1cb815f11c20e5432b88ef12fa000c20b865d056e0a8489885b71c62105c8b087991299047e37880710006195c32e8ecb044a047c012801701a6037c0708f05211e20bc8aa85b709120a742b18e3d04a31a94407411f8cba0df4001841700e2060c08f844b0c8218ec45691310b6e38c420b916116861d445a2411f86fa060c015865d0cae1bbc3728003082e01c41ff87ff073a0adc150891523be047c1288b65226216dc718887684a3000c37d86830fe617dc2fc8250823f000c03891610ffe0df40c1801d00563b2c37584170df6460c65e8fe307ca2d9408f87fb2262265c720899e87ff01c432e800302be105c2db83fe902f03b4708480f812e105c47e884f111e240c8b08b849017344468a478b84e23f821b0c941018a16ac1b047818de2203a30cc941102e031223fc63b0cc90dee04c845300490d86709894086bf036406d86a684a30d841284261864e0d9a128c99d1d9505560aa84b1097a3ad20aacebd096a43fa038c07104a2098444d827108fe19fc30c88e106f61b9437586f11fba0552130c07104a209c413085b504dd0a4e50f894115ce38bc50e426180e20944138924f0df623843758261092a202444d8f4b1bc6342c001878722c21ffc09984171d960a4c0ef90ab114a0d463448c36852745846c4426184a201c41af825100e209c49278003082e120c7659161055e1994470837b0dca1bac37887ff04e2226c0c486fb070a18a4149826120390a4e14987810a8d0a4e0d5829284c30b7c1a892f305ba3c7c8358041047209843c7873b23e61d3447b8885208e0a9474e47818e1a192c3c0852a8c334bd418142af906e212c615425184a2198c32f878a84a301c4001889b055e18643308279168e45841ca8de306d223f44478251109d186603888b50006202c44885b504de095430c8f2b12ce2f945f38b5d14921aa45f44967943e128c20b90d3147a26fc5bf90ed0b5229cc87346199442355430e8619105611a42ff8c2c9123000c4bc480b8cba1e2e001807122c2202c45a91611d961e2c12a8d55108630d23c5c39d072a04cc1b488a504f90abe00182af0cc245842c0c65714661c92157c071116a1604448878b1326000c157896693271cac37d86830fe50abe0018a1f0e4a264c31c89bf055e3e9c5b449ab9702314c5de91571899264e59b8a891675224632e878b8006160450f880a8b0301c445a8003112216044bc826f04aa1e2a4bcca3322c21c922c0c071116a000c32e91611d9620dc723839d072a04cc1b4858104f9224603888b50006169c2da8ecb106e367444848b58b6622d24a0cafb0802100c57548b582b222d2452c4690b01226e13b8d188afb128c437857d204641bc1728f228ba71bbc37886670ba61292448d1051869202e5c08b3d18a20dcc405486ba1b221ac836487991e633dc62b486b93f620dc502884b88ca) (ReplayFast.packedGroup 6 0x291206fc31d216502ee6078c3d098e314204dcec920090096071802500061bec05d809b06f21c0414a8ebb051a05f41d481cd083605ec07683331c4d02ee071802501360de43808214804b02ec1f0802501360de437f87ed1d4e0f2c0a681de804b026c06f810301c2052405d86ff0732198c1bc849d07c2198401280030df6233c1df83bb04d206741d4885507921d7462a891102e5038604d80df0206038405d410381761bfc1bc83e102a2056451a82a10795038637f83e10292056a06fc0bb0c86026a05dc02501c2000c04d849d1dd24a6412a80bb0cf23a9c0a692990fda0de41e38c8905421b7c51a40bb946602ec5c68a7b18a64c0462d40bb817628cc081815311e6037a0a9c153080208ec54482c918ad040e5c08a6f05d23142070c0e102da026c24e802503aa09e413b867902aa040c1ca40e182da009437d80e10e261252070c27d02b2075413b809b093a05b401286790006156c08180e10a2905b600181d504aa09e446589aa82a72e1c4798b80817743d45de40258176038c01283790fda3a9c94c814d02a605b2121c29f0486033a0b6c0bb01c6009424e8ee90fda3a9494c8255239e05b2109c0d3019d05b62419131063a16dc839887901b9054e37f81de82930a8494c40e98d42137c7f580eb02da173205dc0e3004a02ec37f866102a61c4c1bc86fb04e209bc0ea827707ae0f0205dc15301c6009424e800301d20e6405d82131dd20c7413e814903aa095413491cf059649cc15082ce85f7125c61d42cf8aea0ea45a842cb8b8a21e4167421382b209f2074c0e9226216dc1658483063a09f40998b6f094a43ac2c18c31092e2f7a074c1530006038c012827d02a20754150856d042603a40b68fcd15ca1732167cc0f140229bc62680dd17d6027424b8f028597038c774802482b700941bc89e5077d054e0ad80e3004a054c1eb82cf0795056e071802502a61bfc13e837902a2056451a82a103a9054e0ea827904aa0bec0ad815308ce30547758c1882a7054c165431d855e1b4a17dc87902b50b3e37f837913ca415a165cf9517c509f60718271a2ee009206ec0dd18a109be76f89111db1094e01d83aa849f02f47a442438fa20eea0aac36502a9040e059810302a9089e19a823e8427084c7e683b9042e2cfc36042139b6a41642e641df854228d20ead2990135066e228861082c317fc319415f8d163e2a071c3c7013502b62ad8e248137000c04d802507c2458204dc427013600941f08003160e2d5c1b980ad01c628a2056c003004a0f84056415b98a2303c6268fa7187905563b884c082a72fd43488bf08137026c01283e11121026e32b809a81c70b0c1fa40dfa096315a056cbc7160e290c6ca8b56813700941f08665004a0afc04d40ab8d12306204dc0ad01be026c37d827101c60e6c37286eb0de220a424180251706000c1f0916106fa1bbc6b782bb0556054c05582131b1219420a9c8290a8e32f42f580ed0cee31d2071c0df04e202b404d802502be3fa424140df815a026c01283df07c2000c37d82bb056a0aac06f8d6f07361bac0718e371f86447a071c6e50dd61bc476584170df6120c127916101c6054c89640e386fa1bc46b780e3042609ba071cd6f00ae32f410e822925fa03bc19a863b04dd037e37d838f02be0724227844d095218d42db9131082e18f48b082fb236629e2056c09b00060094056827105be1a8c31483e1070a0aec155842d082e3b2c8b082af1d3a40748239087116e08dc1878490815b026c06f8d6f00061a8c01283df07c21bec15d82b505560e6c20b8ecb22c21bc437586e5049e05542a183d901c602b466885f50c52066c810908b209241b431d845305f61d92056cd6f015a20c407680eb164e21aa0aac6fb07361bc437586e5049e458476584171ade14ac31d833502aa20c4668849f11cd055676586830596055206fc09b004a000c1f086a307be0aac0b085430d86105c06f91610eda16dc214839302b6066a0b0c393082e3b2c06f916108521db4295815b8c7e056a056c05f015a1fe20aac41722c20abc30490d7097a3a720a9c5050d05038e26d85af186e44445d6409b804a0f7c00182b50556026c0a9815501c6477c65c86b681c7038c1cd86e50dde194476287ce81c3038472c81010a21055601283e107be16dc04d41538136009415a800307c20f7c1c785b70b160fbc20b8ecb22c210a40b0852b0a86054c0aa8f9d20e9058631b863f2431055612189ae82a73ef472984af1f7d026e01282ab056a0aec00183e107be026c433815522c2054a0aac62907361bc41b4837d02aa0d1c3b9888082ab3b2c8b0841702aa066c0ea866724e5055622f827d1a16122402b91312092422c810891b1e41026e01282b505760f7c1f08003071e094c20b8ecb02aa458404d80310f960e7204dc003082e00941f083df056a0aac1c782bb04a605548b08429163e077c43f81831d96058431486fb070a2bdc0cd85891bae0c7431a82270c96026c40e8a3f05b9026e16d82fb013611220aacecb082e058443f86fb22c210a41bd869f059e00c40aa86970682066a0aac429073a162431a86f30c7e05541bb439d83363b148aa437b812e0d1c06f42278506055411343418a0a44b218ec9ad135e31c47d4415582aa16b44d68689135d0b3e1a080611d8d094e20b8ecb22c20dec0cd8b6f0d2e))) (q (ReplayFast.packedGroup 6 0x3d9c0ec823b038a0852038c3cd051610c405d870106f20a54209823101ba18a416080df071e09cc16f841101de145c1158733084216dc2f585f525c6336c17f884700e247443e382471d760d941c083911cae08d483390610b3a3e8211ac235233a40ca123c197065228dc68740df879a08ac209824705024a0400c80590302383c3c885910b6e44c469781d881770a2c209841101ba0f34118843101de02ec33282691b62454c06780510032106c0c087910b2216dc89880de84d30a2c2098411046203bc06e83cd086202ec332855904560b04134827d0cf6299c13991eb0a7e34ac05a427d88620f341608413082208c4332822b048e317c077855919220ef43f3833313aa09f48989009083d09f62c982790f061e42134c6650ab208ac39985b70bd64b8c642859f19421ad4038833304d21e4413e859084d31da419440bb855a0374332837d0516104c20884310462037411582690cca1a54077855919220ef41c385e123a20ea405d426985160ecc1d68431046208ac20980dd079a16dc2f585f525c6178c33286ab092a328405c80712356211c8e8826885170f34111828b0e020a5449c915903010a2e06e828706c61992143c73323f509a61e6842105220a840778517050e0a2c134900b21063c241728d3685170edc1ef42699cae0d941344287a0ce364c69b4269a4c60a1c77b41d9879a41042088421073e10c4840830f051634143d781d91b624ba48ee41d9a08242041878e97058203e41a282df18be1f24804416d82ce35047b340dd879a1bfc8ba865d0cc60de42d3822b0952128c06e8413239205b41ab83e1046217ac2fa81d91b620adc18041d989061bfc37a83df07fa198c2518167067a0f0416081d904aa17341e385c5072a345c13443c793aa20ac6aa852a867b128c1cf83ad049a178c05a89d5003200d44378e0f1f763a6c7b590851ff603e43c9416d8dfe1bd432e80dd08260f7c1e683792392198c251822b0952059c8ba816d1b620af415683c103b21f1c1e38f591ed617ac2fa8433227a19341b28683003a139c2528f65067a0b3409643c7920a14b458042cd9eca3d7c2558f6082db0b3437f86f50cba037420983df0cc60f34115837922ea17d421983c702da1a0c3e4924b1dc10b3637f86f50cba037420983df04560eb42f1816d88261044331865d09460f34254816722ea1bd411885eb0bea10cc07785410d0613fc4ea886f07ca3eec74d818b1ed503761e680dd055a088c1e540dd879a1bfc85786630cba08ac25491750dea05b41e6837905b6128c0b38421073e0a841538331044617ac2fa844f059a076406e87fd02fe24143a9852d11e624fc8ca8e9b1ff6097407d87928a5b05fc345875287cb0f342548663121a24b44bd897702820f92295cbd70ffa34d45f04515819e0fac76940dd9eba3d5c7a283f1260502ee5008b81187a02ec06e81c51fd9144e47c830889b31bb464a88a8860b0c14737426784ce0c0226ac67f04ea300495b8ce4859b1ba421982cc88ab1f9c2e284a508aa172a260c5c50b46445c28644a98dfe1122248c6610cae19f423d83d91f96129404d8a3309460b6c2548bf714f631645c68c5b092e1242254c67d04623db46ad8514893f018470b88df25491276172905a89230b2483c41738abe05ca228cdd70a21113e10483de88931cac3fa44458d1221d20e3cd9d038e19ba20fc9b3141e21b4523441b8aae17b428740bd800202f41738f5482db05b41e543ff881a14b21fdc9b9027224921fbc1c5242d0fd653589b91b5628e21f2d1750b62169c32e802522f60f9477f8a61148e0b2c52f43e58b7e2b1c56190f314250f86857815310410f7e00a916b03010f6620690a2879745747e643c98b6245d21e3c8e305810f0637f86f5077f1bb437891ac82bb0184678847d02ba164a1a4c6670692144a130c35f04c10b3e309829b08d60b3a137c72f0ab209bc36543bd8cf2155c07785ed1cb10eee6ec858c8757367430e88d90b7e096c53843a987560ea41d588f30776296c2338a5087570eac46c8a748777096c30a8abd1b1e2ad21d5ce1f11b22b721d4cbf108ce30521cec2951d750e6e02c82808733341c2df439582fe2a243a94297852e28d21c7d1c9071d0e4659c8266871f0a54380893922b24c3a1bec2a1256e2b7a1bdc017005612248e64379805a0dfc1478a3486ef464497c437380a21222053c0a7019d09a67af8f591eae3d947b18f6b068e1ab4134436586ca222c7c3436583f607fc7dc434781fa03e474a43419b36132470c411ba3be074c68e811a814f042c05341df83be380219ac0590f82058a199c7cb24950ba60e28444859f119c5ec42cb8bfe3dd2152c987131e11944bd429f9f920e42146c873155909f620684a509c6150213cc58f1da2163451b816280c315bc0304277839a03ac20b8295237229dc1529201043d076642981d884e314dc715426f81b63b8a035c05300d500f6022803c84d311043ea424d8542349211dc1e3121108560f183bc83bf12bc6f840718ada0544038815a83ab275440f417d8d1230420bdc0ed049905ce3768c790b2105b610483b882b7054464e4159917e38220aacc951e0d054e1ab80a4821304241844151881a3b7a0a6cd2f23b90526953888482072b9c24b8a1c813f027c0de40e3985e125c5ee4077846e0a2403b40e1892e) (q (ReplayFast.packedGroup 6 0x39c20e8d1d70771004601b816920723bf407b818901b208240cb81850302083c7a8802d1fce0794008903b00d2093c7388191208217ac82181ff07ba0ed481b866d03a10f768ac84310f69093e0c480d907d500460cb8f511dfa06241078fe703ca08240c0811302d240e43f186672086004481e403782d240e40c480d907d639c401b8101a08222c40c881971ea100de0b490390582189402e8e7107ba009477e81891ac2358c4e48f5103163e64127903b0a3600dc27384eb0202121a01bc03711ad093e2258387049e104a1eec543031203646b08d6307d639c40b282c1097a112c49490410b0a162c7a8818b1f320e1c20941699dfa03dc0c480d909de05a425584b9207639c415b80cf057a400400e903305ce20142a5875f208a488c189933082d33bf4277804308be150c1ff83dd07ca103c04c903d0a1e110423780250aee009c00b818910ae05a409f8f50881f39c4277804307ea235a1f2c3ff1ce23bf439f83e487bb0ffc73890331dfa103c277875b0fae1d9c40284e105be0b8c80083dd2089104e8a684a487ff3bf41ff801d009e104c800441f86523e62209c4ef01ee0af481988050ec21d0427090450a9640ec28d854c87ff062406c80ce87eb147c28e90451bba410a1f8c4ef0fb10c5e012816683a340c418b81d087cb1d5456c41d18bae0fc404681d12416177a1c3c12906510406226903c81b30ffc0838e710826410406b8387083e034c06d810101b225d481981071ce20f941fa8d44885b146481e4387831222c40c88386883f139c080810f207e13ac81e84ef24ae40e2209c5eb02010fd616f82e705c6400462f90308203410c0808efd020e104c1fa903c8827041c7388037021e40fc28e83e511ae043c81f80db09ce13bc7d5903884a739c41299000881f1d1c56c43ff82023bf21face71006e043c81f851d257e0f961f280db07ea1f3c81c43f5821e40fc25c81071ce10f96087810702c90f867f3885b1f310f7e6a2880505be0b8c80083dd958a40c20cec19d0f050e1e3c18f50838f18040e3434185b203b48e241538cba198c85784a302a50c9e0fb82c31b5d046e1a0832702350d062168a9710f50a1e0178a37193a137213bc7c312ee278409c8aaa847f3b143b9887d047e04c213ac4010e5103c63038632804719fc37486df0dce1bac38986570cbe09d425183870046007c0788309057a0aec10f40238dd61b7c0a980a5039a105c13b82bb2555008611280b1004a0084018802f003a11dc4fa8a0915e617d422c8db91979008601280b10cfe1bdc0108555225a47c48e2402184ea008401680b10cfe144414380230a6a14e4779847b0dee10b4848840f1ce617dc89882bb054e001a010c0b10cfe144451282870046135c779847b22960d0401081f6804708a410e867f0dee2ddc3f985f1151a09b401143cb9a3e46121e3c79b04aa10943e98337058649421e0d25d066e35a21d4c3c10752467a1e0c3a9084e2f0a1dfc6f91a250ede519872287631c4c00443a984562e1c0128add06da281c1c581390751091695b923d078a48ec12291c91db90ea611789a887232d54338438f89f244741d887cb090628dc42c885c870f1bdc31387170de5091e1238bfc86fb162c2644365873e06240bb870f03060e841b24183838a445c25285a3005e060c1ee43658e1e3f52127c585091102f605e824e868b006c9454319811e0c6219ed01b210a0b9c78e43018e56480a13fcbf706022e64117833d13ce0c045cc8003156609fc58a8d7f13010c061808426867b0c04115842717310c063308be904fe2c542018b9900062acc1808e7f149d0c0613f8b1508060ff48578b9884ff09fc4a78bdc84ff009455983d7109a2602109c017042509b613f826d00650a8608a8838852301a4048852124d10a2e1878f72850f024c04c851084fb3a4c74c85bd1cbd09ee20b801e84e709ac87e855084d71464274876a84d312ac2a7426583222212123ce630f5908ee20b801f098610a40818668846b006426842159d8a07720ecc18b1fa9071625384a501b64d620b6c2d30412060400c802f0256163c244415b8dfe1a620a8c3ff0949053672f8ff509663fca074cf131c6612cc78b40df9a363d62038c30f0299017e5788e9880130f340388661001216dc898822b02d900261e680710dee017c05d800904621452004c3cd00e2017c33084d50dee02ec32b865f0456124405c80e904d609ec15886250012103416d80de81d30f3432b865f045602e433082c101d240440a840e98dee02ec2c886210871017e15680710cc20714115807101d2017a0a8c151094628cc834901b1e3a0b941fa40e9881a0f3426a86950cc20a5432f82a7092202e40ad858901bf128c07480de82b7056c25180de80bf01c402f8661038b44c42db8295079a197c453405f84560f3403884d5051e0a9c14383ad07661bdc15082650172017c30f84811da9017e02f8008829b0a247b940df94662c041fa40dda572249205dc6e3077d01c605d82950516104c06e83cd084208ac118843100e236c49749153019e0fac00c81811c1e1e442c885b722620532038c28b0826104411880ef086208ac1e680bb0e020de414a862901ba108416080df05be01c40e28ebb0f221b5c2c782d322623a5c8408b2b208107162098733079a083c0cb8181025639a42c791311fee) (ReplayFast.packedGroup 6 0x12dc81d904104d605142bb80aa801f40fc81c87dd0eb61d3c008885f1ce2010c7a8803f04a64104007857704d6050c15c80ab20750ae63ee875b0f72497c3ab84ef011601a421f82c508e21c5412c88f284d7010c7a88115022e0f82007c7dd0eb61d3c07b803f07e2003c0a242538fba1d6c3a780f70af21efc00783f081ff010c7a881e5022e1d2c3a680c124aa03fc0e741b38bea410207fc0431ea2079406c81ff03fa410c81b853711b6227407f41998cb6168a065c5b9223902ae065844b015601442448657222d02ae81f80cb0896199c81e81991ce203ec0218f5100720044055913f0f421f5a055c0cb207e112c333903d033200542a59045222e455407680d90d561ab481981b304a6120c32a80aa84a70d2434083670cba2c120d9c44b00ae3e020ccc4e709d6121402b8efc802b112c8aa853b2086145c0758667207a445c81f8e7101f6010c7a88039002203646b08d63208212f403d87550b2e1d047cc863f0c6e153400a84e709d608945bc8efc824b007489e40cb819640e481f82d91ce206e42db865d03890406908919104d5032e81c903f019604941129039207e410425b80431ea215e4333903d09d204045e54125a07240fc82084b700863d442bc801112ed048e81c903f01970b64738404384a6032c8208043207e01ae2cb83e4808701ac7388043033240ec09190391ac2358c1a7851f0c924112035c0430196048c092858d0571010e09190390196010c06c8d611ac60bd482185f1041a17bc81f832105f239c40d9834f1dfa147c7b68645208a202417f82d5261a0eec03542f9809a06ac012816285eb032c1ff42738b323e62091c12304e50ae602181ab062d09ce81d8199819609ca091c05b0196410406c844b024639c40678199049f0bd47cc412382461f7c81f412382463bf422581b309d6452481e41b38022032c82084bd15c21d543a0874d24aa03cc2a6851f0a32411481e809907be0fd481941238196410402180110f4e40fc8a98e7101f612f41bb80430f4e40fc06c86450196410407d84bd0571032e1928123019640e402d858b08961e748ff867d0691032e127832501b206cc738834f0a32032a091c0d9008635846b18f6d0c8a1a040918b5b207d048e06c80430c8a3db419285430246162c4e341238a86036402186451eda0c944e38043064a048c17c432581b206cc738903b0bea40fc0b2851b01f60d3c81c858b0812139c2a683250fad10261a7903901f6010c00880d916f247fc77e844d15c240f43aa84eb26a90d3e0218011064248448c8876a8087010c1a742b989ce1404216854c81ff40c407f90328087010c0f181ef043a08ac7f38253057217bc2fa904307ff165c82042b99ce203cc031808b207e0ffc15c851b0a32032c81d43ffa07e39c407980110eae1d2c6768ae1207a199c0b242b983f600443bc80c10e921c4466b830b08120e7c20a90368087010c81c80d9044a0faa021c04301e639c40268119844a072a021c0d9008641040d981e3002239c442f824e8087094c2cc85972076410c0f7853b0086078c7f381fb02320ffc27380a10eae03040e785b905710ffe7f3822b0086078c00883ff01421d6c3ab8bc501821c4466b82251a7e25921ffc4ed01950f962f7904287bb2b840798898869f07d477e43259ce200443d1432181b2139c27786451df90c362ca904285fb187c8ad4123824a048c2258d611ac6104a17cc02525750bd62cb87e120850b6600892110eaa1d0413580ca84e741042cc8253832e3e62080c8bb0a1d032e333903c8023032c73881010022093e2fa903e82d3009400481848197004481f85f52082004481f818901b24c240678f51003206349878f98816f2354067403782ce058c092858c802302dc008818901b235846b1824f04e639c416c818901b202dc127823302d202fc06587330842358c6b0801104e600dc81d82df224e0bfc17e903324f6094a127c037049e40ea0b4c0b70022062406c8d611ac6088c1398e7102d20b669488f011ea200640c581811f3105a66b18d6101b2062400880b7044609cc73880fb0e66108401b903b0a3601a417f912720020be417e816884e71c341a7926e849f08247cc820d243905a68199263206102de00881f51ea205a47388191208203ec0f88fe7006e40ec28d806901b235846b185eb0bee410c38f81ff049e40e402b87950a162ecc05b825320660be43a3830d2061093e00881f11fce07d47a881691ce2064482085eb208607fc0c58f99041200e401b854302ca045c046903b087e03ec28d807d2466235c6658755061613a4315874111f240f42a985390d1a41120b4c7b1002100de00881891b6200442a18e71006e05a47a8866725220b4432341699ce200dc81c818903163e64104820f1fce199c438903d0a76410c2de8272806f00440c480d91ac2358c01b8f51031606447cc904104120e1c0c280bb229a445a01bc1890c8e07d4285912701d61f3a008c169207200dc07587cf00223e6401b820d243d00de00881692072062406c824f02d240e401b801103a23e640328efd01ee062406c8d611ac60fac738818b1ea20c9481b83dd046601b40f185eb0bee3f9c38f904302321474469903106420bd416c43dd81b206240b4903900223e641f58e7103163d442c5822b062d0c9619283b588621072127c8b107d6))))) (q (q (q (ReplayFast.packedGroup 6 0x31d4261866e817724f406085b1017624d432e8937017e1b8c3f8858c817f24f405f80c10b621cac32e8da7124e24dc49d917120ee24aa05dc0c1127a02fc05d893a818324f449680c1126a210c49840c1926224b42d480bf1276195449b868b092e033422a80c10e1e128c88140cda2f224ca060c92d08aa24dc24b80bf12761a2c25190c0817f198c49e40bb8e5616c405d8655126d02ee05d92a50ada2d2c6f740bb8d5637bc2ea8b4b17a615b473440b784ee125c3a940b592621e244a140ab838617bc36540a18d2216fa04cc0e9029a0794400408d9c76063c778407f931649d448b407b9472100452140798d12071a035cd411e21015e09d81391501015637b8ee680a7014c09081f302c5011e24b89e8808702c41938806802b00c400e82808023486c74d400f8c0e1a4441a400d80ae40fc007800d07c9003e02b903f002a40e40078e71097606ca006c0431ea2003c7388039002201fc006903d0a46011c00a903908821d2c3a285d70999011e02b903f00f6011c8aa801d002a40e4006903d01b235846b184e709da015477e4057801a40f400a9039001e39c40088100808f005481c800f1ce201ec006903d002214bc080903e802b003c03d87df002a01ec22591550a96445c6b08d63008e0e1c0d183a101764532023c07b0a76410c0078e710fbe40fc07d90450a2e010c7a88039001a40f404880111f32080c023903306264bc2023c07b0a76410c7cc8203001e39c407d904501d603b4031800d207a02440218f510022011c3a587470ef20c7c1509037073e0ed2023c00f1ce203ec0218f510072004403c400f801e410403d80470896036402880cf033e093a023c0431ea240e4023800d207a1104035903f09d2003c8208579096e11bc3dd80cd002202344bb8bcb033e143c7cc811500ae1efa046c00f0086164a007c06b001a010c7a8801101b206e43268db11dfa3abc2878025001e24bc0f181e502823f9c4c28207025e1452035c5f500f614bc0358f990412067c438406b80d6410203dd03b014241042ca904301320234104800d207a14846b08d630bde40fc258807b1ce2067c0c280bb015501ee006903d00863d44008803901f6040403d90390eaa1d042a684e709d60a0c77e40ab8086163c1048f5101b208cc0c29175247a3502050c099011a082402180d91ac60ca40d18027025604a40b4823e81330234006903d00863d4400881e3013239c401c80ab017e02847f385eb0bea410c81f816503fe16f407d905c815741040468209008635846b18225030a02ec0ad858f2261026605b808d9f3240ec2ce90430b3217ac820405783c623a202ac52f05ee14241428cac8097196c3f3400d80aa17d481f82530022003481c804b1ce248443aa87410e96478c3a380fb00c6015c77e8055058a02d47cc83290142082400c8fe7011a02640ff80aa8133146c006903901320364934830b01de14e482283190d1a0c4c81882692066139c17940b5816a015205fc0431ea2044c08a841e8097015c77e805501b2012c89d40578086015402b8f50801b01540218f51001a3bf402bc6672076015c00781e51fce02847cc80b58b3a02ae2f590428143049c19440578bea0152006c05701b21404696844d00aa358c242873501aa00342f9903e801b03642808d2d00ae02d422684850e6a184c2bb80431ea20284738803903c6199c81d82df0132004425980fb00f61d348de873b028a044c006826d04c64002050c64d00ab03cc0218f5101563bf48208011017e139c27e8501207e40e402a8e7124221d3439e922b024640ea02ac0bf01563bf402a80b1208202646b180a1207616647cc8217033e05a48a140a1817e02ac77e80550162140427e850301423f9c2299039208240fc25b84e7011a03646b08d63041a449c0cf8f9900ca07ec15e854b206604b48224055808602ac77e80bf0a02164c81c80d91ea202847f3811709ce13f481f80550166078c00890410f7e1ddc39f922b04a501560218f51208215e402384b70022012c02a8e71200248443a6873d237a11cc0a3825b148d02fe05f801d1fd502fe92b90390b8e14dc0218f5101423f9c08b80ab1dfa410400880d91ac2358c05a81e30f7e1dbc0608cc10f3e49142dc81cf017e07ec0fe8ccd1f3240dc73883af0695028682080a1208603dc7cc85990b9240ea07bc0ab1dfa028482181f1086d03ce05090428157410404c80431ea2004407b8e7101e6199c81d84b515c202ac7f381e50d7e03fc00780cb207102ae26180ab208617bc26180ab20864104333903b001e078c21b827281ef199c81d904104e602de06c8209033e02da055d03d014341042ca8252807f03cc7c4400f8286199c00780ab2082050c81d803f09ce495c186403fa07e40ec28d80ab2082050c13580f700863d4401f80a126aa1d82135c4b104a7199c81d414381564104007903f01ee010c7a8803f002240f427580a10ec21d040a18e7104a612c481d913f057a0c8c81986ad2089094e0218f51007e40fc81e84eb01ee02843b087410a3215320a1c4bd07b902ae81f80f700863d4401f8011015639c40a1903d19aa33b20a1c0ab1ce2003c0218f51007e0044333903b02ca0f7427385eb208616747cc81a30652083c09585cd1edd02ae326800fa07e010c7a8803f002240e442f87dd1ce21d6c3a7800f0956) (q (ReplayFast.packedGroup 6 0x2541158972813702544b9822b12c2026c012813d0175026e48b80e9012a25cc3998025017604cc6a0809b134e05146af89250d021b6c66d8df909a6267c08482e8827735544d641139abe0512074c255004a064c05d40bfa5b6186a05ec65b0751010e0998042814b123405f8996812b46dc4b04091935a262c4cf8c710491023e55e89cb013a286a045c08b11f60254045c0a50122022c0478713102a03a465780bd198503a61fc8814814b009405240bd9b8a044a052c67302f1026609d80ba812b2e24475865f107e2402041c1671a82070202fc22b02d20624331865b0106029405e80e9043e197c0b685f50bd600240a88ca1012a024c43188dd1046017c04c87e482db06240b6859282d306243318083014a05a489881890b6e3d9a0b4c66313ed03a637c8cdd0456350205ec1890cc6020c052822b017a1be46a08cdc817b08ac331865f11ea4b940c48083014a087c32d83630e6210843558231044605a416980bd0bea17ac1a38ca1062a37ac28e819b02a227541f680e90116070c185834d2446270c3668e5083870d8c1de87cb06664b020cdcd411a2e200424191210a7a085a0b4c21f02d102f67ac8fa503163a0a052c21f0cb6197c0528ebf04560d8c398834502ce22248e4859f03fe0e6a052c21f06c61cc405e80a506621c7a0acc009002e2a3a05ec6f90179029610f865f014a10cc33d839b00520022052c20b043e0dd41b182c1075a0ecc10f865b0cbe10cc3638679014a02f61158166814b0a3c10f80a5017a162400485e303a902f6379819b0b190296147821f0b16161c3798e5503ca3abc4ea8bd4810706246d8810707d6423415b81891b6222ac08380cf00360b6c1f591530cc6197c04188f506c608ac05280bd1436296c53783fb08ce3d7a05ecd93017a04e48d340a5941626e473d89d8810736c410983630396014404180ed01d6106c05286bb0a72084c1d88db100a23abc11581c2814b3afc1098363014a0022041c2b71b6222ac1b181cb00360b6c0418213055a05641138411162d089e11383b882b3196c0e58019055a46e40ac42178cf24ad20ffc67b06ba0c120fdd2c70611079622b824b074e1842084cdb10212033a0e1c1c313d9070666e8cdf0e3d01361fd8a1a806f164c026803683672abc4268bd883271e6c0a2402787ce009a02bc90700ae273409f89ba804f198c0134183a202168c88440278326009a073c18902ee060a013c025045e039c01381e507c645d454580bb02ee09fc0c1c4970b5a060c7ea83ef1eed039e11780e70e5a1a3c371858d0326198c33080e7070a07940d9822b02ce3d7c13f85ad0c4506ce1c281e51d9d039e33180e70326009c1f18661222e03cc24b8293045e2692073c19303ca45d4073866303663bfc51341b3804e17fc309845f0366095430d41b38e5a1a3c36f882106ae1cb434786e307c645d424187cb1112454c2c741938326009c345883c8327009c34591bb0e5a10ea0a3c147146d058e1af8fc6825f211439240e783ca35f2013c1fb070a1cb434786df0dc608ac10b822f004e336c02a8278804f1cb434786e3042e163411581fb070a07941f191750cc2445c13c81b3004e04bc59b89ff1342039c079412f9dfe288c4db812f1496039e0bb89470325009e10b872d0d1e1b8c11581fb070a198413c81b30446285c948858d00b6058c0169281004e117c0ff83e30aaa070416d823f14da039c4d0423f870a0eaa10bc66103f607941f19175042e35f4592421783f60794396868f07c645d411f822b042e274c816822f1225085e2468eff109a085c19c822f124108fe0fd81e507c645d47be4217845e26220fdc02503f507fe8ba822f1f1d07ee1f1866115a607ec561872d0d1e1b8c2c6845f045608bc13c8339075507ee01291750e5a0f8c34786e303ca08ac1178a870aee02ec0b3817710c216ac7a185d50bae32942e68aca83cb08bc0f281fb0e5a1a3c3728133072e0f8c115875283f704cc396868f0dc6163c11586610cc61b941cb83e3045e14b413b82fb0ff907ce11780ba83cb1cb434786e3039f04cc2c741c7950a05044e841c393162af46038d7316d906ce8a9810709a6033a0b2cad11aca267a0a9c02515c5053609f88e4829700945614147805a009c0a5823480b311ec04d8e1700b200da0a2c147028a25620a3c147004a02ec0918961029a096c77f861d0266117c23489550b62164a0a6c9610cc6050c4af41478246254c4ae8f4f12b2197c222895e828b19844b040f18d0e03c201bc0370b25050e0978681028605140a988c6828b19741fe81230596109c4b64143825e42bc091865d0596256c8db896c825f048c33189230cba0b2c490412d8cc609fa094c66101e5049e212879b066e09549208302824725fc4c181230e5a0f9c3318fb304fd048e4b1812304fe1a24392840112a1048e33189828243016c206816305fa3cfa089c713079502b633c80ac82033bd42cd40ff9dea127a027c04f048503de11b8354815b1cbc05640e5827e3bba01dc03b01ca0a2a079c0f31726000c5568b5d06da0e2c0798b9300062ab407b8b0f17d603fc5eb813f07ae25ea07fcbeb01ee2c3c07983c9172503de07b80f31726000c55689e31afe08bc4bd40f781e608ac5c940f3a36e2d7206cc3cd177d02fe39185d5017d03367b2870f1efd03063d989bc817f) (ReplayFast.packedGroup 6 0x3ce015852f007603cc63581119aa212ec3e78d4281e7025c37b803b0c8218ec29786290df203cc0888563090604140978161801631dc25d8d9e822300ec04b862900161bdc37c811118ee36cc6ae84bb1ba2367c8f98507089607243a58cb104ca3362088c4e7012e1c740888348825f04bc25d8c6f12363172097cd67123632ea088c03b25b227cc0888d67097631ba088c629046e4b443cb91f31c461d2c07d8c831936322c2208525099e1bd437c85a906a103ee37a86f909764aa46fb85af06a230d2079c00b012e18ec3208629192636b46ef8e211aea03e46e8891b1a0a332496c8e0d0a4a070c2f78e1c81673e6c1d440978dee1fda015c2b5012e36ec63d86f9125200ec6df84b50055025e63d803b097600ae2fa8dca805312bc01d40178dee1bd423f400b82c20aec01d8097097600a438e802b069227cc333800b002e143429783590442020a005c0290e3a199c015834913e6002c286409780521c74015834913e60aec6dd402b8dee1be424182bb1b7600ec01488af057612e46e34029857636fc15d803b0966371c01d84af057600a400b86c925d6074c93b84e700560524049cdbb0a0e32d2041c6f5241100ae0c4808280530ac416f80290017002c34b801d02221bd437c871d057622bc1a480b300560624898920680571bd4131400b802e1b2497581d30446002a014c0290576371a014c2bd0052062401d86f70dea0aec15380fb01e61992014c6f50df244c42db812e802f1bdc37c86fb0052025c00b802b012612240cd8281036608fc0f28cba847f1be437b871d06f61bd418e41e59a860b946c341b383361be437b803b108221246d0883a83371c741588306832b373c2ce8cfe82c30aec15e8c7a825f0aec6e54083843a020a096cb8d0d122e2a041c7190dea1be438e86fb010503ee3148c7b001a34f407d84b325ee36fc3a5863b23e637446e941238d22048a094cc490d12312a091c68b189d03ce15d86f70df21c7463d86c91b8e00ec25c84b31b7636fc24185c513e61442078cdc7096636fa037d1611b6d00ee01282690076009c2da81230b6201bc32e81b2807709b40378b9501e201bc01d8b5f080203cc0938a4a81e709a40948d5f01e301bc1368aae80df01bc078862904d2198c857886f237503c6314827704fe21bc07982c316a603c2079c06f0c5221bc13f803b04d2198407988f31cda1ac2078cb9722ae2d82045c3d51ba901be13980f301e220cc045826910ca198c13f806f0d161ac4544833b0686090c20391b1033503c60798f830116009450782690cc6057c13f408b84d2022c39683e70cc648fc13f40e58d161c943578723040a0584358831b03c9022e51d827301e60094428406f8bfe1a2c31885271bdd00ee134812d004a01bc097803b15361a044088a0e80df00ec554808b0cfe16fc03780f281171aac921826880770a0c01d812f011609a4096803b102209a432e8a4b22ae28aa045d051147501be34484228077039411f803b04d20f5432e84a917da20645ed403b84d21c5c175827f0d1208fc07283d702461bfc1cf86810c2604bc38d83d50cba1a3c25484a30b4e120c85b806f08da118c16788f301e209648b4869306761ac4045803b032908fe134871705d609fc340812f171e19745e7915716b10396134871705d609fc340812f01ca2c245e88fef171d0396134871705d609fc13582850b4e16c42da8123025e09a40728fef047e01bc8b1428584d609a438b82eb050a180413486170516117c1f487ee851709fc300812f0c2e01bc2359138850b048c097828501ca0a2c432806e851704bc1348865029a08fa072c0e516150a16134871705d609fc309826b0d020e1437a877f050a2c346518ea9112e016c2ea8ead1bde1bf4588428586d6048c0978ae722e509ae0978b1310ca2e5a097c26904d604bc33f868101e6200c134802711b23c942d88bda825f09ac00185bf04e603cc097826b162639fc526428384e603ca136c65d04d109ae136826a84ef198c13442738cc209a2136c71b04d20f9c7d9412f84d209ac32e877b07a21c6c097426b825a09a65b18269236e2e6a127cd7f049d09a65b18003156a08ac4f4822f024604e47554263844a01aa129c25b2025054607e8150849f08bc035424b9702096c54c409b9b26026c40d8f0884832eb411fc23f0cba2e9a11fcbad047e09045c842438d1617fc479828b0c65090612082cb175509063318bac847f19845d24227852a3a2c6674055983e1a246104023804601520bac6d90dee38b2045c08b02e902260458088807b022c01e41ff811609020f5c08b23b50796045923883ab022c6ed41cb8116484a0e1c08b1181070604592688337022c2ee40138116004a0b6c08b0e6d05a6045877c82a3022c8cd413b88fa22a2084c661133103a62d8802681bb197456540a585c60b9c803409b9b261e34172900a812b114c22d865081231d641c9905e80ff28343448a0a80d7026c04880e9013602544b980250e2601ac4d7865f00fe03743278ca11a82059c241831d19c501fe03589af0cbe04ec4d3406b8e26026c4c580e9122e009405d89ad012a25cc399868900d633cc4d38601014901ae4d68689013603a4012807f021206fc05c806b105a1c8a084c0e9013601fc492898b122e009405d8c6903d6265c099856d0b22117c7bc812281d3))) (q (ReplayFast.packedGroup 6 0x2ebc57e8e7f01c901560d781ec8097002c2d88089031200940b380090e1e3b142fa804b1c7e193489e83cf0599012e0398d090f9e2002005c0251382012c2d8800a809744a433180251506002454e8acf0cba41dc565401780122edc4328b348013020c013804b0b620f5c00b804b004e169c2d883d70076198c33080910cba128c012816707a2022466f8f6b001218e402a88f1104d024601280bb13322634478890e811304e409f89ee810708bc5be89fd004a059203ec65f1879012e0258b3513fa00941278ad080df0094568905114d5012e01385b50b62005c02589ef164235fc4c6404b8ace009c2d385b50b62005c4268cb7121d005e01289c10176002e4628abe800b012c01d8083002e001400586f70df2374c6cc83130122371c0378dbf095a36ec03e82b709061aac69e84e71bd2024a037c0050122371c00b8dd30112020c36e86f50df214bc2d186671b862774117866b1b02067c3a1839d00dd024601d8083096212dc6df80911b75022604b808280fb005c03e4083800a0afc0418005057e06e46e5407d800a1b5437a82ad02e9005e00b804b857e001200bc03b002e371c02580050dee1bd4332863b1b7e12c4255807d1b95005e29980050216012c0058d990dee1bd401d8563056e005c3328d3d1b7e0ab4314800d123632d40498db1095a372c2f381a70329012e35d8005009602246df81250a950226002804b0076371c255807d8c9a36ea025cdc71b96012c0158dbe80970c8c6dd8041896e00ea015c4b100750016015804b007601f425a84bb097a0014020855b1bf901f6025803b000a1bdc37a86f900fa320c2568c870cce2bfc157407d80fa001437b86f901f101f6025803b000a002c38c871d0d96323c25884b7190e0c8c641404b811201f407880f280570014025802a81e7001400587190e3a106436540f181e601f601d86f70dea1be403e82af008300ec37b86f9090603dc01585e7008101f603e8e010bd600aa03ec03b005612cc2f580050ab63852015c0050dee1be4015807d007603c407a80f701f3156c24140f7a57a077a07ac02b01e70664002407d992e01f463280f10b2e324a078c5f5005501f637a86f900fa025c2db8c92812f1bd437c913080fb068463d402b8056001400587190e3a1b2c37a86f90076106404b80f100fa4b8204bc02b01131bd437c8c9318f601f60dd85b68083379c6f684b3190500ae38c85a70bf5001601d807d0056001400586f70daa1bd437c8041191e31bc07e830f012e320c24184e701e60b046358665046e18a4968891b0f2e34148d88c5d1c4627cc6598c8702ea322c28d84b10522327c64985d9192e16dc94681a918fe022463240f380824b2204bc041259200140208c8f0956321c37b86f50cca18ec64d851f0c5212dc649807d01fa00ac637800b058231ac07981d518ca080c2f58c96808301f4015800500161bdc37a86f90df64b7c0208d71012e4b5c70a86650c52371c15a80f31a9a3434969891b23e633143a592f70312062c0318cea812f001402080971bfa12d470a80f5056a371a07ac6f70dea00143328629005635c400592df00fa1be46a692d323e61d2c97b81890b6d025e37b86f9090600140158d7100fa1c7422589f319f635dc6628d4d0c52246a020c07d00561bdc37c84b9096601046b38d6b090627cc494832309ce32ac6998d7b06261ab46f44041896612e402082b51b761be44948dbe808301f418784bd097200ac002800b0dee1bd437c82c10cca025c0208d431aa2112c4f983230fc603cc0e48ca71aae354c67a8cd30a3e080c17840978c5212cc25e84b900164b7c37a86f925a647cc3a592f70312025c2db8df0812f062437a86f9012216dc70040918df21bdc241871d012d01f6015800500161bdc37a86f91b5231dc6ae92df00fa1d2c8f9803b097212cc6cf8da312520c8c3328d3925aa498203ec00b0dee1be437d82a31b3e03d45168ad900fa4be469c8cb10072062466c8d990122366c0b380b1091503d600582a31b3e1bdc37c871d0966120c6d1809793e60d22031c1f502cd00ae04b811d000a1904155802a80834b9c6a6402b81e200ea002c0410056002c37b86f5007617d4332862900c631dc6498c6b01ea320c2568c870a5e18ec3208c9b18de4b4c48d879718ba388c08292d90ac6322c273800511b631ca07acc6b1926002c63b803b0dee1bd437c871d0906141c273837b0612317417388050aaa157426d875b0442341407792d3065e31ba031c6f70dea00ac2fa86650c5200ec07a852f02221bdc37a802b0bea199431480f50a5e1f3c01d80410bea1bdc37a802b0cca18a407a863b0c82018c25d81611ace4b4c8f9874b01f5018e2978063001636b47108d7501f20c4c07b891b0f2e34146648e23020a4b644f985631c1a37c427380050a4a36440e081f911fd03d601d800b0dee1be4097814901e901062fa8040823b0aac63d40f38dea1be40d485b6808303cc04b86290056002c37b86f9007604bc0208c9301eb36b470084af1be2120c2838cc91b96246c1558d74808300ec015800b0dee1be40a48c7718fe321c1888069095a320c24184f90a0e139c6458c5d0a42010407a82e7023a08142f78c96829300ec00586f70dea1be438e84bb096a379c6d184830a0e139c1848cbf05ce05240c484da825f31ac6a384b51aa1) (q (ReplayFast.packedGroup 6 0x3a40cc80a9086a075455e808f017200dc2f582710b1e3cc426381a8808f000c07489cb01d202a44dc865f0292357c4ec400f81d20664012806b001e04e4023865f03a60524742804c808f03a41a980e903320ea43038046801f00940748023009a03a40cc83a9001e2a6213fd0cb0b7a3fd20e7c1a9039d06d60da84f1223106d605f8abd143631044e5419b8352163a0cac0251541023655e905114b5012e011808a806f008c55e808f033602e401b804b00fa052432f8ae300163cd42eb808d09e5012e1398aa70e6617ec117806b0046023c55e8a1b1396012c2eb8e75011b06a40ca404b957a3cd478d8f27001606d43268ae3000238ec32f818b146e0ca4778403784e62a9c0cd822f00d6008c05c808f157a286c4e585430bea088c640858d006e012c0d485d7011a3cda0f9c1a91e51066e5648273154e272c46281f28117022c0cd4277835205d2139d1b7153100ee25f803a84db124c01d426b895600ea134c4b30075099625a803a84ab12e401d407580ea00ea127c4bb00750916230803a848716bc01d423f895a00ea10bc4bd0075082e2d6803a840b125c01d41f98b72138a004c5cd001107d62e7800883cb174400441df8bc200220ebc7130011017e012805e83ab1cbc10b41d38cc602a2027c2b3009d0736309829e80472a640118ae301520722011c03b0d56022c0118149033246bc26188751b3a3e7455e845f0a860b420e4d1b7154d008e32f808b00462a9c39284011531066e8e38199039206648e38657033507260458b53075105560aa858c81cf47dc03540a581ce029478182e11e150296052849c808f0ea4023909a83871a041d4865f19fa05243428c3a838300ec08189411126287a0cdd04b0291050e1b6836b15e9039e8038ef905c64032057c20b0152073408240a98e620d746ac80e70286156c10b819b23da02a405787e91a5210bc89e821e8337039c0a1822b0386000c154822f1a82059c0cd40e78386197c33d831d0906070415480e7057e132a0e0c23106ba1cc433d81c90d961a1432f822b029239bc16181c0839308ac1ae867b0ab2158446d8e6e838708ac327800306ba1cc433d8ffd045e01ac02f842f003e466472683d92389070682581988377075c00441b9867e1acc01d41b38cae05220cccb8b033246dc5e34199845608bc5058b8b004a06642df41af94f61a2453c408b81162b8a094ca8d0011048e0918128835315b400441a7993a00220d0c0f11de5066e15f84a0832b130c0bac5cb00110596360800882c3082c44e8512829305940a4819502c201aa0b2c17502c906560ba819482c3280409c8160833335940354195845e2ef20bad1b7170105961158bbc82c304f45c04149804a2b5a0a1c68101cd04be32e84a4824b0a7401d405d8906017411a868108a104866be8070823b247c0a1892280871e6c09e8255008500160028c0a822300141c1410b800a0482084c00507e5041600284fa81f7001493240f9800a4a0a07bc005222903d6002915a81e7001430740f1800a2d6a073c005224903760028d12810f001438f406f800a1bca025c783030215c42c8400980961984004808701ba01bc5da40dd8012021c5d7804b016619745d840b3859600ea055c9d5007500261158008810f0094043804b01ba021c0258663159e2a2404384011521022e34485be810f02ac8288087016629940378a691512100451840878096197404380ab0116012c331803b00961cac6d38c430b623684610408b8076012c39586ab0946369c2d8808b187e368460e408b800a00ec025868b10ea022c88a8c051b422fe2043c00500961cac21080e7222a111c20b808681cf012c331803b10ca2ccc58d84451661039620083c6818721d401d40ab815646dc5ba40b38cba012a055c661009502468608d9b094901be331804b8076012c603806f012230f203ec467007501be32f8c470096301c01d85490cae02ca025c06f188e01f45be804b166a02ac69f8bb681572df40258b35081601bc6238009188a02ac6ca8a6a8157001439886790e3e02c4455835d23da0adc214404b800a01bc62386790012012c398871f015629ac058835d23da0362055c005009601bc6238c450e6219e438f8b7d05923a145688245078a360a04bc2fb007501be004806f187a008404b84770cfa31143448a6b0d562df416480ab0cae128c8dd83411b2d02ae0028689224a474c5db4097988a1a24004806f187a008453580970bfa20d45be409796fa01bc61e867d0c4e095404b4089a2ca00ea037c009011201ba04bc0250f362b42044c0791889005e232803a8017152401d40098112002400583d7002e025c599865d165e455c576409790ca002200bc0970016198c32d83a9002e0f4c32f8c3d0e5e00ec4618c070cf2156c69584c10c06030c15e80aa812f002c331865f187a16cc61188430075020e2d4803a802f198c00b40098012009454e800b176e16d4041400b801601ac0848009001625a404b88651289025e005806b129e002c4c6890f004a02ec72e809388d200ea005c00b007502462338d9d1889002e00580898012012e5db91b716f9002e025800b0b5a00240c4865d04a227e424b90bd06ca273a005c04b0016197489481390cc619840448d7f165e0b2c5994089965a039c61c40838cba00245d888950e56198c3308da7176a) (ReplayFast.packedGroup 6 0x19e42ad80490e6a1cbc10e80871b0a007a024c72f0cf2004c23a888f008608941c28a390496039c23e8c6d000600b41a48c630dbe13940278d48808700b40a48681016208941a4806b0086082c03c8049022d01e60588149211a045a024c10509ca19347014033802600b40a4800300660894035820b02ae075c7fe80790a5100ce0018b5706da05247438a42805b00b40018149006606bc5d14033a36e09ca016c0c904e6012403d809d0006004c34080b1044a0f04035889f19ce08141058b070e4e0ea41fe802d02ba03c42b585a102de00cc374813b034100ce0098049091e01ec34080b1044a00b43808c7d024e00cc1268094824f0124009814f0702089c09840f18d02075c0d480f701e231f42f481291411032603d80130baa09cc001809d0292175c0eb82771ffa130c0648bc911060662064c4010191046e0d78b6c822f01e45c64095816215bc23a860d08ba0254846811a805b1c04016837f052e0aec0fd40e78f122bd203dc149013a4144001809d002601ec51c80c98e4e17542eb922102c902760128a9900060722013c65b004d01a6141801280930a2c0248127013a009401180c9236e2e344328af503a605248b4813700260ff4202840700d20a54073806b02720e2c1c692a303ce0da412f86b9037e0f0c2e081650352077c96592cd050e0792073c2950c520f4c006823d04da05a2064c28114190276001801313be2d5c6d581a901520236009836d071604cc09c80e68093049c0a480030092023404e80bf804a4144553409d829220440a08198811b000c03d815280d301a41d4849b09320962024c153024e000c0a480491486101420380250006296c52186ab143602fc03e842b14b601a404684f7036a14843e2408d80d2146c0a8404982a6049c0a48013011a27b401289cb04b601241c48e1f0b82175c3bf837106de13b42e181e11179023604e812702920094046409d829201f40a98149013a01a40018c411cea146c22181e903da07f408b80c904ba095c12d816d02b210ac0aa4159862203f414840c998820bb4177861b19ee03f430280c882a7049c0a980030292004c21389df174638a404e87270baa01f413b84c309e9054e0018427148505060098c1b0efe06a40ac4127824e09ac0a041278516049c0a481f314f641440a941f39f3a06620a0c1410291049e1428263050a1a040098149004a008c09383f7033236740f9813c824f000c09389de8517196c10283a8850b09cc0098003004a008c20089df050704f46d58133027206a4073427384e6066212cd04d04b2097c8b4813703d509ce10283a902923674135865b1f3a2e32131c003084e2d5a0d7c07d028336740cc40e59d2e42cc01490bc809306a482a40278292025c1d44013800603940d78013186e054c5a680268027098c0098025035e24640134013835e098c009802504e5004e0cc82810d1205041c68725080210144468d791cba04dc95183910d9e0124337844120f6004c90592cf198e31a445c87228503066413a89d884c72dcc8db8240836709d40cc41af835e0a041318b7303660ea40058017010609c20d9c1b30106390a131d1b704c506be13181af236e2db2131c24116ae00945538d2704c506be0128283035e010c01141af83320a0c14081af050a0a2c30081b285170a0c140868910690a160cc86a9075106be072807b035e1c92141c0e505020a0c51c812d1f162d5a141c02102920a0403cc07903310a06072815301ca30dc426826281cb0a0c012828515920a0453180e516e50a0614280251592197c0a482811c3d0a161408088850700945538241050205340358b57004a2a9c1208d21044a277a140c28305020902141c281236e2dca140c65f0126052213fc26904aa3ddc3f18f7084e3081401d423184d2182c7b0422f845e3a3c13490ac845f09ac12a8e908457012c7af418f9f6a43240c791531d29088e8588e95005242ea050c1991436469c050904a82b300940ac41cd9abe05220bfd1170752081451984a321823dec1e9858b00d6082c8814159a1322b8a05fc07d017d05560128aa6828706a40b281e50b1a077c7d540d98efe0662054c0250045017e26c8154806f09fc8614003845e000a013c08322f5000e0138199015200940018a1b0116197c01b814926022a62001c0270286009c1158025015201ac00183cd00be05fc51984a31ed637540ac40a9804e1ccc0e680d907fa009401180a9000604f40e9c12d0e49073601380250046050e001814282ff000c09e865702923bfc51c414382860e2a0bace9b017342dc01490c0811f073415240278456009a025ce3f00523d82013c0270b4e03a432e83e7004a000c0b3804b1ebe01342fa80cc809b09ac12a8f61038a38fa025c0e9004a059c1f380030cba009c2d391171ec2012c06682690c9a38fa025c5f5004d000e001822b004a08bc6a0866304560094001822f1a8219741f387330a5a05fc422822b004a000c1178d410cba0e5201bc025014202f2007cae300162af2001c22b01d2000c117804b006e003a025c05f00d5011e3448c1a8007000c02380e9045e08ac1a98733033201ac09c868902661c8c2ea85d703ae06a42c8817508be130c06e89ed001613c2023c0e9009500de074822f00d608ac0998003009a011c09c820b006d013634e869b0462088c1ed80ee806f)))) (q (q (ReplayFast.packedGroup 6 0x1b208dcab10015045e50b800a82172094005410980061dca082c003143d04060018a1c818b000c06240ff800626d207ac003128103ce00187d081e305e400540ef9b4e002a074c0030d79039e001914281bf16d400540d98e16002a06ac72b0015033e383800a819b1c1400540c98dfe002a05fc6fd001502f600182408163000c5d040af80062e7a056c003177502a60018232814f000c4b840a180062a8204ec003154902560018a9e811b000c4b6408b8e1e002a044c68f001501fe0018a4080fb000c4d8407787d2002a02fc05f139900fe0058003000a1c3c066803f21c63f3c7ef403f801600143878eb88073000c53e8a7e8013000c20b4005801600242da80048013002c32e800b001201ac3318039007e433488b90b10cc200da01fc53d0d4d00e607684a6806f048c049880a801342ec86482651d2a00140cf85991f69001600580052192007c00490bb04ca08fc74a90b11b620fac15e8f170cc60ab415b835f20fe003480a80772199002600f8009038a3a52004c01f000a43241279117216100160018025000a3d9401a80091d8a007c25380b72175002600586610016002401a80392162023c32e803701560adc01f40378b8a1f9c01b850e807f40540f18db1055a0af478b800d20fe0c3c144878510ca3dca01cc035000a3d943268e950072002c3268e9503c6372400487090cc2120c273807b007e3c5a03dc50b010d00de0f8803680df03dc04740358b62002a002c00b004a372403c90b10e0a00d400486610cba17142d8808f0a1e001481240358266009400480bb1b9201e40558db1056e0af478b82ad202a41fc090800c801300940c48dc9006a002418a818f00de199c111807986fa272400587050c3e03d2037c009006a0c540c785eb14aa00de01b81f48013002c10480351d2a0624107819703020e847b2812b032243242d8800b0dfe37241c0806f006a17ac00480370cce088c30f823480cb1e0c06b9204806b00d41cf818925d236c415682bd202a3c5c006807120fd00d6005810703120e8497492051b62033c1f58fb5202a3d9400e8035216201940c68115219217ac865820300f204bc85d4079887e149c15682bd001a41fc4238237061e07aa01dc0eb01b603b4298803a80d7445c86340698cb2002a030c4490015017e005805f0cc2198c32e806116522c940598b2280c3000c432824080bf002c00182410cc6017c8db8b7080bf002c1ea802507ae059c331865d02b6198402f8059158202cc561405f931e02cc4c84059800604e43b98ec50bea1a9c2538f6501be0af4023405587aa002a029d1170b463d7c12a8f64809f024c46c40479c7e09a47b040438cc2002a01dce1b04ed00ce0ed827c805b42dc866826b218100a688b85a3213e09548524027804e00a474f824f21b900a611f80291d45009e86c8e9d04ca4352011ce8d214e099412790a1222e427a010c0891281007e32e800a8027198c005400f80161cac07485b1001e163409286e90db60bac10a400f801616c4074872b004a003c33f805919e611e40eb81f9003e18943b98ec502c1003e00585b101d21cac012800f0d1e004c32e83d50475004e005872b01d216c41758cdb0216066c76281dd17a6180c501400f80161cac2d886e30dbe336c13c400b804a003c01180030016197c30980130332009c2738021020214a40998689071a0e4409e86b1047201544ec40278332003c0118003002600cc5d18b570efe06a4013808d13bd009e009800b0cbe000c019819917461dfc0d481d7001e00b45ab803b037e06ec9498173004e2c1c02f858d039e03cc0bf403b8026002c007867f03ae050c0b285e918c500ce005865f00662e345b6812d018500ce005865f08021602016c0030016197c44f888f0366240a013c0130016003c0eb85f701a9003e0128003001e00b45d180271792290c005801308f62a9c02181a9034e086c0cc813325361a247cb838c805b002c32f8199001e000c5218bc900262a9c7d4877f0baa05945b58b56801f002c019865f007600b4007403b94722db40dc8b8c805b00b44768013037e05942ea9196806700b40eb800b002611ec0d48c99254a19d42d988c90bd2014c0b2402d805a009c2eb83b6805b00b42eb8f95001606641248653008d00b600586570026002c1d4820501fe169c0ab40278cbe002a007ca1b001e4444571400b8016009c0a491b70235002e0018b57004a2a9c005806913bd002e0018033044a01ac0a48027174600b403e820b009e2f24005803a809f041406c81d68067052400180bf1485009e0138033009e010e7d18198804f01ec00980250046010c0198027029206a413b8199098646bc096808d00fd013e00185288093086450140438066000c009802d0bd601843f080490dbe1b9c27280430f5219941568650809301ec00985f119b5010e00f8537238900ce03d835b0ab6004c39780330b66180c116807b11ba1a04013802d000609bc0ea80ef0d3a070a019c07b000602bc3408027002600b401283d900660d6c056826f238a0422019c0131ffa3f646e040278066009c0544033804e052401280a1017a022a013c027008600cc20081cd24ba0cdc0cc80490e5229ea024cd8903a9009e0098043044a28e402786790ab601247a9850d014e199c05580ad0d0a009a027c033171a04b47c540498006) (q (ReplayFast.packedGroup 6 0xf401680b70032000c06f8033214100f60168025000600d406f801902ce3d74019d18b029d00b60128003006a006406f8167005a3cec0198e3f00a6009400180df006a006401681671e7600cc01dc0470bea0012019cdb100020adc15e82ad1e9a3d640d2800c805b015c20181290182026405e4019800600d406a8025003e006409b802d222e010c982848301ee492c2fa807b000a1f6c01d8033007a0a9c2ed809b01fd00f601280d50006037c2fa80050086006400f802d222e04dc03c8035260a120c07b924b0fb600ec0198229058203a406281010462004201dc12d113a21a2019d0a104d23a32016c003019a17d400f8019026e009405581110949006600c801d8c9a000a00cc2bd000617d400c401b8006037c7d790b50b3a00ca00cd153000a002400180df1b620064779850f227a4ba4333801b05b6026c07f909f04d6428200cc00301be00749748018803b0024001803501be031484f8043011d006600180df1b62084c89e85eb0036006400e803d0c5a099c36882dd01da007c8aa84df005a3abc01d8030807b0014004800301be36c401a8025007a427c7878f5d098a13bc508813f14a500f6004800301be36c401a80f501fe047c04d801705ae0cb4786403b8012047c4eb40378bfe3e6c46c854308be426c24781248063305c3488c12805f430401b90ac804f02f479c858e804704b4024400780a236c422840038266001c096802301d6036c0768043003e004c01280d501121b7c0018127030a009c14c802f006242cc3d2848307d603dc09081348063001c06a802301b6010c01880050bf600ac10b853b006742b41f58e90806317bc299855509063c32017c007025a00bc11f8041000a17bc299852f006500be0038023025a010c0ab90a68007001c0968023008600941128031005e06f400182b7055a003401d90a71ece3edc80b8e31007a017c12281c68077001c11f8041000a14bc033402f844a008c00380eb0086007c0cf8187005e051c02e80e4800700c41128007025a008c0de82ad001a000c8598faf213e0e8c0414003800e04b40118043003e120c88b8555000a000c04f4031804a010c011803122a6001c096801f044a00bc0ae4031846a1e9411292ba804704cc0188007003e04b401d8103004500ee8a9858f0dc60182018c045006200ec10b8041003e01ac003851701b642b474883eb22a60af41568189033e3d842c7907d001a1e447d8811501fa0c3c09681cb04024282022c0310076085c00f806b000e0e7c09683611f623a44156925a806742fc01990c08077001c002803b0bde007c03585d7217d00ce39090a08063007c03590bc801f060c2de8ffe800f003c021801f0026009400385ef03ba089411084a7006201740338265010a06f4022814702864aec0198276810b019c021803100ba004c2f7801f056e0af4156800d010a141c25185951e36420c6f2891b2031021611f8faf0b2e42d2033c043006201742f7821080bb088411280e70216051c0228e91049e42b2022c23f04ca3a3a018c221044a17bc02190cf217a4434073810b028e0392003c00f0312007c002805d033e06ac15e82b7055a00c48408f6701fa129c7db8005003e004c00390bd0f7a27c428d90a71c621ce48324031803e001402e82ad001a019c15b800f0356067c0428043008200ac06a82210282129c37190ad1f623d848098117028e0454022823700620dcc2418dd7087a139c85c816d0bf614643e68a030999017602e8e9704aa09a4859912121790176020821700563a3c8908e90806300c416380d6801f003c078801f094e010c0128133074202a402e8229001204643d283eb02b20b4c06240a981aa180a02ec01f094e003c078813301ae042414c8043004a02a447c810d020e0b04092805d2501003e078801f094e010c01280dd0212035408d81330c0604ac50180d3017e0434083819b001e0a6419a82c081bb03c402180d502360184301822914061b8c36f819b0b1a01b40f280dd1e8103c600981dd01aa022437186df0272163428280f08107020c02f4139821e04cc1d085ef003e129c09c80090086007c01281550f4a057209cc133001204e20aac2d3018a008a09cc043003e0fac0ad409fa14200ac853402f8266009409c84a5005e05ac04f40d781ae05520acc16102b2085c0158e9e82c33a8486d826521c50566751826921b9055609282b70086049415f8005055a004c2518155000e00ac8564155894609ac0208037220504660aa811921ba438c13590d88233046486d823f21ad0466020802b21a9035e0219304817f043c06d80bf004a035c114811b045a280c1a2819a817f043c08380db0062010c98291550249009e02193050062006c0b080bf0192056400481550232009a0b0c031003e05840acc0d50f5605620b0c0d50112015400482bf003e010c982815d82aa009a0adc155048d05663f585fa82af03d40498104823b14ec010c2c7224215bc2c6400380060082060c0030181002e08e800a82ab000c0e0415380060652081c00302050546001817a829f000c4ab4149800609ea0a1c38f00150506180800a827b12a4005413b800625aa09cc00304a104de001823a8267056c005413180060982097c00312dd04b600188168257000c195411f8006047a094c0030f65049e0018ec48243000c899406d8006) (ReplayFast.packedGroup 6 0x9c25190e6801f0354007809d002a007c0508f9b1c9e37ba007c043012a003c0348152801f009c04b400b90ca029a001c0270e4900060028003003e008401a806b020604041b0800f0002005c00580c5001a0064021820b005201d40828fd521d640a482783a302e209140ff400f8042000c2f78543003e00d403581030336164c2c780cb0046003c10580070189000e00f8021006a01ac081810106c203542fd86030006066c2c98a0301b600740038009018a082c014803f03b209fa001c01f00d6006c00580028047081c80740218046002401a801f0bde0d84123852f0041008e0048035003e03542fd811d0045007600e83ea804f001401386910d16004c5a04029840a082c7584027804a00a4013868b00260272014c027004a001c05d840302ee082c10283a4804f219401480a3002a159401380290d16024c0168243005500b62c1813f0057001c00980a680531a2c0148043002602b2014c36b0d16004c0218007080645cc4d2402380360562000c1b1000100760db800080370afc0004019856a000200bc1ad0001005604580008017016c0129153002a002c23d84790c8e005c0eb81f901a1005e02d8025002a002c00080d90c42021a00ac001035a07bc702400b800203640058589002a075c1df81e4802b00048a9801501b2002c00b84c309fe318c2dd8545005619a200bc00122a6005406c80ef02920ad415d800b0b1203dc03d811b0002007c067820d0046280c0ac80ed020603fc07c80a4802b000400591530b1206b408784f90a0a17bc03681e50ec60364043400f801e43da008c2bb000100361558000801700048a980d9004a3d0432380d1019e3cfc07780fa800f01dc000400580aa0002001c00101160492000c013003204f400180df004a007c0218011002a00042418007000a366c252800b001a024c856801701c2296200bc0030032010c09e8483003e169c01280291dfe08bc1388ab8801b002c00c801f000604f401280df000e00146cd84a5008600042418015181202bc6068a570d16081419f802902ea04c483e400b8006001c00885a7002e160a003c0110032000c021813d0002009406f800718c2000a003c08f0126005c988400580060064021813d0002120c008801f01be3d7c049801705360134606868b000a058c7b54001803e128c012800301be006409e801f00860044005800d02ce000471f80530456011c0028505000d00363fe804f0ea50006012800301be006409e8167002a007c6d882bd056e0ab40068001120a14b419e400b8032007c00582ad003a00bc1dc802d003500be00180df1b62019410781f68037006409e801f0006037c0e28043005e0ab403983b901e617d42f5800504d6006a005c0110016024c22f8043003e128c0918e9b04aa02e42d180048017006400a80110006037c0648379008600c4019800b007600f4345804500820b6c09f9069028a0b244d14045803e128a020c00301be009485b89c91ed500f600180df0022007c0218015001600ec2d385670afe268201dceff04b604fc0c9400b8006037c2d38dfb001500ce018801f0086009401980a1152a09d42df4033804a1a2c46c809523a62a4a018c01f002a0044021802500622b5446c8ada8063000c06f80250062002c09f8a188063000c06f803102262692018c0030b4e37ea003c0110032007c0188003098200cc09e8043004a037c0b380c906f23d7c11a803b018e001a019c0250006037c00c813d02ce010c04987fd009636c415e82b7055a00040064031804a000c06f8019027a059c0088043003e00c40478093002e30344f58059156d00c60018019008604f4241802501be059c00f8f5f0a5a42dc20c80b72159005600880d50086007c00185a7094600540198093007a01046de80f71c8600c4345817c8083006409e80d5003a120c10f80f6807b006409e80d51baa42dc07b84828067035400c801f09460044021813d0006037c01281231baa03dc24190b7011e005c09f8c091ed608140484015803204f406a80250732375407b8483216e024c14640118032010c00f813d004a00445608ac70166052a008c01101aa006400f813d0086128c4058dd501ee120c85b80151852030c5fd4015859e02cc3db4011803204f405e801f0006037c0088991132a057c48e4011803204f4021801f002a004452f8a5d01662982008c0190086007c09e8029002200cc01e8053008e08ac9628004807b006409e800301be009403140338052004401e80190086007c09e800300660a9c03e812f026200342538041033a0742020cf4d1ed63d8412d862f184900f600c800301be03241bc8043003e00941cd924b00a608aa019c02905821a5404d40298006037c6d882bd056e0ab404d800d005201940004015803204f4021801f0006037c01e8015056e071401980e31852094c530401580660052008c015003204f405e8043003e0cfc74182b1054e01f40988e67094e004412d8c24802b0064021801f027a00940718c2914c23a4412d84a5002a399a01ec019003e04f405e80430006169c0c5803301c630bc6148c3b0b4a109a019c019027a02f440891b7145d000600c839f1eb200040388f4c805b05443de4029803246ac1dc4019800600640d183a10033007c016800301be00640e284a7025a00a474640198006037c01a80250032))) (q (q (ReplayFast.packedGroup 3 0x2a006c011001e0032008c001001e005400d80090b7603540218005000e000c05a898f04b62364037891c801f005400d80370006009c021800f000a455c7228aee801f000442680bc8013004c004824300160024121800d80860014003804f02762a22005c005000e002c4a540098002004c0028629017a0024594880b1c89002600080bd003600540218005006e41dc5914003803e000c00080090296001c12180ba8013005400780050026007c00880390012422c0068003142a0cfc56d4003800a00e4001400d800a00e400680150012412400c9021046e0044845830f00363a8c00f801305be22dc3c791f30102) (ReplayFast.packedGroup 2 0x232004c00100860014001801501aa004c00d80090b7600340058b3b165217fc0498d8d110e2c7407b8a268017003400a801b001216ec00980d50086000c005800f015a39fc07b807e80170004001800b001a004c0218011109a30a2008c001001a004c2ff800f017a3634058400f804e3912005c00d0026)) (q (ReplayFast.packedGroup 1 0x2001c005000e000c004800d134240b459b400d800e000c0048093001a05344a4400d90ca002a000c0011649002e00080bd0012000c00f8007109a) (ReplayFast.packedGroup 0 0x94021801f00060024005800510ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42111 : (runProg 6 (evenMask 217) (s42111,get4 s42111 0) p42111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h100 h107 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u191 := (R Z3882 u208 208)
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
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s42111 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R Z7491 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),(R Z5045 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1557 63),Z5714,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2512 57),Z6638,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4402 u93 93),(R Z7693 u28 28),(R Z166 u20 20)⟩,⟨Z915,Z5317,Z915,Z915⟩,⟨Z1758,Z5996,Z1758,Z1758⟩,⟨(R u126 Z2818 126),Z6825,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4723 u60 60),Z7827,(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1123 u94 94),Z5438,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,(R Z6196 u28 28),Z1957,Z1957⟩,⟨(R u121 Z3059 121),(R Z6972 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4846 u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1277 121),(R (R Z5575 u60 60) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6454 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3428,Z7164,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4074 u100 100),Z7535,(R u65 Z25 65)⟩,⟨(R u112 (R u80 Z791 80) 112),(R Z5210 u100 100),(R u112 (R u80 Z791 80) 112),(R u112 (R u80 Z791 80) 112)⟩,⟨Z1606,Z5765,Z1606,Z1606⟩,⟨(R u116 Z2598 116),Z6698,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z269,(R Z4472 u100 100),(R Z7734 u28 28),Z269⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5347,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6032,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6851,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4779,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5465,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R Z6256 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3231 63),Z7005,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u80 Z578 80),Z4889,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1352,Z5605,Z1352,Z1352⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z6504,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3517,(R Z7228 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4232,(R Z7593 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z830 1),Z5244,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1666 1),Z5829,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2649 116),Z6740,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4542,(R Z7753 u28 28),(R u7 Z305 7)⟩,⟨(R u84 Z1017 84),Z5376,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1844 u52 52) u164 164),Z6076,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u116 Z2916 116),Z6880,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z459,Z4800,Z459,Z459⟩,⟨Z1198,(R Z5503 u117 117),Z1198,Z1198⟩,⟨Z2024,Z6368,Z2024,Z2024⟩,⟨Z3323,Z7048,Z3323,Z3323⟩⟩,⟨⟨Z602,Z4944,Z602,Z602⟩,⟨Z1392,Z5644,Z1392,Z1392⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6544 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3644,Z7261,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z4303,(R Z7645 u28 28),Z88⟩,⟨(R Z885 u20 20),Z5274,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1715,Z5958,Z1715,Z1715⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6775,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4675,Z7783,(R u71 Z326 71)⟩,⟨Z1077,(R (R Z5413 u60 60) u117 117),Z1077,Z1077⟩,⟨(R Z1921 u117 117),Z6136,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2955 121),Z6903,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,(R (R Z4824 u60 60) u93 93),Z486,Z486⟩,⟨(R u84 Z1225 84),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u112 Z2076 112),(R Z6410 u28 28),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3380,(R Z7130 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z651 u93 93),(R Z4992 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1435 84),(R Z5681 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 Z2429 112),Z6588,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3821,Z7286,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4026,Z7508,(R u1 Z10 1)⟩,⟨(R u80 (R u71 Z736 71) 80),(R Z5051 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1564,Z5738,Z1564,Z1564⟩,⟨(R u121 Z2541 121),Z6652,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z194,(R (R Z4407 u93 93) u117 117),Z7698,Z194⟩,⟨(R Z940 u20 20),(R Z5323 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1762 u100 100),Z6004,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2827 63),Z6835,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4737 u93 93),Z7843,(R u71 Z366 71)⟩,⟨(R Z1128 u94 94),(R Z5443 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1966,Z6208,Z1966,Z1966⟩,⟨(R u116 Z3114 116),(R Z6982 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z546,Z4854,Z546,Z546⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5581 u93 93) u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2171,Z6464,Z2171,Z2171⟩,⟨Z3446,Z7179,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4108 u117 117),Z7548,(R u65 Z29 65)⟩,⟨(R u112 (R u80 Z799 80) 112),(R Z5222 u93 93),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5776,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z6714,Z2613,Z2613⟩⟩,⟨⟨Z289,(R Z4494 u100 100),(R Z7738 u28 28),Z289⟩,⟨(R u84 Z1004 84),(R Z5352 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1817 u107 107),Z6048,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6859,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4785 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5470,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z6272,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3301 126),Z7016,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z582,(R Z4896 u60 60),Z582,Z582⟩,⟨Z1373,(R Z5613 u117 117),Z1373,Z1373⟩,⟨(R u43 Z2244 43),Z6514,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3524,Z7243,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),Z7601,(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R Z5252 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1678 1),(R Z5853 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2656,Z6745,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z311 7),(R Z4576 u117 117),(R Z7759 u28 28),(R u7 Z311 7)⟩,⟨Z1032,(R Z5380 u60 60),Z1032,Z1032⟩,⟨Z1885,Z6086,Z1885,Z1885⟩,⟨(R u116 Z2923 116),Z6888,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z469,Z4808,Z469,Z469⟩,⟨(R Z1205 u20 20),(R Z5510 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2042,Z6376,Z2042,Z2042⟩,⟨Z3328,Z7083,Z3328,Z3328⟩⟩,⟨⟨Z615,Z4949,Z615,Z615⟩,⟨Z1423,(R Z5650 u60 60),Z1423,Z1423⟩,⟨Z2336,(R Z6552 u28 28),Z2336,Z2336⟩,⟨Z3661,Z7266,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4328,(R Z7651 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),Z5289,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1726,Z5968,Z1726,Z1726⟩,⟨Z2732,Z6799,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z330 71),Z4683,Z7798,(R u71 Z330 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5420 u93 93),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1925,Z6148,Z1925,Z1925⟩,⟨(R u121 Z2959 121),Z6909,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z490,Z4830,Z490,Z490⟩,⟨Z1235,(R Z5536 u93 93),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6420,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,(R Z7134 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z5000 u60 60) u100 100),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1440 84),(R Z5695 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u112 Z2486 112),Z6604,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3866,Z7332,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4038,(R Z7522 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),Z5197,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1584,(R Z5743 u117 117),Z1584,Z1584⟩,⟨(R Z2556 u117 117),Z6664,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4422 u100 100),Z7713,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),(R Z5332 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u43 Z1767 43),Z6012,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u63 Z2836 63),(R Z6841 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4745,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R Z5449 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u110 110),Z6218,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3120,(R Z6993 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z561,Z4863,Z561,Z561⟩,⟨Z1322,(R Z5588 u100 100),Z1322,Z1322⟩,⟨(R Z2187 u110 110),Z6478,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3489,Z7204,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4200 u93 93),(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨(R u112 (R u80 Z804 80) 112),(R Z5227 u93 93),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨(R u80 Z1640 80),(R Z5781 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z6720,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩⟩,⟨⟨Z293,(R (R Z4500 u100 100) u117 117),(R Z7743 u28 28),Z293⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5359 u100 100) u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1823,Z6058,Z1823,Z1823⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6865,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,Z4789,Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z5484 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z6292,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3305 126),Z7023,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z586,Z4921,Z586,Z586⟩,⟨Z1384,Z5627,Z1384,Z1384⟩,⟨(R u112 Z2280 112),Z6524,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3550,(R Z7250 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4266 u100 100),Z7615,(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R (R Z5256 u60 60) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R (R Z5858 u60 60) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z6754 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),Z4631,(R Z7765 u28 28),(R u7 Z317 7)⟩,⟨Z1047,(R Z5395 u60 60),Z1047,Z1047⟩,⟨Z1895,Z6108,Z1895,Z1895⟩,⟨(R u57 Z2947 57),Z6892,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,(R (R Z4814 u93 93) u100 100),Z476,Z476⟩,⟨(R u84 Z1209 84),(R Z5516 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2054 u48 48),Z6386,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z623,Z4960,Z623,Z623⟩,⟨Z1427,(R (R Z5659 u100 100) u117 117),Z1427,Z1427⟩,⟨(R Z2346 u110 110),(R Z6560 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3670,Z7272,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4355 u117 117),Z7660,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R Z5303 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1735,Z5980,Z1735,Z1735⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6808 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,Z4698,Z7809,Z334⟩,⟨Z1103,(R Z5426 u93 93),Z1103,Z1103⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6168,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2963 121),Z6914,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u43 Z497 43),Z4835,(R u43 Z497 43),(R u43 Z497 43)⟩,⟨(R u57 Z1245 57),(R Z5548 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),Z6430,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z7148,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z680 80),Z5015,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1461,(R (R Z5700 u60 60) u100 100),Z1461,Z1461⟩,⟨(R u112 (R u80 Z2490 80) 112),Z6614,(R u112 (R u80 Z2490 80) 112),(R u112 (R u80 Z2490 80) 112)⟩,⟨(R Z3927 u100 100),(R Z7353 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R Z7528 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z751 71),Z5205,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5748 u60 60) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6680,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4455 u117 117),Z7724,(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R (R Z5338 u60 60) u93 93),Z969,Z969⟩,⟨(R u43 Z1779 43),Z6020,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2848,(R Z6845 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z398 1),Z4768,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5454,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6240,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3200 126),(R Z6997 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z574,Z4877,Z574,Z574⟩,⟨Z1338,(R Z5595 u100 100),Z1338,Z1338⟩,⟨(R u43 Z2198 43),(R Z6494 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4214,(R Z7589 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R (R Z5233 u60 60) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1652 80),Z5823,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2644 116),Z6727,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z297,Z4531,(R Z7748 u28 28),Z297⟩,⟨(R u84 Z1013 84),Z5368,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1831,Z6068,Z1831,Z1831⟩,⟨(R u116 Z2909 116),Z6874,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z452,(R Z4795 u117 117),Z452,Z452⟩,⟨Z1184,(R Z5495 u117 117),Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6358,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z7037,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z590 80),(R Z4935 u60 60),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1388,(R Z5639 u117 117),Z1388,Z1388⟩,⟨Z2295,(R Z6536 u28 28),Z2295,Z2295⟩,⟨Z3635,(R Z7254 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4274,(R Z7633 u28 28),(R u65 Z69 65)⟩,⟨Z873,Z5263,Z873,Z873⟩,⟨(R u65 Z1703 65),(R Z5866 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2697 116),Z6759,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4636 u117 117),Z7772,(R u71 Z321 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5408 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1902,Z6126,Z1902,Z1902⟩,⟨(R u121 Z2951 121),Z6896,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z482,(R Z4820 u93 93),Z482,Z482⟩,⟨(R u84 Z1220 84),(R (R Z5521 u93 93) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u112 Z2064 112),Z6400,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3373,(R Z7118 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4977 u60 60) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1431 84),(R Z5667 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u43 Z2414 43),Z6576,(R u43 Z2414 43),(R u43 Z2414 43)⟩,⟨Z3694,Z7277,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4380 u93 93),Z7672,(R Z162 u20 20)⟩,⟨(R u84 Z905 84),(R (R Z5308 u60 60) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,Z5988,Z1746,Z1746⟩,⟨(R u126 Z2812 126),Z6814,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4711 u117 117),Z7820,(R u7 Z340 7)⟩,⟨Z1112,Z5432,Z1112,Z1112⟩,⟨Z1951,Z6184,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6952,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,(R Z4841 u100 100),Z514,Z514⟩,⟨(R u121 Z1265 121),(R (R Z5562 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z6440,Z2151,Z2151⟩,⟨Z3422,Z7155,Z3422,Z3422⟩⟩,⟨⟨Z705,Z5031,Z705,Z705⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5709,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u112 (R u80 Z2500 80) 112),Z6628,(R u112 (R u80 Z2500 80) 112),(R u112 (R u80 Z2500 80) 112)⟩,⟨Z3982,(R Z7359 u28 28),Z3982,Z3982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u100 100),Z7494,(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R Z5047 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1560 63),(R Z5715 u60 60),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2515 57),Z6640,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4404 u93 93),(R Z7694 u28 28),(R u84 Z179 84)⟩,⟨Z917,Z5319,Z917,Z917⟩,⟨(R Z1759 u100 100),Z5998,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2821 u117 117),(R Z6829 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4724 u60 60),Z7829,(R u71 Z363 71)⟩,⟨(R Z1124 u94 94),(R Z5439 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1960,Z6200,Z1960,Z1960⟩,⟨(R (R Z3069 u107 107) u127 127),Z6975,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4847 u60 60) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1282 u93 93),(R (R Z5577 u93 93) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6456 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3441,Z7167,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4076 u100 100),Z7538,(R u65 Z26 65)⟩,⟨(R u112 (R u80 Z794 80) 112),Z5217,(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R Z5766 u60 60),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨(R u116 Z2599 116),Z6700,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z270,(R Z4474 u100 100),(R Z7735 u28 28),Z270⟩,⟨(R u84 Z1001 84),(R Z5348 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1814 u100 100),Z6036,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2874 u117 117),Z6852,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4781,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z5467,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6260,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z7008,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u80 Z579 80),(R Z4890 u117 117),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1358,(R Z5606 u60 60),Z1358,Z1358⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),Z6506,(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,⟨Z3519,Z7231,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R Z7594 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R Z5245 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z5832 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z6741,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z4543,(R Z7754 u28 28),(R u7 Z306 7)⟩,⟨Z1023,Z5377,Z1023,Z1023⟩,⟨Z1871,Z6080,Z1871,Z1871⟩,⟨(R u116 Z2917 116),Z6884,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z461,Z4803,Z461,Z461⟩,⟨Z1202,(R (R Z5504 u60 60) u117 117),Z1202,Z1202⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,⟨Z3324,Z7049,Z3324,Z3324⟩⟩,⟨⟨Z606,Z4946,Z606,Z606⟩,⟨Z1393,(R Z5645 u60 60),Z1393,Z1393⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6546 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3645,Z7262,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4308 u60 60),(R Z7647 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),(R Z5275 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1718,Z5960,Z1718,Z1718⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6794,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4678 u117 117),Z7787,(R u71 Z327 71)⟩,⟨Z1079,(R Z5415 u60 60),Z1079,Z1079⟩,⟨(R Z1922 u117 117),Z6138,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2956 121),Z6905,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z487,(R Z4826 u100 100),Z487,Z487⟩,⟨(R u84 Z1226 84),(R (R (R Z5530 u60 60) u93 93) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2079 u100 100),(R Z6412 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3382,(R Z7131 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z652,(R Z4996 u100 100),Z652,Z652⟩,⟨Z1436,(R (R Z5685 u60 60) u100 100),Z1436,Z1436⟩,⟨(R u112 Z2431 112),Z6592,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3823,Z7308,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4030,(R Z7512 u28 28),(R u1 Z13 1)⟩,⟨(R u80 (R u71 Z739 71) 80),(R (R Z5052 u60 60) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u63 Z1566 63),(R Z5739 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2542 121),Z6656,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4408 u93 93) u117 117),Z7701,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z5324,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1763,Z6006,Z1763,Z1763⟩,⟨(R u63 Z2830 63),Z6836,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4738,Z7845,(R u71 Z367 71)⟩,⟨Z1129,(R Z5444 u100 100),Z1129,Z1129⟩,⟨Z1969,Z6212,Z1969,Z1969⟩,⟨(R u116 Z3115 116),Z6985,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z548,(R Z4857 u60 60),Z548,Z548⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5582 u60 60) u93 93) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2177,Z6468,Z2177,Z2177⟩,⟨Z3447,Z7181,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u60 60),Z7557,(R u65 Z30 65)⟩,⟨(R u112 (R u80 Z800 80) 112),(R (R Z5223 u93 93) u100 100),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5777 u60 60),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2626,Z6717,Z2626,Z2626⟩⟩,⟨⟨Z290,(R Z4495 u100 100),(R Z7740 u28 28),Z290⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5353 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1819,Z6050,Z1819,Z1819⟩,⟨Z2878,Z6860,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4786,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z5471 u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z6276,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7017,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4898 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1375,Z5614,Z1375,Z1375⟩,⟨(R u43 Z2246 43),Z6516,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3545,Z7244,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4244,Z7605,(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z5253 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5854,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,Z6748,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z4578,(R Z7760 u28 28),(R u7 Z314 7)⟩,⟨Z1041,Z5392,Z1041,Z1041⟩,⟨Z1888,Z6092,Z1888,Z1888⟩,⟨Z2928,Z6889,Z2928,Z2928⟩⟩,⟨⟨Z470,Z4810,Z470,Z470⟩,⟨Z1206,(R Z5511 u93 93),Z1206,Z1206⟩,⟨Z2049,Z6380,Z2049,Z2049⟩,⟨Z3351,Z7084,Z3351,Z3351⟩⟩,⟨⟨Z618,(R Z4950 u60 60),Z618,Z618⟩,⟨Z1424,(R Z5653 u100 100),Z1424,Z1424⟩,⟨(R Z2342 u110 110),(R Z6554 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3663,Z7267,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4340,Z7652,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),(R Z5290 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,Z5974,Z1729,Z1729⟩,⟨Z2735,Z6802,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),(R Z4687 u60 60),Z7799,(R u71 Z331 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5421 u93 93),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1928,Z6150,Z1928,Z1928⟩,⟨(R u121 Z2960 121),Z6910,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z491,Z4832,Z491,Z491⟩,⟨(R u57 Z1239 57),(R (R Z5538 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6422,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3388,(R Z7136 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5006,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1443,(R (R Z5696 u60 60) u100 100),Z1443,Z1443⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6608,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3868,(R Z7333 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4040,(R Z7524 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z746 71),Z5198,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,Z5744,Z1585,Z1585⟩,⟨Z2560,Z6672,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4430,Z7714,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z950 84),(R Z5334 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u43 Z1770 43),Z6014,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2837,(R Z6842 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z387,Z4746,Z387,Z387⟩,⟨(R u7 Z1139 7),(R (R Z5450 u100 100) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),Z6220,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6994 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R Z4864 u117 117),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1328,(R Z5592 u100 100),Z1328,Z1328⟩,⟨(R Z2188 u110 110),Z6480,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3491,(R Z7205 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4205 u100 100),(R Z7578 u28 28),(R u65 Z34 65)⟩,⟨(R u80 Z805 80),(R Z5230 u93 93),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u80 Z1642 80),(R Z5783 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),(R Z6721 u28 28),(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩⟩,⟨⟨Z294,(R Z4502 u100 100),(R Z7744 u28 28),Z294⟩,⟨(R u84 Z1010 84),(R Z5360 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,Z6060,Z1825,Z1825⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z6866,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z440,Z4791,Z440,Z440⟩,⟨(R u71 Z1175 71),Z5485,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z6350,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7027,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨Z587,(R Z4925 u100 100),Z587,Z587⟩,⟨Z1385,(R Z5628 u117 117),Z1385,Z1385⟩,⟨(R u112 Z2281 112),Z6530,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3608,(R Z7251 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4267 u100 100),Z7623,(R u65 Z66 65)⟩,⟨Z859,Z5258,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5860 u60 60),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2693 116),Z6755,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4632,(R Z7767 u28 28),(R u71 Z318 71)⟩,⟨Z1049,Z5403,Z1049,Z1049⟩,⟨Z1897,Z6114,Z1897,Z1897⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z6893,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z478,(R Z4815 u93 93),Z478,Z478⟩,⟨Z1212,(R (R Z5517 u93 93) u117 117),Z1212,Z1212⟩,⟨(R Z2055 u48 48),Z6390,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3357,Z7100,Z3357,Z3357⟩⟩,⟨⟨Z625,Z4961,Z625,Z625⟩,⟨(R u84 Z1428 84),(R Z5660 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2347,(R Z6566 u28 28),Z2347,Z2347⟩,⟨Z3689,Z7273,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z4356 u117 117),Z7663,Z141⟩,⟨(R u84 Z902 84),Z5304,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1738,Z5982,Z1738,Z1738⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6810,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z335 7),Z4699,Z7812,(R u7 Z335 7)⟩,⟨Z1105,(R (R Z5427 u93 93) u117 117),Z1105,Z1105⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6172,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2964 121),Z6918,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z499,(R Z4836 u60 60),Z499,Z499⟩,⟨(R u57 Z1248 57),(R (R Z5549 u60 60) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6432,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,Z7152,Z3415,Z3415⟩⟩,⟨⟨Z683,Z5016,Z683,Z683⟩,⟨Z1464,(R (R Z5702 u100 100) u117 117),Z1464,Z1464⟩,⟨(R u112 Z2497 112),Z6616,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3955,(R Z7355 u28 28),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R Z7530 u28 28),(R u65 Z22 65)⟩,⟨(R u80 Z787 80),(R Z5206 u60 60),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5750 u60 60),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6688,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,(R Z4456 u117 117),Z7727,Z247⟩,⟨(R u84 Z997 84),(R Z5340 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u43 Z1782 43),Z6026,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2857,(R Z6847 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z404 1),(R Z4772 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1146 7),Z5456,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6244,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3201 126),(R Z6998 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z575,Z4878,Z575,Z575⟩,⟨(R Z1339 u94 94),(R (R Z5596 u60 60) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u43 Z2200 43),(R Z6496 u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3503,Z7220,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4216,(R Z7590 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z5235 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1654 u94 94),(R Z5824 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2645 116),Z6728,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z298,Z4534,(R Z7749 u28 28),Z298⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5369 u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1833,Z6070,Z1833,Z1833⟩,⟨(R u116 Z2910 116),Z6875,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z453,Z4796,Z453,Z453⟩,⟨Z1191,Z5496,Z1191,Z1191⟩,⟨(R u71 Z2021 71),Z6360,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3320,(R Z7043 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z591 80),Z4937,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1389,Z5640,Z1389,Z1389⟩,⟨Z2308,(R Z6538 u28 28),Z2308,Z2308⟩,⟨Z3637,(R Z7256 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4291,Z7636,(R u65 Z70 65)⟩,⟨Z882,(R Z5266 u60 60),Z882,Z882⟩,⟨(R u65 Z1704 65),(R (R Z5869 u60 60) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6760,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4640,Z7777,(R u71 Z322 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5409,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1908,Z6128,Z1908,Z1908⟩,⟨(R u121 Z2952 121),Z6897,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z483,(R Z4821 u93 93),Z483,Z483⟩,⟨(R u84 Z1221 84),(R (R Z5524 u93 93) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u112 Z2070 112),Z6404,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3375,Z7121,Z3375,Z3375⟩⟩,⟨⟨Z647,Z4981,Z647,Z647⟩,⟨Z1432,(R (R Z5668 u100 100) u117 117),Z1432,Z1432⟩,⟨(R u63 Z2415 63),Z6580,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3696,Z7278,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,(R Z4384 u93 93),(R Z7688 u28 28),Z163⟩,⟨(R u84 Z906 84),(R Z5310 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,(R Z5990 u28 28),Z1755,Z1755⟩,⟨(R u126 Z2813 126),Z6818,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4715 u60 60) u117 117),Z7823,(R u7 Z341 7)⟩,⟨Z1114,Z5433,Z1114,Z1114⟩,⟨Z1953,Z6188,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6955,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z522,(R Z4843 u100 100),Z522,Z522⟩,⟨(R u121 Z1270 121),(R Z5563 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6446,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3424,Z7157,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),(R Z5032 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5711,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6632,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3984,(R Z7361 u28 28),Z3984,Z3984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R Z7502 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z5048,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1562 63),(R Z5728 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2516 57),Z6642,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4405 u93 93) u117 117),(R Z7696 u28 28),(R u84 Z181 84)⟩,⟨Z935,Z5321,Z935,Z935⟩,⟨(R Z1760 u100 100),Z6000,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2825,Z6832,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),Z4734,Z7834,(R u71 Z364 71)⟩,⟨(R Z1126 u94 94),Z5440,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1962,Z6204,Z1962,Z1962⟩,⟨(R u116 Z3105 116),Z6976,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z544 u107 107),Z4849,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1288,(R Z5578 u93 93),Z1288,Z1288⟩,⟨Z2164,Z6460,Z2164,Z2164⟩,⟨Z3443,Z7176,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4082,Z7539,(R u65 Z27 65)⟩,⟨(R u112 (R u80 Z797 80) 112),(R Z5218 u117 117),(R u112 (R u80 Z797 80) 112),(R u112 (R u80 Z797 80) 112)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5774,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2602 116),Z6708,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z287,(R Z4484 u100 100),(R Z7736 u28 28),Z287⟩,⟨(R u84 Z1002 84),Z5349,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6040,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6856,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4782 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),Z5468,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z6264,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7009,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z580,Z4891,Z580,Z580⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z5611,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R (R u43 Z2214 43) u59 59) u171 171),Z6508,(R (R (R u43 Z2214 43) u59 59) u171 171),(R (R (R u43 Z2214 43) u59 59) u171 171)⟩,⟨Z3521,(R Z7238 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4236,(R Z7596 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R Z5247 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),(R (R Z5833 u60 60) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2652,Z6743,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z308 7),(R Z4548 u60 60),(R Z7755 u28 28),(R u7 Z308 7)⟩,⟨Z1025,(R Z5378 u117 117),Z1025,Z1025⟩,⟨Z1876,Z6082,Z1876,Z1876⟩,⟨Z2920,Z6885,Z2920,Z2920⟩⟩,⟨⟨Z462,Z4805,Z462,Z462⟩,⟨(R Z1203 u20 20),(R Z5506 u60 60),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2031,Z6372,Z2031,Z2031⟩,⟨Z3325,(R Z7058 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z609,Z4947,Z609,Z609⟩,⟨Z1421,(R Z5647 u117 117),Z1421,Z1421⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6548 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3649,Z7264,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4316 u93 93),(R Z7648 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z888 u20 20),Z5287,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1723,Z5962,Z1723,Z1723⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6795,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4679 u117 117),Z7791,(R u71 Z328 71)⟩,⟨Z1082,(R Z5418 u93 93),Z1082,Z1082⟩,⟨(R Z1923 u117 117),Z6142,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),Z6906,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z488,Z4827,Z488,Z488⟩,⟨(R u84 Z1227 84),(R Z5532 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨Z3384,(R Z7132 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z657,(R (R Z4998 u100 100) u117 117),Z657,Z657⟩,⟨(R u84 Z1437 84),(R Z5693 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6600,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3825,Z7309,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4032,Z7515,(R u1 Z15 1)⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z5054 u60 60),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u63 Z1569 63),Z5740,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2547 121),Z6658,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4413 u60 60) u93 93),Z7705,(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z5327 u93 93),Z943,Z943⟩,⟨(R Z1764 u100 100),Z6008,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2832,(R Z6839 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4739 u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1132 7),(R Z5446 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u110 110),Z6214,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3116,Z6988,Z3116,Z3116⟩⟩,⟨⟨Z550,Z4860,Z550,Z550⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5584 u60 60) u93 93),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2183 u110 110),Z6472,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3449,Z7185,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4196,Z7558,(R u65 Z31 65)⟩,⟨(R u112 (R u80 Z802 80) 112),(R Z5224 u93 93),(R u112 (R u80 Z802 80) 112),(R u112 (R u80 Z802 80) 112)⟩,⟨Z1637,(R Z5779 u117 117),Z1637,Z1637⟩,⟨Z2629,Z6718,Z2629,Z2629⟩⟩,⟨⟨Z291,(R (R Z4498 u100 100) u117 117),(R Z7741 u28 28),Z291⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5357 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1820,Z6052,Z1820,Z1820⟩,⟨Z2888,Z6863,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R Z4787 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),Z5482,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6280,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3303 126),Z7018,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4899 u60 60) u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1378,(R Z5615 u60 60),Z1378,Z1378⟩,⟨(R u43 Z2251 43),Z6518,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3546,(R Z7248 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4246 u60 60),Z7613,(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R (R Z5254 u100 100) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z5855 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6750,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),(R Z4584 u60 60),(R Z7762 u28 28),(R u7 Z315 7)⟩,⟨Z1044,(R Z5393 u117 117),Z1044,Z1044⟩,⟨Z1893,Z6100,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6890,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,(R Z4811 u60 60),Z472,Z472⟩,⟨(R Z1207 u20 20),(R Z5513 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2052 u48 48),Z6382,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3352,(R Z7085 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z620,Z4956,Z620,Z620⟩,⟨(R u84 Z1425 84),(R Z5655 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2344 u110 110),(R Z6556 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3665,Z7268,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4346,Z7656,(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z5298,Z897,Z897⟩,⟨Z1731,Z5976,Z1731,Z1731⟩,⟨Z2738,Z6806,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z332 71),(R Z4693 u117 117),Z7800,(R u71 Z332 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5423 u93 93),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1931,Z6152,Z1931,Z1931⟩,⟨(R u121 Z2961 121),Z6911,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z492,Z4833,Z492,Z492⟩,⟨(R u57 Z1242 57),(R (R Z5540 u60 60) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),Z6424,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,Z7138,Z3390,Z3390⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5010 u60 60),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1458,(R (R Z5698 u100 100) u117 117),Z1458,Z1458⟩,⟨(R u112 Z2488 112),Z6610,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3895,Z7337,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u60 60),(R Z7526 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z748 71),Z5203,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u93 93),(R Z5745 u60 60),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2570,Z6674,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4437,Z7715,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),(R Z5335 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1771,Z6016,Z1771,Z1771⟩,⟨(R u63 Z2839 63),(R Z6843 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4748,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R Z5451 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u110 110),Z6224,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3195 126),(R Z6995 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u140 140),Z4865,(R (R (R Z571 u16 16) u28 28) u140 140),(R (R (R Z571 u16 16) u28 28) u140 140)⟩,⟨(R Z1336 u94 94),(R Z5593 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 Z2194 43),Z6484,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3498,Z7208,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,(R Z4206 u100 100),Z7581,Z35⟩,⟨Z811,(R (R Z5231 u93 93) u117 117),Z811,Z811⟩,⟨(R u80 Z1649 80),(R (R Z5784 u60 60) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2640 116),Z6724,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z295,(R (R Z4506 u60 60) u100 100),(R Z7745 u28 28),Z295⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5361 u60 60) u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1827,(R Z6062 u28 28),Z1827,Z1827⟩,⟨(R u116 Z2905 116),Z6868,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z443,Z4793,Z443,Z443⟩,⟨Z1177,(R Z5486 u60 60),Z1177,Z1177⟩,⟨(R u71 Z2016 71),Z6352,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z7028,Z3317,Z3317⟩⟩,⟨⟨Z588,Z4927,Z588,Z588⟩,⟨Z1386,Z5629,Z1386,Z1386⟩,⟨(R u112 Z2287 112),Z6532,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3613,(R Z7252 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4271,Z7624,(R u65 Z67 65)⟩,⟨Z864,Z5260,Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z5863 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2694 116),Z6756,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4633 u117 117),Z7769,(R u71 Z319 71)⟩,⟨(R Z1070 u93 93),Z5405,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1898,Z6120,Z1898,Z1898⟩,⟨(R u121 Z2949 121),Z6894,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z480,(R Z4816 u93 93),Z480,Z480⟩,⟨(R u84 Z1213 84),(R Z5518 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u112 Z2058 112),Z6392,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3359,Z7107,Z3359,Z3359⟩⟩,⟨⟨Z629,Z4963,Z629,Z629⟩,⟨(R u84 Z1429 84),(R (R Z5661 u60 60) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,(R Z6568 u28 28),Z2401,Z2401⟩,⟨Z3690,Z7274,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z156,(R Z4364 u60 60),Z7668,Z156⟩,⟨(R u84 Z903 84),(R Z5305 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1743,Z5984,Z1743,Z1743⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6811,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4703 u60 60),Z7818,(R u7 Z337 7)⟩,⟨Z1106,(R (R Z5429 u60 60) u93 93),Z1106,Z1106⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6178,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6920,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u43 Z500 43),(R Z4838 u100 100),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u57 Z1253 57),(R Z5560 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z6434,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3417,Z7153,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z689 80),Z5018,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z5703 u60 60) u100 100) u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6620,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨(R Z3967 u60 60),(R Z7357 u28 28),(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,Z7531,(R u65 Z23 65)⟩,⟨(R u112 (R u80 Z788 80) 112),(R Z5208 u93 93),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R Z1604 u127 127),Z5763,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6690,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z267,(R Z4462 u60 60),Z7729,Z267⟩,⟨(R u84 Z998 84),Z5344,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,Z6028,Z1788,Z1788⟩,⟨Z2858,Z6848,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z405 1),Z4774,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1148 7),Z5461,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6248,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3204 126),(R Z7000 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z576,(R Z4879 u117 117),Z576,Z576⟩,⟨(R Z1340 u94 94),Z5598,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u43 Z2207 43),Z6500,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3505,Z7222,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R Z7591 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z825 1),Z5241,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,(R Z5826 u60 60),Z1659,Z1659⟩,⟨(R u116 Z2646 116),Z6731,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4535,(R Z7750 u28 28),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5371 u60 60),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1836,Z6072,Z1836,Z1836⟩,⟨(R u116 Z2911 116),Z6877,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z454,(R Z4797 u60 60),Z454,Z454⟩,⟨Z1196,(R Z5497 u60 60),Z1196,Z1196⟩,⟨(R u71 Z2022 71),(R Z6362 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7046,Z3321,Z3321⟩⟩,⟨⟨Z596,Z4939,Z596,Z596⟩,⟨Z1390,(R Z5641 u60 60),Z1390,Z1390⟩,⟨Z2310,(R Z6540 u28 28),Z2310,Z2310⟩,⟨Z3641,Z7257,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4295,Z7639,(R u65 Z71 65)⟩,⟨Z883,Z5271,Z883,Z883⟩,⟨Z1706,Z5954,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6761,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4644 u60 60),Z7778,(R u71 Z324 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5410 u60 60),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1919,(R Z6130 u28 28),Z1919,Z1919⟩,⟨(R u121 Z2953 121),Z6898,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,(R (R Z4822 u93 93) u117 117),Z484,Z484⟩,⟨Z1223,(R (R Z5526 u93 93) u100 100),Z1223,Z1223⟩,⟨(R u112 Z2071 112),Z6406,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3376,(R Z7128 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z649 u93 93),(R Z4987 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1433,(R Z5669 u100 100),Z1433,Z1433⟩,⟨(R u63 Z2417 63),Z6584,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3756,Z7282,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4390 u93 93),(R Z7690 u28 28),(R Z164 u20 20)⟩,⟨Z908,(R Z5313 u93 93),Z908,Z908⟩,⟨Z1756,(R Z5992 u28 28),Z1756,Z1756⟩,⟨(R u126 Z2815 126),(R Z6819 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4716 u60 60) u117 117),Z7824,(R u7 Z344 7)⟩,⟨Z1118,Z5435,Z1118,Z1118⟩,⟨Z1954,Z6192,Z1954,Z1954⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z525,(R Z4844 u100 100),Z525,Z525⟩,⟨(R u121 Z1271 121),(R (R Z5564 u60 60) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6448,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3425,Z7158,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),(R Z5034 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5712,Z1553,Z1553⟩,⟨Z2507,Z6634,Z2507,Z2507⟩,⟨Z3986,Z7367,Z3986,Z3986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4010,Z7505,(R u1 Z7 1)⟩,⟨(R u80 (R u71 Z733 71) 80),(R Z5049 u60 60),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u63 Z1563 63),(R Z5730 u60 60),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2518 57),Z6644,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4406 u93 93) u117 117),Z7697,(R Z189 u100 100)⟩,⟨(R Z938 u20 20),Z5322,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1761 u100 100),Z6002,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2826,Z6833,Z2826,Z2826⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4736,Z7837,(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1127 u94 94),(R Z5441 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,Z6206,Z1963,Z1963⟩,⟨(R u116 Z3106 116),Z6978,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z545 u107 107),Z4853,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R Z5579 u60 60) u93 93),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2166,Z6462,Z2166,Z2166⟩,⟨Z3445,(R Z7178 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4092,Z7547,(R u65 Z28 65)⟩,⟨(R u80 Z798 80),Z5219,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5775 u117 117),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2611,Z6713,Z2611,Z2611⟩⟩,⟨⟨Z288,(R Z4490 u100 100),(R Z7737 u28 28),Z288⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5350 u60 60),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6046,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2876 u127 127),Z6858,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4784,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z5469 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6268,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z7013,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z581,(R Z4892 u60 60),Z581,Z581⟩,⟨Z1372,Z5612,Z1372,Z1372⟩,⟨Z2242,Z6512,Z2242,Z2242⟩,⟨Z3522,Z7241,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4239 u117 117),Z7597,(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R Z5248 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1677 1),(R Z5835 u60 60),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2655,Z6744,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z309 7),Z4571,(R Z7756 u28 28),(R u7 Z309 7)⟩,⟨Z1027,Z5379,Z1027,Z1027⟩,⟨Z1879,Z6084,Z1879,Z1879⟩,⟨(R u116 Z2921 116),Z6887,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z464,Z4807,Z464,Z464⟩,⟨(R Z1204 u20 20),(R (R Z5509 u93 93) u100 100),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2036,Z6374,Z2036,Z2036⟩,⟨Z3326,Z7061,Z3326,Z3326⟩⟩,⟨⟨Z612,(R Z4948 u117 117),Z612,Z612⟩,⟨(R u84 Z1422 84),(R (R Z5648 u60 60) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2332,(R Z6550 u28 28),Z2332,Z2332⟩,⟨Z3651,Z7265,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4322 u100 100),(R Z7649 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),(R Z5288 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1724,Z5964,Z1724,Z1724⟩,⟨Z2731,(R Z6796 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z329 71),Z4682,Z7793,(R u71 Z329 71)⟩,⟨Z1088,(R (R Z5419 u93 93) u100 100),Z1088,Z1088⟩,⟨Z1924,Z6144,Z1924,Z1924⟩,⟨(R u121 Z2958 121),(R Z6907 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z489,Z4828,Z489,Z489⟩,⟨Z1232,(R Z5534 u93 93),Z1232,Z1232⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6418,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3385,(R Z7133 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z4999 u100 100),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 Z2485 112),Z6602,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3854,(R Z7322 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4036 u117 117),Z7518,(R u1 Z16 1)⟩,⟨(R u71 Z742 71),(R Z5196 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1574,(R Z5741 u60 60),Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z6660,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4416 u60 60) u93 93),Z7708,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R Z5330 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨(R u63 Z2833 63),(R Z6840 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4743,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1135 7),(R Z5448 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1972 u110 110),Z6216,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 Z3117 116),(R Z6992 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z555,Z4862,Z555,Z555⟩,⟨Z1317,(R Z5587 u100 100),Z1317,Z1317⟩,⟨(R Z2185 u110 110),Z6476,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3488,Z7203,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4197 u93 93),Z7561,(R u65 Z32 65)⟩,⟨(R u112 (R u80 Z803 80) 112),(R Z5225 u93 93),(R u112 (R u80 Z803 80) 112),(R u112 (R u80 Z803 80) 112)⟩,⟨(R u80 Z1638 80),Z5780,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2632,Z6719,Z2632,Z2632⟩⟩,⟨⟨Z292,(R (R Z4499 u100 100) u117 117),(R Z7742 u28 28),Z292⟩,⟨(R u84 Z1008 84),(R Z5358 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,Z6056,Z1822,Z1822⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6864,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),Z4788,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z5483,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6284,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u112 Z3304 112) 126),Z7019,(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨(R u80 Z585 80),(R Z4901 u60 60),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1379,Z5626,Z1379,Z1379⟩,⟨Z2257,Z6520,Z2257,Z2257⟩,⟨Z3547,(R Z7249 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4248 u60 60),Z7614,(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R Z5255 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5857 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6753,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z4630,(R Z7763 u28 28),(R u7 Z316 7)⟩,⟨Z1046,Z5394,Z1046,Z1046⟩,⟨Z1894,Z6104,Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R Z6891 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,(R Z4813 u93 93),Z473,Z473⟩,⟨(R Z1208 u20 20),(R Z5515 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2053,Z6384,Z2053,Z2053⟩,⟨Z3353,Z7088,Z3353,Z3353⟩⟩,⟨⟨Z621,Z4958,Z621,Z621⟩,⟨Z1426,(R Z5658 u100 100),Z1426,Z1426⟩,⟨(R Z2345 u110 110),(R Z6558 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3668,Z7271,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4354 u117 117),Z7659,(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,(R Z5301 u60 60),Z899,Z899⟩,⟨Z1734,Z5978,Z1734,Z1734⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6807,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4695 u117 117),Z7808,(R u71 Z333 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5425 u93 93),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1937,Z6160,Z1937,Z1937⟩,⟨(R u121 Z2962 121),Z6912,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z4834 u117 117),Z493,Z493⟩,⟨(R u57 Z1244 57),(R Z5545 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),Z6428,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,Z7145,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z679 80),Z5013,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1459,(R Z5699 u100 100),Z1459,Z1459⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6612,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3915,Z7346,Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4044 u60 60),(R Z7527 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z749 71),(R Z5204 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5747 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6676,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4451,Z7723,(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R (R Z5336 u93 93) u117 117),Z958,Z958⟩,⟨(R u43 Z1773 43),Z6018,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u63 Z2842 63),(R Z6844 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4749 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R (R Z5452 u60 60) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6232,Z1977,Z1977⟩,⟨(R u126 Z3197 126),(R Z6996 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4866 u60 60),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1337 u94 94),(R (R Z5594 u100 100) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u43 Z2196 43),Z6492,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3500,Z7210,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4208 u100 100),(R Z7588 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R Z5232 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u80 Z1651 80),(R Z5786 u60 60),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2642 116),Z6725,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z296,Z4524,(R Z7747 u28 28),Z296⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5367,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1829,(R Z6064 u28 28),Z1829,Z1829⟩,⟨Z2908,Z6870,Z2908,Z2908⟩⟩,⟨⟨Z446,Z4794,Z446,Z446⟩,⟨Z1182,Z5494,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6356,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,Z7031,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z589 80),Z4932,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1387,(R Z5630 u60 60),Z1387,Z1387⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6534 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3633,(R Z7253 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4272,Z7627,(R u65 Z68 65)⟩,⟨Z871,Z5262,Z871,Z871⟩,⟨(R u65 Z1701 65),(R (R Z5864 u60 60) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6757,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4634 u117 117),Z7771,(R u71 Z320 71)⟩,⟨(R Z1072 u117 117),(R Z5406 u60 60),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1899,Z6124,Z1899,Z1899⟩,⟨(R u121 Z2950 121),Z6895,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z481,(R Z4818 u93 93),Z481,Z481⟩,⟨(R u84 Z1219 84),(R (R Z5519 u60 60) u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2059,Z6398,Z2059,Z2059⟩,⟨Z3372,(R Z7108 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z632,(R Z4969 u93 93),Z632,Z632⟩,⟨Z1430,(R Z5666 u100 100),Z1430,Z1430⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6572,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3691,Z7275,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4376 u93 93) u100 100),Z7669,Z159⟩,⟨(R u84 Z904 84),(R Z5307 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1744,Z5986,Z1744,Z1744⟩,⟨(R u126 Z2809 126),Z6813,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4709 u117 117),Z7819,(R u7 Z338 7)⟩,⟨Z1108,(R Z5431 u100 100),Z1108,Z1108⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6180,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u43 Z503 43),(R Z4839 u100 100),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u57 Z1254 57),(R Z5561 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2136,Z6436,Z2136,Z2136⟩,⟨Z3420,Z7154,Z3420,Z3420⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5019 u60 60),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5705 u60 60) u100 100),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u112 (R u80 Z2499 80) 112),Z6626,(R u112 (R u80 Z2499 80) 112),(R u112 (R u80 Z2499 80) 112)⟩,⟨Z3974,(R Z7358 u28 28),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4068 u93 93),Z7532,(R u65 Z24 65)⟩,⟨(R u80 Z790 80),Z5209,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5764 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2589 116),Z6692,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z268,(R Z4464 u60 60),(R Z7733 u28 28),Z268⟩,⟨(R u84 Z999 84),Z5346,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1803,Z6030,Z1803,Z1803⟩,⟨(R (R Z2872 u117 117) u127 127),Z6849,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4778,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R Z5462 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6252,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7001,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4881 u60 60),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1341,Z5602,Z1341,Z1341⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z6502,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3506,Z7227,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4230,(R Z7592 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z828 1),(R Z5243 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1663 1),(R Z5828 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2647 116),(R Z6738 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4539 u117 117),(R Z7751 u28 28),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5374,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1839 u52 52) u164 164),Z6074,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨Z2914,Z6878,Z2914,Z2914⟩⟩,⟨⟨Z456,(R Z4799 u93 93),Z456,Z456⟩,⟨Z1197,(R Z5499 u117 117),Z1197,Z1197⟩,⟨(R u71 Z2023 71),(R Z6364 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,Z7047,Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z4940 u100 100),Z599,Z599⟩,⟨Z1391,(R Z5643 u117 117),Z1391,Z1391⟩,⟨Z2313,(R Z6542 u28 28),Z2313,Z2313⟩,⟨Z3642,Z7258,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z87,(R Z4299 u117 117),(R Z7643 u28 28),Z87⟩,⟨Z884,Z5272,Z884,Z884⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6769 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4674,Z7779,(R u71 Z325 71)⟩,⟨Z1076,(R Z5412 u117 117),Z1076,Z1076⟩,⟨(R Z1920 u117 117),(R Z6132 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2954 121),Z6900,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z485,(R Z4823 u93 93),Z485,Z485⟩,⟨Z1224,(R (R Z5527 u93 93) u100 100),Z1224,Z1224⟩,⟨Z2072,Z6408,Z2072,Z2072⟩,⟨Z3378,(R Z7129 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z650 u93 93),(R Z4989 u60 60),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1434 84),(R (R Z5670 u60 60) u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6586,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3820,Z7283,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4392 u93 93),(R Z7692 u28 28),(R Z165 u20 20)⟩,⟨Z909,Z5314,Z909,Z909⟩,⟨Z1757,Z5994,Z1757,Z1757⟩,⟨(R u126 Z2816 126),Z6822,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4722 u60 60),Z7826,(R u71 Z361 71)⟩,⟨Z1121,Z5437,Z1121,Z1121⟩,⟨Z1956,(R Z6194 u28 28),Z1956,Z1956⟩,⟨(R u121 Z3048 121),Z6964,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z540,(R (R Z4845 u100 100) u117 117),Z540,Z540⟩,⟨(R u121 Z1276 121),(R Z5572 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6452,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3427,Z7163,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),Z5042,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,(R Z5713 u117 117),Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z6636,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z3996 u93 93),Z7379,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42111 ok42111)
