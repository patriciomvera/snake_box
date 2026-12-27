import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s40471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 936849889374634032) (lf 57349)) (node (lf 53328528777241) (lf 981870486714122268) (lf 53328528777241) (lf 53328528777241)) (node (lf 42336097181763) (lf 9150621008329054142554) (lf 42336097181763) (lf 42336097181763)) (node (lf 13060754226330580041762) (lf 855760899175350284) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 352267) (lf 864793387331960843) (lf 352267) (lf 352267)) (node (lf 101166882275492) (lf 9150566939844758159404) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921869) (lf 134700510019610) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574767) (lf 936849887495585812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 1116994970222919738) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085556881) (lf 630578716770140168) (lf 123709085556881) (lf 123709085556881)) (node (lf 140754200461496) (lf 855768595756744730) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12416393367) (lf 9150449835259330035736) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 1035944469373550664) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 891813890416492552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 891817184522125344) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 1008889885857349643) (lf 107764488405060) (lf 1204359)) (node (lf 3422904355) (lf 9371900838335818137628) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182403) (lf 9150666050922397696102) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 765688909446594572) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552966797) (lf 1035933474257109003) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 112155286896692) (lf 102816082649251) (lf 102816082649251)) (node (lf 990906280989769924) (lf 1103496268921569316) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114718383) (lf 6272586621870053474326) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 1117024657037197323) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 9150620990736868098106) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 7453151213295266594824) (lf 14295916691) (lf 14295916691)) (node (lf 140754603065534) (lf 8191120065332397817882) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 120407060603027) (lf 9150503878454858579992) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732696719070832476190) (lf 1117018059967332424) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832804045) (lf 7453376393276635529224) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 1008892087498440732) (lf 882809987549134910) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 918828887084269612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736546106405347334) (lf 134699302060040) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143297191) (lf 7674737324360576057356) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 136347495497739) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 1080980466318344244) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1103503966308384816) (lf 14027448523) (lf 14027448523)) (node (lf 140753663541456) (lf 828753600967917590) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 117108525703317) (lf 774702703623634968) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140413874196) (lf 8265096213702441074752) (lf 29140413874196) (lf 29140413874196)) (node (lf 14295802005) (lf 693629116385280008) (lf 14295802005) (lf 14295802005)) (node (lf 3187075) (lf 891797395594592282) (lf 3187075) (lf 3187075))) (node (node (lf 15944663597068) (lf 9150593950447406153752) (lf 15944663597068) (lf 15944663597068)) (node (lf 17114325151) (lf 9150611993433217990732) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862875) (lf 6493920523659648335884) (lf 140202833862875) (lf 140202833862875)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 936859780147445834) (lf 319495)) (node (lf 15503515811) (lf 1080958476085690412) (lf 15503515811) (lf 15503515811)) (node (lf 468418346611146760) (lf 1103489670777962516) (lf 468418346611146760) (lf 468418346611146760)) (node (lf 13282160193960349040712) (lf 882786895388737556) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2214731789) (lf 1117009263874179083) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1117018059967332404) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 1103496271069052996) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 936849887629803542) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 837753098406936600) (lf 10671562903) (lf 10671562903)) (node (lf 104465551376534) (lf 9371954901322555981888) (lf 104465551376534) (lf 104465551376534)) (node (lf 1843353) (lf 828753600028393480) (lf 1843353) (lf 1843353)) (node (lf 3244301) (lf 891806189405683744) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1035913683047710748) (lf 2080595991) (lf 2080595991)) (node (lf 140750441873584) (lf 8486529211176512684116) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510329936) (lf 693631310576697356) (lf 6510329936) (lf 6510329936)) (node (lf 3260753) (lf 8781650069469870669862) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548869) (lf 123154362793995) (lf 7305766433879904206896) (lf 548869)) (node (lf 53328528744465) (lf 1080949679992668188) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042021443) (lf 9372063002007264231514) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 936825693675978764) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 981886979388424203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 9150620983040286703660) (lf 101166882259080) (lf 101166882259080)) (node (lf 43985633099788) (lf 16443179040) (lf 43985633099788) (lf 43985633099788)) (node (lf 110621361578709332299202606) (lf 7305793440084505690132) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5570207763) (lf 1035953265466703883) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 8265096210403906191418) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 7231754255613330292744) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17181868252) (lf 936833390257373210) (lf 17181868252) (lf 17181868252))) (node (node (lf 12416393353) (lf 981868287690866712) (lf 12416393353) (lf 12416393353)) (node (lf 104466155454618) (lf 1008926169741606984) (lf 104466155454618) (lf 104466155454618)) (node (lf 999920078253867210) (lf 101164197412872) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 1071961172301299744) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 1116976278524854279) (lf 108864000032838) (lf 1597587)) (node (lf 15235063971) (lf 9150566931048665137180) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1103463281693196296) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788124324) (lf 792710507210866700) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 918828892453732493) (lf 112159246352456) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417261) (lf 125351037042740) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 1103478676869480486) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856913489) (lf 7453178242589612261398) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190542357) (lf 6862891440528599253016) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 918839882200711232) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569923) (lf 675614713043927048) (lf 14698569923) (lf 14698569923)) (node (lf 17249067257) (lf 8191147086930162090010) (lf 17249067257) (lf 17249067257))) (node (node (lf 837756402579759250) (lf 8486457120597125791768) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 140200686117051) (lf 1144040757645852744) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826911) (lf 8781541966586139164680) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 792723701350400036) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 1035913685262712860) (lf 8191246189211708604484) (lf 11074084997)) (node (lf 125905692565667) (lf 8043618180232095678508) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 134702523580428) (lf 15503843527) (lf 15503843527)) (node (lf 130857387475110) (lf 8781587004781436207116) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1302673) (lf 981896874993221643) (lf 1302673) (lf 1302673)) (node (lf 95119165653132) (lf 1026940568519524404) (lf 95119165653132) (lf 95119165653132)) (node (lf 13893198023) (lf 134703463465030) (lf 13893198023) (lf 13893198023)) (node (lf 140753663295664) (lf 8781397859094644441110) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7822122132367603810436) (lf 864774695634239512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416606359) (lf 9150539929242110165056) (lf 12416606359) (lf 12416606359)) (node (lf 1728663) (lf 101164196823048) (lf 1728663) (lf 1728663)) (node (lf 3260675) (lf 936833391868379162) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 9150611964845915668504) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362584112) (lf 9372026965513663807564) (lf 4362584112) (lf 4362584112)) (node (lf 15101321375) (lf 7305577262904345001996) (lf 15101321375) (lf 15101321375)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 1116987273641295883) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 8265060173910305767468) (lf 15503515811) (lf 15503515811)) (node (lf 12175256455500754599946) (lf 1103472078725873686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 828753600833699860) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288473609) (lf 1026940568519524363) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1144050653250650164) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418129) (lf 1103496271203270726) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007269) (lf 7674701301061115166742) (lf 2007269) (lf 2007269))) (node (node (lf 1237139) (lf 8264979098121896673304) (lf 1237139) (lf 1237139)) (node (lf 2039993) (lf 9372062987713613070400) (lf 2039993) (lf 2039993)) (node (lf 16711852185) (lf 7453232278088559411208) (lf 16711852185) (lf 16711852185)) (node (lf 3211535) (lf 101166881308704) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 837755297430192156) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 9150621005030519259220) (lf 5033746499) (lf 5033746499)) (node (lf 15101321437) (lf 6493947545257412608012) (lf 15101321437) (lf 15101321437)) (node (lf 3244383) (lf 792726999885283370) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286739) (lf 702645106632753163) (lf 936845486496284720) (lf 286739)) (node (lf 87046200935750735069642768) (lf 8486421093999130017820) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 9150666047623862812768) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 828752500785184780) (lf 1859779) (lf 1859779))) (node (node (lf 95117487743109) (lf 1116994970222805003) (lf 95117487743109) (lf 95117487743109)) (node (lf 90067113590792198824411146) (lf 981886979388424244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 134705073340448) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194287) (lf 8191246162823429537812) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 1080990363466727526) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 8486484160886587736122) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898653840) (lf 8190984947447971807240) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 69826908110910) (lf 7453223280784909303834) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 85231410240267290920763402) (lf 1080947480969412632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1117012562409111624) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 7674701293364533772296) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 936857579513495584) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 774704900767711243) (lf 111063023288394) (lf 872488965)) (node (lf 15235113123) (lf 9150593952646429409308) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 1103473177297993736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273252903) (lf 936849886958714892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385041) (lf 123151745351687) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 139646433034292) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1103496269055787046) (lf 6376005711) (lf 6376005711)) (node (lf 62129789796432) (lf 891795194289324054) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 46732801122309) (lf 8043483061248158040088) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 1026926274868215872) (lf 3557187603) (lf 3557187603)) (node (lf 5704925204) (lf 7305586267904576503816) (lf 5704925204) (lf 5704925204)) (node (lf 17249018097) (lf 101165405372442) (lf 17249018097) (lf 17249018097))) (node (node (lf 981886983952621714) (lf 8265123213309972791320) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 140200686117039) (lf 8486457149184428113996) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701855) (lf 999873891047030792) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211569) (lf 7674737337554715590692) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 1144000075715018763) (lf 936856481612562500) (lf 13221601413)) (node (lf 125905692565637) (lf 8043645201829859950636) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1103503963892465676) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 7231799298206673846292) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433735) (lf 1117004865827602443) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 1144034160575987764) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 16443179112) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 7305703369191469744150) (lf 811091) (lf 811091))) (node (node (lf 954848893111279748) (lf 981868287690702872) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12819259559) (lf 8486484164185122619456) (lf 12819259559) (lf 12819259559)) (node (lf 14967005383) (lf 909801896485847048) (lf 14967005383) (lf 14967005383)) (node (lf 3178761) (lf 882795691481792544) (lf 3178761) (lf 3178761))) (node (node (lf 120956816408716) (lf 9372062965723380514840) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115691389105) (lf 8855419056655101018196) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587355) (lf 666609717644263436) (lf 17114587355) (lf 17114587355)) (node (lf 3293511) (lf 882796793409601574) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 9060286516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589991) (lf 9150503889449974857772) (lf 12416589991) (lf 12416589991)) (node (lf 13758980291) (lf 1103489670912180246) (lf 13758980291) (lf 13758980291)) (node (lf 15973761226) (lf 8191120062033862934548) (lf 15973761226) (lf 15973761226))) (node (node (lf 5436219409) (lf 1117012562409111563) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 9150449853951027707962) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 1103496271471706186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 7674737329858134196246) (lf 8523800679) (lf 8523800679))) (node (node (lf 13745439023113) (lf 9150422813661565763608) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 1026932871938015304) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 7453250292487068925960) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 1071953475719790624) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 7822284264148849655836) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 8486511200076538052698) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490641) (lf 7305604284502109274124) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162467) (lf 999900283755282474) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 83571943997464) (lf 104465953521726) (lf 1106053)) (node (lf 2617548835) (lf 8412670146501176623132) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 9371981942711529554020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57181383442500) (lf 8781397853597086302220) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 112711552868493) (lf 981890277923356683) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 954868679756480564) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301381) (lf 134702523777060) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 936830093333495828) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 1117019159478976523) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 8855446063959214129210) (lf 16174686381) (lf 16174686381)) (node (lf 5704933395) (lf 6124985639985762959368) (lf 5704933395) (lf 5704933395)) (node (lf 141304358887615) (lf 6494019610548032061466) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 87421711769747) (lf 8043699234030272217112) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956079) (lf 1080987063388209224) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853149) (lf 7674728314962298044424) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 1071967769371164704) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 85766739034123) (lf 1071971072872398928) (lf 1409392645)) (node (lf 55528357404707) (lf 9150620974244193681436) (lf 55528357404707) (lf 55528357404707)) (node (lf 56629748359235) (lf 1103489669972656136) (lf 56629748359235) (lf 56629748359235)) (node (lf 4058752127208773959718) (lf 7674701295563557027852) (lf 4058752127208773959718) (lf 4058752127208773959718))) (node (node (lf 385035) (lf 126450682888203) (lf 385035) (lf 385035)) (node (lf 26391299260428) (lf 981901273039798324) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731147) (lf 134702523875376) (lf 7449731147) (lf 7449731147)) (node (lf 141303419363537) (lf 1071939182068498454) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86321931657363) (lf 8855139800492854706200) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824099) (lf 1144019866924679232) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 6272586614173472079880) (lf 14295916693) (lf 14295916693)) (node (lf 17248952513) (lf 7305793443383040573466) (lf 17248952513) (lf 17248952513))) (node (node (lf 15944730714125) (lf 9371927857734559154200) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 9150566957436944203852) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357932668928030) (lf 666609712812425228) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162431) (lf 828759099599880230) (lf 3162431) (lf 3162431)))) (node (node (node (lf 7231862348606289805445) (lf 94562832187399) (lf 936857581124190278) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 981879282807144492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 1103472078591655956) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642341) (lf 7231817312605183361044) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695919) (lf 1026937269984591883) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1117015860944044084) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 1103496270666399806) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 855785094336987158) (lf 2007267) (lf 2007267))) (node (node (lf 1252017190694215686) (lf 1080947480969248792) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 104465954128038) (lf 8412724209487914467392) (lf 104465954128038) (lf 104465954128038)) (node (lf 1843413) (lf 7231862342004387381256) (lf 1843413) (lf 1843413)) (node (lf 3293449) (lf 891803990382395424) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 85766739230748) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 8486511196778003169364) (lf 106115624272048) (lf 106115624272048)) (node (lf 17114587295) (lf 7010438364923710062604) (lf 17114587295) (lf 17114587295)) (node (lf 3244363) (lf 8781541983078813581350) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10268844169) (lf 136347495333895) (lf 10268844169) (lf 10268844169)) (node (lf 11879620745) (lf 8265123224305089069100) (lf 11879620745) (lf 11879620745)) (node (lf 14698504387) (lf 134700241584150) (lf 14698504387) (lf 14698504387)) (node (lf 130857051963562) (lf 855785094202769428) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 11879456905) (lf 1026943867054456843) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 1008908577555415098) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573325) (lf 134706147213416) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121139304) (lf 999881587628425238) (lf 8121139304) (lf 8121139304))) (node (node (lf 17593863929864) (lf 8043645190834743672856) (lf 17593863929864) (lf 17593863929864)) (node (lf 34088820293658) (lf 1144026463994478664) (lf 34088820293658) (lf 34088820293658)) (node (lf 50033282596890) (lf 7453277314084833198088) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162391) (lf 111063023042592) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459926) (lf 8855301932278463594524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161633475) (lf 8855464095949909688410) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 8781343810401557757964) (lf 1859683) (lf 1859683)) (node (lf 3342703) (lf 891806191687614506) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 90117) (lf 83571943604235) (lf 999900284157935664) (lf 90117)) (node (lf 53328528777233) (lf 1008892084880998428) (lf 53328528777233) (lf 53328528777233)) (node (lf 55530236715075) (lf 9371981937213971415130) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504023779) (lf 882782497342226444) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 102263641669690) (lf 614411) (lf 614411)) (node (lf 96768164659336) (lf 9150593961442522431532) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 134701180551200) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291503) (lf 999900282278887444) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 1117015860944044043) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 1144016568389795898) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178579089) (lf 6124949611188743929864) (lf 132505178579089) (lf 132505178579089)) (node (lf 2105589) (lf 882790193923620890) (lf 2105589) (lf 2105589))) (node (node (lf 101715094446217) (lf 9371810764144247308312) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911211163) (lf 1080980466318344264) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 909828288926007304) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 909831583300042784) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 1026904286984699928) (lf 909835988728627270) (lf 1335431)) (node (lf 11208532131) (lf 8265123215508996046876) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 9372063008604333998182) (lf 125908377247941) (lf 125908377247941)) (node (lf 134155788370116) (lf 828759097855049740) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 774704907479523460) (lf 1080969471201902603) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550791339) (lf 116553870278708) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 1103503965503078436) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773452495) (lf 6493947550754970746902) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29139004465171) (lf 1144046255204073483) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 9371981919621785370682) (lf 16174817457) (lf 16174817457)) (node (lf 1794259) (lf 7674512142180183867400) (lf 1794259) (lf 1794259)) (node (lf 140754602934462) (lf 828759098794573850) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 120409073885339) (lf 8043735262827291246616) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575611) (lf 1144039658134208584) (lf 12953575611) (lf 12953575611)) (node (lf 14832803997) (lf 7674737322161552801800) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 828755800930730020) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 1008892084880637963) (lf 936853183077679166) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 1008900880973856812) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736546106338197510) (lf 1103512759717183496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857387704518) (lf 891789699013197836) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 647215) (lf 139647037456456) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 1117009263874179124) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 134701986414640) (lf 14027448519) (lf 14027448519)) (node (lf 140753663541424) (lf 7305658333195195957270) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 117108257235077) (lf 7527046284777389129752) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557064724) (lf 8412670166292385923136) (lf 3557064724) (lf 3557064724)) (node (lf 9003002017000365523092) (lf 747672307484590088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 7674755346455666966554) (lf 3195139) (lf 3195139))) (node (node (lf 17594132365324) (lf 9371954879332323426328) (lf 17594132365324) (lf 17594132365324)) (node (lf 9371810785588751483038) (lf 8855473095452583051340) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025195679) (lf 828743704692031500) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178821) (lf 891813892429758502) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 1035922479140667403) (lf 999913473465630800) (lf 581639)) (node (lf 1433767) (lf 1116987273641525292) (lf 1433767) (lf 1433767)) (node (lf 1663051) (lf 1103496267847827476) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 891794094777696276) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 3288473613) (lf 1144030862041055243) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1080990361923141684) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 1103503967650562116) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 101165136936982) (lf 1728691) (lf 1728691))) (node (node (lf 10671562903) (lf 7527109335172172431384) (lf 10671562903) (lf 10671562903)) (node (lf 1581241) (lf 9150611986836148224064) (lf 1581241) (lf 1581241)) (node (lf 2039961) (lf 7010510420318724866056) (lf 2039961) (lf 2039961)) (node (lf 3260685) (lf 936842186350477344) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 1080949679992504348) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 8855464092651374805076) (lf 1597507) (lf 1597507)) (node (lf 6510329888) (lf 6051225687487578062860) (lf 6510329888) (lf 6510329888)) (node (lf 3342673) (lf 1071947978162110502) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 126452897726475) (lf 882802290967740464) (lf 155659)) (node (lf 53330676293657) (lf 1116978477548503068) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412161093) (lf 9150612004428334268512) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 999876089398689804) (lf 1892579) (lf 1892579))) (node (node (lf 81000833945388945089052676) (lf 1035930175722176523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 9150666019036560490540) (lf 1400875) (lf 1400875)) (node (lf 42336164282380) (lf 134703328296992) (lf 42336164282380) (lf 42336164282380)) (node (lf 16175194343) (lf 882786897804951572) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 1117018059967332359) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 8855392020763685584954) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080978823360118928) (lf 7305541231908302716936) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2089087) (lf 84669374922778) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 1008889885857742872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 104466155389082) (lf 1026940568519524424) (lf 104466155389082) (lf 104466155389082)) (node (lf 999920078253867162) (lf 1071957875511640072) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277083) (lf 891820483057057824) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 1116976279532273688) (lf 1071965575314260038) (lf 1597603)) (node (lf 11476983971) (lf 8412724189696705167388) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 1103464381204840456) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 882806691430170636) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 116557292929096) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131685) (lf 126450682888244) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 134702523793446) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 101165136347158) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 7084252369413516525592) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 954868679756546112) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (node (lf 17249067249) (lf 891813891624452122) (lf 17249067249) (lf 17249067249))) (node (node (lf 981871590655615122) (lf 8855392002071987912728) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575599) (lf 1117024657037197384) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034767) (lf 7674755336560062316552) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 891813892295540772) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 1035913683047514123) (lf 891820485338775620) (lf 13221568645)) (node (lf 11611185285) (lf 9150422824656682041388) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 1103489670241091596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071983720075411622) (lf 1071933684510949388) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433745) (lf 1008918473160097803) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 1035947767908483124) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966972619) (lf 134703731900490) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 6494019608349008805910) (lf 974947) (lf 974947))) (node (node (lf 954848893111279762) (lf 83567715975192) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819308711) (lf 9371900858127027437632) (lf 12819308711) (lf 12819308711)) (node (lf 1827015) (lf 855758700152094728) (lf 1827015) (lf 1827015)) (node (lf 3293443) (lf 8781587012478017601562) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 8855473066865280729112) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362584096) (lf 9372062994310682837068) (lf 4362584096) (lf 4362584096)) (node (lf 140202833862863) (lf 7453151215494289850380) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211591) (lf 101166210678822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 1144008871808172043) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 8412634126500250615852) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 1103473178237517846) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878251) (lf 7305658332095684329492) (lf 16040878251) (lf 16040878251))) (node (node (lf 5435957257) (lf 1035947770123173978) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 864793387868880954) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 1103503967784779846) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007253) (lf 7305793441184017317910) (lf 2007253) (lf 2007253))) (node (node (lf 1302679) (lf 8412553050711841521688) (lf 1302679) (lf 1302679)) (node (lf 16711622809) (lf 954875276826345544) (lf 16711622809) (lf 16711622809)) (node (lf 16711950489) (lf 7674593206973476683784) (lf 16711950489) (lf 16711950489)) (node (lf 3244303) (lf 891809487940616224) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 8043618171436002656284) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 9150666041026793046100) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 828747003226963980) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277151) (lf 891813892698193962) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 837753097467133963) (lf 882809992917844030) (lf 548883)) (node (lf 87046201075363972919820304) (lf 8855355975473992138780) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021381) (lf 9372026976508780085344) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859747) (lf 738667311682322444) (lf 1859747) (lf 1859747))) (node (node (lf 112709673787525) (lf 1144016568389681163) (lf 112709673787525) (lf 112709673787525)) (node (lf 10994466657705893576714) (lf 1008908577555300404) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849541) (lf 16442523680) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735783) (lf 891794097059708948) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 1080990361923141643) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 8855419042361449857082) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 630578721601978376) (lf 1728595) (lf 1728595)) (node (lf 69826907979838) (lf 6272640667264605274138) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 85232590831888008332066826) (lf 1116976278525247512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244527) (lf 1144034160575987784) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 855758702970912776) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 108858631045152) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 85765396856843) (lf 1071967774337515594) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 9371954881531346681884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 1103478674856214536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 999900281742016524) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 125353386082376) (lf 647185) (lf 647185)) (node (lf 26391299309604) (lf 1008918473160097844) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449747535) (lf 134701315325990) (lf 7449747535) (lf 7449747535)) (node (lf 62129789796400) (lf 909809593067241494) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 83417800140907063963435012) (lf 8264843990133075312664) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 1035933474257174592) (lf 1532083) (lf 1532083)) (node (lf 46734747664404) (lf 7674521149379438624776) (lf 46734747664404) (lf 46734747664404)) (node (lf 17249018081) (lf 7453340374375221149722) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 8412697165899917639704) (lf 1286173) (lf 1286173)) (node (lf 140200686117023) (lf 8855392030659290234956) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451407) (lf 1071931485487693832) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 891802893152731172) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 94561490010123) (lf 999906876395864132) (lf 11074183301)) (node (lf 1026915284114751620) (lf 9150449846254446313516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 134699570495500) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 7305586274501646270484) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695879) (lf 1144026463994478603) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 1026943867054456884) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 134706147819630) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 7453277321781414592534) (lf 811059) (lf 811059))) (node (node (lf 10256524826167014998022) (lf 1008889885857579032) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819259543) (lf 8855419045659984740416) (lf 12819259543) (lf 12819259543)) (node (lf 14161600663) (lf 936823494652723208) (lf 14161600663) (lf 14161600663)) (node (lf 3211529) (lf 891802890870751264) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 8043555121041219354652) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744825) (lf 9150566961834990714964) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070879) (lf 8781316788803793485836) (lf 14967070879) (lf 14967070879)) (node (lf 3342663) (lf 7674737338654227218470) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 116553870114827) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 9371864818334892130348) (lf 11879637129) (lf 11879637129)) (node (lf 14698520779) (lf 1103490770423824406) (lf 14698520779) (lf 14698520779)) (node (lf 15973761194) (lf 828759098391920660) (lf 15973761194) (lf 15973761194))) (node (node (lf 9731940489) (lf 1144034160575987719) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 918836583665827898) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 134703731245130) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1684415537923154022) (lf 8191246163922941165590) (lf 1684415537923154022) (lf 1684415537923154022))) (node (node (lf 18143619768329) (lf 9371783742546483036184) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 1035940071326974024) (lf 1531963) (lf 1531963)) (node (lf 51683154083914) (lf 828759097586614280) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178773) (lf 104465953177632) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 8043645193033766928412) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 8855446081551400173658) (lf 13624729795) (lf 13624729795)) (node (lf 15101305041) (lf 7674539165976971395084) (lf 15101305041) (lf 15101305041)) (node (lf 3309929) (lf 101166479114282) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 918817895927611416) (lf 891820490707484740) (lf 1204357)) (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 9150666049822886068324) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57181383442468) (lf 828755799320117260) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 95118293049477) (lf 1008911876090232843) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 981890277923356724) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 1103486373316771876) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 999880488116797460) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 1144040757645852683) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 9150593969139103825978) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 828743704423596040) (lf 1745107) (lf 1745107)) (node (lf 141304358756543) (lf 828755800259641370) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 102815008792731) (lf 8265060162915189489688) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956063) (lf 1117015860944044104) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 8191237149027105013768) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 114356189265952) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 918820090991050763) (lf 122058139566174) (lf 2483134469)) (node (lf 55528894275619) (lf 9150666010240467468316) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027628456416746422278) (lf 1103490769484300296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 4353927054535982366758) (lf 7305793435686459179020) (lf 4353927054535982366758) (lf 4353927054535982366758))) (node (node (lf 647179) (lf 131950455947336) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 1008922871206674484) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1103489672657010736) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363505) (lf 828752501456273430) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117108257235091) (lf 9150287705672744402968) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 8043699256020504772672) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 828747002958528520) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 882790196339834906) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888187405) (lf 8412724187497681911832) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866543) (lf 9150593979034708475980) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913288357382577569822) (lf 6051198665889813790732) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244351) (lf 7305703377987562766374) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1105927) (lf 918828891043889196) (lf 999907975907491910) (lf 1105927)) (node (lf 1324114368157466630) (lf 1008900880974020652) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535120437257) (lf 1103478675661520916) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 7305604288900155785236) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 927837191354318982) (lf 1035944471588290644) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 1144037459110920244) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 134702925938750) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 882806692101259286) (lf 2007251) (lf 2007251))) (node (node (lf 1252017190627065862) (lf 1116976278525083672) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 104465954128022) (lf 8486511185782886891584) (lf 104465954128022) (lf 104465954128022)) (node (lf 2040021) (lf 7305649318299359805448) (lf 2040021) (lf 2040021)) (node (lf 3326217) (lf 91266444738592) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 981870486713958428) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231119024) (lf 8855446078252865290324) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9371954918371161129118) (lf 7305586270103599759372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178833) (lf 936839988938145830) (lf 3178833) (lf 3178833)))) (node (node (node (lf 684626317392527492) (lf 136348502523956) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416491657) (lf 8412697176895033917484) (lf 12416491657) (lf 12416491657)) (node (lf 981897982156300482) (lf 1103512760656707606) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1957999) (lf 882806691967041556) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 1035951068658057312) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446959) (lf 1026922976333332538) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595533) (lf 5460866824533992112136) (lf 132505178595533) (lf 132505178595533)) (node (lf 991350) (lf 1071939182069088278) (lf 991350) (lf 991350))) (node (node (lf 10268893333) (lf 8412580072309605793816) (lf 10268893333) (lf 10268893333)) (node (lf 34088820228122) (lf 981901273039798344) (lf 34088820228122) (lf 34088820228122)) (node (lf 122610379350219) (lf 792708308187611144) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 114361557975072) (lf 3211543) (lf 3211543))) (node (node (lf 53328528793629) (lf 9150449837458353291292) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235375299) (lf 9150612001129799385178) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 765688905285763084) (lf 6913040483) (lf 6913040483)) (node (lf 3162487) (lf 882806693846089776) (lf 3162487) (lf 3162487)))))) (node (node (node (node (node (lf 155653) (lf 112159246352395) (lf 101166881767472) (lf 155653)) (node (lf 53330676293661) (lf 1026906483658915868) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128323) (lf 9150666044325327929434) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876195) (lf 891789696731185164) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 918836583665713163) (lf 1155085) (lf 1155085)) (node (lf 101166211170440) (lf 9371954890327439704108) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 134701314785312) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143398363182) (lf 101165002719252) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812111379) (lf 1144037459110920203) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 9150503897146556252218) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 6493884492663606050824) (lf 132506252353681) (lf 132506252353681)) (node (lf 2105565) (lf 891797393312579610) (lf 2105565) (lf 2105565))) (node (node (lf 10268876937) (lf 918817891968155672) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 1117009263874179144) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 936849886690279432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 936853181466918944) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 1035911486239457304) (lf 936857586492899398) (lf 1597575)) (node (lf 11476967587) (lf 8486484144393913319452) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 9372063014101892137072) (lf 117111747289221) (lf 117111747289221)) (node (lf 134155788370084) (lf 7305703363693911605260) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 918820095555379332) (lf 1116998268757737483) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550758563) (lf 119852807815220) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769868) (lf 134701181108260) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9372026984762097385646) (lf 828747003898052630) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801122323) (lf 1144050653250650123) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686353) (lf 9150666026733141884986) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 8191020976244990836744) (lf 1728707) (lf 1728707)) (node (lf 1153061708313116862) (lf 7453277323980437848090) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120409073901723) (lf 8265096191712208519192) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405487) (lf 1080990361923141704) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832738461) (lf 8191246156226359771144) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 765702103586127908) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 1026906486007955484) (lf 7453376426261984362564) (lf 9463472261)) (node (lf 11611185315) (lf 1116987273641361452) (lf 11611185315) (lf 11611185315)) (node (lf 13893165251) (lf 1103463281961631756) (lf 13893165251) (lf 13893165251)) (node (lf 130857387704486) (lf 8781541968785162420236) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 81605370723245044590002182) (lf 954875280248963148) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470564) (lf 1144030862041055284) (lf 96768634470564) (lf 96768634470564)) (node (lf 14966989007) (lf 134702926594110) (lf 14966989007) (lf 14966989007)) (node (lf 132507124760752) (lf 7674593214670058078230) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117108525670533) (lf 8043555118842196099096) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819308723) (lf 8486457142587358347328) (lf 12819308723) (lf 12819308723)) (node (lf 1827027) (lf 765686706262507528) (lf 1827027) (lf 1827027)) (node (lf 3227907) (lf 909811794104107034) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 8486529178191163850776) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 9150621000632472748108) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 7010429357724455305228) (lf 15101321423) (lf 15101321423)) (node (lf 3195205) (lf 909828290939273254) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 1116987273641295879) (lf 1071978764487688286) (lf 1122439)) (node (lf 15503581351) (lf 1144008871808401452) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 134700107366420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044872) (lf 936830091722489876) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5435957261) (lf 1008926172358901850) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1117019159478976564) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 134703328591940) (lf 62128917192781) (lf 62128917192781)) (node (lf 134155586912434) (lf 1071957876451164182) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1253527) (lf 7822257240352062128152) (lf 1253527) (lf 1253527)) (node (lf 12953526425) (lf 9150620994035402981440) (lf 12953526425) (lf 12953526425)) (node (lf 16711950549) (lf 7231871349203642138632) (lf 16711950549) (lf 16711950549)) (node (lf 3326221) (lf 999892582073188384) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 1116978477548339228) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 9150611997831264501844) (lf 4765294659) (lf 4765294659)) (node (lf 53332622835744) (lf 6125012663782550487052) (lf 53332622835744) (lf 53332622835744)) (node (lf 3162463) (lf 828759099868315690) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286731) (lf 131950455947275) (lf 7453376415266868084784) (lf 286731)) (node (lf 53330676293649) (lf 1144000075715379228) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505183301) (lf 9371972933313251541088) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 76972793528332) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 1080966172666970123) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841543503907) (lf 9372062976718496792620) (lf 25841543503907) (lf 25841543503907)) (node (lf 43985633050636) (lf 134703462531104) (lf 43985633050636) (lf 43985633050636)) (node (lf 17114734831) (lf 7453376399873705295892) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 1117018060974129252) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 9150539925943575281722) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 7453115184498247565320) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 69826438225983) (lf 828752501724708890) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 1026904284635660312) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 1035947767908483144) (lf 102816283967642) (lf 102816283967642)) (node (lf 999920078253801626) (lf 7231979435594699227144) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 936856480001851424) (lf 3178785) (lf 3178785)))) (node (node (node (lf 873787397950718084) (lf 1116976278524854283) (lf 936859785516154954) (lf 873787397950718084)) (node (lf 15235080355) (lf 8486511165991677591580) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 134699301470216) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616135) (lf 891813890684928012) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 139275) (lf 116553870278667) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 131948912115764) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1103490771497566246) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 855766396733489174) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004465157) (lf 702645109585575960) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 981890277923422272) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 828744803935240200) (lf 1744981) (lf 1744981)) (node (lf 17249067233) (lf 909828290133966874) (lf 17249067233) (lf 17249067233))) (node (node (lf 981886983952629915) (lf 9150539907251877609496) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953575583) (lf 1144046255204073544) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701915) (lf 909801898499457032) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 936849888569327652) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 1080949679992307723) (lf 8781541999571487998020) (lf 10000375941)) (node (lf 15369347237) (lf 864785691287486508) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 1103490769752735756) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243941) (lf 6124994653782087483412) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 1026932874287022156) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 1080983764853276724) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 134704134553680) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 828759098526138390) (lf 974931) (lf 974931))) (node (node (lf 954846693886673028) (lf 918817891967991832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819308695) (lf 8265123235300205346880) (lf 12819308695) (lf 12819308695)) (node (lf 1826967) (lf 882780298318970888) (lf 1826967) (lf 1826967)) (node (lf 3318163) (lf 8781650062872800903194) (lf 3318163) (lf 3318163))) (node (node (lf 86321998758028) (lf 9150620972045170425880) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738289045536) (lf 8412697198885266473044) (lf 35738289045536) (lf 35738289045536)) (node (lf 140202833862815) (lf 7674512144379207122956) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 102258474123275) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 8486421102795223040044) (lf 12416508069) (lf 12416508069)) (node (lf 13893214411) (lf 1103478675795738646) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 747678908983590932) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288604689) (lf 1035947767908483083) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 7822284280641524072506) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 134703462809670) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523817079) (lf 7674728322658879438870) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 8486340027006813945880) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 981896874993221704) (lf 12953526425) (lf 12953526425)) (node (lf 136354475966616) (lf 747672311913824264) (lf 136354475966616) (lf 136354475966616)) (node (lf 3260687) (lf 936845484885409824) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 9150422815860589019164) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 9372062998708729348180) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 7010456379322219577356) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 909828291207708714) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 864774700399067160) (lf 891817192172601406) (lf 548899)) (node (lf 87046201075363972919787536) (lf 9150503880653881835548) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 8855473108646722584676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 828753600296828940) (lf 1876069) (lf 1876069))) (node (node (lf 95118293082253) (lf 918839882200645643) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520702000933650442) (lf 1116994970222805044) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 134706147213344) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 7674755343157132083220) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 1117019159478976519) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 9150566947541339553850) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 5682263782215928414216) (lf 6107603027) (lf 6107603027)) (node (lf 69826371108926) (lf 828753601236353050) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 85232590957988797898440714) (lf 1143997876692123672) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738356244511) (lf 1026943867054456904) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853205) (lf 7305793433487435923464) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 936859778536783904) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483101701) (lf 837755296490422283) (lf 999913478834339920) (lf 2483101701)) (node (lf 1351717) (lf 9150611967044938924060) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 134702523547656) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 4353927054535982596166) (lf 101164465848332) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 90119) (lf 125351037042699) (lf 90119) (lf 90119)) (node (lf 26391299309580) (lf 1080976068271767604) (lf 26391299309580) (lf 26391299309580)) (node (lf 5302214727) (lf 1103512761730449446) (lf 5302214727) (lf 5302214727)) (node (lf 62129789599792) (lf 936831191234117654) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 83418980732527781374738436) (lf 8412417942723020161048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 1080969471201968192) (lf 1466531) (lf 1466531)) (node (lf 5704810516) (lf 675614717875765256) (lf 5704810516) (lf 5704810516)) (node (lf 17249018049) (lf 7674701303260138422298) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888236565) (lf 8855419023669752184856) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 9150539935839179931724) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393756454942) (lf 5534689831825006821388) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260721) (lf 6494019617145101828134) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 837764092583575563) (lf 1071964470836527172) (lf 13221666949)) (node (lf 1368103) (lf 918828887084433452) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1103464382010146836) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243913) (lf 675621314945531924) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433759) (lf 981901273039798283) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 1035951066443415604) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1103489673596534846) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7674638250666331865110) (lf 679987) (lf 679987))) (node (node (lf 10256524826167014998022) (lf 1026904284635496472) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12013854871) (lf 9150566950839874437184) (lf 12013854871) (lf 12013854871)) (node (lf 14966907031) (lf 74773770272776) (lf 14966907031) (lf 14966907031)) (node (lf 3227913) (lf 90166933094432) (lf 3227913) (lf 3227913))) (node (node (lf 120956816359564) (lf 9150359765465805717532) (lf 120956816359564) (lf 120956816359564)) (node (lf 141300197744817) (lf 9371927890719907987540) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202699612319) (lf 675616912067182604) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162443) (lf 8191246172719034187814) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143287027277830) (lf 119852807651339) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 8265096202707324796972) (lf 12416508041) (lf 12416508041)) (node (lf 13893198019) (lf 1103496267982045206) (lf 13893198019) (lf 13893198019)) (node (lf 15973564586) (lf 7305703368091958116372) (lf 15973564586) (lf 15973564586))) (node (node (lf 11879456909) (lf 1144034160575987723) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 954865381221662778) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 134704133898320) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 891795196571336726) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 864774696171208728) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 1080976068271767624) (lf 34638576050203) (lf 34638576050203)) (node (lf 51683154083866) (lf 7231916385199915925512) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195157) (lf 107764488110112) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 8412580074508629049372) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 9150593986731289870426) (lf 14161600707) (lf 14161600707)) (node (lf 17248821457) (lf 8191048000041778364428) (lf 17248821457) (lf 17248821457)) (node (lf 3285391) (lf 1071957877793341482) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 981868287690473483) (lf 909834889216999492) (lf 1335429)) (node (lf 2886000675) (lf 8855392004271011168284) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 9372026978707803340900) (lf 117111747289283) (lf 117111747289283)) (node (lf 55531914428452) (lf 7305676342096147333132) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112710479093893) (lf 1026926274868150283) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234467) (lf 1008911876090232884) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 1103489671851704356) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 1071938082557460500) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 1117024657037197319) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 9150611983537613340730) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 7231790284410349322248) (lf 14698586323) (lf 14698586323)) (node (lf 140203773386943) (lf 7453250302382673575962) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407194837147) (lf 8412634115505134338072) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893935505438) (lf 1035953265466703944) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305037) (lf 882780300735184904) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 1071971067906097184) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 954848888546885643) (lf 130854232637544) (lf 4630618117)) (node (lf 55528894341157) (lf 9372062967922403770396) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1103492968507588616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 882782499758440460) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385031) (lf 136347495497735) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 1026937269984591924) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1103490772168654896) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 7674584207470803320854) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670547) (lf 9371648634557661675544) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557179428) (lf 9150503900445091135552) (lf 3557179428) (lf 3557179428)) (node (lf 14832804037) (lf 7305604282303086018568) (lf 14832804037) (lf 14832804037)) (node (lf 9482770504547611443392) (lf 7453376403172240179226) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 17594132414484) (lf 8486511163792654336024) (lf 17594132414484) (lf 17594132414484)) (node (lf 140200551866527) (lf 8486529206778466173004) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321435) (lf 6124985642184786214924) (lf 15101321435) (lf 15101321435)) (node (lf 3277119) (lf 8781442903887011250214) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 918828887084204043) (lf 8781650087062056714310) (lf 73735)) (node (lf 1324114368627269638) (lf 1026915279751938092) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729259970569) (lf 134702523645972) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 7674539170375017906196) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 1035944469373550603) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1035953265466703924) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434569) (lf 1103490773510832196) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007219) (lf 891813891356016662) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 1143997876691959832) (lf 10268893331) (lf 10268893331)) (node (lf 101167016493206) (lf 8855446067257749012544) (lf 101167016493206) (lf 101167016493206)) (node (lf 1745049) (lf 7453223270889304653832) (lf 1745049) (lf 1745049)) (node (lf 3178765) (lf 1071947978161569824) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 1008892084880834588) (lf 4228128799) (lf 4228128799)) (node (lf 140750441922744) (lf 9150593983432754987092) (lf 140750441922744) (lf 140750441922744)) (node (lf 1843297) (lf 675616916899020812) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 8781587019075087368230) (lf 3211601) (lf 3211601)))) (node (node (node (lf 106507) (lf 136347495333899) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 8486484153190006341676) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 1103489671180615706) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 891813891221798932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14027202705) (lf 1035951066443415563) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605713) (lf 1035930175722291258) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353743) (lf 5534653800828964536328) (lf 132506252353743) (lf 132506252353743)) (node (lf 991336) (lf 765696601867157530) (lf 991336) (lf 991336))) (node (node (lf 101715094462601) (lf 8486367048604578218008) (lf 101715094462601) (lf 101715094462601)) (node (lf 32438948806682) (lf 1008922871206674504) (lf 32438948806682) (lf 32438948806682)) (node (lf 122610379350171) (lf 855785093397463048) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 12348882976) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293663) (lf 9371810766343270563868) (lf 53330676293663) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 9371972930014716657754) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 792710503452639244) (lf 6778806339) (lf 6778806339)) (node (lf 3252619) (lf 891813893100847152) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 116557292929035) (lf 1071957878195994672) (lf 286725)) (node (lf 35736342700049) (lf 1035913683047874588) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505150531) (lf 9372026973210245202010) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789635) (lf 909804095509102604) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 954865381221548043) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275464) (lf 9150611975841031946284) (lf 101166882275464) (lf 101166882275464)) (node (lf 43985633099844) (lf 134701985955872) (lf 43985633099844) (lf 43985633099844)) (node (lf 13503584177088541343790) (lf 1071957876316946452) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 3422724115) (lf 1035953267681312868) (lf 3422724115) (lf 3422724115)) (node (lf 11216124835161333678096) (lf 8043735281518988918842) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080987069898670284) (lf 828739306377019400) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007261) (lf 909811792090497050) (lf 2007261) (lf 2007261))) (node (node (lf 12416393365) (lf 954846689523990552) (lf 12416393365) (lf 12416393365)) (node (lf 104466155454634) (lf 1144030862041055304) (lf 104466155454634) (lf 104466155454634)) (node (lf 120410684874907) (lf 999900281473581064) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 104460584468512) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 1035911484024225803) (lf 999907981276201030) (lf 1335443)) (node (lf 12013838499) (lf 8855419025868775440412) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1103458883646619656) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 7674638245168773726220) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 918828891648401540) (lf 1144019866924613643) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837765199746654370) (lf 123151745351732) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 990904631520952460) (lf 1103512761596231716) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 7010456384819777716246) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 702645108243398680) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607889) (lf 9372062984415078187066) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728659) (lf 666607518621007880) (lf 1728659) (lf 1728659)) (node (lf 140203706269886) (lf 7674638252865355120666) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120409073868947) (lf 8412670144302153367576) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 1117019159478976584) (lf 106115691405471) (lf 106115691405471)) (node (lf 8265136760400524181660) (lf 891787499989942280) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162411) (lf 828759099465662500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 1026906483658555403) (lf 7674737355146901635140) (lf 10000343173)) (node (lf 15369281699) (lf 837764093523214380) (lf 15369281699) (lf 15369281699)) (node (lf 15503777987) (lf 1103478675124649996) (lf 15503777987) (lf 15503777987)) (node (lf 127008761233574) (lf 936825695286984716) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1187975) (lf 954875276826345483) (lf 1187975) (lf 1187975)) (node (lf 96768634470540) (lf 1008926169741606964) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040730831) (lf 134703329247300) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011731607728) (lf 747680008495218710) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 702645114753925252) (lf 9150359763266782461976) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416606375) (lf 8855392024062220468288) (lf 12416606375) (lf 12416606375)) (node (lf 1728711) (lf 792708304429383688) (lf 1728711) (lf 1728711)) (node (lf 3252619) (lf 8191291202118238208026) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 8855464059666025971736) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356162593) (lf 9150666036628746534988) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114603743) (lf 7231790286609372577804) (lf 17114603743) (lf 17114603743)) (node (lf 3227973) (lf 936849888703545382) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 1116987274648551468) (lf 1237127) (lf 1237127)) (node (lf 1892519) (lf 7822338316140471222316) (lf 1892519) (lf 1892519)) (node (lf 12175202411205714526218) (lf 134700240994326) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13282196226605860028488) (lf 81370840039444) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2214731785) (lf 1008926169741606923) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1117024657037197364) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395921) (lf 1103512763743715396) (lf 53331750395921) (lf 53331750395921)) (node (lf 2040053) (lf 7453340372176197894166) (lf 2040053) (lf 2040053))) (node (node (lf 10671546515) (lf 8043618169236979400728) (lf 10671546515) (lf 10671546515)) (node (lf 1515673) (lf 9150666030031676768320) (lf 1515673) (lf 1515673)) (node (lf 15101239449) (lf 7305658325498614562824) (lf 15101239449) (lf 15101239449)) (node (lf 3162383) (lf 93465468026912) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 1144000075715215388) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 8855473099850629562452) (lf 5033730115) (lf 5033730115)) (node (lf 6510215200) (lf 6272586616372495335436) (lf 6510215200) (lf 6510215200)) (node (lf 3211615) (lf 7305703380186586021930) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548875) (lf 702645113813434392) (lf 891809490222497840) (lf 548875)) (node (lf 87045020344130017658339344) (lf 8265060165114212745244) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 9150621011627589025888) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 1071933684510359564) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017453136398098442) (lf 1116994970222804999) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32438747504683) (lf 102259413696564) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 134704133701664) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194319) (lf 7674737328758622568468) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 1117018059967332363) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 8412697184591615311930) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069898670224) (lf 7674476113383164837896) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826908110942) (lf 7231862351899992031258) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 50031738724379) (lf 1035911484024619032) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 1080983764853276744) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 7305766411889671651336) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211553) (lf 107759119400992) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 1143997876691730443) (lf 999910180299456586) (lf 1089541)) (node (lf 12013887651) (lf 8855446047466539712540) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 1103472077786349576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616103) (lf 909828289194442764) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253969) (lf 119855827861576) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 136347495497780) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1103492970520854566) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 882787994900365334) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 7822122132363240767512) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 1008911876090298432) (lf 3557187619) (lf 3557187619)) (node (lf 5704925252) (lf 7231799291609604079624) (lf 5704925252) (lf 5704925252)) (node (lf 17249067201) (lf 936849887898239002) (lf 17249067201) (lf 17249067201))) (node (node (lf 981886983818403986) (lf 9371900836136794882072) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114341567) (lf 1144050653250650184) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701903) (lf 936823496263729160) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178801) (lf 101166076461092) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 909834883848290372) (lf 11074117765)) (node (lf 15369281669) (lf 7822284272944942678060) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 1103496267310956556) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 828744804740546580) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 1035940071326973963) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 1117012562409111604) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 134705074077790) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 7231916392896497319958) (lf 974899) (lf 974899))) (node (node (lf 954848892909928580) (lf 954846689523826712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416508055) (lf 8412697187890150195264) (lf 12416508055) (lf 12416508055)) (node (lf 1630359) (lf 891787497707929608) (lf 1630359) (lf 1630359)) (node (lf 3350935) (lf 101166075904032) (lf 3350935) (lf 3350935))) (node (node (lf 120956816408724) (lf 9150666008041444212760) (lf 120956816408724) (lf 120956816408724)) (node (lf 4362469408) (lf 8486484175180238897236) (lf 4362469408) (lf 4362469408)) (node (lf 14967070927) (lf 8191020978444014092300) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 7305793449980110340134) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9739988966106397196292) (lf 105557411659787) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 8855355984270085161004) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 134702523662358) (lf 120410282221763) (lf 120410282221763)) (node (lf 15235375275) (lf 828755799856988180) (lf 15235375275) (lf 15235375275))) (node (node (lf 5436088337) (lf 1080983764853276683) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 8043645209526441345082) (lf 16040452267) (lf 16040452267)) (node (lf 62127843385361) (lf 1103512763877933126) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147495) (lf 882787997316579350) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768341) (lf 8855274908481676066840) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711688377) (lf 1008918473160097864) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 7305676339897124077576) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 96764002959392) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 864776895194464284) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 8412724223781565628506) (lf 14161584323) (lf 14161584323)) (node (lf 17248821471) (lf 7231817308207136849932) (lf 17248821471) (lf 17248821471)) (node (lf 3342687) (lf 936849888971980842) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864774695634010123) (lf 909831590682116158) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8043735265026314502172) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 9150621013826612281444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 7305658327697637818380) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479126669) (lf 954868679756480523) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 105557948629044) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849485) (lf 1103473179177041956) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 909808495569223700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 1117019160485757030) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 8412724206189379584058) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 666607513789169672) (lf 5704933443) (lf 5704933443)) (node (lf 141304358887647) (lf 7453232287984164061210) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 85232590957989897410068490) (lf 7822338305145354944536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 1035951066443415624) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 7453367386077380771848) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 111057654333472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 864776894657298443) (lf 114361558171728) (lf 4630585349)) (node (lf 29140078338083) (lf 8855473069064303984668) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 1103486371437723656) (lf 1630279) (lf 1630279)) (node (lf 4353927054535982596134) (lf 1071957875780075532) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 253963) (lf 126452897726536) (lf 253963) (lf 253963)) (node (lf 24741830492172) (lf 1117004865827602484) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989323) (lf 134701583761450) (lf 6375989323) (lf 6375989323)) (node (lf 62129386946608) (lf 82470351667222) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 83418980840616371656237060) (lf 8486204919017992585240) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466515) (lf 1116998268757803072) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 693629111553441800) (lf 14295916741) (lf 14295916741)) (node (lf 17248952545) (lf 8781505947684724785178) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236557) (lf 9150566928849641881624) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 8265123241897275113548) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424664121374) (lf 5682263784414951669772) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 828755801064947750) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 864785690750451723) (lf 909835983359918150) (lf 13221798021)) (node (lf 1324083581831888902) (lf 954857684640268332) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 57729259986953) (lf 134700106776596) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 828747003763834900) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695903) (lf 1026937272333533268) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1080987063388209204) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 1103490773108179006) (lf 53331750412365) (lf 53331750412365)) (node (lf 64877763379250) (lf 8781442895090918227990) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1252013892092182534) (lf 1035911484024455192) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819161239) (lf 9371927879724791709760) (lf 12819161239) (lf 12819161239)) (node (lf 122059885166742) (lf 828752500516749320) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260681) (lf 101166210138144) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 864776894657495068) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 8412724220483030745172) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587343) (lf 828744804203675660) (lf 17114587343) (lf 17114587343)) (node (lf 3195211) (lf 891803992664358950) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10268778629) (lf 126450682724363) (lf 10268778629) (lf 10268778629)) (node (lf 12416589989) (lf 9150539918246993887276) (lf 12416589989) (lf 12416589989)) (node (lf 14698537163) (lf 1103503964563554326) (lf 14698537163) (lf 14698537163)) (node (lf 15168258218) (lf 792714905257377812) (lf 15168258218) (lf 15168258218))) (node (node (lf 14026940557) (lf 1026943869403299936) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 981886979388538938) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 134705073422430) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121139304) (lf 936831192845123606) (lf 8121139304) (lf 8121139304))) (node (node (lf 17593863946260) (lf 7822284261949826400280) (lf 17593863946260) (lf 17593863946260)) (node (lf 34088820293674) (lf 1117004865827602504) (lf 34088820293674) (lf 34088820293674)) (node (lf 51683154018330) (lf 7305703361494888349704) (lf 51683154018330) (lf 51683154018330)) (node (lf 3227925) (lf 108863999754272) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 8486367050803601473564) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 9371954915616207143002) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564942032) (lf 693631315408535564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309935) (lf 7674737340853250474026) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 936856486981271620) (lf 1597573)) (node (lf 3422871587) (lf 9150539909450900865052) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311491) (lf 9372063007504822370404) (lf 125907840311491) (lf 125907840311491)) (node (lf 57181383196708) (lf 8191120057635816423436) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 112711552835717) (lf 1035933476472012864) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550774955) (lf 1116998268757737524) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 1103490771363348516) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 693636808134836246) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 1117024658043895920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 8855473085556978401338) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 7305577260705321746440) (lf 14295916739) (lf 14295916739)) (node (lf 140754603065566) (lf 7674611231267590848538) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 102814874558611) (lf 8855355973274968883224) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732696719620923834398) (lf 1080989262411497544) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101304989) (lf 8781532959386884407304) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 130849266532384) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 981870486713761803) (lf 7674728344649111994430) (lf 2483200005)) (node (lf 55528894275589) (lf 94562832252972) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736542807803314182) (lf 1103496267042521096) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 127008828350631) (lf 7453376395475658784780) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385055) (lf 136348502523976) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 1035944469373550644) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1103496269726875696) (lf 7449862223) (lf 7449862223)) (node (lf 141303419117745) (lf 6494001593950499291158) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 86321931657349) (lf 774702702281457688) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557179412) (lf 8043735284817523802176) (lf 3557179412) (lf 3557179412)) (node (lf 14832803989) (lf 7453178234893030866952) (lf 14832803989) (lf 14832803989)) (node (lf 3162371) (lf 7674737332057157451802) (lf 3162371) (lf 3162371))) (node (node (lf 17594132414476) (lf 8855446045267516456984) (lf 17594132414476) (lf 17594132414476)) (node (lf 17114325167) (lf 8855464088253328293964) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195727) (lf 6272559594774731063308) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309887) (lf 855785095410728998) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 981879282806915083) (lf 1071965570348154950) (lf 188423)) (node (lf 1368227) (lf 1035922479140896812) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 1103486372243030036) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 101165002129428) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140957193) (lf 1117009263874179079) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1080989262411497524) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 1103492972534120516) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 909828289865531414) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 7084387477402337886232) (lf 10268893331) (lf 10268893331)) (node (lf 104465954029718) (lf 9150593972437638709312) (lf 104465954029718) (lf 104465954029718)) (node (lf 2040033) (lf 738665112659066888) (lf 2040033) (lf 2040033)) (node (lf 3195149) (lf 101166478606368) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 1026906483658752028) (lf 6375612447) (lf 6375612447)) (node (lf 140750441922736) (lf 9371954912317672259668) (lf 140750441922736) (lf 140750441922736)) (node (lf 53332689952801) (lf 8781325796003048243212) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 999890383721447462) (lf 3244369) (lf 3244369)))) (node (node (node (lf 221195) (lf 139646432870411) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 8855419034664868462636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 1103490770692259866) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897071) (lf 909828289731313684) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 936845489248239752) (lf 1080987063388209163) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 62126769446957) (lf 1080966172667084858) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 5682227753418909384712) (lf 132506252353741) (lf 132506252353741)) (node (lf 17249018041) (lf 101165404782618) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893321) (lf 8855301930079440338968) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276715) (lf 1026937269984591944) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 882806691161735176) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 130854232637472) (lf 3277079) (lf 3277079))) (node (node (lf 35736342732825) (lf 954848888547246108) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 8855473103149164445786) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 101164465258508) (lf 6778806307) (lf 6778806307)) (node (lf 3187075) (lf 909828291610361904) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p40471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20043e2474990021e5a379c7fb0de518063f88600802f1d2400b47458e8a005a3a1c743002d1cfe39f8016a2cb039c02e9164a3cb0dd40f182d9073943ae03090eaa213042c02f9108a3bf07648ef50b18dce42c2312c6e90c49112e035844a80f7019403d46238dd2188a314c6e90c51189e37486268a871bac2a147018dce1c028f1c72d0e11478617a91468f4f1e9c1495165a2ca01ba8efc07f020a06d40c851dd8c2200b28edc73d0e1144de0749136a3b3029c8ebc5a5039d445e16980ed078e0c0a3d4d1170f5147562ed91d38a46163a8e8c68d0e561c923dfd11d0f471fb43df47858ffe1e123a5c0170e961e8a8e7c10302de054a8e6c15d023d450e8a18294a10b012c842425980c209628e5c16b03f147260fa83608edb01948e440c58eda03128e4c56100f544ce0309132a38f03f48e2c4c301b5470e07e91c1898a036a895d12b011946fe26880daa37b0c3c06d51bb8622036a8dcc0f901b546de1e3820ea36b02043a351b38f921d428d8c36706b146be07b80a2a35b0fa423450eb85ae43aa8d5c7cb0faf20043eb51a985c6036a3b3c05d018a1d9c3ff875100e6001c876431f863e036a8d3c05101491f362a6835c8ed703143b3876b0ffe1ff43a887cd00e2002421d51a580d20b9406d51a388b613c28d0c4ff0d9145260f1807f2291467e02780aaa33b152c323519b806202328ccc7550f55449e07484b5224d465e256805d07d2115421e519581d212ec3189126a3271f6c279519181ea1b228c7c50301b5463607b82ca8ee31dc4062518b8e1a16ea8c4c0c50ece1ffc3a88072a30f0144051415580ba05cc0aa508f8bbe423a8c2c7550fbd449e22b805d224d1ef6062876d0fea1ef41d0515d82e645728c1c767018943b68768258a2f701748bd518185ba43da8bfc7550f651de602e80710ea21ffc3bc8154a2fb039c03ac05d00e945ee01a806ea2f305cc07382d121ed45de02e90e2a2eb017401b845d00e145ce1e38306a2e3177c27b50f780ba44743f687a304ae004400390f6a23b01743ac8781223945be02e817302b143f606290fd042945b68898788a203005c06291010e8545ae06c850e8f8f1ff43e35169844a0b1a3e9c7c10fa544ae89580c48ed31da4062508f818a13dc8478766a2cf0ba43605165a27a083a8b1c7550ec1458617383c285230204148515f872e0f228aec05d01ce076c107815322261e423b2c7e30f821d9289ac0f5058244d23a6c74d0fc51d2e3f6874aa2b71454298476f8ede03128acc32d067d429e26885568f4f1e9c8538302a2af0cb41be515586c60f6a8a9c27106c1454627f86c6a29f043c0d8514d86c60d6a8a5c26d06c145260858746a28f131c06d474f81e61d3a8a2c2932287031488087a8a2831ffc3d3513f83ee036a3cfc7fd0f3d44f63c887558ffa1d5289bc061226d44ee0b9820e8e8f017c3a3477d865a0cf23a3c0c50ed61d1c3be815aa2731ea488b8304a26f00cc037475f90021d7a872d0e5060944d602780a2a26703143b587470f3e0972890c08100c20874890829322631e74897c8010f5144b60309120a2571d9c3ff875ca21f03dc24d879b80a2029a3a7c04501451d36062874f0ee11d063cd87a30e821d343a887d1221d44a63b580c4a24f03143b3876b0e821d1c3a887cd221f443c03951258ffa1f32891c7a30fda1f42890c21d04b1447e1f48442a23b01bc0028152a237022418191198ebe445e40087b0a22b130406d5111a2220312889c7fd0ef944463be87fd0ed51ede3a687b6a21f002421e510d8ffe1de287dc05f21f5442e02f803501ce05cc871c06f018a438c3a8478b8fea1e2a879c06121e60312884c1e102a5441e178835ca20b1ffc3cd478790021e1a3e4c7ff0f91440e0628787220320043b450ff8f1a0842879d0f30edd43f6871878ca1f7042c87cc0c50ed61d1c3be81548eff1dfc3fa87a0a1ef054c03790f58ef21ffc3a8477590021dd2879c25721e31d343d150ef81de083a876c7a3018a1d343b750eb843a095a874c1150361439e18190e5818a1ebc871c7ff0ecd43863768710a1bf099c32250dd8de21c4286dc6ed0df1436606b83c2a1af1cac3498720a1ab13ac2f050d386420f82868c2010bc5433e36a8574a19b05941ae50cb812e12a2864c6ef0cae1bda863c18f037943163768712a1870bdc1e450c18de21c4a85fc6e70e621c0285ec227005942ee28a8574a173082c1e550b7840a0f2a193c11b0dc90c4e193831301b542d62d2809703a142ce17682a6840f0c0410383ce8a23165c23984a08a0f141c0668510a1631ca438050af803600a421650ad8aaa154408f45f187e617c2855c30521531e6c853c7ff0f5d1ee63ff87b8a14b1cbc38450a38f9e42863fa877e8453034c0164227844e08a4372509f8d821b24174909d89a6036a84dc59d0949426625684f48fcb1ffc3f250978b3a12a284ac4c50a1d424e27890918f92423e3ff87daa11b0ba435245f1899211ea2f5c5f10bd61c22841c3ed2105422e261908980d60fac225508780ca130c225508580ca03ec03d5083891e4206260847aa0ff1694384507d84560a9a83dc59d0e1141e6133835ca0ef02743828501095201540ea5075822604740e75073823a06aa838c51f0a4200b2837c6fb20db1b3c19e506b85fe1ada834c2ff0565419e27184eb1775) (ReplayFast.packedGroup 6 0x162a981c32b067d4c0611782310dc94bfe304802ca5fb21dc48d92fb80fe020c97cc5ad0aed4bde03f808325654bd636a837ca5e721dc48d92f18dda1bea977c73906460f82976c2ed07854bae3748708a5d31ce438452e78a621b3437d52e58416179a965c3ff0c314b0e0a28542a39f18248e7487790ee4b0c2e888eca58721dc2d492ca90ef4b9447692e710ee1ca448c870325861b94974888b07721c9c3358386a5d301fc040837d0d9e1bea961c07f01020cac19992c2a5cf01fc04185130af14b9629188770e56244c39688fd0e0a020c03e858908e64af446752e18a3a162296ac1a3258f148c2c548b98cf61c7a18fc30d063d21de03f808310ee144c45c857911d922e62918877917221dc47e85c7258e202c96a88ed0b164b8427e85050e461c7c0f792e38d2e036a970c87711fa4b1c2e385f6a5bf218c96ec2ff056922e643b88fd258e4b54476927d12264b74467887711fa170438f867b0cd222e490b8918921304bc0e048b992121ac427188b89213020c03e86591212188c1ff848aa5bb21dc47e85c125ae4b6e2398588a5b30bd439152d78db61c2296ac87711fa01fc04192b30ab22372963c07f0106164c2cd92c6a5a30e441e552c9853e19ca961c37d111521de96192c911da4b44450887711161c2436d92bb1096068c2e8858aa5a7181431252d1a5a2222c43bc07f0102455c43b52d1a59223b41d492cf8ba21c8a964d2c300fe020c95988dd0dd61c22962c29f070d4b0e03f808325864b2442552c3a5864aec45052c3a58a222c1d487230e4216a4346891325964b0a966d2c1119d4b2e03f80830aed4b262d18599258f237495988eca58b01fc041808106f60e4439187210b521a342bb8913258723b49608597119d4b06041807d25794afe18a83daa57b139424452bb80fe01f495cc205037d4ade26292b58a0a036a959c5150af14ac603087d1224a43c4894800d04b14abe04184b90fe14ab62cb858ea5571d7c3e552a987d2115c953c43d254b46cc03952a380be1ffc851815aa54300e402f80e1253a1ff494fd10d0eb94a760dd8088873b0b4c1e3839ca53700dc074845d00e54a663058670a52f0b4c1e3876f0f460e7294ac0e3090600f489552938b3e0752948d1b300e14a3e2c9859d0356006c052528d808a0292945c5cf0a461622944c1ed022a06a2943c58320e54a16066860b24254a0e354862d0d0948ee044923b04214a061e381dd22c949fe0f38152a4fb148c2c985bd0b1149ee0d481ad023a162289cc2ab043644e293cc5f50e1148b691686a4a3bb184c8ee527780a60a1293ac5a30e11450e04082d906ea450a939c3f1085949c6261844aa4df1a5438f526d8a2a15ca935c06b01b549a625887f0a4cf1cb42e38722a4cb00c422d848500e2498e8b1808aa4c31a7c38f50ffa21a43fa92fc6050c4549763468674a1e70b5c10e808121e5496e35f8708a4b317ec30e525781be00c4037525581b21422929c72f0e4149462d08708a49f0f0c926c33307190e9e1d380daa4970b9c0fb91c2a49307dc84e479984360a4c3cc8240a48f1a943058676a48b0f9421d52438d1e036a920c7c10f4948fe02b842ca3c307cc03391e0a47b0844045923b8ebe1e3a91cc3f1086148de12c80150879489e2699226a46b0d4c372523385a218bc3558684a13b0bd484e52318c0a19da917c7770ec148b63058646a4571dfc12e5229a27a0842913c71d242548961968376a4471214045522182a6428400b521f898614228f4d1e922f548763a8913687a70f4c384521b87d610b290cc02b085d485e3738708a1570b4431786ab2156096290ac7f121fd464e3f89192a4270bd4352521182a645b40c9520f8cee18143098252a41b43c412b520b844e094a904c4d12111481e8828256a40b0f9421e520385ea46fa89cc2cf22720a4a900c02704a547fe08581d923eb47d43b051fd8eaa01ba8fdc3eb086147e60378751221a05528fbd19900dd47d68898152a3e70204155821b0f4d47c687a806e87e30fc41f786e4a3df07943f851ed80de43d488451eb8e5a171c38f51e98ea244340a947998f321eaa88dc0e300760ac488d51e789c6121a8e7c6070059471e28a91ad881614ba8d1c7a12142056a8cdc173221146563cf8256a317448c21e51838216056a3d3c2cf0f4d446e03e911aa25701f489550ed80c243b2893c083224d45e616891948e83018c3a0510b83b6442a8b9c0eb234545c62589170a2930b4c8b95121810646b288fc4bf2315200616e91488fff12dc88f47fd83b6473a3fdc06b238d05560ed81548ff3076c8bc47f780fa466a3fac2d7224101ce02e807280df0174037407180ba01c20c8c07f0321095e0308256811b01f4046429381020a4a0c9c07f0325065e03f8196887f018c21f443d80c610f2044c07d0111119e04184668877018c21d444380c6110a220c0630881096e030825a84bb018412e415b80be056a0abc05f02ad056602f815882a7017c0a9446581061192045c07d0115023e03e808e8fe71394243429581020a52234c08308d1065603f81948e8b1ff43a247998ffa1e623bbc7fd0eed1bce3ff86f28c031ffc30047f18ffe460a39fc7ff0e7d1f563ff87d48f831f043fc47ef8f821fba3f1c7c10fc51fb63f687f68fd71fb43f947c58fea1faa3c9c7f50f251d0e40087428f2f)) (q (ReplayFast.packedGroup 6 0x14ba43dc6e30aad219e433887b047a243268bccff1a2e33ec0db8d1499ff33fc68081b91a6d33fe0dd81b519fd50de11e861ea45f022c9178134a86b50946c0543380d601946c084531b1150c603580651a4e114c68f52a7802a001c953542f80d6019c0328d3508a634c2a16c06b00ca35542298d4ea8570c741f0542980d650a422a845b1d1150a60358065284f347c2268d1ca0bb019c032905ca84b115422d901aa8471d443e4843aa84301ac032942120b6117c6d2542188aa114c6d8541f825614d28bfd17f0609507637891a38cfa1c3a82ece4f20ba346c033806520cb05bc696505d80ce393c0328d489c9f41740b981751c9d417672f81711d553f868d182589fbf41fc4244fd5a0ba3f7c7ea862d1fc14176832905b0c5e4172832c6310c6641929cad41906d20344067806900ce0d7c1ae939506660f0aa0dc5990346073aa0cc36921613936035806900ce05cc0ba8e4d1ca618c472a541782064cfaa0acf8d08ba3e6aa09c06b00d21a4c324541188ae3bdaa07d407104550361d483dea8171664384540980d6019c0328edd1b0205cc7bb540780d601a4a02c6030c8d500e3ab87cf08aa10ec0048070a80319b43378642873b07741ce53ffa1ea05629fec2d121d91d063a08258a7f71b7c3718232a7f308649fbc2df04b14fd602280f300f51f663e387d8a7e71344225526f8e5649ba9f8c49527df0fb423d45838b0606c29f6c571032d460e0f09182a7d7017c0f4876ea7d314941fd86e4a7cf031c1f6805500594f860e28150a7bb079c0ad52118b2e11ac9454bc383c2042c0da816f242128de21480530c4d2446377926723d6244451b4b1f8cd21b9251bc3b90d322c7a488d26723d60bd42e3872d0dde1b341e093e512221a7c06d93dd146e167c2ac85f717ce14045d291ad17854f7693386ef27ca4f745ff839127c14f9634c91eaa7c714042fb53e18d9e4dea8a7c1d1229e4a4a9efc1290a614f7693383910b8e1b3c2c992c7031a0de250cc5c7278d277e4ef93db126a04ac50c53db824e04bc4d349df92aa277c0948abca7b31a4c38f53d78dde1bda9eac51b0dc94f4e32c90daa7a31cec38453cf8da60d029e6c16527894f2e3668530a793167c2fb53c7875e4e029e2c5230b124b342ab53c38c364f0636586f8a77f0dbc9ca53bd83a2073c02680a6a77711cc25353b98c06188a9dbc651276b17ec30c532d8c4a188c02b932ca767021c2465325a64a0cfa9d8c70508da12929d7c5ad0ae54eb605082c6a757014405553a985ee1aca9d3cd611f8211447e153a58b5217929d1cff31c6a0ab480253a18562386a9cfc4e30d614e762fd86d6a7371b7c2ab539989d61ac29cbc4e50bc14e5639a8700a7271cec4255391882218629c7c5a509494e3633d8710a717397c72b81b71b854e261c89266a70f04840e953858a2a4e0e0958530a7031cbc391537f80624aa625a92a8a6fb180c372537b831e0de29bcc5ad0ae94dde0dd81b51be54dd634686c6a6e70204167876ea6e312d41f48443235611a29b7c06104321cfa25cc4b907d218cc221536d810612dc3f8536b85ba07ac894536981c603b4680536781ea0af4053536583de0e0c0d4536385c60aec9b0c225054d4d7e024807aa6bb197432c8ba4a6b7194c32b864f173d233632c861e91534d6c454840f11994d6e208840b11654d66240847f1b8d4d5e17f83c8a5234a4421d535589a21c7a9a9c4af08aa4a94220535180624d3e240808aa69b014c0a6419183c2042c0c84ec984e23b229a5d1fd0ec14d268b18088a68f0bb406d53458206042c6db5343823606c29a0c7430ea54cfe02f90f8a3334664148533d855a0874148533780ae00b299ac72d0e3d4bf630686e48f530b3c18187a905214bce25e862d0879446688c8304a5bf1ab418352cd89924cda888c1db2222056248dc383216524661c8828b070d244e2ac842c91fb0e8c476c333070d23762d280a103a9233e269908c914311fc2f0488b8bf6186a43bc31507c1218e39a87089097166c3844151821e06a20a5c1510036052a413c07d10c6212c03f81bf03824bcc48c882711fa080443b482790c6212c97989190aca15ac46e8129104d218e43188ed25e6246497e855f11f921de2b1882690c74bcc48c85990dce1c2439a88a1259a244c03e808125be4bcc48c85990dce1c2439a88a110ee246c03f80811116068c97989190b321b9c384873311fa218c03f807d0102233c14f8de6a59b166499e48638b324bcc48c86e710c64cd448948638b324bcc48c86e710ee246c03f80810e121cd443188a103a6068c445d3211115218e97989190e6623f499f886301424b3299fd2f312321cd498f88a0919f16640e288cea67b4bcc48c933b8dce4cd2467d2f312321b9c99a887700fe020c04088cf08e6163c2c68f1d0dbe19c417784d30d494ce607b850ca66f0fcc22553358e621c22999c23d056d10d6369861c885710ac00f8434a66303dc053532f80a21254996c3ed08594cae2d685e2a653020c03e93278822122a992c6d30c314c8e28e8542a6430e5c1bd531f80fa020496e531d8cf61c3a98dc4230a854c660b28556a62f1ce419186c2919f233c9608912a62b1cdc38453138846189a988c16506b54c3e14f838ca61b1814338530b83464c261998388a60f1cec1ee52db8b2e4b6a982c5990346) (q (ReplayFast.packedGroup 6 0x126c6e4807d093217a4384806b00ce394c0348e6b00ca347c06980c70a1e016c37f86bf0ada39d40b68db0892717a406980c700d2019424988e524f220042874e578ae2395a472c06511ca438ca318d84a1c7239422a943291cb01940358d81245e4092249c5e9021601ac01280190e0a14f4216859d0932165c2499439225a438c81290231e5615c447285df1eed44b60328025003214f421687050bd2165ca1c8493093216746c28d831a7615c447285df1a91438e01280190a7a10b424c845528c5416e10285e69b6303a416887f1267e1d44002806e9b3308748764d25847a0d0a47bc2d72259235e2ce842c918b18cc41247b18e921ec22f4c02500321bac37484308217042c692806b00ca23dc2f485ed1b0e36940c38db1089e438c6cd45e991ee3494032905b1b3236c4692810b11ee416c6cc85e90bde0194a2048a99152231420688d69b330194229844f1b323614a24c5412891416e47b8d2500d601946d18d81030e416c22c90e31b29416e47b806500d6369a47bc10b1a4a23dc2ac845108ba116c1ff806b289a17b482d544d80d6008400c90c9289923de0858d2500d623dc2f69457030e5184812946388ae40daa30c06b08aa48baa2bcd2502161564a2d5449830e516aa04cf7b08aa3dda7c6cf8b08aa3e32871c54128b523de0358021003223dc82490270a8243260c3814c91ef115422b90630be617d42ac9053004a00649758430821751849ca89010216432447d410b8216518469290e3272a240406980c700d601a40328649281250fc0c3856d0a7e23dc6ce844d1b5e518c287543f9b12113c6bf540992020194a1f88f71b11438e035802500321154871944f0a82501c218410b9a4a5024a24939500d601942b6816d030e3604a12810aa8935024a30939512023494035944928ae117c32b944f21c623eaa2bd44928c21574a2b546580d64162a2bc81f00d6019c77a81731f255126a309395120201ac03288f71b4d50266929409272a01ac032943f289150269ca8d2500d60194a1f8d812812042a748c6cf067d349603580651a4a347c7488e8f28a7117c7494e919a4a518474851ab8b423a6e28d85429d2301ac7488e930bda4e5448088f78cae23da692d46101a6031c0348d2508aa114422b94531d323a2c7368e9b0bda143c284847d091e126474b91ab11f618cca2b8e9c9a4b4e5403280691a323494a3094650ac22404693863111ef197447d940711ed519603294650bda51a2a32c06528ca51a6a188d22a8cf1f3c89290a12252002c0a9546581a6031c284847d0a1e01942b685a12636146c2a1848f1a4201940348d1900d6347c69391ab0c62241c48b54618bba518244fc20b113d4c5e33d806b00d218b4324882504164c5c44f4db3889e36626cfcdb3089e367aa31c6eb28ad518627685e0a81f20ac86486fd104a1974a07545f8c061892a2ec53f0e11241e32b865d120d516e0108019029951569578750a1c75154034806b0c924e5406980c700ce50fca2d845121c63f44828850f0d7a402c3fc8f8ea8b701a4035864901a6031c03390591fae3bd428786bd201e1fe47c9545983b643daa2ac06b272a019c22e845728b250fc0c38eeb02e6501ca2a5459a72a01aca1f8f8aa1c750fc7774e4d80b639340ed90e2a3570fa425a80d3019e18aca0985db0ade46ac22154578d721c22a2ac82b0cba208aa29c02500321bac374843118c1514601890e2a89f513c22e84512051513e80d845720415136812942188a2407a085c0d3018e01ac03390251dba409c7bb850901ce5084795810b02aa42843ab806f006200dc716849b2035508606980c70a12143c0358cc9019e508406980c70a12143c0358069199201942cb8801a4b60a1a276c06b00ca200427694499b0248be22f90289fd73fac1568ffc9e0b06ec917480d901a3c140dc8e04901b06ec0da8df089db203422d8801272a01ac03384ed289250fc775944b82e63e2aa24c4ed101a117c400806b00ce51240b88ef4a8932004406845f00d63a4a6c7c06b00ce3ac40b88e6289db203440084ed1b1e117c03580671dea3a4c019810323f23e4aa23c033288b040c8fc531b8a36168498d54438dda1c3aa1ec4730ce1363e406845f272a061c5e1c6fd1055206e16e9110901b13ac270880100ca01ac6d2880d09b613b440d816d030e347c6a7806500d6019c69881db020601a46b380d301a2033c99f82df05ae0b741688da91ade363c6bb871d07a2176c1e1856f07062f0c69e480d80ca01ac61d80d3019e020c03f8805101a368469e85852843176c3959438903701ac40080651a9e4e54035880100ca15b40338d3109c2369c22c8d95287e347c0b7882b103619742118822923f0284254480189d6200422993950dfa247a6a0c21927f92006226845508a6136c27084ed09aa4e5406980cf00d20194012801928423624620942f1ada3674a21842d0ada05b4a1e85db0e561b04a1c871d1a8220046c9544388a611540329395089a3674a1f8d27284250bc06980cf28861cac2ed942d02de50f2a21c06508a611542268d9d0a7a51066208708a87b114c22a8065272a11346ce943f1a4e50bca10943d285950fe0c385410ad950f60ed856f02062f0c0a98d410ef616143eb943b1b5946ae8d58464a8770fa423250fb83c243eaa1cc0cf004241fc0d5490d8a2a) (ReplayFast.packedGroup 6 0x13b4420484583b6039c74448099012076c033806b03be3bcc2f7810b0bda019c035817501ce00cc06980c70a1211f477a845d1dd601bc24d87531bb61d7c41248098bde042c0ba80e70066034c06780c700d6008440485090a1e11f45e188e5108a31cc2d28597093206ac63f845d1a3a1d844128e429a3b05d40738d0b806647f263fc06b00ce38ec7758f3923fe2092639c47d02ea039c019806b00b61c2492d86b918e6117403787510ea61d7c4128e251c8a38ec168848f255e38fa639c1750066390c807882522c644da422c12100d6019c37487070bd231cc66e8c4d03aa040c0dd8f05081e2112472c0d3018e143c284806b0936124424e88e519ba117467648e582ea039c019806b00b61c2492d86b911ca0b7c63f845d208a51540374c7f85be05d4073806b00b6415c80792af24392f0e06980c70a1217bc035810b00d22f0c70b849b1f9e11747eb4bc380ce01ac0348ec30206034c063850908fa00cc412876122260552472d04d08ba417a404c5ef021605d4073803311ca202247dc5f324f123968fe8790901317742f7810b02ea039c10880cf03660084035810b101220340d58593037601ac6269278901306d40d980cf018e008400c80a50b3a1244404927d035520260358c7f24f117be03580650216353c40485ef1b4617cc032806b187649e22f7c5dd00ca01ac0338d3103b6040c0b7815322261e443c187ef1876033c063802101de08440d981bb036a342c69e81ab251e15bc38485ef1b4a12c42da480980ca01ac0338d310216353c0ed810302de054c88987910f021edc850877b11ca368c07784ed042206cc0dd88091a1513b62ef84ec901303bc032806b00ce34c40ed810302de054c3c087b7214201a46b380c700b6006405182a9178635bc47d82bd09d613746bb880905a203125e1c0ef00ca01ac0338d3103b6040c0b7815322261e443bd912f00d2359c067802101020b5c10e933f0522136c1b98211035206d469e48e580ca01ac6a780d3018e142428786a711ca2f0c01c80411a16126c6ca4bc388fa1d7c032806b00ce34c408180691ace016c4128d0b0936365424888fb1b4235bc1f388d691f7031c00c80a3055201a403580651ace0af46bb82d101da0c12412c1bb1049239623e875f00ca01ac0338d311a9e040c0348d670242016c00c80230366237444f8d0b093612446ca8da100820f9c04180170432356c92f825291af020410e8742913f00e4412c0e1011514de01c81b90269124e01280190b36235a0a4c1bb2479042e06980c700d6019408584930a6e0524825850f1d1e2f0c68e8d1f00ca01ac6a78da7030e01a46b39055113e1ae46d4862f1049227e0c388e4904b01ac03486490d8623ec4128739113d41560c386bf11c9347606980c70a1e01ac034806700ca12ec82a8d1d1aca34bc6ce818703d218c46a690c91aea1af43248d9f262e23ea864c63105a203b49588443001e00549fe505589762f0c06980c70a1e01a4033806507ca113c6938d35030e07a46aa8d6d20aa1ae4472505580d601a403286491b3e016c16f863311f620944058443224a08248944e8f8a6e124c03580651d1d412e24985372015411e6a68d53089a353a805c06b00ca411c8058d94a08f36cc6ce844d1b5d402e6d184591b4d3f460328e9d9a9a01942278d54829314dc249806b00ca0524747d43f1b010526249853702923a3a745c06b00d2191a0a4c021003217cc2cd859f1d16061c0a44e9780ce01946978e93889a34ca6d9c4531b653a3e249853717861c242fa8e8b0042061c00c855902993a362268d9c9d170194a148d229787019401080190dd6432461445399a5e113c69a45379786117429b8e8b0a7217d42f9806b19da1c2229ccbc308ba14dc249810b00d6513c0358e930b52061c29c855b28b514e60c3806b00ce15b429c85569d172f0c22e845b0a6e5192744c1731cef48a40374e6d8ea201ba6d8c2b101193486823845f20952f0e03584930a6e406c74480671dd6512c035904b030e3374411882b0dfe2396a2e945a9047195c32e88252772208a462c06b209514de29b845708a2124c0338f8f02e63bba29bc49300d6513c249845108ae14dc0c38e8a8a6f042c249845108aa115c29b81e909762394828880300d601a402d8fd11b62402c35e8649118a4152472c49308a2115422b80d3018e2394287905091cb157c5e147ff8b6a1fbc3c1453780ce3bba249c0d3018e009400c8537092610b42a088e508aa115c3ff8e9891cb01940128019085a150406980c72862348c3ffc9130a11124e2499449021614dc2f488e51a4216743ff845724f23a62690c8e5021614dc3ff84571a413936008874687af0f5c3844d218ffe11f425d80d3018e01a40338e991cda3954247849b0a1e3a5c6e8808307d200c406f8d19088612e474e86bd1cee0b447268e669a331f2c68ac7d708cd1ffe032847d0976033c034805b0042348c68c8499091e126c69083e91a4e18c43ff87cb0fae11942b785711a2a07540d548e58a6e019422a84531a4d1d363a684f48a6f01ac032853711ca3a3ca298d1e9ceb1dc43f785b49cd7086412b48e5a892124a400c06b00ce4e6a29bc5370be617a493c453780d6124c08580d3018e019c284848f2892394c74681e9096e200429b806b00ce16a42ab480180d6034c06385092892)))) (q (q (ReplayFast.packedGroup 6 0xe4042810300ca35bc6a38d5126d20b4425a83e9113e07840f38d371a9622a43e584430c623552454c06500b600843af88d7011635140d99364913f016c03e810321f1202e0b6810300d2019444f8d671a1a34046818083096a22a44058d04915338f424c85e90873496c21c489f82da040c03480651b5635ac6a984b507d2076c0a987830fa6110c3188dae90cf040c405474b8046009400c874b0aba10b23a5c0230e9602340b6810b0206019423e849510ce22a46a981db113d22a60858039011a05b4072942d03b613b40a44867811a10040328d0f08a6344a405c2d11b4120162c281aa8e97123c71e4023811a05b408581030802034c06380650e96202c0118fd103b62014284847d0922219c684889f837647d444f486781a6031c284849108fa076c08180650082113c433875f104a344a403c6db0aad20160b688051fa2040c2ee85ed0ace201c020891b11521ba447d491b83b6019423e8491123602cc25d81491a21246e032891b1ade341248dc1db020601a403280ed0292340c6ce8d10900f076c03480651aca35d46cd82d101da12ec99f40238802023440588050e9605b4085810300d2019402d8023100e12d448d8d651a9a35d416881db01da43e248dc065089e355422780651af6040c03480651236358c1698da0923703b40ed810300b60b4487c480780ca201a011c401011a202c402874b02da042c08180d100d2019402d80231ab235446b48d971af2076c1f2804101da219c3c3875f0e86235c10c8d711aba369448d82a71a7e0dcc0da81909b4b0aa415f929d1a1936860ed8da09ab31004046880b100a1d2c0b6810b020635626cec1e91b49356625a80651ab2367c0ed8da91b3a03b46bd4da980d201946bd82d11ad9367e0328d549b3b12d499f4d5980d201942278d651a9a35d431881db01da0b4489948059ab2020c03288050922201e6cb844f1b59201606980c700ca1424402856711f6201c2058c389ab301f40328d09089e344a639c72b0e3d219e3bd815290170234805474b811a347c200810b2016019421c86bd1b3e01a4035864906e20194081806900b60c6413b862910ce35b46ce8d5f0c660f94020821910161d2c9fc486780ca113c48388671ab110e606980c70ac2143a046c40108a2115c6d48c73011a359c7c7408d98e6100422b80691eb631cc200810b0066347c081808d08ae05b4706843904ee3d52046cc731b5210040858e3b011a037c0748dfc811b38f423e816d0206034c0638e41226e1d448868cdd011a38fc70586a70bda143a71ec0d3018e009400c85090ace10b2046d1370ea61d7c0198e3d0119390622b8f6e9c7f115c89b82d10eb21edc1828e0d1c7b0aa408191370ea2443493f87530ebe115c019802301160ab40dc8f0b1f0e246c7b34e3b98e6100422b84511f1d31ce085816d18e5385e0ed81031c2e444c3c88211037638f2712c0e71ace47c470bccdd20a5359e2f48d669b531004085816d18e6115422b8f9a8873086403e80df22f61d44886910526de054c21c80bf04b131ce0818c729b4b0b446d0c0ed267d363e39587089a3f042c090905d1a3d35de23e842c9adf00e408181db23ea20926b3c0d3018e126c284850b0e6e124c3844d5b87d2119a690c10302a5347e032810b0242019c0c58d0ba72a503a66ec1e902a532362d18e9a91cb0bfc1e748c59a42116c22e9058901309dc31245ef88ba3372200c5ef021601ac4048f77118a3dac20088e51f2601ac64680d3018e117c7c888fb0a11239603588e51f25100603580671d62040c0348f590242363c019805b004a0064702807d01be347c6858761011611f413b8f5322f608643a987430eea100409a8f8b0a5a10b2685c06b1c0a037c0908d8f1a15347e0358e0501be019c75880691eb204846c780330366203468f8f811a7b079c8c04d1f8042033c0d4837300d64d947b08d1f055e09dc7a94d1f80d201ac7ac821d05ae037c8fb8290918b042c035806710123ac408180691eb204842f78d8f019e008489b82d10ea24504886927f1f0223140d98d1f1c0a20349b281a91ec20dcc99e4d1f821617bc404806b118a06cc0338eb1020604846c780691eb244dc3a8910d24fe1d643db82d101d2031c00c80a305520f2c18148e588be11747c8849b1f15231603580671d62040c0908d8f00d23d6489b87530eea1d7c0748033026a14b44628f9111ca3e2c22e8f9291cb01ac0128019085a11f424d808b1c092316035845f1f25202640484ed0bde117c462810b01ce00cc4728d1e89db17742764d1f80d6019c77a4d1d83b64592404c8090bde042c033806b1de231fe081817518e7039c01991f8918b20242f7810b02ea039c06780c700d601a40338021003206cc0dd81b5118a3f4c7788e411e7e076c05181a905520dcc6399135057a3ec47fb917b04320b5c8cc4c7380ce01ac778806918fe3f4a462c5ef00d6019c22f8ef50bde117c03580691fae042c0d985ef08be31cc0dd806b118a390a5e1c597094923160678021035617bc08580c7003202940518d1d226a0af422f845b00d634f446284951a3e3ecc7fc80831785231622f845b118934f603584b1095a347c24a85852091347e03590569a3b076c0ba80e718ff43dc035802105a20b7416b900926ca3f9a639c1b500d63d025e1c2d7221523960ed8e889083) (q (ReplayFast.packedGroup 6 0xee439150e3872243260c68388a13b08140e1507d8bf6193430c505f8a2a14ca801c5151fcd400619986e70dc93a1e74386ad1d013da68008f690bbe400a82ec12f025624f282bc6e706664fa282ac02d0676413629386e4a09714549d750498a4e05a42ab492b825e04ac4955045840a178a807c0f12325402e39b85f6a0130c6c16548638dce218a7fcc39716393fde18a82ca9fcf04bc2984fdf884e3f5e12886269cf339e4743870d1d053f4e368852e9fa328ec0978bea9f9f19f486e4fb3884e12a27d8c23506853dae097833e9ecf19ec3614f6180be4442499c12b025e24ca7adc12f06853d6612686269eab08147a9c397079521c601188709e8309343144f3f941619645044f39849a18924bdc20112f53c2e09785349157008c4554f05840a3bee27585e69df308140de4ef58416249a779c20516cd3b1e18c86c89d8714c474ec6d5067d3a6e2cf914e9d2f038491d4e8f83c6450a3d3c0810f4d3a2632793d6829303840a44e7781d6500a721c40d276d390607892de9c7f01849b54e3d81d64d4a71dc1e92545389625e9282922f135448b4537820a14da6d8c03b1b61235e03088d69b67115c6d94e1783ca4fb2705c597277537f637593d49be3193c9ae4dad81ca488a6d5c039253936a607292649b4b03bc8b84d9f81da45226cec4b52241366e0f5911e9acb16646b24465895a11922f4c1f10bd1365e0f8880481a703d406948258072209248fc5a5123d35ee39c942a9af319344454d758b324b523fec05f0ff91fde06f87f69a571cbc695458383e2160a6b8c72b27b135be0f892869adb1ca43904d6b85d641f26b4c04f04a5352e6a58df09acf18cc3a04d65834616326b1c1a31abf162c371838c9abb01fc04091569ab3134c6a8c2ef01b5352e319864b104d351e09083429a8b0ccc1ac4d438cb21bf269fc5d10e3d34de1b790b09a670da43804d2b875e1c823b5c76b0006003c9484d29a54e096a68fc6e10c8d344e19e86d50a5d34460b991809a1f03a43a04d0d8dc60d72685d0f500e1342615591168e834a9c3a04d0589a607dc38e85da9a0717449634d018e5a1c8a67fc053029d33f632d86550cbe305a48dc0f505820ca248bc4551189241e2aa835c92032fa42088bc491b71934454c65b0cb22e9a44fcba126b62e72407c031101d160e08e858290cf0194079909c90931dfc0ac484182fe4fd2415c21905ba095a411c0f32519207e28e858a82a307c40a848158c1e00b2232c3e708fe1192407c0df269201ba3a5c11d0b0e06c22fac04308b2185c20b45e9899616142ed45398c2211c433844ed8b3e4c52200c29f0589042e39783dc81a70af48c3405b8c664fda011c06700ca008c200805b1a52115c40a405b8bea019c01184010216048402d845108aa115c2f4853909da202c3a58ef700ce034c063806b00d2143c38486b91bba3b1c77d8649037618cc424474b80ce1d2c24c8eee89db114422b806709da359c777474b80ce3bda29cc45708aa019c06980c70a123bda02dc5f500461004085812101a6031c0338065004a00643a58cfd037614e4284805b1a6610b4420853d03a914e6085802300ce01943a58cfd037617d4200812101a6031c40588411a66143c40784990a71203e032806700d234ac615806b0e121ae469a86490c622122405c5a503a91d2e032802300ce10043a5806500ce359c29c45f58046100408585f5101e202a2f4c0670bd231c2407c4570bda019c407881503be3be240ac0671d6d203e22b80671d6e115c2288067101e3bbc0338d671bb9203e0ba80e7006617740dd8e76901717d40338065004630ac47d45f580ce008c03285f50e9750bc69945f58802008c276c06708aa504202dc0671d2e114422a8eec80471004276845108aa115c02d90510046042c02d812101a6031c2fa850923561d2a401c5a10a8517d608584ed02e2100422b84510066016c08185dd0bda3e3c0738e251c2d13b602d810b08020194276816f1d3913b602d8023021613b42fa874ba72a15b22fac121019e031c03280210032146c2a185a30b42165440781ab014a33fa276c02309da157c41544ed8046016c41186fc89271ba41ebc59d23c5016e02d80231a3e100408580d3018e01a4032849307ae05c46cf84ed0ab617d46a18d530c62245c48384230ab214222fac17100d601a4324874b01a6031c03285f51aa61ae4287474b82e213b429e85e90e1113b62f48065004a0064218842d0e96501c276474b8dfe15b42fac5f51aa513b603480651b3e13b43188d4289db236c0948fde8927042c0b783d78046342a046c5130a5d016e011810b004a0064046816f09da207c489810b011a05bc01184ed103e124c40180ef03b6100422984550bd2347c034806508fa05246898d6d092a36b41eb8d7b00b600fc13b8d5e87af05bc257886680b710041f4806508aa114c0348d6d021605bc01188030206347c02d8d7b07ae09dc40a8d5f0432005c850927f0791052601c8148811b023420044398f3a0962046c4552859008e2b0840102160234011874b0872114c2b1942d09da1bf4480443982da040c032805b004a006440580390872354c0dd8d6f08fa10b429681350ee644343fe4439901617a41ff816d1c7a11f424c84390072040c0348065113e350c6b480e1104a12d41f48f050eba1f544868464913f) (ReplayFast.packedGroup 6 0x133477580250b4a3f7c9d684712b164294a81940721190e9e14f86050cee19cc2668f5908f50e961d283a69ddb167c9e84025871a0e1c0cd81a3074a036c012847b29e60f549d64eeb812a0c6c1634d2f9dda34bc22a8eea95c7193c32c8ae2ab8b068c2c755c3951208f457255c184be0d7295ac4fd256956fe573865b155d56f6143935f050156ee3288c2094e74bc4539491192221beaad6c4112b5956e61d49266ab6f16f46ba55b5951608f457355b38b8e43e2ad8c2350c3956be1de819b071156b62078b76ab531044ad455ab87761a5c39055a9881e2db2ad3c50109f2036aad2c6e5102b183440a54a986ce0594a5455a383460e22ad0c41d0a85567e0c690cea8db0d8c39c946cab3b146cacc559b8a36168caccc23d2b2922e62d488b8ab2f16a42f1559586860cf409086d32aba150aac9c4630ae556461b692eeab1f068ca1c558d8b5a26daac5c73920fd1d963b284f0ab1341bc48686170df9539611e94e4ab0f1cac3498d710d86492c36055858b52560e33d8726ab0303c435682d521c955fe395907eaafb1394972557ba6ae2faa189c31307bd55e6208840f16e955dea2b8bf2aaeb027440555738b521c4aab8c18d039d55be0299200aadb169499d50c987224322ab5c6cd0ae955a627285e6aacf158c4da556582563b0aab1c39126ad55860958342aabf0bfca92555d87fe1872748ce910e25556e275865b0d61556627592e4aaaf0074013814ca37f01ac8df5555847a0cf2968c20b25a1554e207890caaa3035c284554f8cf616a4a68554d84162512aa5c5250dc9552610585e2aa8f16a4aa2c39124c9550e02881d2aa831384972553f89ca1ad2a9ec2ff0d6554ee17e82f9018954e619593d8aa6f19f4359553582560cfaa99d46520d154c629186e4aa5f04840e7552d87fe2432a95c367219954a61b29310aa4f16a4391552584160f3aa91c5a91ae154860c681ccaa3f04ac4c9551d87463512a8dc01d005610b2a8cc04b0505545e37d86cd0a5d4df6374937caa2b14549bc5513849e18a2a88c5d11ae9543e20f86269f67169404e8fb288931124325550daa060e1aa85c4e509d62a82a84c4cb099a5342a83c65f0caa2b92a82c3892a070ce419d802c8c131824119550189d641aaa7fc3910e4553f61c3866b0dc953ee3748d8ea9f3197c37e414182820752a7bc2670c061912a44d489067953d60908fb0a9e71ba483f54f1831a15e2a77c6d3067953b63658710a9d70bfca375387810a4e1aa74c18d29cf0ccc1dc8388a9cb41a414594e386660ee41c354e18cf61acaa6fc2ff28d553761c89308a9b713940438488a9b30bfc35a4341825e0d02a6bc4e520b553561588342a9a716b4a0e54d18e521c7aa67c5ad0e25533610081bca997108c31154c984e61922a63c513275d531602680f501455206a40810f0719530e2d0809d084a12a2a60c6eb0b424ba2a5fc4e10bc152f63708386a9770ccc6fe54b987fe150aa5bc609048e1892a5ace910df552ce09381bca963049ca5154af810e4ae2a56c367291952ae130860f046552a61339468a94f4bc456d54a586660ed41c35411a8220f22a51c55d139135060768d40a94319a4324549f8b2a1474a4ec05700a6150aa4dd2f1169152662068618a1971694865549788c6412a21ac4350679525628a9493882214baa48c40f0a5d523e02b8430a91b099c6a2548b847a41baa44c32b070d521e09592e6a90b0c649d65483882214caa40c33325a951fe094895ca8fb1b64321547b8dc2190aa3cc7eb0fa151de2088e9ca8eb0c94364547395c21944572546f879e51bc15c52ff8c52189421392fea8e30e44861546f83760d0aa36c32307b551ae10283cea2cf459c364546986660d72a32c2350c490d0629885350daa0ffca018340a8c7161c3725461825624b2a2dc23d1eb5515e3988d32a8ab44b41a0545389fe17da8ddc3252375513e10281ff12a5513613391b09fa73f4c30e544b8dde1bea6b1c5991ac551260978ec2a8831cc4360543f8e0209c4361543986660e8c1c45433810e0adaa18c087091550be02780a4a85b099c325542ba5e22d2a9fbd3f7068150a618c82c4a8230bdc162540f84ce191aa01c2350c514d2618c9348879b08141c68387031a0e4495c83cd010a0bdc16353f78daa14ca9b7c12f26dd4fb616282c70d92092c07b80a4a7b308d419e53d58512208c16553bb8982133436353b78a56069c2c5539b810a0b2a9c0c72b21f13a7674e8532a6df104429a536b825e4b9a9b4c4e1090d4d76102935389c2179a9a4c24d05893d661f68f58a49b06ac926533d86664c5e1db8386a5bf1bb43788c16a5ab0e34961c38703de06aa953c08525714a8e04f82c6a53b01fc03e8908a51f130428749bb840a07fc4dd528d8cb2197455652878402179a4bdc97b13e94a0e32e86fca4fb168421292c2a4f30d8c1af52658e521c8a91ec023117d48ee176922f83de0f0a914c12122b1488e014801f0299487601381b0a3ff06340e851fd89aa1ada8fcc6e70e661c228fbc319059547d60c681d2a3e3066c0e851998e5e1c7a8c0c3910e4d45c60c79156a24304bc8ac43fb87f644828a7c231044a18928a4c65321b5432619590c8a287194c9eb514187221c4289bc35b226b07b408a81aaa25b1b54298512187da188a88fc3a9270144461dc8726a1f3))) (q (ReplayFast.packedGroup 6 0x5bc6e14a73859e0c1a516c1b70076022a4fbca2d126e082c4fb49fd808e05324c1d2b1087a24f60078015802a43b246bc8d716c2260c10089fc91af235c51981ff1385235e1058205127910e646b843894db4fd413f4a6b88e64ab2533c5930b82162a52ac5951a05250e074917f00e5216e4a18a7114aa197c537885b0cae29b4b2d8a729483015c129494386d21c04520873114de295432d865514d629b49dc83ff0ab6158c533941f1285183630684470c8d5b0e2cc933aad83132c23d47e78b6a064c3c387e6ad7f099c14056bd84ce5aee3058644ad730a2c91253bba7761a3c338513f8a0644fab5bc3ad07b15ad623c8588ad6703c425890e6ad63015cb0d533989224ce2b57c5d12bd555162f185a92a8a0f2ab56c23505955aae0339505022a00b2687c2d11a1d5aa60e281aaa31301748c456a7806604140da80e70326592c03856a583d23482b51c2eb01b55a8625a83e908755a7e08281d903255a7615382310ce15a6e0f4815aad332094b4bd29f0ff95a5607d85ed2bc95a4e07b84c10922029400f847aad231814339568f8d1a1b0ab46c4e50bc95a2e3468672903f165440f56898722549ab43c0e900e55a161c983c8ad07039c3fe80331a155a0630592c8acff0d9c1af567d81e20f3a8c5c4bd0432462ab3dc4630ce159e611e8d78acef0cb41bc513d81ce083c89e8070aceb114482856738a4617442ab567182e205bc6aa566f8dc20d729a0d34100e559b63958720acd70a2c16256698d1a4c32b33d2c9053e52f2b32c6bb0595390616a8e40ab571cacad555d38142574aae2c5992b89598e39d93c890cf07dc4334db181c636c26d5c0e11b554b6639492d8a0cb164c8324d5f8b32357a40dc06110354a5e0ee9296a8cf017ca335123a24609728c5c6332316016ab30c45b006e01c2948c7a10eae01bc00382589cef05cc73b8455214205540098005252143ee03f90faa9ab012485e431ba9aa0f3a185c31b0616036a441c72d0b26220a96cd2d90e3d597e126945eacbb011c03d565bab0e435a971c055085940261968127067d22ae34a92e287630ecc1d880da910717042fb4819812a4022068c05100aa073203cc88300f2028412691f680f31ba4276888303321694a5b8819115601e4211963d0c52188c36f86e10a8604f40168067019e03441e1914a80f301e42b65659a59a49c4250565782d20d728a5d14b06b5595625b85712875544e91e802325e2230a0aec15d06b9493e371835aa39b579c826407991061814a6580788333109ca8940799106206445594b70c0a188c31284272c1a4cbc247846d115e01e41b3924e80f3586c0cc80db064a01e2457c3110d221b12455c5a50dd24ba240cc8830b4a206423981a323a521c604b84a49033220c3028623083e109c21185a5239a595443888ab00462064095915b115d595630294b70dd200b40cf95d5039d473644186050c46109c20f94b7239a594e03483672c6d4736a81802d0272067c29391cc9107572c441564781e6029ab1ec6070842188ab0fc5992c8d58561cb8a8e910758f4441961eabe710a4a8948838b4618143118625084210a411a82472c2a220c01685412be559461af826b0c4a593e370835aac9b097c119488390e2008c3be8882ac3f58f4b0f564b8f0e1d4ab24c1f70785591eae7858f251607c406d563d8c0a52ecb1e5273866649cab1ec6e90c0a188c312824f2c7901e603c80feac8b03ec143563dac7a10b2b21d2ed03de0742b02c5a32c0a00b2b20c1d503a2043c9a6563f80aa0532b1ec3332a9558ee016819f2a0958e629283fcac6f0ccc8665635aaa2176a832c5bd258d393e7278d4920ca346ab19c28b031a0deab0cc68b0ce5585e1559224ac2b5834b0b9615044a5862b18cd6b0c894e867f293a11f45487690e82a6ac5f38c42ef8dfeac5b176c2f4962b83ee0e22b14c39706f1589eaf395309abf06846af562585c60ba4339561fac3e4b4ab11c2e3054d55460649550ac43015c3114dad807a36b2b0fc605265a5832b0ec1ef0361586e1f6802cac33036415356178c0a19cc33b868f2c2b0fec23d5613863a0b2ab08c3f908f5583e0b5835cac1b18149868677044a57c2a04d4091a91582e93893f30d895826293811eac0f06742c55605827a580e0cf81ceac031b24af486c29c7b00d471e55ff961a1df456155fdabce1b92afdcb49072e2c32afcc35d02321b92afbc0cb01920f0aafac45308be36022a2c545044d57ce0d081ceabe319dc34882a6abcf0cd4af3524f80d2034492755ef86921b92af6c5490dc957ae29195ceabd3131c28455e7866e00b2af2c4c50a11578e0d0858eabc313842464199833204e40e655df8a4e0cdc37251c99a0a47242ed55dd81424e3aaedc16506bd1dae031876aabb30e5c1bb4bc9975a13845e455d78b3e47e2aeac11102261b92ae9c5a5094d574638281ceab9f16642c455cd86d60d62ae5c6051e715726ab6933b0b3211eaae3c10f03a13a3e10e8e8eab170e5c7e7524f80ce033c1e1835e9eb302540e84eeb81b6025474d4d5f8a56162a1d3c16b0aad0096302829f0ce600941d381a30b32357c1c582f50e3a07dc92743a79dd60e9a55acab509c22ab2775c29f0142093416440258c0a0a7c33986e91dd600940d185991abe0e2c9749249280e489a012c3a70dd20a7c30286770ce6) (q (ReplayFast.packedGroup 6 0x1a246e78dcd1b96117c0758e250b6213dabf3c0eb2311469616982e11b82374c07e84c7234934a622b86311a515f9625683e708cd51e66e383e528f15ede13997b71b815f8e13983d8af6b09d46e147b1843a0b5c6e38dbb2ec6010c15597b50f620902915d22b02b15f8622e97d388960fac6e352038c6218bc6e492031ba51fb66e986ad096603c431582cd0a9e36d402f81e72f4e36f41758dbf26e61fb4344870d2fb55e9e0f3805f1fc244a43a3879f2fa53f86005800d1fc142a635680f1059a0bc41768dbd1b7e5e9c6dd88f721525ed2807c6ad201d5f7e6e997dd897a12fc6e497db8a96373abeccdb506ae37129ffc03527fe01ba847c4b1211d5f5e3178dd0afab49046dd57d3802209628dcc06523715f4622a85ed1b995f3e1b981b303515f360ee82d30fe15f2e04082d922514cde1f89336af93370c1a78db4af53076cbd457c788a63742be2c6311ba15f0e01a97beaf83004412b57bf81d601cabdecdc12f7709f46e157b981e21abc27b57b7887a3742bdac2ab06095ece1a78dc2af6312f422054798c5a371cbb1844f25e651e433057af82fe4212bd6c34b1b8536660408d98af5315346da57a7af525e9abd5c1891b855ea607882df08aa359a342c6ab0c5e0b44bd4800d04b21e943e08684af530b44030876f0fda1a12bd3ccfb248309ec6e150c59b6a15546e74e41869a370a712c083095a1d9a332d24104b110f6bd38e410c5a114c16a84af0cca10f43e887ed1c49199635682d501e218b422984af00c6003c22087d1224a1fac3f687df2252199434484f7073616c486257a78c5a114c25787b3224a110271ece3d2f4b09b46e14e3d9ba218b471e8dbaaf47016c6e457a182fa370abcfc63307ca12f4221516da30645b40c8579d812a0752b72c5df1ebd4e2eb72938a9ff33fe45b1579b8a8e1b9289dc0e722755e665a489fb025e2a7a4d7c9e7135d5e5e25480590b4a052abcad5e706b5581e2cc9606af2716942504e95af263a542418dccaf27121423f8dcaaf230f94979578f99f233b43198cb2af1b153c0b88c6eaf17015c219414f809a053ab9dc0510dd21bacb9d578980aa053ab9dc3ed2e7532d665a862f0c6233ba65accb50c5a32b2bc3c0512e5d5e161f68430a8ff1a2cb5d4a1ba67e519c4f0c013087524de49b8a1b0256278282ec1f10afa06b24f3d05d28fe279abc1c319046a1002bc0c11b03515dfe07d965caefb5894bbdc6910d855de61058f529d1b11547465777a65a10aabbac02b08615dce10290c6aee3099c143576f8b4a0742bb6c2672bb55dae09394b4aed3167c8f157678b524f1abb2c3190d853fae9238674918b115c4624e5b9fd638b2406c80d1cb55d8e6dd86171b8d5d860db8210aebf1504218575d8dc20d62badc21905ba43b2b80c60b2e015d6628986d12aba5bbababc26706320a04141836727ea0b2ab66c0290a524ab4b668588aeab5d5414d950caeab00b40d3950486771814014829f06764b24918838d099a069c23d4fd788523f5aba9c29f08025d4616480f501495d3e1c286e4ae9b196c9cf52138662048c19f4adf98822b7c67a5163899a484a3fbd1630fed5d26ba48ac295c7115422d8ae2ae9716a496d573f8e061b22571d73f19d92b7e22a8cec95bb2b8c56e865315bd5d262088ab6ae8f469432257458206055a10fc219043e0cf28d9d1b32d415d0e24880f70982142aba0c29f11f9100e2fe84030c315cfe67280572e5d5cf611d8d78ae77125421957398936469ab30c0eb2cc15cde0978a0aa4df175c9375735946204bc5ee57339a4231e2b98c04b23f55cbe37486eb23f5427e06b8703098a427ab96c6e90dce1bacb92572b8ca6271ab94c95b047a2722b93ca1f02562792b92cbe517d619345f446978d2e1b0a5f3c6e90dd62f9c329865917c12f9e37486eb17c6193c5f357238dce1bac5f4812f15c95c8651c864d14755c7e373971d939a04ac572571b81ea0752b8cc60b0ce55c5e1c28d6f29f94afe1b792beae2b182c34c8672ae27182c13396f4ae230254165570f8a961922b86c6eb24e95c2e39783af257d0f6e1d483daae130ee4a465707a55a5c160a88588a78708f49e157038cf61ac2b80c6990c85486600e9218adff03a48bd56fd809a00b409e80aaadf71a6469551cda39a00b2b7cc69929a135962398d64adef1764391562b83e258aab7ac6990c895bce29196108427177c109511b878e0b4c88d56eb8dd6165438456e78b26167c0d547d987ce119c3ec8416ac8f0114b235463a8c60e326cbc29f07160e1c370811b1b2e19dab0cc60b2c315b96b7596e52dcd5bc608781130b155bbe2d18542addb1a2c94c56eb83765b9ab74c6311305359e25e8d66aad716b4ab5870e9e071cbc1d887229c070d8c1ec4def9bde06e40da8e029bdf37bc0dd8f029cb7396c6e456cb84e65b2a72cce59036e398272dce63036e396ab73cdff036a37aab72c1b91dfd1ed63c987b4adc71814b1291c2adc34c0415356df899616149f756dd83de0e0c93d56db8ade06aab6cd301216543f616990fc9d4f077475356d785ba1fc2b6ac3e9096a10f2b69c03100e15b4606480d70a155b3e0438946acb7006cb2d56cd83e206a2b65c357069e0f62b64c08100fe379ab63c7870f1d1ea610d82ab0f5110e616b8438ad8b37046dd91f31b7d596e014842ea2ff) (ReplayFast.packedGroup 6 0x10ea120d7a11b69033e87888f6800f1d9c7268cfb019e001c6e680c9048205b403d804b1b8e11646e84241800e37347268cfb1b72177c25888b50f7e36f403081d7048236d40f981ed1b8a36dc16e807f018a1e4c90182148483001c6e684b11b7222d41208dc90f7e36f487681ef1b8a0b74685862b259a372c0418f60a1db393467d87bf1b7a43b416897bca1db36dc0038dcd096222d487d4e4d819e001c6e68d1588be3742067c0071b9a033c25887679b9e09042c8c54b1b91033e0678cfb2f56033c67d80071b9a36e4bb18dc503ee373c2ef88b50b221d9c3df8dbd03ae03249af807b1b76012c10c8dc721da0b7c6e98e4d1a295d8e0038dcd116a164468553fd803e01ea901c3c72f79342e3df8dbd000e373445a876703ae0b748994767800e373445a87bf1b7a01fc05c8db703da07bc6da97a71b89033e6dc80071b9a22d4067807f0006002c6db81ed03de36d46e281731a1649fa067cdb9000e373445a85910f7e36f40eb97fb0ece373c16e82d10bbe371406780750eae1e4c1e48214916b03bc6dc45918c5622d42c88cfa9c9b1efc6de82d70cda36fa68ac0071b9a372c74a83e7103713c468a87dc8b2336e41208dc9000e37343df8dbd01ae032422592cd003e0fac1fa8dcb094601ec041935902da058c6da881b1b8a07bc0fb8db70b22373c2b88b6c916b18ac1208dc903ae035c726844b259a0fac6e58dc7010622d2726c7bf1c9a36f28cac081210f020c6df866d1b9522d601b918884831efc6de82411b6a07cc6e282dd000e37346dc80ef116a33ec22a84af0e8218cc6e980071b9a09046da8db901de12bc0f68db700fe075c3df8dbd00c207cc6e282dd0fe21f6c0fa8dcf0bbe22d467d845509e211f484786a7018a1f1406b80d50c561a9438585b70ade15c46e5918927de00dc6e348b58f7e36f403080071b9a09046da8db901de12bc0f68db700fe075c0f98dc505ba44a489280c902fe01ec0258dc7109311349224241800e37346dc80ef095e1efc6de806103ae09046e281ef1b6e01fc45a884922524494be3844090931efc6de82d11b82001c6e68db9095e03bc73b8848916b1efcbe28dbc8483001c6e68db9095e03bc3df8dbd05ba5f14bd34007848237040038849af7633ea120c00719f65eac12047b18c561a9212ec8491b69090606b80c904ba143cb68859d0f7e36f41688dd1000e33ec842807b26be5d8c314801f005e36ec10c87b104b21e743a48241055636fc253866d0cde374c32286ab18291ec63158631210d09760038cfb1b7203b43df8dbd05a2374403081d701921a9c9208dbb0f6208648ca908500f65d8c314801f116a263490187b30f5e1e7c3f8825904ba18ac843d0871b91480e6dc80ed0f7e36f41688d9f060e37140ff81ef039a28128cac7bf1b7a001c67d8dd1248236ec10c82f7050236e407682d100c2075c0b6817d1b6a46543d98d9f1b8a07bc0fb8db71b9e01fc894884904ba12dc12c8dc91b9618ac96651958f7e36f416891948f631a9c17b800719f61efc14092031ba25d8c3d85203831242123d8c7bf1b7a36ec10c82f70502001c67d8db901da0b446e880c91b8e1ec4021844f1b7e37240c4807b003a007c843862b04b21e743cf87490f6609046cf82a91b8a0edc85940079ba2001c88bc0e71b7143d635e850e800f5fe43df8dbd03ae001c6e4863108ae260c726c2dd1b8a033c90190f500e9001e3df8dbd2ff6373cbfc81d72ffa372c0418007019e371471f879f1c9a39b62a78db49c9b0b747268256819f07cc6dc81731b69001ebfe8dcb01061efc6de97fb1b9e5fe40eb80cf188a39b46e9911722ea45ec0378dc71b7600bc00383eb2116151c315863d0dca43b49fe950305ae37049b18dbea22f020c3df8dbd0ea21d548868e3f222e3712bfec7bf1b7a4b3431597fd1b8e00dc22e80730ea2441447b8dbf0c1619b432257fda59a123caa885590c165ddabfcc0d7019202ccbee8dd32ff6373c25d84b71b92372cbfc845d259a371c247868b0a155fe605997fb1b9e12ec6e497f90ea212dc6e583f300e600bc01b8dc7091e244caa857fb8f7e36f40eb81f503ee36d46888dc484bb030c3df8dbd0c620972bfcd10501861efc6de97f90c560972bfcd10d01661efc6de81d7222e3714bfc8dcf03ea36d4688cd111b715fe625b92cd1b951efe6dc97e90f7e075c0b980e71b6a370c0f981ed03ea09b41388dc51b6e373c6e88dbb1b820b4c03f80350a9e372422b84bb23114d160768db8a407075c0f981ef1b6a4d140a9511d85aa480a3dfd7a51b764474bda8cfb006a03a40378751221a445c6e1834f1ba236d43df8db8a22f07cc0f78db9222e36d2bfbd7ad1b895fd622f80eb09624622bf9c7c50f9d5fc62cd8542afdf153c6e457e9af6a33ea88ed7eb1b811efebf587bea22f466c6db47bfafde374c67d80e71b8a075c06b80d51b820b4c1e387bf223a1c2c3d187b7073a445c183837305521a9c6b586a51b7e19041ba8dc92d8a36dcbf481f11b9d5fbe67d80e71b8a5fac6e086ab1b3e1eccbd287552fdb45ec6dd57eb84e2370a3dfc0e7078e1efc1cf57e981ce075c22b84bb0ed60b4c1358dc0a4071aac1834e6d80ba0b7c31790ed0fe2001c736468980d6036c9a382cd05e20b9c6df8dbd1b82087490182590f4a1f0491944f785be12ac26784c30992))))) (q (q (q (ReplayFast.packedGroup 6 0x9946e480151b6a260c6dc81db127902be0108dbd04ca372400a8db513060bc405787471ba618ccbd38dc505ce0bb46e08dbf215223dc6e687a50fa612e4bcf8dcb2106371a057c0211b7a09946e480151b6a040405793451b820ba4171815b1ba636fc3c08633019d1d1e00a8db51306040417a82ef1b8a36fc0f391b485e315546e7863f1b6e00546da8983020216146e5808305e21dac6e982f51b8a079c3a3476b8c7e36dc2aa8dcf0b0a372c2b780211b7a09946e4863326e10bc62aa8dcf002a36d408080af02b61dec3eb876a804300841758dbf0102260c1728dc1268a00546da805f05e237140f39129222604046dc933f02aa45fc13a8cfa8ed718fc6db82651b9215bc2c28d9d1b9500862aa8dcf002a36d44c181010efe00846e991950e8e079cbfb402180421dac67d82651c7a37223b5c2652f6e3722010c5551b9e1dfc00a8db50042001c6e684c51b72036c0ed80fb19f605cc2aa8dcf0c7e36dc1328dc9002a36d44c18101267e1dac04184511b96371c2c290828eff008400380dd116a036c2628dcc8aab15546de8b1f05e200546da81e90c7e36dc08e811b13060404622877f0e8e02040418dbf1b9619bc372477f84ca37248438dd31ec21dfa58fcb1f002a18fc6db811b06b52c7e1328dc9020200546da969b0f061f4c2aa8dbd03d2260c1388b1f1b8210ec9a2800f0e8d2c7e13a8dd108ae33ea2aacb231b8209946e48d9b1ba618cc58f80151b6a04041718dbf0aaa5a6a58fc77f163d366e5918dc1002a36d40f4898302020ba484391950e8d110e319844296474d1458fc0151b6a07a41328dc9130624f6be28443a56224f4221477f84ca372400a8db50202008400380dd116a036c6e684c50982373c71d8dca8c7f063400a83372c110e3ebda8dbc84cb00546da89830202099425584cf0992130c6e78dcb1b9a07a404188b50e8d099600a8db5130600a400d8007089618ac3bf8dcd071e33ec72680fb1b7201ec0ed826502da48ac6de438f871e37040148527089600546da81010a96373c0f4815b214218fc3d4c1731b7118fe9a2862b002a36d44c18c45252236f431f86410236374c6db84bf21f50e3e3bf8dcd0042001c1c780fd04ba5f7a3bfd7db116a00a4225862b0a4e00546da8983020231140f484b10e8e01fc7f08db71b7a046c31f438f802a36d40808029071e0b9417382e31b7a37146df844b0c564f742aac77f11ed0e3e00a8db513060404010800701b61fec8dc80dd1b9a33ec6dc817303b6054c99f90a100061d5c68a8070852b5fac6de4117899e13246e785711b9500564c18101188a045408b81191b6e01fc6cd9203002a374c17482f505de0bcc6e08dc51b7e36f49a2837500c20a546e485551b9e2c7c6e58e17096e440a14acd9b002a374c1798dbd05de36fc10e8983052a5f1412c42959b3600546e982f31b7a04546db82f51b8a0bbc6df8375043a260c74740159b3600546e082e305ca36fc6de82950f3a0e3c31588f6871f0a543ce8d9b002a37041728dbd05c636fc10e97a31b3600546e082e51b7a04546db82e71b8a0b8c6df8375022e0e3c33d90ad0e4e373c6e8870d0c5e2c8a14ac1151b6e366c00a8dc105ce37141718dbf06ea0b946de821d13060a5200ad7ef002a36f43d48cfb00ba04546db8d9b05e237149a2920300fe260c25e876f0f6e44741e38db8a23b4d1488e8dd08f5304546db8d9b002a36f41788dc505d636fc1ba8dc51b720f1c9a287a904de36ea00ad3450a9a373c25f920300c204546db807f13060052901c1151b6e07948d2c54d1b9d1f1606287c50b7543b689296a09b37366c720ce411b893a3e3ce8295a25e0a526cdcd9b210e04546db97b31b7a045c08c90ed00c23114372866b1d1e36fa876cc4521da373c25b908ea1db31142aa8dc9096a423e58f8dcaa10f008400380dd116a036c2638dcc9b3704546db97b31b7a00840038dd3210e037445a80db1b9a130c26284c11b92373c6e5857109725fcc6cd50879ba604546db81e32f6636f4030807f1306421c00ad129224a153c6e48633002a110a843c117022a12fc25e8dcf215a37227b0c62d1ba118fe31f86e49307260cbf58dc105a65fda726c02101f64712685c15b21465a824c1cdbd05ae36fc16f8dd3188a19acaef47bb83be423a27bc62f05be09643d287e30f8213da1cfc70b1b72076c06e8dc1000e01b40b980ff1b860d2c6e291a5078e0e7c3dd875504da5fb23dfc4b305c244a23d0c4f108fa05f42f845f585d246e2120c2d11b7203b426881db00c20904315844b259a152c1f183eb1b96373c6e3936d26b21f0c2fa8dd084830b4407681db04320964878854b1b9e12c49f58d99210d05f62b785b480b736f410c8dc900b61e843d290f121421f4c25e82df0c6605b40308db90886003c00982411b9e05f46e688b52f521dba120c16d19ba090212ec2e9228d05f6bde8dd10a96372412e8dd30c5a12f403284c501f6001c06d82cd2d2a36e4bd482f701da05f42278dc7091e15346e58db507d2519c221425d80ca131407d800701b636e4bd4854b1b920bcc1778dbd1b7e18c447b854d04b905f66e88dc91ba618b46e0806501f6001c06d82cd02fa5a8c13782651b7e0b0c6dd82ab14bd05f66e88dc91ba618b425e8db91b8203b46de86492482260c4c7828103b605f46da4767a8ce) (q (ReplayFast.packedGroup 6 0x37246e784af03be002416e8e4080435fbc6e097b31b7a469416884bb0ed6002600280dd127900160048dc9000a0084267876b1b9d008608b8dc5000a00840048dc900d6001c12e8db503d2373c92482df1ba5045e0028009071e3722002c2eb1b9a008410c80051b7a0b4402d8cfb268a045c6e3803708b610f48c48751001a481a08bc43f1b7e0bac6e68021001237240358219000a36f4168805b19f64d1402e800707d6045c89480831b9613249a380db1b8a0bbc6e987ed000a36f4beb8826822f10fc6df82eb1b9a00246e4806b0432001c08b844b268e036c6e282ef0fd9045e3cf805b19f6017410c9345004200146de82d1001237242648dcb01061da43c384cf1b9e4db43d782eb1b9a13446e986ad060e0f1421f8dbf000e11046e284430e164bb41b9838304ae36dc0088117032d110e10c80051b7a0b449a2805b19f6017401080091b9213246e580830ee21f041758dcd09a2374c3568686888308640028dbd05a24d1402d8cfb00ba00246e484c91b96133c6e7936d0f5e0bac6e684d11ba61ab46cf8db8887f008410c80051b7a4d14879443d806e116cbdf42eb804200246e4806b043200146de82d100b633ec9a2805d000e130c1758dd101b60bbc6df8081087a44a46cc87550c564a6c8458dc6887b0bac0048dc900d6130c00380db05ea10f2175cdd105d6372c0418dd3001237242618021043200146de82d1268a001c3178689226610f66e2838f83ce07ac86242eb80123724966862b000a00246e482191ba60bac6e280211b7a0b449a297a71cd90bae0048dc90986008400382df8d123742010c25d1b6a00246e4806b0432016c67d80072fba374c16f8dcf096212dc6e68dcb222a00846dc42df8012164212ed7ef00130974060800884bb016c67d8219268a00146de82d12f8a1a146e8400985d6019c12e84b50976372c0048dce84bb08640028dbd05a24d1449e400984ba3734262805b19f6001c88a800908a25f4416f4009843200146de82d100b633ec9a28d671ba6374417786311b7e23dc3d291050fa61d4421f80092d0d0bae12e8dcd043200146de82d100b633ec9a28db505d618ac1c78dd31ba21a1425d80ce871f08640028dbd05a24d141c742eb843200146de82d1268a0bac6e9838f897a110a175cdb504ba373410c80051b7a016c67d8dd10c62115c4138d0f22f2033e0678dce85bf371c247850884bb08640028dbd05a2016c67d934508aa12bcbe28740800b00141758dbf05e6374c10c93451ba21aacbd291391b7500160348007000a373488a8dcb05be09746e442df800a37340348007238909760028dcd00d2001c12e91c11b9d09760028dcd00d2374410c805b19f6001c06d84c71ba618b416a876b224d0016034821905ee016c67d80071ba2117c06d863f1b9210f46e984d3099a373c6e587472f92342cb5080050fa61d6c12c42198432370212cc4552f7d08666e882950432001c31786311ba6372417491be8433016c67d825d00d201ac88b8dbd1b92115c6e182771b76086401a80730ea21f2488282590186110212ec38f1ba6016c00382df09ee36f4324825d2352036c6df84b905ce020447b8dc50f3e152cbee8e3f1b9d13de13382df852a0e3c6e9805b19f6001c16f825d235236fc25c88f7220a1d4427b8dc9097a1a1227bc05b19f65f8402d8cfb00e600dcbe9425d85be016c67d800701b212ac12e86851b921fec26784c91b9a373c6e586a908be389427b81e503d608746db8dc51b7e0e0c9b182191b751a1622b874084bb016c67d912304b90e3e02d8cfb000e09941748dcd01b622d425584d1099a37246e591970fa243c495480351b7609ac6de805b1a5233ea120c2d52251016ebde92410d0a374c03282411b9a03ec003805b0986036c6dd838f1ba21aac16693451b7218bc10c825921561e7c15587b31b7e367c1768dc48d0b01941208dcd01f6001c02d84c301b64d1417b8db905de0bd46e283c724825b121cec39d0351016e1208dcd01f636e403280071b921a1402d8dd3098e036c17982ef05ea36f46df8dc511ee1e7c3d98d092fa9016e6e482411b9a374435592411b7651e484297b500b51a1607d8dd100ca001c318862d1b7a374c179914684830e3c6e882411b6a260cbf782d1095e114c31897b90fbe44943cf923684830b449a28dd11b72076c1208dc9095e114cb7442419b72076c6e89345163e370c342827b1ba609046dd4b1f89625f6a2fac4cd0be9260e6dc85df23491dfe257844d24091dae0ef8db88c7f370435793450c7e088c1158dbb227236fa31fc4c91b96133c6e784d11ba64d1400a87472fd2117c31f474783d207acbec463f80ba020c16a84ab201e46249ac802f07d608a21cec373073915562a495ee8973445c67d425d800e037445a8dcd268a370412e8dd30ff6036c6e484c1073e0fa46e5439f88ae4bca178c1df26d9099607e825c819f36e467d81730166030406180cf00d243dc6de40cf800e033c17491c2819f36e467d8dc1004212ac00380db0ff236f40678dc5073e17b46dc83c719f603042558007188a176c1328db722de1e043d191e51b7e19aca9883471b8509962f48dcb096a1642067cdb919f61fe4057d7ad1b79008617987f91b79005662282651b9218fc6db811b023a005425e84b5211e374a00ac0af0aaa373c3bf80211b7a) (ReplayFast.packedGroup 6 0x15cc891c4d508c65e4a88ec2fb0cfe1aca88dc2f723f9445e32a8fe8917313ac35888b90bc1440e1b1810aa1f70e149519502a1ef1ce419186c8a1eb1ce4b7550f386b644d41c450c5a9ce0ccc1dc9136a15b063c2ba50ab8a2a456c2ba90a9824255c2847c1ff1ea5421e13392789fd319f43584fe1a9fe0f2a3d4c6eb0f513ea639b859d28a53e9602b977504a53d8609781bc9d1f10ac2188051213539de11e888a9cdb01f402e80df28a1393626390f49c8350bc23981ac9c7f587c23b80db1c7b174cb034e3b810e0ae2712c6992531388637396f30dc9385e33b86711c270bbc3524df18cfa0e3a687c5411a1d374e04091449ba30154baf4dcf86ce052a6e6c2a50465053602a8541215e05326e5cf571d8205cc6b04439843a10e26e4c26b0d85371e2fd93909b8b19ec69f4dc389ca1ada1edc72f07b536f633d86ad1b7937062e88dbf8a464b6a6ded3a50e4d36eea77861a9b7317e4365938d0ce536de16f86df14d5366ebae8644920f1474aca4269a3ba19da00cc9070e0609a4924801906c6434a6ccc65b0cb22eba5d9d579170610345d949078e3a36640e8801903aa043c1d1961d04d249249749227250a54c41a883450c1a589c023927684d34e5438e951280330bd40fb871d1b3207441e181a3033e07546828269003215640a682f50e3a07dc1e1965304d30bd40fb871d1b3207441e181a31a0a134c0ea8383033e09a49138737256e1c24b8686d90ac205349a6963f13fa19dc911979708f509a617a81f70e3a36640e883c30346341426981d50706067c199860b0d1637f433b8d9b2b4e12a402a961b04d208cc4838367269936d62578e769b3b076c108490786661c7417a84d3120e48b26cdc47b0ac2488a6ccc5990b3e341268ec1731a391aee35d87089acf05d4b5349f1824e04ac4f84d298e625d9268ac51d08e65c1c2a14d11835206bc0f885889a1f01549118430855b021415693a092af009c015951b25fe10c249bc9371a1e04a409789569a1f26a40938abe99fb014491c4cfb8d1a34aa622c4511805096612c84af284530560e8804d039d301e029804f03a5300e95296a097ff097c8664bfdafc649e25f7c36704c60eacaed4b23853e0cec01292d4963f5c148e94ac1821e06aa512c04d01492876346966c93c719dc16484cd27e102be0578cfd127a197432b8c14927b33f449e8c1a9307170cb03493d8c2a33f4add48f780560a9c177853891d711cc92e48b58c260b7a44fc1852efd200e1c185828fdb0a7c16447c189ca1ac23d9c73720f51ea639b884a8f4b092c8fb47a3adda58642f894008d2f1cac18886968ef31a2cb40476b8e720c7436447478d22490a3a0c42510051bb638284a88d0f1a2434386ef17e253dc5f7928317111a26344868723d51a2634386ed0d122ff49418b928d131bb437794f718051a1e37786ed0d0e300c34586ed180e1bf4376865f172517362e683c11a011a1e37786990d1a1a8434f8bff17e2171c396855924ce4f1c87c8bcf07220f045a883c90dde23ac36782ff14fa3bac5128f6b15951a162ec83a68c7f00a400f81468b7316e4094812b13c516e650e8127158116462c88a17024e2ae22c8c1290256276a27bca8b150613945384117822e38a470982ab1c4112e651d812715cd110e7708e8102e236120e3d3070886043c25c8443038e0f7439784f700aa007c2f4835f04ce1644b2c85f08b23493c2ab44f788860f7439785e906be043c034924f04be00b41f985568887110c21f835a88874c1c9df964f01ae0f7438195df088612e60d7833306b5110e382924f019e4fc42a1856c888307c40d8443f86664d0a21ec1eb2d650e76308954a871f1934358419780d2065a183d1d903990bae14f867685bf11cc33b42958e0a12848d784a684bb168c04e8425094d090608796a8843303b412041598376446a08bc1171fd20abc7d4411785620ab47d240cf8e0a0752063c2e90d7a0ca2060c0ef24d102be44f8df111b62eaa02dc0512c35005635284cd0ced002e04e963a801311b494c4007892a1e6a002c00b052a370c00380091b6a016c67d8db902e6001406e80151b7645ec3a8910d017e056200ac00705a209dc6e0400b9b82001c1698dc505a202ba003c007002a36f400580091b6a001402d8cfb1b9a03f46dc87f91b81005606080091b6a001406e805b19f65e946dd8db902e64ffa005c00b163e3722005c0091b6a016c25784bd097637340678dd2800f002c6de97ad000d002e0048db500b633ec3d480091b6a001406e805b19f651646dc4007801236d46e281e7000a0374063805b19f6005408b8dbd04320204041800b1b7e372c11580071b8e5ac46dd8db902e647a2003c2190016000c0048db503ce001406e805b19f6001c6e080fd1b9a36e422d81730ef1001e10c807f1b6e002c0048db503ce016c67d8015000e36e40b983c702a645743c081b30f460e7210cc0091b6a079c00280dd00b633ec02e87f122521d443c6911304ba086421e8dc684bb00246da81e7000a037402d8cfb00ba00540038dcd01fa36e46e0919b078e4a5c6db97cf227508660048db503ce016c67d800501ba031c00a8c451b860d1c0cb8dbb006a34548c4419784464cda08bc0091b6a37140f3800501ba016c6888cfa8043177c2dc400980420a5400280211b7203f46e6854f0a9a))) (q (ReplayFast.packedGroup 6 0x167c2838b9709ca414237bd419209e17c4ad48b7716ea2dc432c86f70dde5c045b955a9a09e17c4b8095a9015e5d8ca4a9760af471044bcf57a18a2a158c554938313195e7e83e8afc8cf3182c34c8678af2f17e430c504faeba413abc8d3b51749413e71280af209e5dd65bb93d716e5413e712904f2b532e2c5bd8b8f171a56a483e504f9c4a02bc21597611c4a413cbb1cb8527ae2e02827c41119ca413c38487170ce217e49c85761815e2e84bafd3d71739414e208907ca09f414c82785711e755d7637387290e115ce60118a6b034a11cc2888503231e1d1c1518674ae6f008c53581a725b611cc1c182690cea49242818093178552f614f94bd05d55cb62148a370a855c9e05593ab009e18a2b85d62501ea0ca2b83d707070629aa8eac4d323a95c1e23982df0cea182c91356dda5b6359436f8d3f8b2e11cc16f96dd0b191a4e3498d3eab5b2e14ad68ba0a4d31cac93456b58046581cb5a802cae0b164c2e086df0b1219a499a56f58dca477601191dcade75cdc5c256e98d325a0299ac5c12669510e2cb8708a8270254af754078d321c7a982c28b0569358e0118d63260a0a6cb0351e981d247a29e2c38303594e561f28414a6471ce4364523d8e760f828f1c5a90cf64662855cd491b0e177c6c244e789ce4402754c5ad21553a2e0b9816f1851230e375859b23c522fe2288f909177165499148b78e6e4baa459c4af087520062b7847a80d3020c03f8ea8804701a401188b7272a008ca2588be80d716f49e24069a47a008c03580690c9219ec45994131d1620042d49443118522ce01194071166008c6a188baa47b4e5491e56e181420b2ab69c3ff24bd5b360ef8210ad93182c34c864aad8b0a941c6554380aa550ab3ac333261d56ae37283852dc141661d8810a9b5f0db48694917922e36bcb3a90589d1b19c433b82ef2dc1369e1c8810a922f245c7468da6a31f13ec8c751c3ab561cacb3686c10d861c7c1de91c2ad530ee450e4e65ad5206e40db8e64ad5300140da8e08ad4f1c0c36056a390461674250569f964a196c580411f8db61b7408f569b97f616b4605568f89925bcab44c0870009286e1558e108ecf286c00787668b0316042659610ad0f10fc1c381b0aca71bec3668575208a1a1ab26d0710a85592e208848ca39b552c8e6562d8f961e5c20c561f9db20f1c766561d8dca581e2959606ac13167c0e756078a5200b2afcc4e50d6a19eca6885a9272d4d5630293551c2d423e67f97890c4d127e24f91a69e030bac26692c89d5b273c5928b67211e309216bcb35141208145cc421d843a0b5c1494ea7a38a592cac34e9f8c260a7433941e383c607840ed81e71e01078e74f81d903c63ab274fcea71d3d57be14f82c6abb714ac08f51ef80fe47ba5dec1ef07025e025d8cb731762103c5de55bf8192035c28752518dd64942addc23d0ef947ce07191f2927316e449c812f12b1403e259900eab4307340ea85992c39561e01980e702ea01baac0c081059e44a2abcc0fd0a1d3876040807d1c395036397940caae31cacb47551b853e5a428c3c4a5230e1282a89c29d0c265932a7fc5c11a0153be2399298a9ab184c11954b3a2b227b2a3cc6f1299d519e1c890b6a8b3049cbb9545386d2397aa28c1af035a44d408e802901ae112c2ab543b83e206b2920c3eb2482112aa1ac16506ce0d6aa00c4c70a1d4ffe2318e24a7e3579c01686131bf94a9e10590b92d12178a161d2a705854fae1c88a1ca7c7133423d53dda3720b2a562c6ab07912886231867493cf0bd41e149af93ce26bc510812715894e9614c8674a6e305a408f5359831e3d829aac69d2531441eaf39106a68b0914125802ca67303b418187b504294bce8579788a20f441cbca45918b22268c0978950a5c3063ca5952c792b61c2c96352d5872259da963d2f112b94ade95b97270252049c56152b7935a24ec097895aa5630e5c38992a38d9e58a225cc4b9139d4a3637086449ee31df45804f6da51a56fa78cc40b09c214d42f381bb09193c4e19695349ccf399cb388eb69d433a847b686ab1f393a8635786a91ee134e678c8efd1e263a843fc8d38a5370b7416c8fb692ff26fc4bf820512713bce6088ef314754a5e49689ef0416280a948c2350ef949fe0da8f52a4f34f1493bc54d25124b1a934c68d1a7d490e1cb9676a483175c9aa4d119a22163a09dc13b028600b28bcc1d922f1359e0ec8d66a2df076c8b74e8d88a63a32237c46f2d9944ee0ed913a945b0384516523981d201d28cad19521ad48de25a943aa45711fcbf2520788be5f0a726c0fd1c99212625788488d1317743445205830a5972063c0fd018d480e2d095a0a3fb0d8cb8551f78c165bd25f3cbe72e59479606f96d2a3b30c7416251c989824ce28e2c1b52d3d45ee2ce917aa383165497051bf80fa5b22874c1ed21d146e607b973886271ce4189406580ca53528dac4cb2c5946be291961ea34b0cdcafc519b89a647228cbc4b32b014656a099586a2ff006c900517b8e764f8a1fac3eb07ea150a3ffc7ff1a413546338867709a2354285ec053217945e60709760a2bb4fd42ae932e8f3f444c3cf97c124fd019e0338225021a014c01690b306fe0e728a3c1ef268d45161ea8708a23317c4832921e8113038c88c8088a273113cbc85133a86a4092450c515121a22842b951278bc2) (q (ReplayFast.packedGroup 6 0x282c1028aaf2de63d848ad818d17222a8e2cb8d02879b0a7c1e64a578a62295c504936b1559295e6a18a07974214c4502936b15511a4e52c85310d26281c2988a590d26295c5d58b771416535c5cd4a579a86295a298c5310b4a167c5798aa317562ddcad68b9b20fa1fcc9ff8ba6954714c42d2859f15e60dbca888d43176624345c74531954614c4547cb351a862cda298caa315ee2a3c2988baa96530ccc1dc94348a630dbca888b910a2a14c45574a8f9546296457b8d4317320dbca888b8f0a2a24341ff91271d1216a45478ba4954729641b78af72a222e845cf8b8b0a2a2e541b7890d07fe449c8a18aa295ef29641b7951115e62bdc5d58b772b5a2e6c5c884e50a2a41f4b258ba7010a14cc09091f527212bde1b795111a862e3cac48aac95e70dbca888ba1173e2e545b88b8b06de450c4508aa3973a16a4547c6992221296639695b306dd1a4e5cf8b31172a2814a6b8b708a6314c409088dd29ca298a1b7c36f24d250643494a47a4f616324ffcb7d2a8a158c10589868d270dbc6e08692922319ec8c0469393fe1a4c488935b170524463498911140e291c5d58a579766545a523c36f1a862ddcad68b9b0fe6139423196af20b6282a503cb29166e2dcc9304911940e24445d54a078d26350c1b7872d0b8256b483e9407174d28065d08b9f22865c4c5ce469396fe1a4c1b78ba115520cb48909487140a26342cc85d11a0606341be828b2e2a4f324f4d3972a9e1f02349c69315ea2a3cab2942c8d272bec1b78b6b16022bd43498af3151e4dac4f4913f2916291a349c72b15ea4984327869315f927fe1b7888b8ba24f1a1b7c36f28ae222a1b7d10314022bd45bf836f14ae56ec551436f86de222c5008af5165644fc4ff8b7b031e2e14a2596532a462e02500c88b15ee5d7452c8a0717162e445968b891ae22802503c51525ce281c59b89ef2ece42b2503ca0722b65bcc5574a078a2a3a249dd868d18e616a48228573140e118cb7653bb94062e5ca9190aca5cf1cac502818f217616a4346871e94b34b9c9dd8b8b17222a94a458a58a7770dbc4458af725ce5d749dd9763155e56ec53157638a2a24341ff8e892b122a9c5559523224d4eee5d0944b232a2e72973caf711160dbc973913f2ec62e44552936b140144fe011872b20fe0c649d686d90d1a28749dd82990d8e44fc38f57638a2a5e442d29762af231454486853107fe0484bb194f18142574c0e9846329e135c610285e30b523a246b88b8caecf16a46b88e8916654b9e5d08aa926d64b9c50281210b4a028418c81d3058e5d860c6828b22ad5d7657b888b06de5d84bc897672eba145427f872b0a5e0ffcbc984630ae616a49e4579197422aa4a43856113195dd63468c72aec30dbcbb0888aaecf5d9c5c886898d121beabb3c5152ec75d8c8018a0b20de1bf430b852eaec7145455789d9215a16a47448d7115555d8627f872b06324dd257bcafb16022bdcac48a8eaebf1694431575d954a56ec52c56f98a9a0d6a445d419111556a611e8dbaa85b158c4b0488b911650b45c18b7f170a2a8c32c91fd2786295aa16c88b285a5bec0575103875e440aa3dcafb0cb22bfaa16c88b285a51ec5d58aaf23fa298c695823d1af21a645d3547b911650b46a18b8f155a0ebc0858365270a2642a16c88b174234ac34c975e9117222c9c1cb8316fe4d6e6a18b84a3af0284164504f8b5242b279dc6fd17412dae5b68afa91170dbc5b5888b171e350c5c8488b91162dd6b8980ae96e72cd432c8b36911714541b78b6b16da222c37e8ba70c16389434c867308c60a2c2b985a90e4e0e445ba837691172db428a93b511160ffc11a8e8917562cdc5b991eb0a6208d4557823d2de6298c48f95d32dc203f49474b75865a2aba5b9c67b2a7a1acc53182f72dc20b2c5058085031e24245574b6d95fe350c5804b6b97162bec5b58b9d0a2a4e44298818d031e04848eb8a0496d72e849ad93d686df0dbc37bc68d0e5655c436080230e42492c38f4583aece42ea1b7cb7306de2dac5b6851527050dbe5b986f7285a413c2c18b2b031a0dbc5ba8da706f1160e82786f716e6160ca1687291e76485a827c6f716e6160ca3d8411209e5254a3dd5a916e550b637b8b730b0650b457945838dce5be4305858303e24f069a186e496e75e845b953918d32182cb3d92b296e702bcbba80af16e65d8a5bac32d15452dce057976116ea2dca930d3c127212dce20897908def1bdc5b9872924c2389437b8b730a2651ec9c18b6aa8f71bdc5b9872924c21b7ca16975d0ce21a7cbcf8f3b28f62caa79dcb8116fe3cec5c1575daeba2dcabcfd79f16ea5e7ca4a8b8e96eb1044a4a8b74af3f56a45b9542d95f65e7c57a4b738dee2dcc34c8e250dbe17c4a1657a1ae0257e62f88e24a4c358442c09260a7072a842b1938313093cee011864d16f635e411a8f3b0b4e2df427287c12bf241ac33d82f714ae35b4a6882cb072207dc04a97a1058a132c9a357a18cea0a2c9128aa29e77167c2b589ff130e063c0ff81bd024e2a8a37bcf3b0dee1c14699579f88225e7c57f55a9af422e2aa3dc0230e0a0dbc86990589e771bdc3838b730c161a6471286e50be251ea5b9c0af2eea02bc37b9763015e10acbb084111e762dcc827cb75171d2dce82784112f46063c83e8b72a09f2eac9eb8ba496eb41f45c64b73940e) (ReplayFast.packedGroup 6 0x1a3e34793ee82c30d941d6816106bd26f64fb81ff040a26f24f3c1ef13cd512ea1782c6a64713549914b718c52107c5b84c198846497a251d2cd24e2128a504ca090dee30629f5c31908013066a2595a727d630629d6c319053e4eb2ad3d3eb0c9e19749788ba8ab4b164c3845589874651b2abec01b014d38f62918e3caa9f00ac1535547ad3a19d258fc51d0b2a2c7aa91c5230ba60e9aa8cc0c9019a176aa8bc6eb0a3a1b92a86c6eb13fe47d21dfc3bf01b5541602682caaa070ed41db80daa9e31b8c1aa8556a9cb036cb738505201533f62508cfd0949522e09f818aa8c3153c68f54598e0a1b0a9ffc6df0aa6191a9f8d0bd0a854fae50493bb84ce51fa8cdc0572a3117262e485d323354e460a482b8983b07dc06d4a098dea307432e8a08a6f34f1c2698d2aa6d70ccc1d1913728714d6e6b89657028d4d1e1b1832107b1366e1d183dc85cf0b9c1748d9a82bb0cdc0ae45bf8b7e11dc2c452b5827a008a94bc3a306c652328fbc3ad01b5307637a80af183a197c504d2f11411435e6b891cc983b5c4c60e4c19a5e2306260ed2f11839432617f915ea01347dc34c860b1ad619ca79fc4ff2dc2577448f80572f093cee29292b49d2311e41754d99874a46a26c7c36d24792e7e3058dfc96db3dac5c24b2f8a2a063c9bc4aa98b523a42547c0a12edd298618a8a6d1fed296e2d294f09413081c5d18d9917590dbe34d869d01b5081e1b7855b040d28061d48a1c8ee30ea49e38d2b2e2e23f2298c51d0b2a5662103c2d719f6081a16bc2d7040e0dbc9f8872b2e1a2cdc5cd8a0b27d642da16bc20705ae2cc4744934685af518416b820706de2634395970d125a15644c590b71d120e4486b898e85af28049f882d70a622cdc5cd8771155d1a4e18d81c28a630b5c50093f1040e1a4c59782010a611a4e9f88a01040e07fc5048a0103fe4fc4103872b0d262e5216bca0114b60b5c5804a5b94024fc41038a6114b65dac54b4a6194022bec8048aa894b707fc504c72b07960e4474490d70e46565c5cb4a01840e4fc450089ef14061cac9534a0186de081c460c5a30dd6363a32cc2672e1d081e1b7855b040e1ef45308659175628245b68aac8cb3280410386591a86264c5578127068647f49c847bd875e0d940854771824e42e419f90c91df116ee28d92b485af4024557420786de081c598855b151d081e1b785bb040e159453085690ee20b5c7b6898b03fe0f2c1c888e524ca365c52d477186de081c2b28a610ad23cfa103c36f0aba19643b885bb27e2081c4c88bab2ed62ab2103c70b06e6350c46088bd13262e6c0ff905b21a242dc10383cf09be07ac16987bc8ee34eec9f88b9514c228145cf87711e7516ee1b7855b0b750b5e16b935b17313db610295449e7f280c94b95448b770dbc2ae85ba8ee35164a35465994c24dac50245bba7e229842dd93ff0ee23cfc7b686592012264aa2cc6af20b5196632c8b6daed626423b8cba1140a2634bb58aa88b773cec5b68a8f14c23cec385936b0dfa230445e8bab13262e6c0ff90b70bc651ac82d839507260c0426f87710fde2abca2c85baa4f3174493c430986120c5c06d547b8d321c9a80ec5d701b52dd65ba901d090211fc715501da03a12147174b759c6240b4241901e96e700741534a61a2060dbc2ad836f0aba51ec5b98b9f17562984a458aac96e751ec5ba8b31166e2dcc52693c3152d2dd65ba947b27e20dbca728d4313262e6caaf8a62a9cb2e8437d86ef173a521e30594baa8f7295c5ba511ba236247a5bacb752777156c1b74b7596ea51849f8836f0b46146c79d947b277604f42a094870dfa2abcacc8a62a90f028448f95bf03a237040d853bb8a3649f49018d710b464eeaa3dd3f10dfa2cdc5d5899316ee55f45cd54618aba0dba9c8d391155d50b6142828101f201ea9ffd47b16014fc62ac836ea7771bac2a186e507fe5e5a9c8c23d14c54e0e9e480db01ee4a4a9c0c12928c10dbe881836ea37b0c848de536b9416350c504535b8bc6551c85b40a981ea02a29a3d1951665008e011964c9ab3008c6ac518f8046463a82cc02320b14d16011961ca66f008cb0351cd8046473297fc02327e142f601190bca5cf008c9a2413b804604ea883c023220d35460118d509c7f008c71f51478046451a87dc02321f546ee01191ba84d3008c13449578046255a40ac02310294ad601195a48e8f008c3a3400b8046002a88ac0232229016e011805aa4f7008c99b526180465ac2132c02304c9492e0119794a493008cbaa51f5804657f28e7c023239d41560119054a13f008c84f51bd804646f2781c0231e05470e01196e2a35f008cb7e51a980465432185c02306150ec601183b09157008c4555181804658ea8a1c023235d449e0119604a0e3008cb0d50458046589a1d2c02307493f8601195a69dd7008c95a4d718046579a639c0231dd50c4e0118312974b008ca814b7d804654125b8c02325fd2dae01191a895ef008c9a3431f80460c7a579c02324912966011924a81b7008c06d402d804600b24ffc02320e11a4e2f185a91fc114c6acb938086df008c1b785310d1a470a298c53116561a4c4ff93828d271a4c29893828d271a4c1b745318a621ca41b78333077243e41b496f8825304bc094894a94af0a7ca714a0788222612349c7292b6514c65038a8f0d2614c452c8a571736)))) (q (q (ReplayFast.packedGroup 6 0xf048e54295afde0a525acd02920422d64bc0539b85ee4e6aa3ad4750505601e91781d0aff30bd4bfc5805918a081abf6d7ed139d600e137835eab5b419cad658019ff2307abe3c25f04c65f1a455c8ab0782036abdfd7bf178d283e27584e3141d396636f8611085e150a6f7cdef1cb20012bffc68d0e561b1cb498670affb19cc33a861108f5266eba9804d0fd926164cd8984aff71d1c33948f7a3ba23dc01657f9a45e59242c54269805a11e413457f78bf618dabf5c4d31c2d5c1633e953c8fb313ac3ec542787ca509a5dec0512fd5295652a85d1177a51ea69fc5c12e0a34fc68057d984ee55c2438c5a508e621c471f4f8dafb23e341058a30afa3148cba55047846a3f4a7c6c9812fb227ea45fd0471f1a116c45f5631a42211cc70b55f1810e0ad2820c60b2c6219ca749c5590855364e6c9904108b6410a697c09f0059349e4e7935713012f86749893a937f34bc4df8d26940f4b34be8802b2be1261e4c38a0713192ec68338be10cae2ec2bf9c04b00f551d6025908528ea01eabf7d3e900594a3e94784a6a07f117422f903eafd75fac0ea57d59a925f547ba57ed939a19f44e857eb814e03240d84bbf8346166429484790b1d2ece5d98bbeafd3184447bc8f72f855f9606580cd0d495f8eb2381d4abe31844af857e185d20ca2befc26f28415f762f48556afb70a8cbe14be18cae19745f05751aea20b12833d06717ca102c2078bc0a0cf10342078bb49def419c77b57d9840207fc5af57d78c9a273a749c9c1040a26024e3ce930cbe19744e357d588a23ddabe9d0bf0ad95f4622593f3259a0364aa357cfac32182c3459630abe357c433857cd8052165423c8d10af930354064832892fb26f44be57c7854e0052be2d1dd23995f0e2388676af83132c33a528b88ee4a2abdfc41117d55ef638281d0af773624bdbcf7d02e63b8a5f1c18500f52efe5df8be2af6b2a1c32d8a8aaf6711c491857a9ac324b32a13c03704b1399e4c489950b5a262a72ac8fb0a0d34d67cd84551f2534be733817502e639524cfc99f1a69348e6918d2e9e77182c7314e51af36191a691ce51208e05bc6914e63a09a3cec0164e53a59a4fcc9864e5182e239447294d23a84e348a729ce6108a2398a728c17502e639442288e52ace300a42184ef797562ddc2728b9a9ddf168c2d2842a937f59c469a498593222614272898a933f3bdc22d8eee9337267c4df84e313353bc624084669a635ea46b04d2f9a5e3bc46984e93939e196c4e44d319d2634c24cfc4e109d6267abd6c5a1094d5eaebd5862f0c6240aabd5cfc30c5a3f32bd4cfc308aa3f1a00ac0150ce55e9e17782a684535e9484680150c2208a2bd2d1dd0ce55e5602a84309bff037c0738dfe9ff73ff47fd84511ae557d62619578922f00cc0188004918b231448b4ef188b611447785425af2a509422f84591afd50966c4845b20415086afa97a4a26744cca1294211b095e966c4903708aa40a2bd1c4e1178d5096a12844d1afd5e7e11a8d78af2b40dc6c2845d203d478eaad91e321a95e462759286ae23103c368c52f0da21862ad3cd711bf93afe1e387fd1d7d53fe1dc94fea4ff490c93f91589b7b0e446de44e7880e139a52dd15b121a048452d5527863e5c4406d544f87fe46aa9c0c1ff126927c60c6837c925724ac4f88976a237051409e91cea03b446cb7049398e56549a2dcc9390b7226aa77ad5a715b536d62ec901c96b35dfc2288d88825304a49c089d894db081c5c349f9a89e3bd24ddca6d059525ee2118628926b27e41058a2e85cf24d44dd897b16b10b9617282e6804312c4010421381de084a29dc0e71b69044e29d8112a78b07bc9e2509789fe425a237c59708dd427e066909ea57f1cd495f4ba3840e2e8ab7cc6072df1480e28f920293c7278c339534180ba4d02807c2d5201d1f9e0f287e6a6d3102c9b44e3f8a4638fa12cc45504b1311601b8c44af0b00d494042ad85ee0ab24abc01d12ad2ff61b18bfc9a2b165c68a4ae381da5f32060c1df018100860ef80209457117c571421383be084a4fac5a9122124d64fa8935041628aa77acef513b95e068109029089a40dabb7c0550865265e207840d132d5dae2a5871ea0b31a8c82c43bd812e202a1ddc3bd0776036a929ca090df90ec692985d7076108ce130823294b70ffc52d4233853608cabb3c121117502261688088aec7066c15180daaebb176438f54cb834a512c2c686e32c55512e0d2858e91571cacb7b88ab2cd9170e2e191baa637108c98d5323a8960b125d8c40b176136cea7d80789b4738ec9d982f72645365630194ca8b771bac2dd48c5918a36cc6ca84591b4557d6afa8d8508ae4092baac0f7285d545e28d85950b12163ca8b85d32f015c5e6af961cae1f052c00251a18e6e46825dfc40b177d205640a8644adfb09bc13d835cadf3107c31156f381321292b71c30b07bd046608c835aad63013c02981d4aca700b48e7954aac0b0a241a5828294130fbc50453f18842581298dc5a3263618a409e93f0ac9b4cdc2c4563b86c60c5491e43ef8dd21814969925f2bce3ce4a5b961d24c249ec1f783331d19589ea2f961da96e093c0164113822658fab0dc0cb01b21432b03c41f21ad581630184292a194fc6b1e86e90c461b7c9f855fd8dd21ecaaf3c6e90c0a577aad9c1f70bb5569e54983971539) (q (ReplayFast.packedGroup 6 0x58320ccd4b70332634eb7c802cac1b52dc96995e72c1a498492f4d118b2e11cc68851238a2a24342f0857307fe448a98ed31d26196346c3f92feb163109c31451a58c0653dc133864709a24694c5891bca34b099c30186e9234a191cb5f961d07d6497ac67c6052a61445e2759116b19b16b42f058cba772517c30186e704ce50148d298c987d65872c63c333318b188c31280572399630e5d185ad171563068c784a8b17f107c2138d70b01741c42524229ac4a08a2748c6111d22602ac5ec4630ced62ee5f4812f14714b560c692d4b17329dc09789d4b16f08f4ab058b5813203fa947d28f0a0d62ce33d94eeb1630eb40b5835eaff70ccc18c95ef258a4c3c14f8095076e62bcbfd584386664b1452b930f076a62bcc218317282562be308819f23ba4b9c04d87ecb15b27540938946b157063c56758a9831e59daa8fd51f155d6276133989d269a27f41425657866e595ac53c3e904b1629648b8258b147469401658a18c7e480ac39ca83128e08044ea5513866a544aaa1c5a3028a550cb77444986de11222dfc73b247a53542df91bca9ab0eb41ee5301866a097c113930129a90ff6305844708e20ff2b18d8732c610ff620e83fcaff351a41ae835f1a1a5fe494658978ca2625ac4fd27d224d627619b810d20f1626e573864d15c962663289710b12f13ac7f452ada4224ab2c4ac3332589624e532823d156162465e5841117d95e8ebf297e0a0c7141c77b80af20c53bde77b8c112f462eaaa89c2452a25623e142817f06bd5fae96d84732fd516fe2cf85230b7d623611e93ceb117014c129588988da551ac43c2ab06ed2ffe19a8bfeb10b19ec94c4dcd86663732b8dd71b0651620e14e96b4a6e3149c9b85881813655f24a1c031128561be2d087bb083a11c415f84a6887b0b7421e586b8dc64732c34c1a130d1618ea61987f27794f262d2986ea1371cdc9e485670b4a13b4c35985d21361b7436c985f012e618ac3fc41d08e25e4ac3ec6130ce5022601c8088b0f710c4bca9574b0c758ac3a352938142169446e986303a1426e2d2909b09524a4c2389794a41f094c112920eb0f3426c3388677012e3562c3bcbbf2fd161d636f9873a3ba068453557ebafd619c2c38c47100594756122824b256a4b9a2c6c58d23a94b5e0cf97a4a3ab616436f91d48b1b16942c692d730b161bec2e986b30bd16360d1858cad6b16646af96b4b0db02847fb85a52c814f3e9e7861ab0d7067cc34c139039d619e23684c72f255006bf29400b0c3618403d586593fe5bd2c31c10f2c7d618607d90cab0bf14e433982a50059617609f9574b0b7184c308800b2302616c02a880ab0b7184c30886e10b4a0e1c005866f094d616623995c4a3ab1694239943d1aca068ca6591d4a887382c0d850a9a2b242a4b3b5219a432596c02d53bda886460274dd3bd1d3606c2c2bc23d05650eee14f87ed013e02643dd8ba523524c5c1dd981b08da19d2c2ac28b2e29614e19593a5846a613a87dc29f0f76599c962838b0d7643ea908c4730b2e148c90891d325b607c4c2984a50132036c3a393a4b0a71ae49d2918eade7027c2185443854a46a2956c59708e6510c36d86d90b124ab4a1e81f10d221d1c8c796f2adbb11cc17594bd0dbe5b72900c0532402051ac28c39123a14dd639593749b7b118c14586768b9736f435843bf8b9a606c38f87210b960efac27d2c528e351c4200584d8c1647d2c25c56f0be15f6e14595d8af871b7c2c557378722533a4d3c36325dd26762fd867d0c6d265e4ce89a7081626324c3c997130d29b630a8a6c8c1f1b9caa542338c1e08cab83c6112fb51eee30897c28d2b03bc3dd43138d2a0c4a119c339046526f61e289bc8ee31dc4a1c45c98bb21722b6ed7372e0e5b729aac0d926a916460d985908f3f0b743cf4d979b2e1c8ac24c0852525611e1458a2093370a7cba998291336006c00f88bb308a1b84961930eb08b0bac780847aa7271bac9c95843853e4b2498b836f0029610623192bcb07f08040e14a6d88221034536583d8a3a47d2c1dc2ff29c15936838964c91571a5c45551e7a73e479cb3dc67b2cf5373612f8dcc8d1f181433b868f2d2101ae2c9927700d560e633885810e4d436606c90d8b06f0ccca1a57e386ca0f8288dc6df22365bba8aac73b22a955f62d1814503a905062d181409d3755f474d53bd8b3e4ef2847d5d5211d569e0b2818a9cc7398c01686e3088e155a214c1852fc501ae2c9806a8843181431484290842569ab71c73b075e4de42e696e2b06b5b440d458338e5e5c32b01c5a3005a1504b015831854a449ac17c0f9059560b63469690a4af138ca858aa6948f11cca1e859705d6385c26980d7148d278e14f89e28fef1fdc92b533985a60f1c99c582b819a0292c14d75300a21fb2c13c473287a385cbf284c7230d60960c08556b0471cdcad258218b26162ab36cbb5010e29da3ffc1e90ffd44c61c8966c843b43ac898821cb03f033c0e683830e41607696693f30ce95d5641197551189606e350869f01b51276145846324610c36065830d05da4c8c163849d0d8d1636239859714d6163436f8717287960666058a35040a2d8ac0bc0871771605607e8508b0272f742088bbab023103c7e9580f8cb65c425dec1d5177a073ac06cfe12135602e14f9480b013025c25357efa7d2129a8e5c0db1b6a) (ReplayFast.packedGroup 6 0x62c09c813f0fce0d441ab8363191211261ce84488fcf0d8c13382352b220f7439a862927bd16fe7ba8d7f006a34748b28edb03ba0d5c8094449805a35c4ae041138ae21f9a035c36302260ebc1d685610abe31141918321062a46f42df84490ab2052c47e8c4506c60c54929806a8893182c1338448988b0d8c91e48fd838e3dbc95b479b8c16503a0e3c0af1d09044e1b1930681530e8c1b19307252e56249df8d9b01521e6c2d281c706c60ccc47e82a5074654a4668985b239a044c372479bab125d0419988fd054a4a5c1b180a92872067c1d1934707ba1c0c9df87050f361bf49df8333074623f4a1c9741054a0a8cac4929722060d8c0e380a9033e4d1c1ee87030e0a1e6c622930d1f3e3bdc81b4c45a77e0ccc1d188fd28725d041529589252e0d8c054819f268e0f7438187050f360e8c1b183dd0e060f640e383332e824efca94835b2a3a5b2c1358d8920623df47d780e71d4205d474295ed0a9e47748148055188a40823cdc79b24be02ba3cdc79b03aa0154be24d9b87de02ba523cffd18063ffa054c3a306c60f6488193bf2b12071c1b192972e82366c92991370152291c9b540a9a05e02a471991630902141c81a5163978a2f1ca0e8bcaa26f0ccc1b19439074658ac89b91bd0afa4a2a6cdc36322c64602523c1c706c6440c94b95890b2e366c52351e9b17229128c0c5a906420bdc0e383630666440c94b958911fa0a8c145974107464efc1ee87030e0a366c338867b1f3e461c054925323022a2c27b86b4a3034604b1791e9010e2794c2b92d3146947a65e585ad2a622ee28c0ca312be22eea6cdc6df0b124daa0e3d181287223f41998d9b0cde563c38183a306c654a4af681c6a3030ccc1b183a306b6366c38188fd0cde0ccca1c95312269458e135951c9b370d8c6cd4fdf81aa18925d6c10323d10a5601683f10529044eaba809d0226129a5d5d51f17092e66ac689d0971f2f0cc06951897071ba4397907e95ff0ee4a7394e3033e62c41528afe966b1ba4b294affa39e543c8c049919322494c5d54aad8c0a3f7c37496dd053e4b2417597b323522e948b1930f262e41ccc264991955a158c4c849e38c0a009414f862913c60b7cc144aad955a157c5cc93bf166a4b442af8b992a6a2bfc0b693bf166a082c199836928322eb42ad8b8302564cac5c795a32c6b052c72f5535865a156ca9a8b82ac2b049c10090c6a88708d496953f186d25232939c6e927e249ca926d3572387246415951538e621b0a735c9e50efa27b22eac5eb2c6911ee5d78b37072e2c021fdc29f2499059e8e183fb02ce11ec92f92d3099a015c34786c5229e4d8cb55944282cf470c0b386c50cd21894311805707f639aa2e1d615152d059e96981670b8617542f483fb2e2e454aa45c251049200b28a9d2d302ce454c944944384d60d7c404cb7d1011454e96981670afe170c2ea85e907f64edcb0e4d359a6a35525bec6e122a6593a0b3c6050c4a2df41fd84cd2c3a46ec13b81672ca12df61fd860524be19cc02b8b7d26c5170e8e187370d921b0426686690c4618949f780570b86164c2c2900a8b87170cc108247266d4e069b186c2a6ef1b94113811b24c1470e260925f27de4b4c02b83ed0c0a39ae37490448bab1cac8e8868d0996497c36086c327de17548e14b5d80c6020c25a912896b70b4473549f7972a082c5984935a6ee0752457c16d13ee26f41008b5a8d2f24d4100938116b9035606a859f0e6e4bacb3140d5a8ae0894a4582a72c62032c06a80d9115e1a5c382850900f251945208d690036510c603548ba8ae522cb94c6f700f1522ea2b822528ca622c6b480492cc61c1c2d1856d2e5219ac0e683852bda0d9ca4557298e0a51646e482772c6d59c69f992710d81598eb589464ac63089415393632ef52de65bc844f08ba353aa32c22504a5291e2cb8a47304d4d8698786e105d54d5636997db1b714d0e09081d49acb166423998591aca532c36d86df0bd661e2954d23126aa4d8292dc1a328161b741c65259847a49628b9d4650565424e165925b2af140fe6e096309f171214849877e9b2712b423f91729b2300cc954438187024d0a4f0d10d0f9212ec4f08cdc9b1b364c81f8d9108b236325bccf8b08ae3532536c207174629b45bc5607803659c2ae3d3e908f55056a0a8d52a4ab032c92a54d59c5a341c2288e2aa7bf02bc7be53d3897e12f48134e879cfa346c2288e7a9ce73a1c739539fa7ea4ddeae389fca6b718fc9ad4f9f898e1a927b7c9df135e4f4c2dc4ea1ae52251a1f0c70507c1192e3fd864a9d373f0c25d8fc89ccb16e44d7867d126d39769769161058d18267508f9b1f3e1ab47b7429b853618226f7cdef101a1134517ce651e1239949bb8e5c941f280c5078a2e84ff544c9cf425f849a0c5412f8a612cae09fc5ff8e9a84bf097c9cfc6e90c0a3d047ef9606a34b1b9c8d2411982321b929b8d293123d4696394907ea1a70cdc9b84e9b80ee634a2e2d30b164101aeb0686e90b7e157c50c91a50ab2158495b814b0b8a01ac19998cf26d501ae869806b1d35434e5058a39147628f450a86550cfa4e7a74dce9b2e4e001274dd66d1d361454c0b8a809d373a6c04393df13413a6e9ef89468b8b167437493d08b7f1cec91e90d329aa366c18791bd0b7e171474d8fe12cc5631e1ff9402ac1b52dc3748605318e))) (q (ReplayFast.packedGroup 6 0x60fa1eec55912010f563748eec875f16b4825967b0e1d0d96572877d2b860eba189c31306ca4bbc1898c21174e0f542ae8be887ab603c1d7c3ef182d0c4e572831301524564590435186c621da189c39f181e0d44090971d17d2168c28d8543174e0f54611872f075e34ac9e392410d0a0c4c2d490d518410f56b8e8be9174e0e7c60783d5180216b42f084e109d62f14a608c2087ab0e7c60781212e3a2fa445d83ff07aa2f141ee80852bc22e9a1eec1212e3a2fa41a885a303a90f56090971d17d222ec28e835121ea109481f439fae3a0d5e2ac8be886a32b940548b21065a28e419f98bb060f049c183430f86c6593a183c55d13990a364b889d11ea62602130cb050efa2ada107c4b1096e41820f0c5852d8106463b184b7010603846d580c5041e08dc146953b056505862628c1c82170614059c5412c7d01d6c4d8ae080d334d4034845708a6354a034cf9108be353a003c323061e0c841b6806904e601d400384d301664164916400786da01a41398279311e0c3c191832106da01dc03a8279062a001ca64810b04e605840c881e116e206142d2817f07aa09841c18563015e1c246768c6519e631e46528cb3196e33e41f48633020600fc21c426181ae0c841879143036107d6057978083c30db4139815c8323061421496470e0a0f740c8819f2a8d0646ad083830ce905860c28306821709cc0b091bc80eb09e403b8323061e0c841b68075000e0c5413040698a960db41918069284201d62628a59260e55e2034c36d06420c8c0348a59260e4252034c07500d2001c1b6831506420c3c1918d491ef63de403b827913223df43548f7f02160d440fa8f7680eb01a41b6819100ea152c6c04075832201d4041800706da0c54190830f064601dc139827913220784059862b06a207d480a90251f863eac0ee84ad01de5d6a1a8c8670031078613c8077000e0db418a8321061e0784130c4cf03ea07dc93541f5899e0f7438280db0aba07c4bde81cf014e04e45b891fb2f25078681290290d5240aa0c8c07500d2001c1b68321061e0c8c1f4810b032210dc0f0827304f25eac7d78fcb231640f20f0cd8b0c5a36220c8c323061e0c841b6800700ea042c034816d03660f14b6a87cf0fa21e4c87881e121de076c0c8854d1a5906464c8819102fe3b920f0cd85207209cc13c8fc727f23eb20c8c6a906ad042e059862b2daa1f2c3eb8af30166134c25a83e902160f74382836f248e119c0f8847d2f7a30549b340b3919e489c085407580d2001c1b6816d03660c8419183c500ea3b7c6c1902d03b609cc077820f132240c47e287910d521e7c8198af3202d01d6034800706da05fc6c140698a9a07d4036800706da0c54190818b027e01a405980e701be03ac7ca8e09014e46f423e84cf09a63e447ce83e91a320e7c7cd406986da01b40c581f5000e05b40d9832100ea1d443a987c90ebe01a41308191038a46f45798351099e3de40f093511ef5078670283e9073e38320c8c26100d205b403a87530ebe1d4400381b3062a0c3c27980190a8a07840c8844883c33c249a88de083230d443c2805d03c20644957837305b65a747b193511bf515161b68f7889e709840b680750ea244340fa8007237a12ac26784f31e0e442475944f3862a0db4036818b027e0c84053816d00ea1d443ea8f7708fa356a130c16d00ea1d5c3c9836d03660f14107913b03b23a940b680750eae1e4c0d983c5227601a43a9875f0ea21f241b6806d031607d40038321038a46f457984cf1dbe09846ef8ddb07d20e7c6ee42618062022c2408ee080d305b403a87570f261d4c3af87510f920db4036818b03ea001c0d98321061e0f1406d84cf09a601a40f181c504c244ec0ee8dd91dce4d44774426186a209840f38eb308933ad49a88dd484c33e0c7c083e9073e3e1a034c36d061e07d419080db09a6133c255816d00ea1d5c3c987530ebe1d443ea806d0316001c0d983c5041e01a40e2835104c23e0c7c08f851c020fa477843519f32383c018934f1f39098602e82e11cda4abc703406982da01d43ab879303660f14107836d061e07d419083dd01b6134c255875b0fc61d54036818b027e017400383152f7a029c23e826106a201a475a87bf1d7109867c28f891f0e1aa427941f5800e0db40b681b3078a035c0eb81f703e207d4085854b04c201d43ab8793041e3dcc1e280750eae1e4c10787510f921d5402e830f06460d4475980691d6a3ac43df96d50f623ae21a8c3c500ea1d5c3c9820f0ea244348848efe84c3039c0758f7a800f0db426591bd06a207c40fb83dd0e0a073c09c97bd062a0c840038c15014e1c0c2a2844904c235ac337866d27910986191831506da132c8de81f702160f7438181f10e0a305419097bd014e001c1a881cf02721514224830f071616fc352826111ed16fe26591bd03e207dc1b683dd0e0a30540e781392f491126036844905090d4626591bd03e20db40fb83dd2f7a0c54190800703ea0d422a2d1cf0c4511262a2825286a30db40b08bfd04d60d446ab435782fe3b8a1a8c2352b2206cc0b68363078a099c2df80430fce0d441ee87350c520d5c0578d8886af05b468e916503ba059476c43518fce0f141b1816d036616fc021835706a2062c09c813f11fa3474637844891fb0d8c1ab818b027e04e41a88c3508911f9e1b187e706ae) (q (ReplayFast.packedGroup 6 0x372a5e2c05d0fbe1f6c3aa80c1000601c25d8c74d14722dc47e34b2194723f1c7e484b10e9a037403e854f1d82017c0f48b20974f1f8c5b8d7b91f952c863f88e750fb615bc278847d09022dc2402ce69100a3f123a6ca391f8e03346558b211f96117c22c8d611f8203e4079804b07d6152c7dc8e151eae112c2a785471f921abc2ef81df1d82017c3a682d51f9a18f48fa474d94723f1c258807d01ba1d3473a847d090215bc5b8c5f11f892d960dd90ff0ff92c8651c8fc71f862b962298fca955b3f04544c45d1f95296622b8fca900b06cc0db8f15021e201251cc0fd2c8927362a68dca937b152c7e449a587063eda4bfc1df03b63f242a68ec092fb2094734492f934a0814497491598ca1c22480d56d00f123f6326953c919f0e449f848b7aec2074a457c1a32ce921de99b95e30059219e0d0852b14d5212e12296b48fcf0b2c162809b31051f3e04e8427094d1a5e34b897e8f7f22bc4be47b182e21fda352c02515590c1ea33930885fb08141e7939b213902ae57280ab05fa62ec3528a39060e2fa2352c2fd01562fa460b8ae531763a742078ba686270e44161c18d261102ae18980ab16ca0bf451c82c31642156460785c5a16e10e61c8989487bb1c342f243318a424b9a055c2fd147202ac5f48ae5317644b47b543079d3a631c7ad40ab86262d94544833105fe308417b8ae505fa28e418380ab234215744de869281572a24572831316ca0f7460b95f3296e0c1cb1e82fd14722f140558087000a04ec0e181ff13990c1e17e830714710f7657282fd1472570c183834286630c4c5b282fd14720f3c10281ff181e159c4e642fd85862c8417e831316ca0cc46108a8905fe0f7460b8ae52b86615c1e4835785160e44a4442fd85fa02841ab831305862c845b2829f0f760b1c3f682f700ae0f241c891a886af0d5c17ec43905fa2f141988c21181e0b0c59085c505d662bc9b045c588c61fca1abcae50b8a0d5c5f445c586260bf419882c316425c3439e85a5077661bc8ea443987ba305c3df8bc487bb0cc4610831305fa303c1618b2116ca009454482ff07ba5a4433d84392a7e2f1221cc3dd2d2219ec1618b21004a2a241988c2105fa0c4c5b294f30f761cf438c94d9235213547d943dd85160b0c590831316ca0cc4610802515120bfc3029172873f34148da867486632b941ee8a89066201e460b839f2b362fa21eec2c32ff62c821cfc33100f2305c5d382c31642103c1cf904727d50e7eae18fd286af0c4c1618b2116ca1e7cab28391306e2732198c2c32d522c8217ecae505862c841ee839106262d942e28c2306660e1c1c4818d07360e6421c8c01066215d42bc85b305fa305cc1b839f28860d0a198c51506ad0bf61898b6505160b0c5908915104e0a7c54495c330ae4ccc19e834305fa00e4369832f066244041f3861c8b8b4e241ee443987220b0c2e243dd86262d942cf82c316420f7460081a3087230849ab8a89283630540908d63067e1b3c2d485c10e26308a21cc3dd1802167c1618b21087222dc5448c17047a351ca0d43dd8d4a2f143d88c1707ba308421c95c3067a1b4c30e87bf881a2e9a1eec31316ca1a945e287b1182e0f2417b935715120f74375949517d10f761618b212ed2308c1ee829f080236e4ad847b186262d942cf82c3164222dc6109357004a2a22352c31316ca1a94610935715121e7e1e482f711ba53d4b7046a58b3e0b0c59084390e6e4bac83f925109fe305c5f4909b2b865c7c1a145458b3e42a2224c3910e461c842d4867b0bca0f1c35a43bf8e0a5e721bac77d046a0f2491282f72cd50b0e161839115ca1df411a96b90d490d9691488dc85871514611831316ca0efc390872d181e0d9451c879f051642dc1ba82c286cb151461183bf0e421cb460787270b522874610836515ca0cb419f812111ba4e5c5e243bf8a8a308c50e8c21077e1e7c1b2867b15ca0cb43be9157067e08d40c6812111ba58245e28c0f09ca1f0422486b50cd60bdc31282cb182e021430b848c8f3f2b941968a3922ae06340c78c011ed60cfc5f481210372165428e88bb0b1e29ac1ff846309162f121dfc28b077e2b9494886a586ca0c4ca088b64877f0a2c2a28c230cf62874610836515ca0dd4161877d089208d460782c90e5a02541df444986ca2b943be823523ae0b145e282f72a7d0b0e1898b6506ca2b9451c8449181e1df4a35823505ee0b0a224c54508911a169c493568b7f510c3be454595ca1df41898b65072e489411a854505ee0a2c15582c515111516189915f16c913ce8af82f725225b8221cc4390722625421c839106262d9459083970893499c61144398e6e5d9427984490e6e10e438e90f88873308c3d48be90e6e10e460b86e920f61cdc37495a5180214545e291ad174d10e621c8a390cf61ea45f487370a8a56943d98c01120224322a2d72327961c4221cc4f308921ea418c85bf087215122dfd41315e515162cf900a89e72c84279859f21522b92279c7a917d228e457291211641112639b844917d21bac4254449974e112451c852d15ca04bc2798cc51b9e317a279c12f0e6e56943d98c01178a102c82f44cfa9da1862224c59f1b662e9c27686eb0632336c79f842b1762335221cc4d509fe2fa45d38bc50816123404295ee886f4b1414f86e1002909a60d382688853168c6d94425824e) (ReplayFast.packedGroup 6 0xdcb3087510ea644343cb9395082a106c7e180130c2a081c2a589950a9e3f242d881531d81084e000845b02fb48146b0414f8a823f04090803b090a38549fa8d6108b6252ca5a899281bb00ec00080dd0a82053c90f85070a1257947e491c1113e4e9c2ae926f1ccd0556b508fc2829f037400084c10a1104a615887f681f30fa425a942323c9037623e8f570a5a227c2a08d611f822a240738037007601c43a88753221a1e5c9ca84151f86004c2a781551d8103062a78ec0811f0434059403d88b23f2a01dcf5700763b040b7803d1cd100ee7e5816d011e07b401d8d61000228242a780670a9a03047e18fc11d363f1c22792450fa24d7cade87eb1f42099430b97ab0cc5030607781ed0002153c033854d1f863f047e48e9b089e21242ef91250fbe5ee46d284f11f721aa423f8fcd0bea3f12047c03b1ac205b401e8e690002019c9af93f5039a3f2c7d0854d1f82185c020854f1f863a6c1f2844f248a04a4b164067809650b413c95bc807b05b401d8d61008e000403d403b80da372c2a7806d139a3a6c7e181751cd2372c08680e702da02cc7e093a7006e4a9492240019eae000470a80f31ac200ec0d9803d02da05d4734804d26b500f60008e1501e6358402e80f51f7200f47e48f5703be28e47e385df01f212c4033874d01ba03240608fb7011e0aa48be93390ea21d5c3ad8fbf0f261f8c1c082151b4a3c5417d91ee818301740ef84b12b021d548be408f800238540798d6100ba03d47dc803d1f923d5c0ef8a391f8e177c25880670dc21b8c06e80cb195608bc15395ab06fe3c547df807f078e43f201dc0011c2a03d47dc803d1f923d5c51c8fc70bbe12c43a6803b174e1e5201dc0011c2a18f407a8fb9007a3f247ab8a391f8e019c10983c706a63efa000c03d1f923d5c51c8fc70bbe12c43a680dd00fa053c27887dd0fb61f843af879302fa084c0458001007600c40608fa11ac209e47dc82f9011d05f60be8e691eae03e406481b3036e1a520a7ca391f8e12140a78fc082fb28e47e3803d1f923d5c2ef84b10e9a037401c81bb02fa3f040a787650115053e07c8a391f8e033423e848127de3f1207cc56f01f216d478a814f1c2a06dc7ab414f807a019c2b785b5103e3c5407c81b31eae06d47348111029d16d607c81b300ce032408d8333035103e67ab871d1c2a28e47e3803d1f9212c4033874d01ba177c0ef80f91f7e0d4c760817d1f8216d43f487ef22261e543fe82111cd21f346e5417d890a1d946d640f9807a3f240ef8a391f8e177c38e8e1501ba16dc1088213078e3ee407c8d611b96153c0be8fc28b6f00f47e481df14723f1c2ef807d09621d3406e878d0f2a1f943f185b709e21c342408fcd1f8a19b494d8b210fe2018c7e1471d94723f1c01e8fc90962019c07a8fb91eae177c0ef863d06a63efc1e382130f1a1f942da463d94723f1c01e8fc91eae177c07980dd1d82372c6ce87910eaa201201ec81b0f421c747e080f31c2a00f451c8fc7090a21243e587d70ebe18f240dc71d1f8228e47e38d610a96509c7e148059ac21d348be471d94723f1c38e84af0f43152c7e1471d94723f1c3d0854b0a9a3b0438e8d6108ca3d5a38ec8051f86019c3a68a3901ba033406480cb01f23ee47ab81db0ece0b541678fcd1f6e1c74117837f054e4bb43b5922c900b019c40d88051ead206e0b680671ac205c4734811101651e867ab8fbf00ce1d3406e81dd0f42358407c8fb905a6152c2a68fc31d821d9c402c16f1cd21f36088810a8f4328e47e384658a9611947e1463d81e638547ab88251cd20374064808b0c7a06cc0db856f0d2b2b0478a4683a24a2122340c4f121222122033c7cd00cd19fe78a96df1f8918f606e80c9104a022c91b880488cb153429d8ec080cf019c51c8fc71f9202fe2ef8f5680cf3f240338fc3017e38547ab807d00c628e47e384b10e9a03740ef84650d2a44a431e8d6101f23ee43578fca88cb119451c8fc709621d340be8d6101f23ee41678fb717621f7c892866d2d423f120bec1df14723f1c258874d01ba033431e87df0fd213c423e8481090a3f147e0817d27dd18f6036874d14723f1c892875523ca05b46e581751cd2043442480b31f81119651c8fc709621d3406e84651f8a0fa4240881a88cb3f347ab80630e9a28e47e384650cfe36943ef87db0c7a1f9434180208cff3d5c0ef8a391f8e12c43a680dd019a19fc3408f8b1f8218f43ef87e909e216dc23e856f27dd18f63a691252f6111967ab8fcd00fa28e47e3874d0d2a1aa47e540bf81ea03cc14340679f922f140338fc5017e385407a8464817f3f245e280671f8a02fc6b080f908cb3ee416a82cf1f9a19b47db40bf80ce3f1405f8a391f8e12c43a680dd08ca1d443ad87e50fc61e82232c06d0e9a1192033ca391f8e12c43a68b710fbe1f743aa87d70ebe019c7dc80f501f238546b0846597d24792033ca391f8e32ac16982d5059e3efc7e68fb700ce38542408db11f4208942328fc100ae18f44be8f5688cb11946d6856f0ae206cc9e28f148c7b03341f5802d089618f4aea40679f6e1d3451c8fc7195603cc6b08f571f9648e490395871b963e8473482bf00cd2dc63a68a391f8e037427884811c2a03d45b88fb8978b28e47e38fc909621d345908e1501e603d47dc8b711ac23d5c51c8fc70e9a03745e28be98a9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d820e5c4810ffa4a7c04541b981ca037473480390076152c2a78fc91d82054c081877b0ebe1dd46d6808b026a3f0423e852d0096486a0afc0bf1f89054e06e8e690076153c2da40f98002125402891a707da00ec489932f243215742ad853d1b665d0c20d40bf87da0374734803b000203e405f854b0a9e3f2476081e91a421dec850875f0eae47946b0804b00ce3d5c2ae8d77104903e607c8fc7091e05f47ab40f9800203e46b081530aba019a07cc0f91f86057c760854d1f923d5c06e8e690376177c0e5415f8a763d5a0a9d32f1c2a03e41f68fc3095e0004025807b085a11f406e8e69007605fc7ab8ec1104a076c0a9875c81f30fb426a80dd1cd20004698804b22ba019c2ae842d1c2a3d5c0bf847d104a5a5c76040c1a2261ff205fc54b259a0fb406e8e69007600047e480bf1e2a121407c847d091e12540258fc71c2a01ec01c81b901ca157404584310ec2589c889815f06a502fe26492cd000232ac06085f12d1e15bc3059377017e3f1c284945f1d2502fe06e8e69007612c42a78ec1017e1ffa060c47d092a385406080dd1cd200ec0f48d210ef61d7c4128f5681f335842a580dd1cd200cc01d8f15090a11f424784951f8e16dc70a80e51d8206e407c808a890b4b3430585f1103e5dda147cec10323076c06e8e690206017c0dd80e10072020c01d80010ffa2d943bd9113214217743af87750f22209409a813308fa120c2968fc1009610b4af283e31f92064400b419381ba39a400084910cfe38543b087630ebe01f407081bb0eee444c3c985f30a1e0a3c78a81930a9e0782147c0e101ba39a40dd85f3007614dc29691091d8205fcbe9419381ba39a40c9854d03c31ff476041939f86018c06e8e69007600047e48e9b03be1da469082cd1d8207b488a417d9f8613040008cab032605f46b096950a1614247e4828f1c2a13b4411417d83263f0c06e8e6900da039c0f287510eae1f243c9817d036606ec70a9693237216147e093a7090905f6260803b000207847e085f30a1a3f2c89c8fcd0d7a25fc3318fb9222a18f40be45f3807617742f6821103be3f220f0c4c1007600041f681e10a123f242ee96cc83cb0374ac38e6883273f0c06e8e6900763c5408281b503b207946b0803301ce17cc3c8878f0eaa1e1c03881930c9e4e9a2f9cfc303ca358407380dd1cd23c540ec81b5098200ec00082110bba14220f2cf150982037400096950a123f242f981e51c2a01140e780a48cff0374734847d0922209470a466380760ba417a8fb90c7a3efa327c56f210518f607691b6851f17747ab807d0976018c06e8e69007600040ef80e10376485410882cd0f22445488981ed1a423b020f2c0dd1cd200e403e84bb00c6177401d810503ca06e47ab80e122f23a5c90a878f05520b343c3819323be15bc1b9828f2102553c7db45f580022bcc7e480dd1cd200ec2638f57228e03b40ef8f15036a15c410896c7238916d6b528ec0887711f4240842d00a238521c0d661230a364a0bec1ef1f7d037606e817d0ac215640a5417d81ba177401d8001036610ec70a81c51eae3c540ec83811f8216d47e380ef04221e443aa966102f916d61c08fc1087638547ab81c51e2a076406e81b30bba00ec44f8d6101ce16d21c0c0dd0c7a00042fa83811ac117d621d8e151eae071478a81d901ba177401d81b31f8e03bc10887910eaa45f47e3845f1f9510ee06e843b1f8217d478a810f0ac202ca0e5c0df007647940e587571f921e4cb66463d995623ea2fac08501ba167c8ff45b78a9e34c2232cfcd05aa3ee221dc46501ca037c21d8fc688cb037400085b71d8248140d985dd007635847ab84651b3916de06e81b30bba00ec000854d1f9248146b08f5703be16d610884658bea1e4221dc89f1ac1084e8f280df24c5054e3e4910d0876004c0a941cb81de00ec01891e50ea61d5c3af879301164d448bc847d0cfd03e694f910881bb3d5c07c846501ba158c0a540f9800248146b0846501f23f0401d81b30b6a3f1c0e58da91c29072e10981b3000201340e281cb1e2a4cec03f81d913222f8c077803b1ac2017401b9661227a1d443ab83c50f26084426f87f1059a0bec7dc891b050916d62328001113e3584073863d1e2a16d40e585b70ea21f5499d90950a0e143c8e48fc909863f147e1847d2ca916de07c8fc1113e358401d85b68b6b03e47e0889f1ac200dc0d9803b0b6918f607c8fc1113e358401b81b3007607142dace150b6a022c3b085f58eaa16de8ba8fca8b6b000423e84832aa2495488a8fc488cb03e47e080dd007615b40c2817b1eae358476080e7006e119406e856d030a358407c8aac890b3a6c922446580e20dfe3a8910d22dd03e6b2b837f1f86037400083811ac203e421584650ac605ec7ab8ec10a763f1c283850924de01e4bc4446581ba595cb1f441b930a3f1a1c0c18500cd03e61bf8fc3007635841c08fc70936123c70a8fc514b203e21c0c37f1f8600ec22a8f5708ca14ec7e48ec10bbe05ec4c5437f80aa037465591fb06fe5e2408883810c0641321c0c3eb1ca50dfe06e805523f632ac1bf83810c4257521c0c00102725974142437f81ba01548fd83eb005a63244ab4353a2123b020a7c14f2e5627220a7c64f2fad037606e8fc706a6156c2ae814e86a7157406e8fc70a823f04109852d007600044c5965d1ac2) (ReplayFast.packedGroup 6 0x39a41f5843b085e168c8e081cf03c243a408a8ba52c06522c14d404180e2039470a804100be017476088411ac1010603380711f8e177c07780211f8a12dc0ef808301ba39a401d804122521da490a912f036606d478a80a3017a02c2051c071007a3f047e380ef00423f1403384b703be020c06e8e6900760fac05180b1a82e3b02051c00100e2039470a803d1f82014405182a9022a44d4944802d24920dcc1c1821705223eda020c0411d8202c42a780bd80e2039470a8fc3017a210469840bd80423f141f4912500e222cc7e340b180e2039470a803d1f8201440338fc70bbe03bc0ef85a900423f1406e8e69007600043c887df0422085484c81b3036a0bec051849f1e2a3ee415e82c1022a44d4b2693fb0b11010603880e51c2a00f47e080671f8e177c07781df007601047dc80b122261e4410882150366034c94d83c8816303743fe8e6880830374734806700e23f1c2ef80ef00423f1425b804109ea03043ef404181ba39a4081806700e23f1c2ef80ef03be00ec17d82150f22444c66e403d80e2039470a80671f8e177c0108fc5096e077c06e8e6900760f9c23f83811ac200f402083ff01de13c43ef87e10f8e1e4c20a8211025e06ccb518aa680e301c47e0806700423f1406e8e690162385424188250ec21d7c88980f902a63f0a058c0b100e2019c0ef80211f8a037473480c51f8602f45ae8113222602fc9d340c5816200847e280711f820f9c06e8e690082019c25b81df010600ec2a781531d821dec850805f02061f5c06280171b42039c7dc81931ac1044e058806703be00847e280bd21da2d7207cc0b100423f1403384b703be020c03180bd0ed102fe42081e0817b01c47e080211f8a019c25b80dd1cd200ec07080e71c2a35844208ec11f96040c22780f8816302c406e8e6900e23f0402080211f8a00ec05e8ec1017e35842a78fc3274e06e205fc0bd1d82019c2d4802101ba39a405f81051e2a07b40aa90e92bd64a2205fc0bd1d8202fc7dc82cd00e23f040108fc501ba39a40898fcd05c23efc0f987fb1f86210470a84831f9620949559138822700847e28067096e037473482651c9a07b42ee8f15036a044a05fc00105a60b547df91e11f9902f605e80211f8a01c47e083e701ba39a40208067096e077c041803b02061ff4910877b0fae02fc6b081911c2a064c7dc82cf02fa3edc14082bf01aa1d3a0c9c04500423f1413c8fa104363edc9b3847d08cd05f60108fc500020b4c16782d51f7e3edc7e685f5098e177428740bfa1421d5c0f2407181ba39a40388ec10ffa42843ab80bf2b0e358205fc0711d82037473487fd22261e4405f803b02fa02c46ce85dd00423f1400081911c2a126c88785070a120c64263846482fb019c0388ec101ba39a408180211f8a12dc0ef8083007632ac99f8da101c23ee470a849b221e0c6472a415580020b3406d84c71f9a0b8416d89a51f7d01c603897af1ac23f2c22b854f1f8501c60be8f15032607b403897af1ac101c60108fc500ce0374734803b0002017401980e700e21d443e482f1059a036c261815483270374734803b1d82064cb418d60832705f478a80211f8a00040259085051e38548dc849b039215743b68563085636cc283417d80ce00847e280dd1cd215c46b391c51ac21e24842911302fe078205fc0dd1cd206cc0dd91b91c29019e7e4854b1f8602fc0338ae51f8d057e6cf8ae30f5d019e05f8fc90a963f0c0338fc1089e3f2a033cfc9098a17b40008509017e00847e2854b1f86126c70a817d02be019a0beca591ac102fe05f8fc881cb037473481bb01c902fe2a58fc300423f1406e8e690a9a5a842428ec0804300840ed89bc8043008470a8f5701ba39a40dd80e5098202fc7e08041007605f423e81931ac24e9c10941db9eae077c0108e1501ba39a40dd80e50982038401d80010a9e054c760877b16ca1d7c2ee867f0a1100867ab83e51f92077c20d84911f8e3d5c1f28fc90bbe12c421681db1f8603bc24b847d017e3f0401d8001195608541e2835302a61d443ed87832cc213d43f78d610d4e008402293f50e161db42b191da87cb1e840edcf57083612447e3847d01ba39a405f8fc10076076c78a807f020a07640da83e508d610c400082cd01b607dc7df82e1253619b47e643e5889a12bc1f2806301de01043f89129232644043b987c3224a04cc20b973d0efd076e2358431083612447e380bf1f8211342578f5701de00ec00081f101b60b342a68ec103b61d9a235c41b09223f1c05f8fc1089a12bc7ab80ef08fa3f242ef86808863106c2488fc7017e3f0422684af1eae03bc23e80dd1cd200ec265846b1f9210b40ef85df042213c40d981b50fb63c544f091351d81106e20d8fc71eae02fc7e080dd1cd210c42a5854d1f863b04257844d248a121685187fc88633d5c20d8fc701de02fc7e0803b1f92077c2ef842d042206cc4118d612cc20d4c3a8442d86a61e3220dcf57000232ac0be85f12e86608c90f4353817e3f043e4910d10923f0c2a581531f9103e666e87830fa6491205fc0f9017e38520e5cba5071906e68d9807082bf05fc14740e59f8e039406e8e69007200ec0af8d6103723f149a59350837302fc0dc415f83723f1c06e8e690002019c7ab817f1d82057c0728039039506e67e38fc1007636a46b0835303723f0a1a9cdad0d06)) (q (ReplayFast.packedGroup 6 0x6252280c501090a2b5c2578ad5093e597c569865b154d140628086fd28322b62280cadb095e2b5486d8ad90a022b1c2cb83690f36099c2a797f88a032b6c26290db15b212bc56a860b090a127c2808353053e0ccc800930f05d64c5cc2181128a03436c56c84af0a020f9656a849f05521fd41b483e48a03127c1bd818d031e2a3c4ee44f5acbe2b4a257c4af14122b64a2b8ad70caa2a9a262c49f0722625477a44af898a12bc27a8ad309f7572c24f44f5954e41f420780670ab61312278d79f077513169eb8ad8893f2a9c24f848515ae131456a8655153a290c9298ad90ab6019c2788ad324be0ffc27a970515b513d69298ad90e52121456b8a9d148624345638dc52a7913c6262989915a91316262925315b21a643948659280d1326398943f28fd1316b5e849f0d162b5c54e925315b2290c1b493570722523477a44afa8ae2b5a24fd253277e2b6224bc36931951216929945715b111aea198dbd28610ff6375851b07fa6132232d103294d10ee1b1826714c110c69788ad8885b147445d8e0b1a2a0714535441ba4a62b62110d2b12c524c842d982211ba5105e382971a882b08f4a7543e584ce00021d8cd6f2e9d037606e89e286a70d4c1d88b1b20de2a4a1d8ca9306a60ec403385632ac225a21a9c23525a60d4a1d8c55b24a62c6a1a9cb1706a62c6c9418af88703407446e83ff02424c921a9caf9162e515c58c865b0ab65c44033403d8b821cb4a0388830b9a00f42e0872d21f20e041a98593270649e21c0c4c726690d4e2e088830b265bc41a997751a7e53fc1d8814b0ad60e021d8d835103d0e061a98d3f0b261704bba96f10e5a159c9798cff0c52494c05795ad19ca1c221a9c883113e164c2e096f1007a4cd426385230b12299c4c194e51fc24b3423c976923f2230c37480af25c6081c19dcc4105b733b42288ce485af251c522812b14ed0b065049724854324ac4eb429b8ca6195c4c84295941202aa148cf931f1e11446aa428f8d1a2b9c23e80ab15c20a3cba4907c851f1a3403a8ae705224e4c147429195c25d3416b428f95ce1f0456c4269824e1a4a128c1271461030606092532832256a060c2510ab609449df855f01810946963895c8493196c82842159c16147445d80c514d5084e3968d32841b291453b91e91d3907ce31486230c0e58720f6d6210c490796303862682ab57f40aa41e193425b3c49d41558dd2055430283332a9654c4c22960c82ab181431186050c4a18140f085bd0ab2148c0aa41e18e6e18143478f392c61076e9c096908373292c546839714a5024e04985232e71064615094a481275b740c887370b1a1c0c04982a50372014499b8a6b034e0e1414a41b98b2e11cc04994cb094a0696151918e832735942c641918322024a047c17b011d024e2cb84731b6e22d447586770cea09a40d286df0d221d1c8c7858901262e3a0c8c4730b2e1c242cb86db289616240c881931785064636d85970b12512c0c8819389f6140c5b58d590d85064636d95c52dba165c8c8918682fb0dbcb4041558b26162496d932c82a74adcb874119a7ea24d2089c58720e503e6106967d0bcd039612689e281bb1814175824904a20cec23c802c81a7140486540c5809a043c0e28146818325244a9894f01822534062894a8183034c06040c59e32031449340d381a6254c08980dd12a24cacaa2895c81bb165c99d40d381ca25344ac8953129e252c77d89f901ba03e4069895081cb25644a980e52ad1044e072895281a7254c4a789f90a2a252ca4880d3224503064ad8a0901810396105894f13f215b44a580c5129a037407285e101f22544486840f01a7034c4aa40f993f2082c062894d01ca5f442f040e589aa1164275890d12b22544398916710e103764a580c5129a5c444aa95cb127e54044ac80d322465b0c4a840d38b52034c4a896d31219034e6af8198818b102c8d69369297e243428984630b52573c4a840c18dfa256a05fc235016102f628a8a5a8163169405088b723ad029e015801f04a501d656e807480e316748fc406780e2029c05e8abb00e202c453a945706d22f6c033965f04ce2f5c6dd823505020bdca7096ba80cf01c4a2b8bdb15760f140588a7517b2019cae58bd6817b02f45ef80710e5234cc03840bd816229d405f8b41017a0e441cb9895161102fe9df8070817b2aec03880bd06d20f2438882f70d9e1bc419e8bd9046a5afa05ec071016229d433d8d29158a2f6a058c0a3168202c45ee8a090df2436c3778bdf2df62f62058c0a3014f4efc5a040a3878a028c5848333014e1b9c0588bdb05fe0da455d83c907224fc41ac8bd900ce2f5c302811925a6065c92f40b1a8ae029e5ee8a0921b62f7c55d93c317ae028c58483b9143a2f6c37c953d0dde19eca7b8bd881472aec3be8235047a4b4c5eb4071a4a62f72033cb410c9a36ec11a823d14ea3a245ee806716120cccc274067ab1650645ef404197b22f7c5ed806714ea01048a48bdc80cf59e455d404197b219f43789141257d00f62e0933505ea340201dc3b12331008606582e92e8d00067ab80dd1cd200ec000806703be01c47e380e501de177c70a803d1f82010423e91a7036608443c89113004202f42da402180ce077c0388fc70bbe00ec07780e51c2a00f47e08001008211f48d381b304221e448898051014e16a40108fc501ba) (q (ReplayFast.packedGroup 6 0x37f430986110f962e7c375855b0a7e1c2413f815102c21c6c3e741619bfa18445cf904902c260720a8cb9f0ab61bac6fe853f04fe04f40b48b7d02a109fe08781690c0a0aa497480af229a1f741e283d3200a3b8c7be8f3101da460c3c087b706060b3c16a8ff30cd640f20b0cdfd0c2618443e5816102d204ec14c8605173e1bac824855b0a7e112c06680d7240a09fc3e892e9015e1f6c16587dda28a2df23edc2350e3a0d8cbdd47d182d20f0c5be914b059509fe6fe861120922e7c22580cd240a04f413f85590c2604ec938855b0cde0584bd6866b0c0a34ac352820724a63bdc3e4941482c304f413f801b1bfa18445cf8161209214fc22596593055058609e827f0ab237f430986110f9619bc58f860502c203cc07b95190a9660120b0c2bd027a09fc2ac8dfd0cde0a645cf8a250b424944250909502c21ce40a847cf83ee184430983c325da3974afb916101b201349f095b3005a36dc09e93228f97146c375930f053e04ec08780c5073f42f416442918a361bac148930f053e0e7c0d181a72dba22ecb7a805713350a460fb83c325da3974afb916101b20bd416295b30cea4b9caed81a11c810546375851b0aba078c0b4853f0e1218fc2ad85590dc2452c162866b0f9e054482441e38c7e42f4a82814682a3157437087d10d8a5dfc50e98950a8215642ad85a90a9a05441b0835b03c609b416582c5009a19bc0a38101052228243e480ab16f22ebc23d90c085231f2c7c98eb71f2e0a4468547d18dd614fc384854124be156c2ac855d0e7a02bc103872716b215341b0914b04ea098c165980501ee36d23e7c54b2c161c9c39e471d8e3a1f363be80c08f97235c97887c99f1a2f8213fc27f0f8f15040a547c3938e154a13fc027005204ec85796070f8609fc0b6810f02d204041b38ebb1e1a06140ab8f4f1aae428407391ed1f5e1d5c018917d1c22117c8dc8fac8f87006c013862084ff0d9c19b816906b608d40138029027605b408781011ba20614857847d2c0a1f0c6968d491a76055c3bd875f145a09fc68347c388fa043c0b48101006a1f0c6ff806f0ea21d4c886875f02ae3aac7528a2d1bad1f0e11a833702d20d6cb02827f84fe5312310c6e9317e18848e647afa4a63bda3d0c77d16191e56af6835a8f234b4c75046a1a6f23c0c01d86a11b691e3e62e87088f1b62b452247878efa1be23c1c0cb22d51dfe06091590df11dde03096d68ee7268455b8bb925c22c123b6c64d0ca226423b4d15906a51d9eb908a34829f053c4e588a913891d967578d4d02e239823b1c92f12ed1d863988ec68e9f1df41a9474d89ca11241e4437f82e60dfc037474783be12fc10c46f98df225ac34a874728ae25ba3a3c6950ab6154cc0789648e3b25b43a3871d12dd1d1e3a683530e8e25cc88b85528e8f1d1c1a9874d8abe1a523a3c74712521a543a68f6d12bd1d3669b86948e8f1a5439486e720fe502cb86896312ce25948e385528e3b515c34a46f98d2a34cca2b8729093d1a9693788aa8d2b494c4b846818cb6103430f45538a021a044c985530cc51a0650486150d011a4e52b86a48d03081c86d89948aa7154c4c98a090aa61bf44c94553a77e1a044a080c10d262584199850106d208f46bc898f0c161e6c83c855320011a4e4a086918efa08f42804681a83225d435389950d022584341c39706ea0302340d89530860e4449690b70abe262a33fc5ad0e29198ea2b89908c1f18143078e528cb32de414844c98d16132232bc1712d05194e2d287ce8c9f184c6e6463d8a3a5f32122c36717fd08ce122823289cf494c57340098d36002226bc4d709cd181ec12856c8beb3ab451d430d85ea0c322f9c6051cb11706ae58f3e8b6f50eca2845b58dd660f22d9c12b28ed163609394cc8b0f5a4429dc28b20d114de1cb935485fb08d417e450187de119227dc6e9318913d659b82ff14c5131619986e9296e12be30298c4893f52dc1b486e90c0a572c969925f03da632cbe392a907da628a242c32d0ab22db2218c43109da12145ca44658862515c24f443188ca2cc421893bf1741127e2188ba0890b16a46ba98c288cb11945ca83c51746127c1998485095e27dc102898d140a4c2c1c48b8b031a54542ae8b7e895f2644242833311ca4b1452e449f95f62e8c1cb83c507964bc44fb8ba10ac62632242c391174626441e58fcf173a1214a54898c890b0f144fb84658862157c5d04431a5e22e8a0edc1db25a5106ea4c840d0bf2479a124c24907ca2b62124c46504910f969df82498836506456d8431090a3bd456d8353153a12bc56a83e52bb20cac3678249310a1c421f2c4af07c9092637384af15aa121456d8353049227743058a9d0dca127c33d8673051613142918ac6898b063c990449f890a3bd41a9824913ba12bc56a849f01b2035c23b869b078606b4563818f1e6d127e28084af15aa182c71044858a0212bc56a860b093e5ba496482eb053e3c0456d867b098a438456c86e706664004a319610849313d4033848515ae14045598aa724ae141c20584fb15a610ac12444f5893e12bc56a84f50b465c342428ad70a022acc55392570a0e196c29b853b0e521adc24f82f72bde0b1c77a8299300e410a29dc50115662a9c206848515ae196c92b849f15b21adc17b96ad119914de042850115662a9c206848515ae495c246450daa06) (ReplayFast.packedGroup 6 0xcdc02c801f00b619c42ac8677005a051cb8680c92c72152c2a7855b0b461114223829906661bac21488c125d21aec0a18235057e601c0d581b5038f09ecc0141b59b1a06d49299800836b494c0558e4304c106ae9298b01155e2cdc0d4c47b06e9050e19b814702e2549cb3280c52c0a07e2064c6b90a0d016ec38802d0aba18fc20e95d2803f0164375805500a601342ac801f0b425eb4254846d2125007e2ad8059009a1e9409d833300b2015402986e1146e01340a1814500b6494c2ac8047003e0cac0b080c90be206a2064c1210dd619c4a2e80898cf606ac19f8e25051e2ada02dc5590b2a5bac2ad87a50356295493c405982760cdc19a83330dc21564044988100b20324a8b855b11765baca4f805b0a960b2440f93650cda1c9c3d281ab9fee1cf2064c05902761b8428d80890e8217c433884d10cf6156419998811fae007c2ae855b08961e8cbd085070192494c77b824b035610ec3e485f50bce196c60541ab8d6212e474c40c982c211946a1899080b30224125813b0dc2022400f851b0e820324034855b0aba0cccc40855924a60164048882300a2150c3828161057a06a433895e922660d1445f83df0f9106a6b60908110f60d2489940698ce64f8c33b40598a3602243a0813b0666620492980c90ab615743708fd70ab20b2c034853d00b2058413e82731a3e1e9405785072f0101a67fb80890a36150c02585590aba1d0409d83333102494c2ad80c902c21b8400f87c9035619c40d4806883575b04840887b06925022064c13b0ab60ccc04498810ab20cdc19a86e10b2a545ca9188bb2dd64a2c93b949f00b659cc165830b063e1cf2044c13b066e0cd4370851b005a032483883eb0cee0a6404485a32e1a0efc8a181cf02a30cdc1998441074e06c2044c13b066a0cdc044802d01920fac2ad855d0dc241c433885590666494c31e815102c21f240d5415182760cd419b8089005a03242ae86e120e219c49018150835706a40b88068835339349ee4171a7ea60bc03d415188763fdc8818363234e35ecbf240c982760cd419b8089005a480c21085590a361bac45d85432dde1574382855b01920ccc9298161066a0cdc01686e102a20fcc223854f088a19c40b8868d278e141c77b893d0f923e6a0b8d25302c2385c18c82cb27ea0d443e4828d0eca05c42068773142905c660f8c0b26562fea0a8c6e12c720e9c43d94f108ea0c241a489ba81930ccc92981612ea20cdc0d78335005a1b842a5854d2c72132c33681512a3201ec0644151aeba47f439083090f920d1416593f52fa90326b1c84cb0baa546469180a51bde24ea044c13b0dc20cd419b815103561564199851b005a61bc0b8863d036a150c2ae87050ab63d042a583350dc20cdc016963907c608d419980890192554403d942f0351022626586e10552176c1848207038e1a9c9ba868d0d4a5f64bff80fb1b9200049c58ffb29aa022474341c7840e141c0e387212d7a0d140fa41c7840e19b4baa82c6836b14f409d86e1066a0cdc8388677057e05c42ac802d066605440d5863d0ce2134c1f5855d30de0f8c11a86eb0ab61c2438b85d52a3201ec0d4c1a91a2e28bcc52880c8357146c2d196ef0356074a0b8c13b066e0cd4370851b02e2168cb7781d5035741c415f867682e304ec0b88355069200042ad8151066608d4154821d03524e2c15f8e6f1ebe06d478d41a9a4a639aa0b8c17102a2207c2ae813b066a0cdc016986f046a156419986e10656146c37585571cc6156c1f583f307ea11146a886710cee1c1415d82bf0352385c0d58a0924be058419e947283571c1411a86c901f626fc38e41a98ab21a343918507068a4e2c5ba8a11142a0a6c9eb417182760cd419b802d30de1564370851b0dd605ac1d38e6307e60fd433b8705057605c41e096f682e3554406b86c91c2d054609d8337066a0ccc370851b0dd600b40a881f102d60e9c73183eb11765bbc2db415182760cd419b83330dc206a40d885a32d6a161433b82bf03a904ee28d8dfd173e184c308813b0ab205440b881c7261e295c14f9895262e60740d5802d02d20a4482441ab8036015ca4f96ef0355071e0b8813b1bfa2e7c0e385a30b2a16dc869824b23b9071e0b8855b02a204ec2ac8dfd0c22184c5cf851b0dd6150c38480570be609fc46e85b721a600b20b8c55b02a204ec2ac8dfd0c2218145cf851b0dd605c4b7a90d3038e14f4217870903c609fc46e85b684ff3704908873c83c7295c9f5873c838f146c45d91ab2dde5d4c2db41718ab615740a8813b0ab237f43028b9f0a361d040e388bb0a865bbc929899b0f9205c49fa82cb04fa0c649ef4171a4a605843e4861100b205c4c0e865882e3494c3e487050c0a19ac15e81e30d8e05c20f1d4590a0d071e28d87410ab6156402882cb2afa071c18c8506838f181492987c9063205c605781e282a315745cf8dfd0c0a04ec054855b02a205c40b48363062a3fdc1ad93f52c0905c60b482352dfa0d8c97780af038e3b8c6c481710e3905466fe861125ce04ec28d86eb2dea0d8c18a8ff700a20f842a1413b9bfa18443028613173e054409d855d0ab2156c29f8dd1062a1844309802d00a601340a282c90cde129c92987c90c0a0c6418b80af251e078e77b8f9a8277146c375813b2dea05140f141619722154c5578b011736585450541518ab2)))) (q (q (ReplayFast.packedGroup 6 0x1fc03e82251be63d2ca2082212e160d54793422581ea19bc02d80f3057a0d1411286c104410af63988345044208962728225263e229c44a85ad287a2262112c85d10d650f42d6885e81eb01fc04091bf1e4203d415e8f1f01e6089215ec49109825ff433985992f8508c6a2b88fe81eb01fc04080f51e41089603f8081068a177c77e40f5899a46fc079807f01023bf41a285df1e3e124407b850881e70894a848231057a4994a6892d90cda0f0406d807f010246fc78d80f301ea0d341a58d38857b08c402d8225057a0bb6040807f06d23c6a15ed5090dce01fc03e8d6b0cde19b46b681f72db22bdc2c080971bca37e42a88d4a8463089402d86e7046219b4a688d6d10065b62118c2bd045301f404083691c35089639486e7062e08a4112805b00fe020c0408f1d05da551c041807f01023c7402d8225216608c41178d6b1e2e1a6441386e700fe020cbcd8f3d0c623d12112c05b062e01fc04180811ada0c0c78e8f332f4e19ac50e82252e163c447838f25078e215c437823d229e2272181c317057b1ca4181422983921c2205ac0b511e902b600f82bc80b702b402d855b04510c5e03e808305930da4717405b80b60b2414f8f01315e46fa164d5ef053e46fc0cd8308815b22bc00f80ac851f357443f40ad815a016c7058563252507e614788a2815b1b9c0568729281502b62cc933b00b601fc03e8081069202b40fc8de72c8637b414792c107a50a3e4918397111907e614781f8815b01fc04080ad12090a3e2c2805b0b321b9c384808300fa1bfc71741f98342007c2cc805b03f238fc14c8563059107e62cc852300b6068400f828f05920a7418b81f885930b249a681d4851f573c23c85990dce075409f96b5053a0e7a05bc08924c1016e37380b70e52502c02d80b70e521b9c93a822980fe020411492f71112455c43a422980fe02041478886816f028403f808304521cc4b8696c3016e0c7c012832711964be44644327864e01fc041834711ce4acc0334347810601f497d932711a90c9e03f88f911d2545446c431f80fe020c15ec8f52566238a05bc2292d860af405b8904857b08a4b6180b7064d08a6050807f01020af418f822900b602dc056889a845308a4482405b80b659d218fc07f010623fc49192f911dd0af602d83470b320d4415e8923114601fc04088af063d0af6050807f010222bc1a483ab07ea3c7c79a82bf057a0bb4b2487e687eb01fc04084e511a64c8444243ab81420eac27283d391a60e5c44243ab80fe020c0408f431e3e0af43368f271e960d563558f4886a347248e9434980fe0204440915710dd0d1e4578345920a0c9e44d807f010202b6990835280b7016c056819d0342025404d91dd0ce219dc14e8d592d6908a696088d282fb01fc0409320815b0c0c39482a902fa02dc056422180fe02041a240b780fe020405a889911ea4c8444440b580fe020c04092f90af24bd444940ad815a02d405b80b900fe226c48288e704420d4a0bec05b0136067c06bd1dd05d501a600f806680b7016c18187290bd2026c4258303014201a439485e921d217c4373887b0aae571c06b874a80d30284034809b033e415c016405b86061ca4398805b012a026c05088af0336067c14f840102fa01a48ee822880b70c0c394805b08f243a41f983f92fb9016e18187290bd21cc40e4809b01420c9c162805b2d6a00b42f890e920ea155a02dc0950142016c74f819d08ee0dbc84643278392026c373829d0cde00b483a8326868b228c491831fa6422232181c1c9242d0aee6f28df90c5e37da130c06b04c10a466ae887c84c3020c03f8261277e23c414892b311c10a469df82910aba20b214dd2f912490a4613093bf11e24bdc470829104c24efc478887d0dd64bec4929833109e58543b888908523098448188e70ab64bdc0334261a77e0982147d15710e50a3603e862f0c6239143368e1c84c321f413f82612b1e213a130c87d00fe01f41468869121223840e082612ecd0a3694e88e11206020c03e90f512424af4468807f01025b748ab889084ff3574448426187fe020c03e80812666243ca18842311a1083e290851d0a3e01a4c40802c83f316643f396b12d6907d62e88e3d25160c243f341f18d6256142f041e38b4a5e4c254809d30e1071e1a181b58efa25c40958b0c83571bac2b64171875647da0a8d2530155051e50a8b3d040a2eea03dc07b01e607420a1d11f0bb2175c185940c827762ac54a4089a2d20b2a034c02b00b7184c14e806880b31da4124401f8276050c28d8089003e0cd419b802d07e611e40a880590aba051c2d181d100b641c42ac8475012a14242ad832b27ea08d44629253067a2aba0a1c51b003e04ec19b8059066a0224838802d07e615740a3855b2e1a168c23c815108ea1564370805b0dd605c40a18673053206ac0da82cb012a14248e583630d8a1cf20d5c333036a0b2c04a80db0a12472cb5b9133035506d615e81d0828719b416282c92c4a1aec04a91cb062a1cf2044c0590a82157400f813b066a0cdc3708677005a58e422284470ab219c402c805b02420cac0a3970d0ab6152c2a780c90286384c38c8f41040e06d40b89425068e0a0c15e9253011106d610382a905760afc05781c7284a36344cf834700be079c37e8ef720c641447ed8e4720c2404410782d12529050e09d86e1066a) (q (ReplayFast.packedGroup 6 0x16c474800f001a1ccc373870900e2166c464932911a9016e00687330dce01fc041805b015a1c242cd92b311b102b6041807d2652122c384840d0b3622b202dc07f01064acc00687330dce1c24038859b118d0116007800300fe020c022885125f220fa022c00f00fe020c05692bb001e098403f808325f22262007c00f00b6011443f405b81e6003c0068261008a229c02d87332576241202dc00f008a098445380f300fe016c48282052dd63d84471405b80b60032022c045001a00f40be811b06a505f60068729008a09840be8881254e158c409417d801a046e39486e70e12539c2be90f881e709840018837001e214401e8843001a1ca49538811016b158c0064045800601146ae8832808b003c0068045016a03cc2b2890481e700f46ae8248816b011403f807d016a00f4124890900cd02d6007828e808b4aec13080b4801f0034373800304c2003c07988a3008a165cb6e84730a46474c96d8d11023616a4013801b1e7650744134045801e098407988a3008a4b0444a40f384c2000c0078837001a01fc03e87312dd602ee44b890910dd003e02292bb001d02e614f930f258a15fc1c8938d0ce9003e0228003010601f400796dd107602e495e884c8173000cb6e883b01ba211c3bc88271c8620e2022c00d0dce0984022889b0e665692022c00d00060114b6e80dd00b6232c47c884300fe020c03e848b03820ffc20881211176019a02dc59323f10116006800302fa20d41a9886d00fe01f44848565110d003e001826100fe020441a9321106d003613088a50006213c03f807d037e4aec0ff8903105a159c470890910f9000e001800f10d2003413088a500fa020496e892102aa243c999887c801f003c4578003008a23c2007c003001e2242022c00300b50036001804511e20034434805b80fe020c959801f11c10116001800f11224c2c1c89511124a00344348261114a21f4481941b21720484416813f1552358a007c00305210036001887d00060984452931f1242000c481800d11e23574448807f01065aa414d400d800621f413f800310fa098445282a900fa02040d1833326160e341c8935712424ccc06a92d3121d000e130855f0dce0034199800f017219bc001838306d21e52007c08300fa0b2405c800d00060e0c0e282a30176016c373808303921c2499d841706d2405c7bc83c71ffd000e03f8083044207140e681f90dce003419993e901e602e4152802d008a02742f8908106d2003c001807f1a763cac12c8f2e83f30714006819f21a5071600680f3038a0da403f808300fa3cb4717819b0481071600680b9054a0ccc373807f00fa4fa433795d5005a01341b48deb07061e5205cc00d00b603cc1b48333071a067ca7186e7010601f40408fed1c364fa48da81c51fe202e47d18225013a0144840862903f223e4430823d07c9089604086e70666020c7f693e90327193c01640b9810239bc373833301063fb49f4807d1c36013c05c802d03f2088c1f296370ab6208407ac12b00cd03ce00686e706d203ca05dc00d113602ec44c8193112a5b0c96088a28177226c05d92f7112d03ce199807f010616640d18f2d071a0a943378c15268902ee03f80832e1a1ca497c88a6801b0d2400680f301ea0da403f808301023cb47f6923b202e0e5c05d40f5801a03cc02d808301020d4c07a839106d23fb46b58f7906b20f1c11796231ffd08861b48f2c81eb01fc04182211e5a0dac07a8f068443020c040822124760da47f642218106405c1b58f8301eb082c37c400d80b60d2400688551aba214a05acd5d10dd0036079834501ea016c05a8d6b01e600342f4807f28ae05f444682ff079254941c8881306d65734791822f2c4503d602d80f3114e21ac03e808128ae4b7449140b581e600342f482ec801b03cc1a28081016a03d47b280f3001a229c1058221105d003604080b501ea3d9400688810416204c110c36b1fe1003604080f5016a003403e8e1f038a39c40be855b112e158c437812b102d03d605a800d01e6020407a81c9068a4cec8e4836903f35b947f740f5816a08a205dc28f112502d602d866d1ad619bc05a8645104e4b347ea40b58cde016c3368d6b001a03d405d81f9044a03cc1a2819d04421914413867d016908963a5866f0cda1b9c112943d278108963a5866f0dce586cad541f980b619b439886c30982588c01595c8817719b4a2080bb01ea19bc02d800d0dce07e4b1197c9045e1d2c37241f980b603cc1a2923b00fa08942ef81f90d5a1aa471441f980fa07e4700422580fa389c71c870d03f2229c17f886a817719bc02d866d001a1b9c0e480bb28821c24b858d6b0ac61bfc9fa828681eb19bc02d866d001a03cc373834501ea072405d94410e125c2c11285df0dfe40e2112c609044103d607983450cda01f407a8e490bbe383a07ac00d00fa016c079834501ea1304337866d044a143c28395bf019650f490e422580fa132441392cd051a392a07ac66d1ad6386405d8f5d0bbe3f72006c0f50cda03d4079805b00fe01f4337800d1bea3d3405d8f4728825c2c79486ad044102ee33791c901721cc4bbe8b72801b03d402d8d6b00fe01f4112800d2c460b8c07e801d0652132441382bb01731244998400d801a454c8e4400d801a02ec05c807f00fa37946fc8df71bd248cc3178664844b03d433780f300b6) (ReplayFast.packedGroup 6 0x1aca0c9c5130106268408d89ad2922264a0b3d4ef0ce2525c4db411b8a3601fc385800d13021bac77689c1016a2e6493e807f139e50741fe80aa816b1694239821510ce147412e841d23ba5fac2dd8877045e0b7a056c4110869020e03f89cf0c2a154c3e1841a80ff01fc04080ac80ff08d49698235001a260439c80c113923a8418e84012c26476437c8085051601fc4d6970d2dd624ec8b889b680ff00344c0807f13421dac26a964a80ff00344c0873924a201fc2b64081801a02a44c0407f801a01ac4c0404f8caa54f2006c08101820f14006804f0d2a01fc4e78083016a4b4c11a833d06562c8c4a38d27123241a205ac0b50155020e040800d009e1a5403f89cf010627243cd860b0be24b4c91882eb046a0a2c83489468107182c0608081001a01fc4e7804f0d2a0f1430a879b0be20bac4a38ea11a4e0d5c834407fa77602ac0278695001a268403f80e5010501fe040800d00fe02d64d080839392390c4c9407f928e268430292d30c4608d41ff868f08d6035449d404f8182046c3be8ea100fe013c4e78683063255c44e8407f8182046c040800d0efa3a841ba839704ce2744afc96c8809f1a9c060800d1342046c4e4877d1d4202ac0578dc701690036041893b009e273c00689c11e0a154a006c00d0df201fc4e8808312760304396912124a226b205ac01f1359020e00686f90182169404180a126864562056c7cd0df1020e00686f9018202d4006811b0df101fe060807f06ca02b203fc0830181013e00686f90182013c03f80791276306489089ac80ff013c006868d0e56076a027c00d0df2030402789d10d1a01fc89f80b480ff44c406086f9065a02044db937b1275013e00686f9010226dc0608397009e62a449d404f801a1be4060836501690036060800d00fe273c0b389c9009e0a7c75093bb015636ec328899282cf1694a7d8900809f003403f89cf2c3202ac040804f032619cc0b3839107160e1c0cd843e832726dc36f86e10db249f41c6957f09da26b40c689c1173242ea0b3c67b0d1a43744e8404f809e00343dd8ba5071a067c0c9404f801a01fc4e794850f7602044db804f02ce46a41298391004e184cc2f968b0cf6274433f91a11381059e2d296b0809f52142d283250622059c0278c0700ae066cc6041678f76483c5d2846d262e036a03fc00d0b4a02044db807f135a059c0e38947014259048eb41c7a6ae0e441c58387031a1b84c5e92b282cf0034145829f128e0bfc1599357046a3a841c886293162107c9de407f801a01fc98d89c880ff0034b8686a701820f1430a807f128e3a8417f81670e7a615c6bc828b2e2a02aa0b3c07f128e1bac00685a50182059c152959911f6530c4ff41678666003499e94a5071a3f840cf94c331a101fe00685a5053e475c3dd823501820cc4aca400d818224ec0b389ad00fe273c0e380ab0392272420a8d79128e08d4006984e8393059c60c89ac838f059c4d681c71b2a27220e3c60b00fe273c0b389ad3142020449d80c1082a251c14f82eb001a08cc1c693172902044c3a0950c80ff059c4d685a10dd603041e2807f128e3064ace89c880ff43ec98a839100fd059e49d80c102ce2724a2d8947038b3dacc298f5a82cf0d04060408182ce1a5404089c90c0a0ccc04089c90dd254c20dac3912ad24e5c1e385a92b061ad20b3c0811392046e2df80c0810302044e880c10c2a046c4d08167135a104474e92b70b3254440da823503ea3a820b3c1670102274430a80c1003e5444750878682cf046c4d086150102274401e89c1078a1f249a98206823703042cb811b0a3a566400f894682371854060811b02ce1be40e3877f046a3a840bec1210161059e040951113a1046e04089d1007a0f1449d87c9256e06f4a74877e8177156439e40818182046c4e480bb139e059c49d8415128e020434a96dd13424dbc4d685950a3a565411a899a82cf020434a81a30b32046c06088af1d42351c0e7411b81761c2c1e286e90236059c39e940a82cf046c04095b70d29046e37480bb0e160f1408d81670b2e476a0b3c93b02ce030208dc0810d2a037405d89cf128e030449d811b02cf15641a089ac82370f143e488e48177020434a83c50126268405d81551382046c4a3817d127607843e4807f295e070c1c8818d256e165428e81670b1d05f60d18bbf0c0a07b47ef81ca8237020434a809301ba02ee04086950126268406089c90176251c457893b26de26b4079c5950a3a5e0caca40bb9392020434a80c1047a0d0c090941b018208f495b8595120d02d6750877c815b03043be82350f2102060608081010749fc49d4081872e02042ca90a90181020606080810b3242a2040c9ad01820cb47b5893a80ff26043e483ca80fb2adc4f28087148901c6928814b01425902034c10f0165016e001852f0a32145c8804045827a2e94b62802c801f11b4c338670801b1b8c195833f0242480c3a08ba48007494c00180690ab60032001c05b001e000c02292bb10c1016e03e808125ba003402282312576000a022c55f0019000e0018261106e003c418800d28ae4c7c426400f801a156c02d800d008a1ca4007826100e202d403f80672576225a03fd2f711ce2264953881c80e3003c001807f010620fc959883c80d3000c130807f00fa02ec41b4045808a003c02d806925ee239a02dd5cb001e))) (q (ReplayFast.packedGroup 6 0x158c4da872917e606049538b528327156c5e8417783262b3407c855b17a2103c0bb8bf30ad6507c4da4177832603240bb8729254e559a0c9c1770ab6064c2af8067038e158c4d141c7aab203e20c9d80f01f105de2ad8177032603e432d93bf167e2a6c528840f286d05de0bb819396a6060669b80c882ef156c0bb818101f22cfc207865b01923c2c4f991a5167627a4aeb8b4c830347f4064417781f2032454d91e30abe092209bc6f7019104d62b185528267083cb77410989ca1ad417b940c81f3032407c92531721008e2d18022820f3dac5e940fda4a62b3a07cc72901f2158c4c492a70abe2e2207cd3bf165903265c980c924a603f2064c0c91372000c56888f3277e157c5ab8bf70416156c5ea812b02ee549485c80f925ca55240f482d309b61f1207ec563181103269298c0881874e8415682af1f4d004eab7934c802305d407081bb0072077c40795870ea61d5c3af87750f2620941088011018612dc9b481cb055e004a061c003002203240e381df03760384ac387570f2608442ef85dd0ea61d7c412847d101e00e48b287511cda0be41e48c7f0eee030c0c99007302a130c81e84572055030e2ee81db1d92030c1a78fdc8187605426182711fb2115c7f14013ab0e1d4c3af81df037603843ab879304222094407803922ca00442ef87750ea21ee402e80c30b5e12dc2d593691d4e04dc8ab81e107420f22008c003038e077c0dd80e12b0e1d5c3c982110bbe1d4c3af88250eb21fac3a487750ea2203c01c91650eaa03f4099813700260044084810729265364121818107920be48bb84bb0b5e441412b81348303077c8b285df29b2441402e928105665f2c25d85af21d604d609a81810df6199c31d41818d961bbc3338638826b198430086fd0de61b5a07ec1df03760384ac387570f2608442ef80fd0192071c3a9875f104a1dd43cb87510f72203c01c91650eaa01740f083c918fe060409a82af05b25f2c3be85af074104d6c2b82b3046e04d20c0c5df090e0bc416e81db1d9206042a941db9dae0d3c7de4135826a004c0928418826b000c0ed813483c3000c07081bb00720ac417c81cb067a0bc4092832f090e076e202873e8193000c0ef81bb01c2561c3ab87930422177c3a9875f104a11f43ba8751101e00e48b2805d01920ac417c917705e216bc0e59369090e10140ed813326820cbc19e41db8a5a04041ff81f314d9072e09a8137020e0cf2064c1df03760384ac387570f2608442ef880f007245941e282a907920e4463f80c9032603f4063961f200a115c2a78ffc819300e40dd81df22ca0f2406481bb101e0aa40ef803922ca0f140638c7f01c2561c3ab87930422177c3a881cb04e209dc8828ec510563af20e5c18106d20726929800c819307240ef81bb01c2561c3ab87930422177c2ee87530ebe209423e8751221a1d5406481db097612dc3fe81e1039619a42a7900c83c33b547698ed12f52141a0edc003221a01743bb97cb1f6a5a941a78eca8393000c0ef81bb01c2561c3ab879304221d443c2803922ca477c8e283930b5645da064c0030cd6561c0ef80e10ea2017406482dd0eee34f417884bb0392072e2aa854f197907263368ed28193077c0dd95870ea2443440782a90072459406484bb0ffa072c0e440c983be06ec07095870eae1e4c10885df0bba1d4c3af88250ea21f54886880f055200e48b296a50396072433581db0cd60a2c23e866d069e3b546368ed30566120c1f482351d9e11a42b780c90e12189429e8eef0b4d072e0e5854f1d45072e33581cb03b73afc6548554839719ac6b58385069e31b4bcd41c99f760d3c76841c78006077c0dd9587007245943aa805d097e1d1c0e48e6c81fb064c0ef81bb101e00e48b281c705f203f40e4c2e1079103f60dd82f901c200e407e900707920b6432b8fe51d9a19b42a78a4681fb0be416683c5055216a407e80c70652334c35f83c907220b741cc82d90e4a00041598ff51ad609ac9698a0d312610c20e3c0030326077c0dd80e12b0e1d5c3c982110ea200e48b2880f00ba04848bb82f1097e12ec2d58ea700da07242a79023078a071a0e4c18b0aa5071e15480850a9e1524664902b1e56031c3348e5b05de56aa0c9c1df03760384ac387570f260844ac387510f0a44340dd880f03be00e48b282a90b52071c17c8f6903260f220e3c0032b0e1d4488680e10072077c8bb84bb204a1ff42a78ee08327333416e839305b20b8400096a523be3fbc81c822b1dc23cbcb11866b070a57b20b3ca09256d046e1058066810749c407d93fc8103307c01e8c0a80ff0ffc82f400d801a272406080810b7e1be2006c07f13a20034881898080ff000c03f89cf0c2a0304414811b1276020c0b38343039204b4091870f0e2207ac2a987c308061ac430d86b309de13742ff82d32201059e30a8ea1046a00344c0807f0876071a041c11b1276020c4d0807f0e161854060867b2fda53bc30589b70ce60a2c0b38ea1053e45c437c41678c2a03041a18121256e1f0ca27861e8237020c4d0807f0c2a00344c080c1023626b40e3860b30da251c7508343024207240c9867b0ce6059c14589c130920ada0e4d06d0181064e3858083134200344c081930e1e16a496d8b9900d627020e3c003139e03043858615001a20a4055814f2fda3f3c2fd86f11fd218dca0e8e77087a) (q (ReplayFast.packedGroup 6 0x714a89984f170a08d4125859b13fe5652082c0dd14c6008c2e28b3681bb008c59b80171322105428040238046298c55780dd0a022abc00b89910046298c08295a88047008c5058aaf003e2e1409780a922b22c02082d29711b5008e01180a91601008e5578023017f0fbc05f8a6280472abc196801700d60c5419f877d024208d40588ff7058a2ddc77b808501360a74969848d07fe008cad64017820a5624091815508ca2abc00b8a63047a15645c283430ac2547a00bc12302aa119400b8b910f522e1428a812d06321704a498b76825b005c5c881230f522e1428a8aaf1fce282a091cb37020a0ccc5cd816114160f3437b8a63166e2e6c0b08a0b002e2e4455788bd175e16b42808205047a42dc2f28343067a0e6c1cc812d02461b4c367832f079e1874387828f04b1058600b8b9117362abc082833302c2298cb548baf00f216b4232823d067a1b543678575032b438ca674161aff60416580810502aa269c5cd8b3702c2282c1028f530dee2eba0b0d729020b2abc0828a631602005c1038baf032a0584505829922b21ce418e97e32e1a2eaa0b0cb9b16022e440d98b2f02c215745c24195832a0a66103847b166e2c04557810506ea298a0cacaaf020a298c580831d1b1e4e4c5c2951f22b1041655780dd8d222c0205fd5bb08c9005e55780bf14c615bc06e81b30b320a64232823d06820dcc04981a3177e0d1412980170a3a550c893401788ca22f45c295ad085618749fb8f0f0bfe17f40828131032a1e2c00b4341817e298c14c8465047a3dc214cc0dd0b3236ca06ec291141602fc531846528b614c45c240bf955e0a6406e8b01065a02fc9ec92d285330374580877d046a03ce18c82c505960a641a040bf88ca02fc5bb8a0b26de007c5c240dd817e0a7c06e8b370e720c7492d93ec81bb02fc06e8465115e282c0e280f3170902fe0498b01155e0cb400f8b8522b23dac3be8121017e282a129cc0704a50d1e2d2981b0cda60221a2c3392d890d0604a8e3e866309249128352864f181437494e3054a539c0cf83332b5e0ee42d28aff24f6003c06d809705e25904c2e93bc86431a7cc4442818bc20a04936431f8dd25da218bc59f0e110a0626f87d880935bec1b1804884a309441244217a9662792071cb1d047a2a52024c3ef23fa494c85880ab0dee0f1418b831f07b640141408321050e591c0248e3504a6519407182171fe64e8c3d34321846a088c6b58d6927462a1c6bc8a8a8503401414482811f5e591c6b58e3523e63fca18fc3210d41030e9d080c31436388a18bc6f7216202ba181c603280a486c3114237820608da178c3f12fdd001e00397e285db4e441a142e38e9e0922164c605053e4cb491842bb87ba1ac213fc18d1ec1080e16480a78dce0b8c1018b4505762d1cb2f8d3328320da41338b430e662d2c00080671656196c275903704fe4fc41999469014e153c8f0864884ff0aec5a384eb1532080c576877d0bc23bec35b85b10b5e09fa171c2bb168e293c1718b43153256a432d8b2a85c70b2410184971689080e17882ed16920b8c15d8203093e2d0a178c203098a2d0a0fdc60503f50bbe07884b104610bb6a1582e3a8320b22101c2c9040650645a5420384062caa170c6f10cfa19342fd8d7916b618da101c2bb168e19f432682030abe0b269298b4884070aec1018b4685771bdc15d42bd8e620c643b0918d2c010aee5a5945729350ade1c890a8855b157c033429b901259420fdc6e9053e3c04175869328c6571a027c29b03f6013c1c88a1d17d62d2403382ff2a4a0034c1b8ac32bfe08f41f78be4853707ec5a4957b03f62d241e482f72ae1013e8f5867b03f62d245c293e50d1a02ac0278bea83f72b0c0fd80a92bfe08f49698be483f702a40fd4203a732019a0fdc2352bfd035612681fb0406287c06a982c840707ec14d82032cd21814996429b99f607ee1268a77046a1ba403c8a1f03f643dc92f83ff25d2368c24c8bb483f701e450f8bed02aa2d24033820500ce07ec9958bd284070554b7c80670e5646545c296710406135482d8b4884074dd413c8277284107ee11a8ac300ce2e140fd84eb09c22fac5da80930f4107ee123824f266e093453b823500ce2e140d9829b233e59b45da815303f62fac78293971c762d242d482f709120db423183e10b1107ee1268a7705362ed411a806711be1a9c9348bed0bce1784a198e3b20b6080c0fd85af14e61edc9b9429b848e093c99b80672e961782148c6150a01057e374908e8007000c0af428f8006135a146c003242909fe0018d408433000c10c426b800645da130c0032fcd097600197f484b3000c807425780064622121c0032d6509060019196846f000c6d040178006005a119c0030e8508c6001876e845f000c3a2422980064392112c0032215088600190e6842b141c2158ef72b5a407a0c5ce4f03160032032c0a906662644a46970907220ed4110821520f2099c37380650652029eaf6854f250a1922032c4970dce099c1409771014e45fc9ff8064844341e413382f709ea1b9c14097710092125c9ff920a842b0f2459b421396722834093833f22b20cacc278b02841f542c55a41f989ca5364969867b046a161a0fad719015507862b180c083b72944aa68a788397072c10081ff1699072e4bc82051361071e385945702ed060606482130192) (ReplayFast.packedGroup 6 0x39c37486e702e647b43e18c8080cb309c6168c2b2d3230a2010c0610db2019406c802080cb018436e86e70dd6099ca9580eb0ada1c1c38180650bed03ae36c82650c95019603082670db24672030c0610dd21b9c057806506c63342032c0610db201940758cd1024609f462080352c4a04cc8468f9f09a2133467a8ced314e33ca099c6d924a603ac668827119661b9c0558cf90ce218cc9668cec81d71b9c3748061015d019603086e90dce019493391eb015e334413e83c104ca0372032c6e700c21ba405786e724a61ba43818cd100ca302c0758b6280cb3344373806124a61c0c0328c1116ce03ae953836700190196668827d0dce494c05582f70dd21c0c83e86b707fe135435998050cf65daa030c0eb00c20c448dd909f0352201a030c06500c21b9c13e854f19a233240008631052903ae032806104fa1b74b07406580c21b9c032832324a602ac0068133046a0a140758cb3188200d409a816b18f205cc649413598820c4418c86db237612ac84f8cf7035233b42ab8633069a33e466d80c705ba07ac56f826119e903ae191806500c21b9c92980ab001a04cc1888135186200d40758161237606a63fd84d12d4d05860b58c6b02e63212075c3190dba1b6c6568cb508ae031c65880eb180632bc26691bb0b920e9a09ac32300ca01843739253015600340998235050a0c64318862f026a05ac1a691bb213e058401a854f19de335c67580c705ba07ac12e8ce882c330ec2688c42826b1b9c92980ab0c5e18c4030832506321b741b081a902c204d462141a999de2bcc403416180c21b7419180650dce494c055800d02660d8419283190d4e058463d80c715e631d463b845f240e319c3ad87e31b49058603286e724a600340b98c9500c21b741b08325063204d62689503140d04ce18c8123026609dc6178c970c6218bc64f8ca709a246ec0b58c6902e6320a099c7070dd21c0c3758285186a00048bf8631269a3324bc6878e8247329413b8cd081bb33d4620801715be482422d8ce480cb018436e952a80c309cc1388017186a334422e845f08ae331c666908b199101066158e8b1859005e09180410ab6005a020c01700c20194232813501ba22c41f28b8900ce010400b836904ce000410f890d22b6096c2098409024a08cc3ce40dd80ca081c06e8ab102662e1a06ec061002e05845bd85ad277e03741014161826601845528161035107861cb85ad0ae619fc0dac463310906a600b93bf152d05862d680ddaa9203742a94135802e058409a41a5872e0dd20b0c065040e01045d48061171a2e5c00b932b04164efc5994065808201945558b8102670374ab2855281bb158c00b4065892e005a030c1a5002e0da4148804108ca018406e806517522e5c5558b811666516c1028a5f1ea60f2c21c8afc825b51240334065802e01840d980dd04ce34cc38297f900ca49da030c017277e005c0308041025a0a3c5c0412d802e34cc13387050a465fe403292770a9a153cae794a10c8d019600b85230c164002030c01728ae010437a8ab104922aac4ec93bf00c222bc0324061952e005c2e183cb041604d2020c161034a010406e8b39025a0cccc27806108ca005c11a8d790cc504b602081a501ba2ac4030846502c2005c581832d28ae26446bc907d067e08d41ff8121025a02c40998a6c825b2ac400b8a0d04263dac2a98569170d0186ae58160808304b44c880170dce01040d4873510c601840da940b2ebe2a9410798cc836b005c4ec81e1040255a49958aa10b2e2a920d4c12d132219f437887110352010409689910cfa1bc40b081a50c56005c1c881b50e1e16a42d6801f04620e5c57a828faaca04d2118c01715d62cb40539159224204ac4f785530b324f320dac437258a599c174832b27b21002020c061008206a609689910cfa1bc40b08711072262542e14061825a06a43b689910cfa1bc46bc8fe90e221c3c11d81eb2fee1acc03082dd241a0bba020c04103530584ae584648083005c096855f034a18ac02081a916dd0106124801710c61cd4373907f0b42280ca2480408353264400b862b0ab6414c0204161852211940d28017051e05840d48a6482c3119414c8859036a005ca2b89910eda058433e86b31f9e447418082e1073643c4118429988ca0a3c0d48016851f06d40d28ab1147e04b44c8876d2e0906d606e81b484b319f437887110d621c3c0f597f70d660b7412141b5802e29341488465152e06a673b94570ed90696a0c801682c317ec33e86f10c6a12eca0e412da8ae005a091c55f002d03769df8016817f025404d98950666540c9878f01033e4772012c20f0491008e1c4838730c6066c0d24017a4a62abc00b8023166e03745058025040e02fcc2181a9160102fe00b8023132200942328a6309ea08f40914025817e2ddc00b899101ba282c0118b370dd204b40128b0106ea11ecbb48b9b1dee06d2012c0dd14160094096ca630046005c4c884f52886048e00b899100462cdc3be935705660d5c58040bf8522005c011899101ba282c23280bf14c613d411e834305720484042880a817f03745058023166e02fc58084390f3d04162d293130846093c12392b52c3902fe06e8a0b06ca02fa06ec0dd065a008c59b801713223dac5c281051736537c00f8a62820b121406ecb01020a2e6c148846501ba298c1998023166e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c281848f093601c43618cc301d631e46798af3006212d466d82d303ce09aa063c6eb0dd2031c09186db0dce018c009842b09fe181c24796ed2115031e0318123018e01cc00980dd01d21bac37486e7002e13fc929906681d3005c039801300c6048c06380dd08ba324c09186e70dd615b40c3801700e6004c03180c701ba11743838703122a031c0ef86e70dd615b40b681230db6181c2a7801700e6004c03180dd08ba561c3a8910d2e65037601086e70dd61b6c65d8c8b01d2037427f86070ada153c0b6818718e2511c63040dd99161b9c37586db01ba181c2b6921f030e03dc6308011189503760b380dd097e12dc6738cdf0d164b3206ecc8b02ce153c638817309fa14140108cbb002e017435387070dd21b9c36d80dd19ce33940018cd505ea036c0f7858b18fa446466f85711d4e31840c3800d0cba26ca06ec0210e063d9a063c017024601cc03180130dd21b9c37586db01ba31dc2a78607018e33aa06eccf70042330400b86e90dd6115c22e8ceb19c65e1c1f5842b19223144a47847d02e60372091cc89199e048c039806300261ba43758017025213fc2158cc708a2153c6644129802e077c0108cb901d2017438386e90e061b9c37581ab02f6153c0b1878f19921144663842b091e11f409a918f19962094166936d0eb9048e00b8073024611746684123900e01cc01087070dd21c0c3758c6f1972331cbc383eb0856523c624979508fa32643c782b10f6103760948ca2818f114427f842b19c501ce03180130dd21b9c375807309fe10ac61c80c5a4a656b2039c6e70dd615b41b38c3480c7004c030c0212e7d01069298b668027005c020802105061ba4375806100c630e40098c3f291e0fac61d84531881018e0098061187e11646204061802601840318ce1018e33d2031c01300c2018c674845719e9018e37486eb008200848cd91fa80c328ac03080418026099c37486e7008202bc67a40418042010413387070dba1c0c031807301ba0aa40918d6b06c658141b3834f071204cc6618ca519b631e415881e718a6031448a89bf175904ce01086e90dce28240a7813318da05cc64341338dd21b9c3578c1b16ce56d464d83c71905048e09186e90dce02ba091c021198632941558cb681bb01cc03180210082099c37486e72c0a0d3c0578021002601746618cdb18f2079c12080dd19f101ce03180210511018e0208267002600841368cb904da33445048a2b04461abc09182a900c601cc15f8cc518920b4c4a141238dce1ba460d87070dd629046b48cc709525efa039c6e70dd2306c5f38075046a1c1c3be8b2507060a7c545825328b61d9a031c26d19a21abc3738a090dd201d413182350db2005437394e30efa2c92020c04104da30d2020c2671882282437386e9004230cc0098c3f0d5e306c48e807501e20a2461780732b6a08f4165973b187a58141a784ad186e30ac16981e70451004e020801300421ba43738063015d037e37486e704ce02ba039cc2f0c2e30e2020c04100260084b0240418082004c010806384ce0a0a021c6e70dd615b42f688068083010c66d8cf70042330c6208013194a0b4c6498041259a153c6798c79096e0892020cc931882004c652803519da01040314071804203a406f8c4680c3008414140439882004c6528cdb00c2010c649854b00c707740108cc305a603a4676811f00e6095c3ac84bd096a1edc67c8cf31a1219b465b4043826630e40218c2e80c3422c0098ca519b633b4020cc41006a008466182d30e0e1ba438186eb1926077402084b519e65cec1f6848f18a65dbc0ac8914808331040108cc301d20184135401380421ba436c81610026015cb97820704da191c929920f0cee0aa40388ced19e631046618cb300c612d407482d10082336c64981dd078e0882020c161002609b436c80572e5e191c92986e7015601043748207241e19dc0388c41057e314c659802119860b446768cf3096a489c67b8c9303be01847364071857e0ffc5f386e90dce01d43838f0b1d3a4d0c3b34041996a5e3a009c017024605840098c4104da32cc0108cc30a9e31e43fc8c928027130c0b0854f06ce005c38386e90e061b9c37589c700824d34009814b00e2043c7ac850a840f1ba437583ed091e10ca0b0c20700421ba461a8cc700ae083c1118cd114825cbc6648457042618b4669821f2e76058210fcc35004232e407486d9199619dc15f8c490062300a109ccc700ae5cbc6648457004232e407487070dd21c0c37582132f160fb46658d912daa1e3c3e992230eb605b491c4213804232e40748cc7091e04d49bf8cca841f00841434207986a33440d4c45d002d059e08f801682c319b41634135998e126c624411f80da047c16d4133806e00d464e41238676047e08f85ef1875047e2278457187103ae6298c4d08ae309a063c45d08b230fa032c0170e0e1ba43758cf518821134672842b2c0e255c025980a80c31c1c3818c41192605d40b98915011e31e2010c02100ca018436c854f0c8d008603280210dba0d741e8836080cb099c030404180ca117402040658eca30e40ba8c60804300840b580610e0e1b6436e87030dce1bac13390792a560d8413e81f703de1834322856d0bee1af4b6880c708fa2a3ca898dcf023e00b4017809f00ca048c0758c9302ce315a091c6e70dd631e40b38c5481d7) (q (ReplayFast.packedGroup 6 0x2acbd2867b2a7a4a5c5aa40ff80c6028414f95ef0f760bdc5d286b3261e19ec96b40f981f203fc60240f9821603e4083411f82fa456207cc0f9023e2fec32d95a9159d047e085931b00c5042e567810b001a55945e9410b8ac203e45fa80ff180a13ac0648bd300c6603c5fd95cb17062a045aa935729b227d42f040ff80060324abf806281fb000c83f806281d7196c20d408389c6005a031c0630ac2020a074d811002d018e03192530106157c00640df881e005a063c3130379018e074801f018e03ac0318bfb01be03f40938d251501018e06f80fd024e3ec403180c701d6037c5aa81ff01fa049c074897b1772456458a81c3010e278c54040fd818e2b3c075c689010503a606380fd02da037c2c880c724a63b0c5e940df818e020c2ee8a290d0e1bea063c55f0107031ca2b8082818f018c07580c724a628a406f95e7002e4d740cc8bb881bf494c5fd80df162a03a407f8107803e2a0207fd25301be2c540748acf145208f41a181270aba0032074cacf14522f4c074945b150103a62e28a2881bf03f49298a29010649fc09b40dd8b526142041c08301d2037406f92531809037e589806316a6289c1028f530301037606e806301be03ae9298b5481bf018c04180dd15de27cc54d832d1ed6156c10140dd81d203744ed820501be3bec07c40df81ba276c0418a911eaa03a206ec08301d203ac0838a2913d603fc06e8a172aca037a06ec397003e03744e94107a5e203fe04180e901d603e407f94f9145103fe064808301d203ac3948563254e24c2075c0eb01fe3c1407c40ffa9be08147a98a492b962c3a075c20501d605dc078c3cb002e13ac32d82ba81d708140758f5324a62c52075c0c901f213ac32d82050d6e172c1e540e9810603ac07489b081d70924511812700b103a62b180c7a4a62fd2041c33324a6020c07480c721e503a60418a2300c627cc9298a2907220f2c10580df8ac624c206ec06326ae27ca041c00301ba020c064806324a60ccc06f80e916aa29440788391076e4c3c1fd9073003600a4c268fcf16a103a6929833301d62fd4074800301ba03ac929808301be29e4064833307220edc98783fb20e6006c014984d1f9e2fc2075d2530106037406f80c9066603ac0fd8a8101e20e447e7849714f903c619980e881d7081406485c5150229ec1e5839106d24fc46a28a7d04aa1bc4326899c81d30e2489a836906b5037e03180df0492537c54d40df80c6037c5aa94df17e9037e03180df01d2537c09640e980c6512405340df8ad2072c4728b4d009625e206ed253180a2b3451380dd14fe13145fc945b032503760318b5317e617145134083a4a61c2c04181811809020e929808328322fd2041d25301061c2c07c84eb218a416c063c3691451020e031941916a90196001907a80c74efc9298063159e28a40328b15065a007c0834065ae82018e0318c052b122c540328073950201c6add8ace80c72a04567806300cb0fbc5fd4063847a35e43be80ab252e2c5202ecacf2b522a02025d791002d010e3098027054a0ce41a282df2585008607882090bcd004e32a865f0155000e00980210e061b0c0218013000601b438386e90e061b9c375817f0ada4fd48f5854f28fa02bc67c8ced19a209ec032889f122a075473240438086004c00180210e06012c361805d002651f401087030d86000c38386e90dce1bac00b80af19f231e46618cf519da0b54259844d19ca581c0858c93122a05bc11b405d81f617b484a404b8a96010e00980030db2012c031805d008609d4322808280bb0174031c01300421c0c36186e90db21b9c66880af01be1912025c0130db2201c86f804b002e004c01087030d8e1c1c37486e70dd602bc9668cf9198633d467284a10d5a2eca02ec1890005004e0098367002e494c009800300421c1c37487030dce1bac13d93f502320b2c95b805d02a6316462d82b104ea018c48a94752f69018e01082cb0e0e1ba438186e7122a316462d8c61000a185c1588a8680c3019c499824880bb000c37581830295004e66880130dce06ac00b80030e0e1ba438186eb00ba33242278453198e333444f817f08561e3c6448c6f08fa5a6409a405d80261b9c0d5801700061c1c38184d10096331c22c8ccd113e152c0bf80fb0f1e333c6448c6f0a121ff423e877b0fae1d7c4128c490922332c1f384b708cd012e00186e90dd65cc2009c0030dd21bac0098ccd002e334422c8453198e5cc466440138dd21c1c00180fb098e004c285847d0bba1b6438186e719a202bc02e8cc7026a012c842972f02da191c17980db113e075c3c781491911017637380130dd23344057800301f6005c010844f199219042b095bc80271ba437386eb00c213fc00b8cd10856331c5049066800701cc001854b018d000e00180170dd21bac215811e8007005c08f847d018e008437486e70dd6000c65e80630bda126c2b68c4d02da1fdc15482b11f4a327a001c6e90dd6017400b80c700260084381845500e213fc8a88c8f01ba3a3c67883e3096a000c65080e902e6153463a40038056323c0108cbf018e004c35386e9148262d40018af319b103a60108cbf08fa5bfc3a887d508cd03766478021197e031c37486eb07da5cecbca948f189e03fc6318ca115e605d40dd978519b101c603186e70dd6005c22b856d02da031c2a680130042) (ReplayFast.packedGroup 6 0x55aa119d25317d508c62ce816084535e54059860502e500869cb87c11b8612fc16a8020807b00f4005400380060bc2113c0031ca1089600183168447000cc3242218006155210fc0030761084e0019300841f000cc2642098006398a103c00325d107ee001982283eb000cb7a41ef800633f20f3c0032815077e0018f3a83b7000cbb441d780063bb20e9c00307ad072e001839c838f000c85241bb800656aa0d5c0032399065e00192348327000c3d9418980064c520c3c0032f35060e00194628303000c276417d8006577a0bdc0032a9505de001904482e7000caea4167800653f20b1c00320fd058600193d082b3000c97e415380060fc20a7c003044d052600185ea826f000c384413580061b92099ca353032431c58e412d95d20cb4593412980061b7cc354105b12a0a7c2868af32f81003e211911b001e0414c3f84710a721eecadf83471c2d048e2cb800a8217457c064c2ab2bb1029e001949d241500869cb95690042077c11040a3802e0c0c283921b2fbd018e777842b2cb615045de400b80164efc00b80a300160da485f8b530abe2d34275806316a2195454d85630ab625e4053812b1d0a40dc064977f011e5eea064c0171d0a40dc911927116b1018e051800b00c6125c5a740638146002c031945716a5018e051800b00c6157c5a64063802e13ac2ee865b0d4e18540518a9b0016018c1b4856304ce40dc4bc855b0c1a141c053989d30f6103c0958e7a814703240518ac90c0a188c051810b01922b240018333066e0cd437186050c4a49841268e8c8217028c0648ac90c0a188c00183ff0146032456486050dca37f428980a30a5e2ae207fc1d12c660b1a064c0a30016071c0649457159a03fc33d867d2d7a2b2a07fc0a30016515c5668d330e660924aad80168147048c085812d0016028c09480ff316e08f43be855b0416002c58388cf079504a607f812d0016042cc5b813328ae04a208bc655002d028e0858117014504a6096812917a22f3c33e88fc814704b411e80ff2ac2028c099c55b001504b60058117025a55dc07f81170266018c00f810b025a019c095941f0686185c208823507022eda096c00b28ae03fc1058133003e005c77d812c8267045c1e281db14f2002c00b8efb28ae29fa094c00b0192071c08540ff821604a44a2823d0266266407f89b50d02005a099c10b0252251400580632ada26d402e95a88253007c00580632bae04a400580c9038e572c4d941198e0a0462094c0630216268c00581291332104421a8235057a610c0d286f88253169405084f32c821fb437c410b8016157c00581290216515c5fc412daaca2f42085c1290216002ca2b95cb14fd04a6085812d2b96005c53c83c509d6048c0ed85e714f1048e2b1800a821703fc0858123025204b600585630016156c4d99565179904a600b800305fe03240058063025219541e48391072e0da424b8b1106660e246a2925f25a6067c0cb4129aac6000c17f80c90552002c1e28369200a406414d8397092e5e8c81e867d1622181419995ec824703fc5fc810b001652dc24f800317f20ccc25741178abe002a085d419001503fea2b800a80270e44c1b400ba4a6042c00b80ff00262fec602865b0016106c5dc40ff80162ee40098bfb081a08d407f83190596021424684d509c21b2439b8bf482172b3c3be8b1501fe018cc218acf0efa2c5407f97fb00c503fe567800b1772004c5fd8a8101f308f4055c33d0da6008c30e4071847a10d2011c40d002d004eae58acf002616fc58a40139502004c0058bb90046301403180a916aa0c7c0fc8bf48027008c60280c900162ee400b84e300e202ac0098fe880e3002ca2f8247049e49cc92f4023826e018c38580788017018c07c870b00163014011807917f5008e0118b1500c601c45408365159d01c601180711629008e0058c0501f21c2c031807917f64eb45408acf047a008c5e980fd867a1b54a4880168047018c0058c050666008c1db83b5231e032ec3f94c3224e009cc6840738666540c1c397630711002e0058bfb24be002c5fd92d300e62c5411a80fc80e7000c0058bfb083e109c3028073048e4152039c00b25a62fea005c00b00bb196c00b400b80c6002c02e901d046a237409093cf159d002e0058b1500e6032c085800b162a03e403195dd0cde0a7407f867d0156045c08f8ace822f018caee84710142169402b926100066134aea811d03a503fe00180cb00c60a7408595dd0cde11c435982f72dc2015c86b40cb819608d40058b1501fb1df456740cb87fe03e403191d71502041c065953d0d6612545aa82f706c6030a065d7970ced002e03180ff0016032c0508a8107fe50dc56740cb8016042c07e80630b4a4e3c06593b1022e0a8c8f880da822f03e43f68a81020e1acc17b811681971a9c07c870b00c6032c09182a50c260ce4a558014824742d40cf93e71015042e07c84d521061ac46f8867b253202aa005c06301f24074540810b054a048c33d867d0a7202ac004929900161244567880b02426232005c0fd00c61bb486595030015048e07e80630d6254f426a8b550dda432cbc9809d08e211b41d293bc821703f407c80630f76041c358953d09aa2d5437690cb2f2602742368d98820f19ec33e81f481ff018c2d296b100c6185407c80ff150251943dd93bd174a0e441c68fcf033e))) (q (ReplayFast.packedGroup 6 0x32205ac063078a600458e854500c6307c93f8a3480c702d40068ae1021228d4093806316c607fc0638109016a00345708133946a049c12a41098266042458e4133826602d40068c0b00c62d8c00b820b07963becaa483911272306a05ac55d0169096e9ae8016816b15840318ae117ca02d451a9819025e3d848ac818d29ce2c7205acbe5016a2f04040800b04af471c00b40dd8e0a11241ba40b58ac2018c60580b50102606412b8081146a018c5b180dd183651ac17f826c81bb018c5b185e301ba0f2a12bcbe500c60204c0c8a350b2e2b8413f8d02816b2ca405a41678636427205ac00b00c62b8458e80b5146a60649ac855d17c902d658e8ae106ca302c05a855d00162f9428a97750b52059cac9925c82cf287412290b280c7018c397816702c628d20b3c0a9163a059c605855904ad059e031825b19f6306c0b380172f22528a031c25b0f7a018a12dc88b00162b8400f8be5270a0a0a12bcae122422f92031c257146a042458e80631432302a12bc00d15c2049c57080a904a90906445800a8377020451a81bb04ae09040ff827c84832b840dd8257010228d412080c7818e0f2a120c0810481095e12b833307222b8412d8be52aca50d44e4425b98162b8404083c5146a007c543825d1836024c5e08087084a528a12bc081181642dc51a41e79ed62f920ddc3c530022c7460f81e7181641940c681ba83cf02047aa8a34810316640228ae10102307c12b8b1d300242a2040c1e71c7a2b842cc870b2a22174468196af01022c740c6806321521df48ab8391046a0a2c39382c5099a0c220f3c04516c62b842cc81e70e1654442e88081163a42a41c891d11836096c1b2816684b7007c2ae8a872abe00320f3cc1f04ae079c58e4257808a2d8cadb80be83cf01145b18ae10b3205de1cb90a8816b15740b3404584d602d402281e730ba61d4c3b817683cf02d42cc8c0b00c62c740d18bbf068a0114c348c15005902d605a81e711ba048412b41e783462a3a05acae11782079c29180b5115e2c7205ac26b181602d460d8599062a0db41ec83912cee03fc0c680853082163a0f3c00d15c2007c5f2812b115e095205ac73903cd01162cc800d04b6147405a8b1d0346550c0e78bbf008902d60068c0b04b6018c87a888b016909ae1e2814180d62d8a099d3890a8a2b82064cb63150e0dcc7fc83c915c2585c3be406380c604cc4e48b631782550400b406397820dcc0a080c91392096c13883630a364bbcb77806304ea306a0a0d103183d04ce54381b316c603245708c1f065a1df41b38133310e0f22099c39102662f941358a1d183503263858a8706e62b84196877d02822d8cc0080c907910506570836722b204842ee81412c8e05940c54141ab22050410a42838f7a2722129c0bf163a0a0c1ba8ae0817f02fc605825305062a1c389935725be4eec60d40bf850602fc86195ee85070f1438598011816094c141855d2a922722141c391078a1c2cc00833307120634985800b1816094c85d8be482a7054c9de41e382c604245b186a70e7a4d5c57081a30336067c1c8968705460a947f0986303c62f941ff941f04fb15844e4427b82c256dc005801f17ca02845b1819b033e0634570879f07224accb438463052e60320b0c16129ba09ea0b0c59f02c2076c60f818118362d8c5e095b7001606340cf819b0ab22f9428a85752566118c13e8a8726ae0bfc1c8870d29b25a1c240930484fb62bc175427b8302306c2cf816116c64d5cb3a8a8684eb14749cb85a92382118c3f983ff2dde09c6090915915c109b600f8a8684d72a1c1358559181509ae5b188e50416528a099c39102da28d45709159024209ac395872d18161c14099426b950e2f045b1839507260e4448587210cf6287460d88e529b209ac27484d9051909ae17f874c82cf2a1c5708c1b04b627245f2826b146a16940848b1d22b204841368b6326ae0e441b3813398362a1c5b18109163a04cc0e7800b031a43a485d924f0b52059a136c36d1b4e42a2135cae117ca04bc8ad82659b82002a130caa300150976a6f8b6284b72f94ab28ae084af2b8412ad1591639094e2ee85a91aea5a6a127c01f20062f92120ca35024e04bc4e4856717c906eeb3b8ae08267166468182a906e62b840c681a122ae0a2c0dd8bc130ba22d447b4109826656e439783a9181628043908163183619ec0848bc0826704ccb548c1a8267539c5b1824115c206340998bc109ca06ec58e94e305160a7c1c18385150e072c47294d925ba4ef4105867b010a272409f981e837713943be915722b259dc01f82d90f320a2c15794d9091219ec5104133826606345b182410d4e2b840dd8b1d22ae0d941458a872e2a005c0579500837709040cf8a57150e23949ab820b07222724c2e93bd23ba5c1c29281bb0f75059e393867b28f62d8c1208133049e2f041298a570e4e066cc0d8097033e1c8c382867b16c62a1c0b394d90dc20ce41c284d50cee078c9f381d484a72d8c12081330cf62b841278bc1031a2c74874915706ca155c14597e93039093e35380af0f8104ce5b182410bba2b8451a981929be2a1c00f8be5049e04cc96785d10a461c1413f858a826728d4570801f17ca04bc0058a570265093e51a8b6328ce09065708c0b0ab2499c3968be507224d5c5438225146a3dac8908f5b06564e9458e42378626) (q (ReplayFast.packedGroup 6 0x9d4168839701fe19ec0c0825d003e07ec166800b027614541bd98470af103fe04a84e7134e0b4c13a80ff0266092439b81cd044a0b441cb825d0e2204ec95141cd812a139c39b95cb001a1de403287a902a24fac1a485fb2b6104ce07f800b012a139c4d382d304ea19fc1c883972ad60b0c16840ff81d6025427389a705a6073413a40eb812a139c36692ad003e005c17a91ad05990256ae58095001a03ac0f5860b002e196c20d82f50b2e090cb6e847308de1ac426a8511178604cc02885b481d7572c04a800d01d6090c23995dd09aa017435840ebab96003417a80eb002d025607f80950492002c13a8e9f046219f4083815105160a7c305929905a2118c00f82cd24da4acc386818d02760ddc12e832b0b3e30540d54231ab960254124800d05ba0b4c11882f52e9a005a16ec27501fe0f047e783b702a1082698482d081ff03fc0f541cd87821c4207fc67b0d361a7400f860b012a09240058275059a145417582d105ba16a407f825d02764acc231867705164c840e640ff8c1605f41688275012a0924b1d859f18e60b4c0b5839722be0bdca8980ff0136082216ec2750e2a0f040e6d63b05a5025600582750b5a50740a8860b039a19ec33f870f07220f0436682d305d60f340be809502d6421a0e6c2752532118c825801f059902561b7809510321a6c18581b11eb21c142d181cd2fc64d32121c2750cf619f4a77815083d709d4ae5800d05520c5c0a888db0de217ec33e8fe90c6e3f3ca0e86b305ba07ac1e0824283c307841f1c6f102a10f767aa82d087a709241e983db8b5216b40ac43d389ce0f4c12443d787ae139c12480172a0e5404169872f11710f5e15490088727139c124801709d60e4c13a83d7001610b4211800d312e196c35898b302a10f5e124839304ea139c00b84eb31990e4e00b84e730660974bc8839287a7435400b43d1865a1bdc157924306f20aec1c8946c85d70bac2318579031a59d2175c2eb297a182c1c88fcf02a10f3612e85ad215a0b441e680a905a50f3614f81070cfe0f061c88397312a0b421dbd65f001a005c1db83c12e9a0bd21e0c65b04624e6412443b78cb65a0416882d3072e007c166840f099d0ed600b931b0cb600321d8d59900190eae11e953d0cf614ecb8c43a9834a09b21d3c2d5040a0aea1d2c2f51cee0bea1cfc659002d0d5e17a823d05f50c362fd81508127007c04942c9a85e266a049c29f28520ee404940b989c2005a049c093053e0c341c882c92c32054400685fb046a02e41ab861c81730034b0c81510de217ec11a861d0e261c441a385a90cf651e4964800b0dc2184405c93b725cd0c6619e827481274eb404941c187220ccc1c683c9031a09c418e81c081270a7c04993490019024e00b809300160a7c18689a72c3205441c886510bf6185430c840f00ce0034aa98203216e09520a3c14707960bc2186c319076e060439b8189061a3bac364439d87960b4a1ccc3032aca0bd20d0c1a100150e4e2ae81c8870f0d9c0e44383a4a65cd205ad25301690036929800c825b494c0964107a4a6041a06ad25301a9038e92980e2842f494c10b404fa4a6013a128d25304a101f6929807c86d7494c3c64215a4a608520c5d2530315051e92981468277494c09d42d7a4a60b5a1aed2530f910836929820c8373494c0dc435ba4a6626a1abd25331210d56929987286a3494cada434fa4a662e21a5d2531fa10d269299748868f494cc094341a4a65efa19dd2532d3d0ce69298ef2865f494c95b4325a4a612e218fd25309ed0c7692997988637494cafd4317a4a621e2189d25310c90c469298af08613494c5af4303a4a62ed217dd25314e10bd69298ab685e3494c59e42efa4a62f1a174d25317750b869298a1485bf494c51842dba4a628ea16ad25313a90b4e9298a9e85a3494c54a42cda4a62b0a163d25314ed0afe9298a8a857b494c54142bba4a6294a157d25315190a6e9298c108533494c5b44297a4a6309214ad25317950a469298b26851f494c5f64287a4a62c12141d253149509fe9298b2484fb494c586427ba4a6223a13ad25315d109c692989fa84db494c4f6426ba4a628f2134d2531489097692989e484ab494c50f4253a4a6237a127c651002d084ec07801683cb107c0f241f5870648ea0f7c5d10015079e6af800a83c7084c0fa833311ed06ee28e800a83070ccc09a4167aff6610a0b0c1351e020bacb0882eb053e060a010c4e525ca00820accdbf001505060ac820e82671294b7984a08213118c069c5890015032640f800a818f0becb4240bf8666167c069807309f211b40f74081848a06aa031c40b002d0116365861c801b003405f8140801b018c60580bf16c6307c00680452d36005c2f0836309d64bbc60d400d95c2020400680c7026502060638b1d15c20cb40408063183e5a6c00b8c0b017e2d8c86a9591183502060408a350aba079a063c0bf01522d8a05fcae1016b018c0dd800b017e2f9428a80b51fce28d205fc0bf150e02d451a83c5018e302cc0c94b102cd031e05f80b5146a2a1c06385671391031e0ff8268817f018c0dd800b016a093c51a40b5816a018c60f83c5017e031c13d8a8f02c1031e05a8063183e02fc0c08c1b150e0bfc1e283c907220ccc1c481e302c102d658e8063078a307c05a80c730323d4a063c063016a2c741e28c1f04a6) (ReplayFast.packedGroup 6 0x91e2fc86cb075d08de0b382c7059a0c8411982a302a208dc0eb820305fe091c006823d0666470c0b38399a6ae0b1a123c2a302a2180ca2f8247066613ea151c167058e0c841198097051e1bc433e82a303ae080c193c1172a790c860b382c7059a025c1478173030201e4033800d0b5a0c84acf9554846f182c04b828f02e6019c2d6832708c619c433d82370e290c9e04b8173051e019c2d685730a26060a151c06702e6025c14785ad2345088e151943902ce058c0d180970e7a01e4006822302ce025c0b1873d00f2003415181a302e60c8419382af0b5a448a193c09702c61cf403c80fd00190c860b38173012e0b1c147955506561b3cb9b83888547058c0d1816702e6025c0c680a90e7a01e4006822305460b1c14795550b5a433a151c167012e058c39e8079001a05cc07e9515055d088e15e806701fb08f407e41a382e6025c11182a302c602a439e4173834605ca151c2f50446139c12482cd02ce09a428a80a905a60a8c160c1f90019088e12482cd012e09d4111818d2a2a068a111c09700f2003416681730a2a088c17a82a3a9260b32111c249012e09d42d69123059905ce1758223068a073c60a8ba5005a0e3419083ed0cde05ca111c36f07ca0fb20f5c2bb008259e416941e185360af4b3c824881ff14541e040b58b46068c0dd83ed068a550c1f29126812f0ccca7394e3033e0a9404b8223173e05141998dfd0bf21814646800d049e4b2a04bd4e3054a0ccc05a91110cd613ec1dc80b5222210a404b867b28f603fc0068167077260dc0e4839903c210441e041e182a200342fd86f70c32507c1604097866656bcc0d94e30cda0a8c1938097000607ac25340b58dee059c0548429026e539c0d194e305460a2c0c685a90e2e02d4193800d21760b1c1018233059a0bfcc2b40b587721bdc0f090bb03060b1c1018233059a181430580b511b656a2214c16729ce068c0c687050b4643e42d490bb0783013c16343b78486002c06dc3b70782036a1bcc3792059108e15f8d2509cd1086863841b0385107e8ac82868837106c141441d81be003220dc087050d1066054827e882f0abcb3c8296882709d4a9b84e6839b07344cb439d8abe0e721f8c275025e09aa1cec1d70ab21584197408389ce020c17a430185ea049c1704171801a01740b8943701060c021bdceef03a905be770816f1ef50de681a85711e5d0c1e173805d0d2d0016002834300f90c069d9825c84c308f430e424f82a2093c0064209881240da0b8c2f52b520bea079c0f302e20554006820920160b0c2cd821d859a0d24486420982e20554006803d01e601f417a84d5004612320b8c03d01e60bd4134825d09ce020c9d9855905ea018c16640f3807a03ac16993c704ea1cec8bd859d1f5217dc27384d509f23f3c0a88171252e03cc17b8e0281e7139c35a867b208103ae01e82690412139c9ab803d04d2082427382ff01e601f407582b505160e446808275072e23b41684209807a03cc03e825d0dee09d410e81bf079606341c883970411087601e80eb02aa0034079807d05ea09740ff80c10ace008c166848d09aa402c48682c283271cb433d95630e4903ce07580f309ce064c12e81ff0ac203020c9c03d11ca09a2079c19301d70974124820501d603cc10e84e70dee09d499581588483090c069421d8492097401e94df04d103ce12e8249007a09a4a5782f481d7063412480eb05a20c1c12e40eb84ba0924102803d04d203ac7a9827481d70dcc37b83d6807b097415480eb012a0b4437b84e700720bd412082d301e6098437b84e70e5a00f4a03818f02a2340438f83910cf60de41bd821d0da61b3c08b863681e7025437b84e700720bd412e824105a616a407985c704910986a6b824884830984120809484c30254b7180950e5e00e400f83f1026d00e607582d1012a097401c872f038e494409182cd031e160a01cc095060200e41ce82608767090c0f7800a873b0b4c12480eb05a20974bb9818f02424ae400f8085065e0d9c9c5430183a6025201cc47d012a03ac1808039049200f42e681ac86031cbc0e3812320ba06b41d98722807303ac16880950dee139c12e818d05520c5c1698ef9040a4ae401c839d28d6031c1ca83012256137c2f3401788c2005a207c453002d103626e80168817114400b440988aa005a202c45b002d100e22f801687fb115c00b43fb88b2005a1fcc44f002d0fd6275801687e315bc2d341ad8ade06b20d8c56f036106be2b781ae8017162c00543ed8b1e002a1f4c47300150f9e23b800a833b067400543e588f2002a1e6c57b00150f062e7800a876f174c00543778b7a002a0d3c1a70015068e0d1800a86df14a400543218a56002a175c59900150b762ca800a8587164c00542438a46002a06ad45701a908c606c832083f7515c21441ebb0f610aa0f0c6df3071073630a898682774b940e44133a9ae0972079c2052d1903ae04a80f301d619ecb7480e501ff0bd40a886f709ce003403a907d0f820d24461824881e7025437b84e72dd2054434983bb2f3e0032075c0950dee139cb7481512a36003427882f51c86005a04ac09509ce03fc33d80eb0126599a075c2752b96025427389a705a60b4409982490276002c0758397001a1c4c1ed8537003e0d2430e823501e642dc12e413b872e533c36681e08267025427389a705a6)))) (q (q (ReplayFast.packedGroup 6 0xc2402092d301ba0aec0a4929106210376969823529b61274a1940d18176025c06884e705ea092401e81f904d1034605d8605012e1c142df80e501a2037413640e586a6037687c94e7043e538a068c20501761c1485b83910e4616a43d785e48177166c16180bb01a2039406e80fd01fd0396302809702be09c418e82f106220394b9396890575037606880bb0b360b0c06e80fd812e03f40a4816384da04bc13e41498c0a0584a9c89e281fb181419f8343065608d40b0862900fe09f206ec0d10176181404b859b02be5c9c06e82ef05b60d2cb4482be81bb025c2cd860502be1c1406e872307224d5c38290f90505037604b97270586166c30285a9029215cc2319231051654cc17d82d5058e0d3c74a8f0a81a30b0c2cd8097007a139c16980eb01fe09a403e85a905fe0ad424e85728177166c16180970b7e00f412e82d301d603fc82740b5a4da15dc0c78254812f03442cf85a30e0a025c37b80b501760b341018067046603f422480dd073102ee175859f001e02ec06880970dee49b42318e2502a2058c171829b046a414c065416385d602ec45080d0816b0bac2cf85a3001e02ec0688353114209f204bc0d105d6167c05d800f02c6025c4508352812f0bac2d180d1016a0bac2cf80bb02c6034404b839711420c220b1c5a30176003c175827d04060a3c1cb809681fb019c272823281a3167c00785a505ea0a1c17882e901a20a5437b82ef01fa1ebc06e40fd8b4a0bac2cf85a305ea003c14382f101a20a5437b82ef06064564098832d05d202ec1a28281121903463be832d2bb2457c0d282ab05f5025e38983e30e261b3404b40bb8b3e0bac06880bb0b5a003c1a98309072e092419883c906ea1df415582bc81a316a400785a50e0a1bdc391839101a20bd414382f105de4d5c1ba82fa81a31c142d487230722168c17580d104ae003c2d1827d059a0dd410140d184ae0f0205dc2eb0b46169414a80b584ae0a3a04bc573036a1c5203cc347276901d604b80790089003e02286050666003c022817d02f6587431380d10355003e03a833302f6003a03ac6050089003e0cf819b031a003c11b8173012e011403a94f300f202a439e92b308c6194c01681911fc254b4bc94075833e05cc02281ed0439003e02281fb00ea075c007804500ea50e40b98605033e168c28d972d2c7a087203ad70d008a025c0fd80ba808b004c0b3800d001202a403a8045012e05cc05a85a32e1a1cf407e81632b3a09220b1c1450b465674bac827505ea16b49d785e108c611fcb76830d0c3903f6006823d06ae09d412485ad017f02e42f040b582e6025c0048013001a08dc07e80bf016a187411e81a2816b1b4c12380b4817f08dc03a800d05460d22041c51b010502d613a823d063101160b380a9001202fc30580750026003404b817302c60cac5d28345032a1cf4b868237034602d407e8411047a01141d741958c165bb434583f30c85058e03a81730396077c05fc15100ea003405f86f702e6072c0b182370a2a02d4378939d01fa5454195819481fb0024006801301fa092205ac009001a02d413a41cb804e00ac309821c82c7449c30894ba817f002403a80a9001a004c0b380970e7a5c3405f4153ab32139a05fc15103d602fc17f8d7911b608f420940bf89ce0d0492c40af85fe236c6e140758012088c054800902c6025c39e851b24fa01d435c987f31a2009cc4f4075a4fa14e4c4f983130f901ce1e982748013004c0068167012e06040eb800905320a5c039829504ea03f414783b50756105c0a840738642002600481cb0441002600681810b3e04dc00982a5015e08dc07e84e700ea0024199807326ae02fc83b839102a502be0068181054a004ca4380af00ea521c0a88e7700250a960c081d7001a004c1698041047a0a94a4382d79af20542152c00d002608f421a83ff017d08860c081d702ce0a94009800d05ae08f41a882d326ae0e4403a948d04ce182c110836085af075c0c0801305ae139c16982ff24990b5e0eb81810026349419e81210da60b5c17782f1054608dcaae97f10dbe0174c1d86708643004c006809704ea08f416bc2d70869072e37082a503960e1433b41cb8666072a152c16703ae167c0c481730026003423182a503961b8c1958321010608da190c51506420d1617a835706790c862089483270e122a152c46302e6063415292b3046d0a960eb818d08c6167c0c48173002600342bc85130105087601682a52f4a19dc26688008107566427382d301060bfc02e86b680eb139c0a880752e09072e2cf8167071a0a2c1a28173001a004c0e881cf010a4ccc0e591af043906ae1a281aa85af10442ac82368027059c00982690ac2156416b831f9d860b1a065d2d3001902364008fea802702a4009400f9b2a003a009c167012e023439e8079001a004c26a8269016a032c0b38013057a02e417d40b5846e088c151401382ce025c046873d057a0abc0b985ad05760ccc2f2820b0392004cb76860b08c6531c09a401382a2004ca3c408d82ce025c0b181732e1a08dc28a82fb055e0ccc190831f011a02d430284630cee0a9427d4321812e058cb86823700f2003415181a2816b4ebc15e408d82ce0abc15e82bf0666023405a94d3173e0542046c167055e003415f82c7082237c40a8860b011a060a151c16702e6145407e949305f5) (q (ReplayFast.packedGroup 6 0x50400a966f031609cc137840080870ccc987829f294a4cf48ee80d7002a044c0a0402986664c3c0878e91009a00b48ee804302c1006e199930f053e52940b38083003600a40d38087014a0334046408781060ccc987811d312a0d3414f80992a06041423690a70ce9020e14f81670106010c3dd8d2e8107059c199930f053e4cf4b6d989502c21b7c8ee80912a060b2408283e70cea034c26896e70c0d01fe049989480fb003c011c33300420014011834f065e0594122836720f201f4006824f2b5101f630284fa804700841a180230042012e11a823d019501160ac83e90b524c72015c0632765009e1f8828e80470014010834f063d0086054800505a603ac2d482cd04ba09a4199802109ce537c17f935711ca09241c88377217606340db93050715008612e8021004608142b0824880470f2c1c894348043001407585a9059a09740e4832f03fe55240e18249010a01f484b807f06ed007e15f83f50579007637b823d07ad00161f7855b000a0074013802b25fd001601085a1003e00342d18023046a467cc45855d0392168c00f85a10b36012c002830101060942011c0210b42007c2d1800d05ba166c011818d009601142ae81c906ba06fc0de812700f9011602280a9035e4a24187817c808b0e8c1d681ac804700842d0801f001a168c02293ab0aba072400f85a10b36012c01182bd05f6020e05c92868047012c2d1855d039216842cd80870106008a043c2f506023492011c59b0156008c12482011ea1012e2d1801f0b42097404382d4808b00842d085a3001a0b742cd804b008a0974043c0f905c10116010859b0b460b742d0801f009600340228357010708f40438249004602e4246404b803e0af4134804b22b20cfc141832b0d9e539c1c49737055d012e00f855d06d5011601085a1003e168c00682dd0b36011413480ab05f50116022804b06660e24a1c838d07220a2ca19814680970b441a9841b1c220e1c1008127084101160c78de30efa01f2010c55b0096007c022800d00420484053855902f2008c28d813d028a09a40ca8082828b34940a9413d857a349412440a7801a007c28d855902e2012c1b192ef0a0e1ebc80f80a70046064a025c51b009600840a2813d003e078a0c9c3571f5905e620f82f482e31504010404b809601140108121003e15742ac82170392003428d819302e25664100824882e301640bc8405250d012e02280210242067c00f855d0f8e156410b9201039200340b8835d1ea20d44025805882e3007c0108045033e1564006851b03265664273839302e1067e2ae80210ab20724022801f001a048428d81932b32068c124825d250e08042028178832704841348153a2b20a0a022c559003e011400680210242054c2ae948702a202a4211835d03c20fd42f34153808a146c0a9855d035607220a9c01f008a146c0c185f9001a00840c982bd05aa15740e487c7033e4a1c30c81530172216a0cfc01f057a15740e4804505aa003401182fb02a71094943808509aa12a2010c51b0ab2156c2ae8543004200340e483ff02a6067c0d181830bf209840d5c6f70492097413a820121a2179c2d485ad0172034c1f482f483471bdc0d183b104ba09d486883db0329067e0a9855b0ab201140cf81a3801a0924add8352833f156c01086f7001a054c28d855d0392081cacc804504ea0b44bbc82d28337068486941958dee0ec413a82f5017217842d485ad0212121a0a9c55b0042146c2a183ff0ab2007c15e826902a6004c141819505f602e424680852a420f420cac55b003e054c010851b24fa004c141826907a2063486981e282a7156c00f855904d20af416a815301720bec901851b0e82156c2ae81c925fe434c0c6858c82a7007c2ac82bd0aba0d542f3402182a6156400f800d0a3615742a1805d03920ffc0ca826906260af41fa819b00260a0c3be802106ae49f49018d712f2e04d20cdc1c9250e0b520cac51b0a860ffc2ac800d02a6017400f819304920fd40ca97970305065600682d100e60bd42468dc30562187a0c9c51b0761054e00f800d0a360afc0a98559003e1684273818183260bbc15f8181001a08f43be827f008a0b6c19c808703860c940ca919f06ce3d3a0cac2bf05de0b6c043833903860c941b381948303066c0c082da8337064c020829b0f5e416a0c9c3ef032506563d785071c61064e20c82bf032356ec0064181801e16fc13f417b8e5e1c7c3518f0282e7008c83e407382e6139c134827500e64324169407380d601ca0b9c26906e60f5c0af806b05a5057e134837307ae171c1b983d70e5a139c0c9953d280e0d6a079c26906e6124c1eb400984ea00240c080f282931c4c37897cf02a100260aa839100120b4c1919154801303ac1cb800905a104ce16680630a5d03f609982d281bb08cc273809705b60bbc785841101a2003205ac0dd01a2003404b80b5069608cc1a08e9c816b025c05a82e106060bec89081c5050d02d604b8149016a03f416b414985aa4dbc16340fd847608fc11a80970e0a02d40a888db20fa371c88e8407068e095412982c3242608bc3d5829322e209f4a388d96816b1c1471294072dd2118c2d483cd016a49b413e40dd85e2025c13880d1001a037415d823d03d650cc072d85502a10376178809704e20344006801f26de080a068c0970176034413882f105a6) (ReplayFast.packedGroup 6 0x237417b828b027204fc1e48391151e06341be832b000646c4115802c807f572c00680e90599009e02680f30019007e3be800906ca002c04b81db004e00fc15e801f0bc201fc35a85a912220f2201fd159024208d411e800d039e07540c691570516021c918402783b60d9411a800b012e0aec184823d001a517c1fa8151022e0adc0f8400b8012002c14b804909ce003c13f83650012139c3be80090016139c1b98297003a08cc024823506a200341b3856122b2048401395a701f608c4287402783ca3ecc6b8862907fe24340cd82451669002e00484e70012010404b800f02ee09fa004c6f7013602ac004800b004e01d437b809504d209d41688249072e009c16683171ea6457c07681fd05f25ca400681490a6a3f4c2d7803f0472016a013c249012a09d412e807d07b9002e00480ab01361bdc005807106e6029c02c9159041a009c7aa80be814f02ac038800b01360cb437b877d014e0a3c08582c6814f1df4b94800d04764564092803f065a1bdc486852f2aaa145c157831307a208bc7a98789238901c6005809b00e201d413e82830a5e1b54aaa80ba80e3002c03e809b015e09f2005c00901361bdc00d800b00e2029c057cf0b04d9029e04b86f700360d4c05780a680e302ac04d800b0dee0cb403881a5063202be11a97572e52093c368800c80e302bc055400b8dee006c03880aa801302ac37b8009059a002c163801b00e3034413e400b80120b340aa800d013601c2004c0ab0dee002c13a80b105a20e5c37b809504ea00242d4814881631bdc04a807c80170554006809b0dee02c40058f0b22b21df41358121046a08f415796092ec250a2005c0ab01620dcc2ee809b0d4e0e5c06a941f24860634005812f017e0322005c53320be144c36682c32ae6002a06ac155001a177435381b322b21df4095823d01930cb47a9915f2486576407681d9059e0c143da82108163055400680b1012e0622058c09b0dee3c2c21a826d047a006c10640ab81560c441698203013602c4006877d046a08f415d9757049e1b42058c2d30136080c785972904e102ae37b801b00f9026e04d80ab057602c410140ab81360b4c1ff80c900ea0c44055877c8193026c16982a9018b080c138912100fa0c4204dc3ff013601d4062827d059a034406482c681a31bdc0d2828e819309f40c880d50c51031604d80df01775ca400640b587fe10447a0800c8163572c20e40ab846a08f4314800c814f55940e4833d06561b3c0968367262243341c895f704c6533c91783b6813702ac05880a707fe02d405d809b01be0034314823528aa01f409780be81371bdc03e809a817f1bdc135826d01220cb408540bb84ba03ac1029596814f029c05840b584920e0c8ac807d06a502c605586f7051e0954166927f00fa09f2055c6f7003600f4055828f04fa49fc12a40ab8dee006c01e80ab015e058c13682fd068502be01e91590dee02bc01e40ab8dee006c01e80ab22b202be0d2802681570d4c053c15508390296054801481370a0c15d82bd055e0e9c7a940918efa058c1a1408dabce589a043c4950c5101661c1805880cb0994024401d803a1cb40328048803b0724ab2801c809f07bc04383b2803b0724033804f058e0074197825522b209f4a74858c803b572c0068049001e09f48ac877d024208d400e80b1058d021e96a87228107448416d4049a2060014024407f8bce0f1c854407987fe10440464049809201e403f82f501220b34099809704ae018c28981ef02121fca03fc07f0b7e01242ee86f70f5e141c03c800d0856031402e905080f301fc37b84e700f2020c11980dd2aca07241d981ef04860634069915705164c64b8a92cc810701242ee86f705de0104273807f065a0cfc03c8121010e06041ba83910105021e37b825b05b5020e16e8137017e0efc2d480c90e4e0674c0d40798dee0bbc00282570465012603f86f70092139c14d8005046615840419158809b1bdc0af82d28093029404d824900fe0dcc8ac81210092003402686992e320a2c198839103de51ea026c15111b601e483e81bb05ba52e2024c09b0492012403f91590242029404386f701a2013404d807f049245640028382814b021c04d80a502a2572c00688db000a01e2052ce2530965c0204dc72d010e089401e872d010e012415486f7000a02d409b4087810e026c03582bd07de0034b3c96fb02a1026e0358248810f026c124807f0dee0b4c0af80870019026e04d82bd06120294006823d2cf20394834409b813602962df807e813700349f2815111b605cc1d240878e5a1bdc05d92ea80ff01fc03e8086812759e400640918dee139c07e82f4811b497c0064087a2060b4403f82870dee021c13f828306a60c4417f952503920b04188935707220d4c1439555015e0caca26408780fe0a0c37b827f00d61a1418840838256072203fd5cb001a295c14386f704fe05ccb898150809b073cbce81d503420674c0d809b261a3a7c1f2802c800318b43188d8b00020bcc7cf404380860ff42078d84808708246c440298dc219142688d1e803701fc00ac16706664c3c00a87ed0036043c029804280370054af787ed04ee0054af787ed04f2062c00a87ed06664c3c0b381150496010a00ac29f312a059c0428015013e0244164932305ee070200ac1670052006c199930f053e5294021811d022a))) (q (ReplayFast.packedGroup 6 0xdb41ec83911f9e0544b2f8012804302a40014019855201f400c801b801e09f40038f5b04d900660078015001609f4003826d00320a1c011802a8033003c13e801506a6001c0b1800b00320a4407183f5319a4f2c0224019801e038c11a801506a6002c00183f528be17840a885a9022e5c0c8cc400f865a003c19f800700060e741c1400f800e003c1979158801f0064007804d058d006600780072242013416a400f8006003c1b683150032006c00680030552002c1e2802107ea084c02e82350d62094c14782c5059619ec12c8539053a027c0a88129041d006e12f80028033000c18a836d000e006412693d480331774001836d00161a9c10a400f800e0dcc0018049001e00642ec85d70616024411a82cb058a02646ac803a8033000c39780490032048c0274019801e16a40018007001603fc2b990ad08c60b541b68da7244a0a2c33c923101260542007d3c70005001e0058003001e0124397801d170600340038daf2fc646640bd82f70cf6236c359400f801e572c0078167003609f414880032c760d4c18a800b001a00641438023004e07241b683e10bc216a401e85ad08c6090201ec4110fe5009e006800f02ce006c13e80190b660a1a00cc00f02ce006c13e8003062a5b8411a80192ac2072200cc3152dc2092c05080890b4a0db446e83d9151e5adc08792e7036261c41b785390032034a00dd291001e000c18a82c5051648948ab8391031a0f7c382952f22b1003e001801b07aa006ca21877d0016003c00d835305220fd42f098cd0b520bac12180d30c0a0fa4996402386a61394143401b80360086005800d00ba36ea00dc00d047a002c10982c68017000c1b1800b25de000a005c0030016006c14b814300f9006e385800b014a01f2005c4e704fe08cc041827f0016006c1b284e68037006c006827f09ce0d443be401b8466000c0058b83052e005414d85a500363aa40ac401b84fe139c00a82330006002c5c182970b4a0a6c196833f1e2604840e483bd17de3aa406d401580d6000a005c3ef000608cc17784e700f2507c0e4836d001301ac10a40038012002c273801b0006002400582db00820d2c8ac827f002a01240e9829b29d23be200dc0090006002c273834b22b201f413f400b8016006c01080030189006e010800300160c7400491590622295c00a400b8006008401e80270016006c048400b8006009c010877d00163d6c011826c804f00f400580030042009c03e8235007e4484785828307fe18a4071403f84d609b486482d4804f00f401080030036009c1d4826a807b000c0138021009211f4385800b007a0b5417f935711ca012c00fc77d003d00f652b8027000601240e982df004209b41ba839107ea17840f885a9022e51ec0a8402780425124005c00b004e08d401e8049077601f201ec027046a002c010800304aa002400a82c7082a032a013c027001600840018255001200f41478015058e0d0c1e494df1c76049c1cd82ed079d00f652b946f058d009e00582ff058e295c00d400b8042000c12a827d00161df41478235004e0bdc17f82c700ca59ac8b84027879251ac1c8926700cd0086001825d05a6000c07585a9007a09a40108275283a05449ab88e521920e440ff82d1295a0722010c003007a0024024802700420b42009c2130019002e101800304aa49fc166400380060124009800f0522002c3be82748017000c0248013001600241478295007e0abc0258274807f025c00d829104ea04b43be9159046a048401f82f7026e0b1439e828b13e2582201fc01b052209d48ac81210efa3c4c14c809721520e5406383cf03aa073c042818d22ae086c1548097036604dcae582930e7a00343d685dd2c961e4c2748210802700fc00980030092025c02c828304d206e4854405980b600fc00980090006012404b8095026e1cf402c827d0ac2072405a941e80b3000c0248097012a05dc02c405b80b200fc0098003012e0bd40bb828680b300fc00980090006012400582bb06220b4c3be823522b2048404b81370e7a58240c6915705160b1408395cb05ee1acc02e800c807f0aa403e803f05a60c44026c04b0ef900fe007800b007e000c17f83c9072e0c6c143807905fe0f241cb804d2886344a026c00d01c602b201fc00b001e432416840038016000c01f804d00b20b4c13a90c904d1016601f80591e26072402d877d046a18a4c5f84270c0a020202dc03f009a000c005800d00b608f416382af057614dc02e80df0c31016e3be803e80b3013401f800300160a3c10190c9058d0136001803f06ca025201fc0030012002c01f800f2fd20a0c007831105a20134046800d06760eaa026c29102a219f4193403f801e000c148800b2b96003401f815111b619f46bc823527525b8201fc00f05a200fc6a388dc807f028400782d10006025c11a91d72c86182c46e81212606099c1b093ff0269000e007800b0366000c1688311003a00fc3cf839106ce5db4ae5800d02a2236c6bc8235070100fe168801d02da09f4385828305fe09ec168847d26ae23940ee801f046a038ca2f8151022e447483580ef07ea1034146401f83ba0d0c15982b902620b64070808b07421ee43ae4003812e002400f82d3059a009c05081db0492000c0e4813b2a4a552405e84d505ee16a40f395dd123e02dcb704003814200fc11a96e123ae) (q (ReplayFast.packedGroup 6 0x1dc0ae88148003001401f80490002000c9fa935f04f209bc01c80fb2fca595c382800b13fa24d400683f500c239ca001c049000e00fc00280031a36006c00380031a360124007854f0a964b346968d871b06017c08181e902b612dc88980112bea1e0c7cf8d731a9208646c54011800e0004001800f0a8e053c0088d7f1a36153c69681030a96361c0f4815b0ef61f5c9668d832456002a008c00507d6015c91f8621291d003e00780070006346c02485071a9211f40088d7f0936009468396991a5900460038d8107f23622001c03f0002001c002814b24464d3402981b302fa05a4293810f2496441c00185571a5a34ec0fb803d06e645b2000c049000e00fc00880151b0200e46c4800f0e0a0fe428380011afe352402c849b019e01a40e8401b801a018473283f51b1650040054015802a00fc9fa800500721c1400d939f019d006e024803f000a052c039800d022e3a143028049001a00fc00289df00c239941fa838e802b00fc9fa8049000a00e4312817d13fa033c039805b001a26bc08b801b00c1004600880490a9600fc00283f7089649c49f980cd0016000c9fa92052fe6128c01c80cf002a6072001c3f724e2002c2a7803f27e659bc11686e10092001c0028d8b000600746bf9607005a02cc028837b1cca346a00ec3fb1b1100462a3817d0306061c19a80110092152c2a7803f000a036406684c3088a1344027835f003a4fd4902827305960a9c06197f3094607cc031401d800e361c8558d8b1afa1c3400f4011a59a012470b4007803a001c00892710a0e1e0c7cf85388023002c20184052042002c20180070a96153c002803f2412422406c80cd2f6e01244c28011207640f47be8ee31d0a39942ef803303662112008c04900da00fc00287c72aae343c02a93710c4200ec144400780da001c0078049006200dc01a802f007e001428380110936245c70895570c42343a008c06d00c9001e0368011081610241fe800b00423df40ba8065000e126c24784992f6e15340b58169011e00941208e7f1d065b6c72b4025811e202a010c011081601b4032801108160ff4204800b007e0124283804b00de1d4c3af8751221a009c771854d08fa03040028025011606cc7858020804b141c247849b0faa1e0c7cf847d1c5e00946ad404b80da37fc073849b073d009e036803f000a5d148b78157073e397c080963e802300442a68edd1eee039c1bf4011802241240368199000e003a008d0270096009c7bb803f000a343c215849b1cfa0044716404b80da003a013d01b035240a2012c4ab27a6143c07b8e36802b0094013801500424e2c097804b1cf1018e215850700f2002c031806a80f33b6c73d8e2b25423dd2039c93700e501d69dc8005003a028a039c0591cbd009e00f8507004e002a038c0451cbd0036002803f0019016e0a58e8500b6397a035ca6907ea29ba032d02120360ff46bf406380c602e40334015941e02e41fa8a1280130054004405b802a0c1a02cc0150f7d013e00a90d8809b00544f3404b802a07d2001c60f0005012685f8002808f0054bf04045802a0b9a021cd330005010600a95f6807f158c001403d802a0f0a01dc015065100e638080028017000c2b1800a8027157c001400b8006157c7bd800b002a000c01c8e81000a40dc38087310b720c1c08b8497126d002e001803900763dec6c280e700723a0401980130016153ca228ee080774fd401d4039800a000c81b80390026052c01e87010a8e00fc80f93b9035207346c286ed013a618201fc0b31a1e04449be403d800640dc01c854b259a00f406692050e02361438281a90482407c0348378807b112c00292228073409481b804307f2011c80f8541016605340a5810f0b4a01ea009c0130072110c002816d2446361481b81a90452407a01cc0131b0a153c00540138006004c0b78e8102da00140a581190e01004e00a80031ef605b401c8e81000a157c00993f50402082c150803b819e1c0201cc10d000a27f2013c3f51791007e0019457000a00e40d9824900ce00ec01383ff00c6572c542801518262d8417f935711ca500c00f40278006019c124941f004d00ee0018067007209246098c0d01be0174a0f861f138608d411e8a8506e24084215811f30860d4a01cc24914660014a2480208057037c74e40278ac6270a010c003002a00841018027157a0da42af8067040a158c0a593db1cbd009e00a80030ac6157c004802706d2005400185630abe00240a59457001a3df472f8117024e125c55f40278006158c0138369092e3df408b89a8804f000ca2b80030ac626aa010c00300420ab2011c3690005008600a80030042080c10280230ac6000c0a589af28a5008e00a8203040a55140014021803a005410182050bba0084011400d802a0032011c003002a080c7a983cb16160e441998369262200362dc800c80430054101820501e10076a2b800280370fd47f44019a162000a00ad3bf0005004e07a8248801f010c6c0800b8086002c814400d8d2e58d2005c4032049001e00380028013080c08d8762800f515c2834003800a001c00586a7001e000c03e82d107de003403983630011003e0038095000e000c02481c70b4a00e2003c003000e1ef400e40078032003c010828300060c5400a8353001609f4003826d02c60a4400d82351fee02140e182010392) (ReplayFast.packedGroup 3 0x4600640098003000201241339771050a0b94002835f20f251a419b928d1a3e00a40209363008e491c1f992e6800b00041338005000e182c0cb400786be51841ac40058a923432001c001000600140bf81850086099c83c95d12cfe51a4026928c800b00149fa8039313a033a001c0010092001c005889f01f6143c2638005001200340018044801b397c01f89de80130004024800b09aa03ec2878005001a131c036805d001e019c2f380030011003e06f8016801b0124006400b800200fc005800700920014006814b07ea09240338061005601c2003c60328be07b4311826f044e62fc03a400384ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40471 : (runProg 6 (evenMask 217) (s40471,get4 s40471 0) p40471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h80 h84 h90 h91 h94 h100 h107 h108 h116 h117 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R Z7692 u28 28),(R u1 Z3 1)⟩,⟨Z771,(R Z4994 u100 100),Z771,Z771⟩,⟨Z1713,Z5830,Z1713,Z1713⟩,⟨(R Z2530 u53 53),(R Z6937 u80 80),(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4371,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5290,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1928,(R Z6286 u116 116),Z1928,Z1928⟩,⟨Z2834,(R Z7132 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z387,Z4666,Z387,Z387⟩,⟨Z1202,(R Z5530 u100 100),Z1202,Z1202⟩,⟨Z2071,(R Z6716 u80 80),Z2071,Z2071⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7298 u80 80),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R u108 Z582 108),Z4836,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1485,(R Z5667 u100 100),Z1485,Z1485⟩,⟨Z2332,(R Z6841 u28 28),Z2332,Z2332⟩,⟨Z3428,(R Z7454 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4023,(R (R Z7746 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),Z5020,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1746,Z5866,Z1746,Z1746⟩,⟨Z2596,(R Z6980 u116 116),Z2596,Z2596⟩⟩,⟨⟨Z293,Z4451,Z293,Z293⟩,⟨Z1060,(R (R Z5352 u90 90) u100 100),Z1060,Z1060⟩,⟨(R Z1971 u118 118),Z6382,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2866 117),Z7176,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z440,Z4723,Z440,Z440⟩,⟨(R u84 Z1225 84),Z5579,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2119 121),Z6742,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7340,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z632,Z4857,Z632,Z632⟩,⟨(R Z1579 u27 27),(R Z5696 u100 100),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 Z2391 126),Z6863,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R Z7774 u116 116),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),(R Z5197 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1790 u43 43),(R Z6022 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2658,Z7017,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),(R Z4507 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z5379 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z6522,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z7217 u28 28),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z479,(R Z4772 u100 100),Z479,Z479⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5610,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u108 Z2177 108),(R Z6777 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3318,(R Z7381 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4887,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1598 91),Z5741,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,Z6890,Z2430,Z2430⟩,⟨Z3613,(R Z7589 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R Z7835 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R Z5255 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1844 u44 44) u164 164),Z6138,(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩,⟨(R Z2689 u20 20),(R Z7074 u80 80),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z336 7),Z4583,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5406 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z6610,Z2041,Z2041⟩,⟨(R u121 Z2962 121),(R Z7252 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4814 u100 100),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5637,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6808 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3375,(R Z7427 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R Z4947 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5774,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z6917 u80 80),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3692,Z7631,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3947,Z7698,(R u1 Z7 1)⟩,⟨Z776,(R Z4999 u100 100),Z776,Z776⟩,⟨Z1720,Z5837,Z1720,Z1720⟩,⟨(R u121 Z2542 121),(R Z6941 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z4391,Z268,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),Z5305,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z6310 u28 28) u80 80),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2850,Z7145,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z396 1),Z4675,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1209 84),Z5544,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2078 u100 100),Z6723,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z7302 u80 80),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4841 u100 100),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5680 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R (R Z6846 u28 28) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,(R Z7460 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4041,(R (R Z7752 u28 28) u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z5034,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5958,Z1758,Z1758⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6990 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4470 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1076,(R (R Z5357 u90 90) u100 100),Z1076,Z1076⟩,⟨(R Z1976 u118 118),Z6406,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2884,Z7182,Z2884,Z2884⟩⟩,⟨⟨Z453,Z4737,Z453,Z453⟩,⟨Z1232,(R Z5587 u100 100),Z1232,Z1232⟩,⟨(R u121 Z2126 121),(R Z6749 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3291 126),Z7350,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4863,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1583,(R Z5701 u100 100),Z1583,Z1583⟩,⟨Z2401,Z6868,Z2401,Z2401⟩,⟨Z3519,(R Z7520 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,Z7800,(R u65 Z64 65)⟩,⟨Z897,Z5227,Z897,Z897⟩,⟨(R u107 Z1808 107),(R Z6062 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7030,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z4523,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5391 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),(R Z6542 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2930 u116 116) u118 118),Z7226,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z488,(R Z4786 u90 90),Z488,Z488⟩,⟨(R u91 Z1370 91),Z5615,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z6783 u28 28) u80 80),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3323,(R Z7390 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z687,Z4892,Z687,Z687⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5751,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2434 107),Z6894,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4247,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z958 91),Z5261,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1897 u53 53),Z6178,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),(R Z7097 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4627,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5417 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2046,Z6634,Z2046,Z2046⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7260,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4819,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5652,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u108 Z2284 108),Z6812,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3384,(R (R Z7434 u28 28) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R Z4967 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5781,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2481 108),Z6921,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3753,(R Z7641 u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3975,(R Z7725 u116 116),(R u1 Z15 1)⟩,⟨Z780,Z5007,Z780,Z780⟩,⟨Z1729,Z5850,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6949 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z285,Z4415,Z285,Z285⟩,⟨Z1044,(R Z5332 u90 90),Z1044,Z1044⟩,⟨Z1954,(R Z6338 u80 80),Z1954,Z1954⟩,⟨(R u117 Z2855 117),Z7155,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4698,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z5561,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2082 u100 100),Z6728,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7314,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z620,(R Z4846 u100 100),Z620,Z620⟩,⟨Z1553,(R Z5685 u100 100),Z1553,Z1553⟩,⟨(R Z2347 u125 125),Z6851,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,(R Z7469 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4055,(R (R Z7757 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z5040,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),Z5978,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2623,(R Z6996 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z305 7),(R Z4485 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R (R Z5362 u90 90) u100 100),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6430,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7195 u80 80),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z460,Z4743,Z460,Z460⟩,⟨(R u57 Z1245 57),(R Z5592 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6757,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3301 126),(R (R Z7360 u28 28) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z651 u69 69),Z4876,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1588,Z5712,Z1588,Z1588⟩,⟨Z2411,(R Z6881 u116 116),Z2411,Z2411⟩,⟨Z3546,Z7547,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4119,(R Z7810 u116 116),(R u65 Z68 65)⟩,⟨Z909,Z5239,Z909,Z909⟩,⟨Z1822,Z6090,Z1822,Z1822⟩,⟨Z2669,Z7045,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z328 71),Z4547,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5396 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R (R Z6562 u28 28) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z7241,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4791 u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u91 Z1378 91),Z5627,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u107 Z2226 107),(R Z6787 u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,(R Z7403 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4903,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1637,Z5765,Z1637,Z1637⟩,⟨(R u107 Z2439 107),(R Z6899 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3649,(R Z7610 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4266 u90 90) u100 100),Z163,Z163⟩,⟨(R u84 Z1001 84),Z5266,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1903 117),Z6202,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7115,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4643,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5519,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z6654,Z2052,Z2052⟩,⟨(R u57 Z3029 57),Z7273,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z548,Z4824,Z548,Z548⟩,⟨(R u84 Z1440 84),(R Z5657 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2310,Z6823,Z2310,Z2310⟩,⟨Z3390,(R Z7443 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4981,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5818,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2488,Z6925,Z2488,Z2488⟩,⟨Z3765,(R Z7649 u28 28),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u100 100),(R (R Z7739 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5015,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,Z5856,Z1736,Z1736⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6970,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z289,Z4439,Z289,Z289⟩,⟨(R u117 Z1053 117),(R Z5342 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1961,(R Z6362 u28 28),Z1961,Z1961⟩,⟨(R u117 Z2862 117),(R Z7165 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4703,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),Z5569,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2093 57),Z6735,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3246,Z7332,Z3246,Z3246⟩⟩,⟨⟨Z626,Z4851,Z626,Z626⟩,⟨Z1562,(R Z5690 u100 100),Z1562,Z1562⟩,⟨(R u126 Z2384 126),Z6858,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3491,(R Z7478 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4075 u100 100),(R Z7762 u28 28),(R u1 Z40 1)⟩,⟨Z871,Z5049,Z871,Z871⟩,⟨Z1768,Z5998,Z1768,Z1768⟩,⟨(R Z2636 u179 179),Z7004,(R Z2636 u179 179),(R Z2636 u179 179)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4495 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5374 u90 90),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),(R Z6494 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2912,(R Z7201 u80 80),Z2912,Z2912⟩⟩,⟨⟨Z467,Z4748,Z467,Z467⟩,⟨(R u121 Z1279 121),(R Z5597 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2166 108),Z6767,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3305 126),Z7370,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z657,Z4882,Z657,Z657⟩,⟨(R u91 Z1592 91),Z5730,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2426 u43 43),(R Z6886 u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3606,(R Z7578 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z87,(R Z4205 u100 100),(R Z7825 u116 116),Z87⟩,⟨(R Z940 u20 20),(R Z5250 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1830,Z6114,Z1830,Z1830⟩,⟨Z2677,Z7060,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z332 71),Z4567,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5401 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,Z6582,Z2033,Z2033⟩,⟨(R u121 Z2951 121),(R Z7248 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4796 u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5632,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6798,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3357,(R Z7416 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4940 u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5769,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u107 Z2446 107),Z6908,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3665,Z7617,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4305 u90 90),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1008 84),Z5285,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u117 Z1914 117),(R Z6226 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7128 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4651,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,(R Z5525 u100 100),Z1184,Z1184⟩,⟨Z2058,(R Z6710 u116 116),Z2058,Z2058⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7290 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4830,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5662 u100 100),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6833,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3422,(R (R Z7447 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z754 u80 80),Z4988,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1703 65),Z5825,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6931,Z2507,Z2507⟩,⟨Z3825,(R Z7671 u116 116),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3895,(R Z7694 u28 28),(R u1 Z4 1)⟩,⟨Z773,(R Z4995 u100 100),Z773,Z773⟩,⟨Z1715,Z5831,Z1715,Z1715⟩,⟨(R u121 Z2535 121),(R Z6938 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4374 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5296,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,(R Z6294 u80 80),Z1931,Z1931⟩,⟨Z2843,(R Z7134 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z389 1),Z4667,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R Z5531 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2072,Z6718,Z2072,Z2072⟩,⟨(R u126 Z3200 126),(R Z7299 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z586,Z4837,Z586,Z586⟩,⟨Z1487,(R Z5669 u100 100),Z1487,Z1487⟩,⟨Z2334,(R Z6842 u28 28),Z2334,Z2334⟩,⟨Z3430,(R Z7455 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4026,(R Z7748 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z5029,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z5868,Z1755,Z1755⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6982 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z294 u69 69),Z4459,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u117 Z1064 117),(R (R Z5353 u90 90) u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1973 u118 118),Z6390,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2868,Z7177,Z2868,Z2868⟩⟩,⟨⟨Z446,Z4727,Z446,Z446⟩,⟨(R u84 Z1226 84),Z5580,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6743,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7343 u28 28),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z635,Z4860,Z635,Z635⟩,⟨(R u91 Z1580 91),(R Z5697 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2393 126),Z6864,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,(R Z7502 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4095,(R Z7789 u116 116),(R u1 Z45 1)⟩,⟨(R Z888 u20 20),(R Z5201 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1791 u43 43),Z6026,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7020 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4510 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),(R Z5380 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2010 71),(R Z6526 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2926 u116 116) u118 118),Z7220,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z481,Z4773,Z481,Z481⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5611,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2187,(R Z6780 u80 80),Z2187,Z2187⟩,⟨Z3319,Z7383,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4888,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1603,Z5744,Z1603,Z1603⟩,⟨Z2431,(R Z6891 u28 28),Z2431,Z2431⟩,⟨Z3632,(R Z7590 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4235,(R Z7846 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5256 u100 100),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1871,Z6150,Z1871,Z1871⟩,⟨(R Z2690 u20 20),(R Z7075 u80 80),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4587,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5409 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z6618,Z2042,Z2042⟩,⟨(R u121 Z2963 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4815,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5641,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6809,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3376,(R Z7429 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R Z4949 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5776,Z1659,Z1659⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z6918,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3696,(R Z7632 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3955,(R Z7710 u116 116),(R u1 Z12 1)⟩,⟨Z777,(R Z5000 u100 100),Z777,Z777⟩,⟨Z1723,Z5841,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6943 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z269,Z4403,Z269,Z269⟩,⟨Z1023,Z5310,Z1023,Z1023⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6318 u80 80),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u117 Z2852 117),(R Z7150 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4685,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,Z5548,Z1210,Z1210⟩,⟨(R Z2079 u100 100),Z6724,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3211,(R (R Z7305 u80 80) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z593 u80 80),(R Z4842 u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5681 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),(R Z6847 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3446,(R Z7461 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4042,(R Z7753 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z5036,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),Z5962,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,(R Z6993 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R Z298 u69 69),(R Z4474 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1077,(R (R Z5358 u90 90) u100 100),Z1077,Z1077⟩,⟨Z1977,(R Z6410 u28 28),Z1977,Z1977⟩,⟨Z2885,(R (R Z7192 u28 28) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z456,Z4738,Z456,Z456⟩,⟨Z1235,(R Z5588 u100 100),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3292 126),(R Z7355 u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z647 u69 69),Z4865,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u91 Z1584 91),(R Z5705 u100 100),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2403,Z6869,Z2403,Z2403⟩,⟨Z3521,(R Z7524 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R Z7801 u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z5233,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1814 u100 100),Z6070,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2665 u123 123),(R Z7036 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z321 71),Z4527,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5392 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),(R Z6546 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z7227,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4787 u90 90) u100 100),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u91 Z1372 91),Z5616,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6784 u80 80),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3325,Z7391,Z3325,Z3325⟩⟩,⟨⟨Z696,Z4895,Z696,Z696⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5752,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2435,Z6895,Z2435,Z2435⟩,⟨Z3644,(R (R Z7595 u28 28) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4251,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),Z5262,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z6182,Z1899,Z1899⟩,⟨(R u117 Z2758 117),Z7100,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4630,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5509 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z6642,Z2047,Z2047⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7265,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4820,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 Z1430 91),(R Z5653 u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2287 108),Z6813,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3385,(R Z7437 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),Z4971,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,(R Z6922 u28 28),Z2482,Z2482⟩,⟨Z3754,(R Z7645 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3995,(R Z7733 u28 28),(R u1 Z16 1)⟩,⟨Z782,Z5009,Z782,Z782⟩,⟨Z1732,Z5851,Z1732,Z1732⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6957 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z286,Z4419,Z286,Z286⟩,⟨(R Z1046 u53 53),(R Z5333 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1955,(R (R Z6342 u80 80) u116 116),Z1955,Z1955⟩,⟨Z2856,(R Z7156 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z422 65),Z4699,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,Z5563,Z1217,Z1217⟩,⟨Z2083,(R Z6729 u116 116),Z2083,Z2083⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7320,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z621,(R Z4847 u100 100),Z621,Z621⟩,⟨Z1555,(R Z5686 u100 100),Z1555,Z1555⟩,⟨(R u126 Z2377 126),(R Z6854 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R (R Z7472 u80 80) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4059 u90 90),(R Z7758 u28 28),(R u1 Z37 1)⟩,⟨Z859,Z5041,Z859,Z859⟩,⟨Z1763,Z5986,Z1763,Z1763⟩,⟨Z2632,(R Z6998 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),(R Z4490 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5366 u90 90),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),(R Z6442 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7196 u80 80),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z461,Z4744,Z461,Z461⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5593 u100 100),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6759,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3302 126),Z7364,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z652,Z4877,Z652,Z652⟩,⟨Z1589,Z5714,Z1589,Z1589⟩,⟨Z2415,(R Z6883 u116 116),Z2415,Z2415⟩,⟨Z3547,(R Z7550 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4191 u90 90),(R Z7815 u116 116),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),Z5245,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1824,(R Z6094 u116 116),Z1824,Z1824⟩,⟨Z2671,Z7046,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z329 71),Z4551,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5397 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z6566 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z7242,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4792 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1379 91),Z5629,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u107 Z2230 107),(R Z6788 u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3352,(R Z7404 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z703 u94 94),Z4929,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1639,Z5766,Z1639,Z1639⟩,⟨(R u107 Z2440 107),Z6900,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3651,Z7613,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4275 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),Z5267,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1905 117),Z6206,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7118 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4645,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5521 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R Z6666 u116 116),Z2053,Z2053⟩,⟨(R (R Z3043 u27 27) u43 43),Z7275,(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩⟩,⟨⟨Z551,Z4825,Z551,Z551⟩,⟨Z1447,(R Z5658 u100 100),Z1447,Z1447⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6829 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3412,(R (R Z7444 u28 28) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),Z4983,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5820,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2491 108),Z6927,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3799,(R (R Z7650 u28 28) u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R Z7741 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1738,Z5860,Z1738,Z1738⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6972 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z290,Z4443,Z290,Z290⟩,⟨Z1054,(R Z5344 u90 90),Z1054,Z1054⟩,⟨Z1963,Z6366,Z1963,Z1963⟩,⟨(R u117 Z2863 117),(R Z7170 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4707,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,Z5570,Z1222,Z1222⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3247,(R Z7333 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z628,Z4852,Z628,Z628⟩,⟨Z1563,(R Z5691 u100 100),Z1563,Z1563⟩,⟨(R u126 Z2386 126),Z6860,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R (R Z7481 u80 80) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4079,(R (R Z7766 u28 28) u116 116),(R u1 Z41 1)⟩,⟨Z873,Z5054,Z873,Z873⟩,⟨(R Z1787 u43 43),Z6002,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2638 u179 179),Z7009,(R Z2638 u179 179),(R Z2638 u179 179)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4502 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,(R Z5375 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6502,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2913,(R Z7205 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z470,Z4749,Z470,Z470⟩,⟨(R u121 Z1280 121),Z5600,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z6769 u28 28),Z2171,Z2171⟩,⟨(R u126 Z3306 126),(R Z7375 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z663,Z4883,Z663,Z663⟩,⟨Z1594,Z5736,Z1594,Z1594⟩,⟨(R Z2427 u43 43),Z6887,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3609,Z7581,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z88,Z4210,(R Z7830 u116 116),Z88⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5251 u100 100),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1831,Z6126,Z1831,Z1831⟩,⟨Z2678,Z7061,Z2678,Z2678⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4570,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1145 7),(R Z5402 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R Z6594 u116 116),Z2035,Z2035⟩,⟨(R u121 Z2952 121),(R Z7249 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4797 u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5633,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6799,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3359,(R (R Z7421 u80 80) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R Z4944 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1654 u94 94),Z5771,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2451,Z6910,Z2451,Z2451⟩,⟨Z3689,(R Z7625 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4306 u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1010 84),Z5286,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1919 u69 69),Z6230,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2825,(R Z7129 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),Z4654,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1191,(R Z5526 u100 100),Z1191,Z1191⟩,⟨Z2059,Z6713,Z2059,Z2059⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7292 u116 116),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u108 Z576 108),Z4832,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5664 u100 100),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2323,(R Z6837 u116 116),Z2323,Z2323⟩,⟨Z3424,(R (R Z7448 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z762,Z4989,Z762,Z762⟩,⟨(R u65 Z1704 65),Z5826,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z6934 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3850,(R Z7689 u28 28),Z3850,Z3850⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3931,(R (R Z7695 u28 28) u116 116),(R u1 Z5 1)⟩,⟨Z774,(R Z4996 u100 100),Z774,Z774⟩,⟨Z1717,Z5835,Z1717,Z1717⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6939 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z247,Z4379,Z247,Z247⟩,⟨(R (R u84 Z1020 84) u116 116),Z5297,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1937,(R Z6298 u80 80),Z1937,Z1937⟩,⟨(R Z2848 u53 53),(R (R Z7135 u28 28) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4671,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z5540,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2076,Z6720,Z2076,Z2076⟩,⟨(R u126 Z3202 126),(R Z7300 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4838 u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1490,(R Z5670 u100 100),Z1490,Z1490⟩,⟨Z2336,(R Z6843 u28 28),Z2336,Z2336⟩,⟨Z3441,(R Z7456 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4030,(R Z7749 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z5031,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z5872,Z1756,Z1756⟩,⟨(R (R Z2608 u116 116) u118 118),Z6985,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z295 u69 69),Z4463,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u117 Z1067 117),(R (R Z5355 u90 90) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u118 118),(R Z6394 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2876,(R Z7178 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z450,Z4731,Z450,Z450⟩,⟨(R u84 Z1227 84),Z5584,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6745,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3261 u125 125),Z7347,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z641,Z4861,Z641,Z641⟩,⟨Z1581,(R Z5699 u100 100),Z1581,Z1581⟩,⟨(R u126 Z2394 126),Z6866,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R Z7510 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4098,Z7797,(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R Z5206 u90 90),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u107 Z1802 107),Z6030,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7021,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z317 7),Z4514,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5381 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),(R Z6534 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7222,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z484,Z4776,Z484,Z484⟩,⟨(R u91 Z1368 91),Z5612,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6781 u80 80),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3321,(R Z7386 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z683,Z4889,Z683,Z683⟩,⟨Z1606,Z5745,Z1606,Z1606⟩,⟨(R u107 Z2432 107),Z6892,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3633,(R Z7591 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4245,(R Z7852 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R Z5257 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,(R Z6162 u116 116),Z1893,Z1893⟩,⟨(R Z2691 u20 20),(R Z7077 u80 80),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z338 7),Z4622,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5410 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,(R Z6622 u116 116),Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7256 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4816,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u91 Z1426 91),Z5645,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2280 108),Z6810,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3380,(R Z7431 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),(R Z4950 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z5777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6919,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3750,(R Z7633 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3963,Z7712,(R u1 Z13 1)⟩,⟨Z778,(R Z5001 u100 100),Z778,Z778⟩,⟨Z1724,Z5842,Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R (R Z6944 u80 80) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z4411,Z270,Z270⟩,⟨Z1024,Z5312,Z1024,Z1024⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6322 u80 80),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u117 Z2853 117),Z7152,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4686,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,Z5549,Z1212,Z1212⟩,⟨Z2080,Z6725,Z2080,Z2080⟩,⟨Z3231,(R Z7310 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z4843 u100 100),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5682 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z6848,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,(R Z7463 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R Z7754 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z853 65),Z5037,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),(R Z5970 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2619,(R Z6994 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z302 7),(R Z4475 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R (R Z5360 u90 90) u100 100),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6422,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R Z7193 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z457,(R Z4739 u100 100),Z457,Z457⟩,⟨(R u57 Z1242 57),(R Z5590 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z6754 u28 28),Z2136,Z2136⟩,⟨(R u126 Z3293 126),(R Z7356 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z649 u69 69),Z4866,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u91 Z1585 91),(R Z5706 u100 100),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2404,(R Z6872 u116 116),Z2404,Z2404⟩,⟨Z3522,(R Z7526 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4111,Z7802,(R u65 Z66 65)⟩,⟨(R u84 Z903 84),(R Z5235 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,Z6074,Z1819,Z1819⟩,⟨Z2667,Z7040,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),Z4530,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5394 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z6550 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R Z7238 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4788 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1373 91),Z5625,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6785 u80 80),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3326,Z7396,Z3326,Z3326⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4896,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5762,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2437,Z6896,Z2437,Z2437⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,(R Z4259 u90 90),Z141,Z141⟩,⟨(R u84 Z998 84),Z5263,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1900 117),Z6190,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),(R Z7105 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4631,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5511,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,(R Z6646 u116 116),Z2048,Z2048⟩,⟨(R u57 Z3019 57),Z7267,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z546,Z4821,Z546,Z546⟩,⟨(R u84 Z1437 84),(R Z5655 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6816 u116 116),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3386,(R Z7439 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z4977,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5788,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2485 108),Z6923,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3756,(R Z7646 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3998,(R Z7734 u28 28),(R u1 Z17 1)⟩,⟨Z783,Z5010,Z783,Z783⟩,⟨Z1734,Z5854,Z1734,Z1734⟩,⟨Z2560,(R Z6961 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z287,Z4427,Z287,Z287⟩,⟨(R Z1049 u53 53),(R Z5338 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,(R Z6346 u80 80),Z1957,Z1957⟩,⟨Z2859,Z7158,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),Z4701,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),Z5564,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),Z6732,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7322 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z624,(R Z4848 u100 100),Z624,Z624⟩,⟨Z1556,(R Z5687 u100 100),Z1556,Z1556⟩,⟨(R u126 Z2380 126),Z6856,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,(R Z7474 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4067,(R Z7760 u28 28),(R u1 Z38 1)⟩,⟨Z864,Z5045,Z864,Z864⟩,⟨(R Z1764 u100 100),(R Z5990 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2634 u179 179),(R (R Z6999 u28 28) u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4491 u100 100),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5370 u90 90),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),Z6446,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7197 u80 80),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z462,Z4745,Z462,Z462⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5595 u100 100),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6762 u116 116),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3303 126),Z7365,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z653,Z4880,Z653,Z653⟩,⟨(R u91 Z1590 91),Z5715,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2423 u43 43),Z6884,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3548,Z7567,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4199,(R Z7817 u116 116),(R u65 Z70 65)⟩,⟨Z917,(R Z5247 u100 100),Z917,Z917⟩,⟨Z1825,Z6102,Z1825,Z1825⟩,⟨Z2672,(R Z7051 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z330 71),Z4559,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5398 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6570,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7243,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4793 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u91 Z1381 91),Z5630,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u107 Z2233 107),(R (R Z6791 u80 80) u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3353,(R (R Z7409 u80 80) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4935,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1641,Z5767,Z1641,Z1641⟩,⟨Z2443,(R Z6902 u80 80),Z2443,Z2443⟩,⟨Z3661,Z7615,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4283 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1004 84),Z5270,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1909 117),Z6214,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7121,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4647,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5522 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,(R Z6682 u116 116),Z2054,Z2054⟩,⟨Z3071,(R Z7276 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z557,(R Z4826 u100 100),Z557,Z557⟩,⟨Z1461,(R Z5660 u100 100),Z1461,Z1461⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6831,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3413,(R (R Z7445 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),Z4985,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5821,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2497 108),Z6929,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3823,(R Z7651 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4019,(R Z7742 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5018,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z5861,Z1743,Z1743⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6975,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z291,Z4447,Z291,Z291⟩,⟨(R u117 Z1056 117),(R Z5345 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,Z6370,Z1965,Z1965⟩,⟨(R u117 Z2864 117),(R Z7172 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4721,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,Z5575,Z1223,Z1223⟩,⟨(R u121 Z2115 121),Z6740,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3257,Z7337,Z3257,Z3257⟩⟩,⟨⟨Z629,Z4853,Z629,Z629⟩,⟨(R Z1574 u27 27),(R Z5693 u100 100),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2388 126),(R Z6861 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z7482 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4083,(R (R Z7768 u28 28) u116 116),(R u1 Z42 1)⟩,⟨Z882,Z5056,Z882,Z882⟩,⟨Z1788,Z6006,Z1788,Z1788⟩,⟨Z2651,(R Z7014 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z312 7),(R Z4505 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,(R Z5376 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6506,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,Z7210,Z2914,Z2914⟩⟩,⟨⟨Z473,Z4750,Z473,Z473⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5606,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2173 108),Z6772,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3315,Z7377,Z3315,Z3315⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4884,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1595,Z5738,Z1595,Z1595⟩,⟨(R u107 Z2428 107),Z6888,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3610,Z7587,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4211,Z7831,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5252 u100 100),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1834,(R Z6130 u28 28),Z1834,Z1834⟩,⟨Z2680,Z7063,Z2680,Z2680⟩⟩,⟨⟨Z334,Z4571,Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5403 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2036,Z6602,Z2036,Z2036⟩,⟨(R u121 Z2953 121),(R Z7250 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4798 u90 90),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5635,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6800,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3372,(R Z7422 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R Z4945 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5772,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2454,(R Z6915 u116 116),Z2454,Z2454⟩,⟨Z3690,Z7626,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),Z5287,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,⟨Z2830,(R Z7130 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z370 71),Z4655,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1196,(R Z5527 u100 100),Z1196,Z1196⟩,⟨Z2064,Z6714,Z2064,Z2064⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7295 u80 80),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z580,Z4833,Z580,Z580⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5665 u100 100),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2325,(R Z6839 u28 28),Z2325,Z2325⟩,⟨Z3425,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z768,Z4990,Z768,Z768⟩,⟨Z1706,Z5827,Z1706,Z1706⟩,⟨(R u57 Z2515 57),(R Z6935 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3854,(R Z7690 u28 28),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3935,(R Z7696 u28 28),(R u1 Z6 1)⟩,⟨Z775,(R Z4997 u100 100),Z775,Z775⟩,⟨Z1718,Z5836,Z1718,Z1718⟩,⟨(R u121 Z2541 121),(R Z6940 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,Z4383,Z267,Z267⟩,⟨(R (R u84 Z1021 84) u116 116),Z5301,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6306 u80 80),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2849 u53 53),(R Z7136 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4674,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1207 u20 20),Z5543,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2077 u100 100),(R Z6721 u28 28),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 Z3205 126),(R Z7301 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4839 u100 100),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5671 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2339,(R Z6845 u28 28),Z2339,Z2339⟩,⟨Z3443,(R (R Z7459 u80 80) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4031,(R Z7751 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z5033,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z5954,Z1757,Z1757⟩,⟨(R Z2611 u118 118),Z6987,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z296 u69 69),Z4467,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1070 u69 69),(R (R Z5356 u90 90) u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1975 u118 118),Z6398,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2878,Z7179,Z2878,Z2878⟩⟩,⟨⟨Z452,(R Z4735 u90 90),Z452,Z452⟩,⟨Z1228,Z5586,Z1228,Z1228⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6746 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7348,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z644,Z4862,Z644,Z644⟩,⟨Z1582,(R Z5700 u100 100),Z1582,Z1582⟩,⟨Z2396,(R Z6867 u116 116),Z2396,Z2396⟩,⟨Z3517,(R Z7512 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,Z7798,(R u65 Z63 65)⟩,⟨(R u84 Z894 84),(R Z5223 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u107 Z1805 107),Z6058,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7029 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z319 71),Z4515,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5390 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),(R Z6538 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2928 u118 118),(R Z7225 u116 116),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R Z487 u90 90),Z4782,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u91 Z1369 91),Z5614,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6782 u80 80),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3322,Z7389,Z3322,Z3322⟩⟩,⟨⟨Z685,Z4891,Z685,Z685⟩,⟨Z1614,Z5750,Z1614,Z1614⟩,⟨(R u107 Z2433 107),Z6893,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3635,(R Z7592 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4246,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5258,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1894 u53 53),(R Z6174 u80 80),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2692 u20 20),(R (R Z7080 u80 80) u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z339 7),Z4623,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5415 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2045,Z6626,Z2045,Z2045⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7259,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4818,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5650,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u108 Z2281 108),Z6811,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3382,(R (R Z7432 u80 80) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R Z4951 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5780,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z6920,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3752,Z7636,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3974,(R Z7716 u116 116),(R u1 Z14 1)⟩,⟨Z779,Z5005,Z779,Z779⟩,⟨Z1726,Z5845,Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z6945 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z271,Z4413,Z271,Z271⟩,⟨Z1025,(R (R Z5328 u90 90) u100 100),Z1025,Z1025⟩,⟨Z1951,(R Z6330 u80 80),Z1951,Z1951⟩,⟨(R u117 Z2854 117),Z7153,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4687,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z5560,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2081 u100 100),Z6726,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7312,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z609,(R Z4844 u100 100),Z609,Z609⟩,⟨(R Z1499 u125 125),(R Z5684 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),Z6849,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3470,(R (R Z7466 u80 80) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z4047,(R Z7756 u28 28),Z35⟩,⟨(R u65 Z854 65),Z5039,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u100 100),Z5974,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2620,(R Z6995 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z304 7),(R Z4482 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R Z5361 u90 90) u100 100),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6426,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,(R Z7194 u80 80),Z2897,Z2897⟩⟩,⟨⟨Z459,Z4741,Z459,Z459⟩,⟨(R u57 Z1244 57),(R Z5591 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6756,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3294 126),(R Z7357 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z650 u69 69),Z4867,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u91 Z1586 91),(R Z5707 u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2409,(R Z6876 u116 116),Z2409,Z2409⟩,⟨Z3545,(R (R Z7529 u28 28) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R Z7806 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z5237,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1821,Z6082,Z1821,Z1821⟩,⟨Z2668,(R Z7043 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),Z4535,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5395 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z6558 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z7240,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4789 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1375 91),Z5626,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6786 u80 80),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3328,(R (R Z7401 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4901,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5763,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2438 107),Z6898,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3647,Z7605,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4263 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z5265,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,(R Z6194 u28 28),Z1902,Z1902⟩,⟨(R u117 Z2764 117),(R Z7108 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4639,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5513,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2049,Z6650,Z2049,Z2049⟩,⟨(R u57 Z3020 57),(R Z7270 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z547,Z4823,Z547,Z547⟩,⟨(R u84 Z1438 84),(R Z5656 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2295,Z6822,Z2295,Z2295⟩,⟨Z3388,(R (R Z7442 u80 80) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R Z4979 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5817,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2486 108),Z6924,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3757,(R Z7647 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3999,(R Z7735 u28 28),(R u1 Z18 1)⟩,⟨Z811,Z5013,Z811,Z811⟩,⟨Z1735,Z5855,Z1735,Z1735⟩,⟨Z2576,Z6964,Z2576,Z2576⟩⟩,⟨⟨Z288,Z4431,Z288,Z288⟩,⟨Z1051,(R (R Z5340 u90 90) u100 100),Z1051,Z1051⟩,⟨Z1959,Z6350,Z1959,Z1959⟩,⟨Z2860,(R Z7161 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z427 65),Z4702,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5566,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2091 57),(R Z6733 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3245,Z7326,Z3245,Z3245⟩⟩,⟨⟨Z625,Z4849,Z625,Z625⟩,⟨Z1557,(R Z5688 u100 100),Z1557,Z1557⟩,⟨(R u126 Z2382 126),Z6857,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,(R (R Z7477 u80 80) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R (R Z7761 u28 28) u116 116),(R u1 Z39 1)⟩,⟨Z869,Z5048,Z869,Z869⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R Z2635 u179 179),(R Z7000 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4494 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5371 u90 90),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),(R Z6486 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7200 u80 80) u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z466,Z4746,Z466,Z466⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5596 u100 100),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u108 Z2164 108),(R Z6764 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3304 126),Z7369,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z654,Z4881,Z654,Z654⟩,⟨(R u91 Z1591 91),Z5725,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2425,Z6885,Z2425,Z2425⟩,⟨Z3550,(R Z7568 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4203,(R Z7821 u116 116),(R u65 Z71 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5248 u100 100),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1828,(R Z6110 u80 80),Z1828,Z1828⟩,⟨Z2674,(R Z7058 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z331 71),Z4566,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5400 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2032,Z6574,Z2032,Z2032⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7247,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4794 u90 90),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u91 Z1384 91),Z5631,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6796 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3355,(R (R Z7413 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z705,(R Z4939 u90 90),Z705,Z705⟩,⟨Z1650,Z5768,Z1650,Z1650⟩,⟨(R u107 Z2444 107),(R Z6907 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3663,(R Z7616 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4295 u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1007 84),Z5275,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1911 117),Z6222,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7126 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4650,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5524 u100 100),Z1182,Z1182⟩,⟨Z2055,(R Z6702 u116 116),Z2055,Z2055⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z7285 u116 116),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4828,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5661 u100 100),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6832,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3415,(R (R Z7446 u28 28) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),Z4986,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5822,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u80 80),(R Z6930 u116 116),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3824,Z7668,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R Z7743 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z5019,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1744,Z5862,Z1744,Z1744⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6979,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z292,Z4450,Z292,Z292⟩,⟨(R u117 Z1058 117),(R Z5350 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,Z6374,Z1968,Z1968⟩,⟨(R u117 Z2865 117),(R Z7173 u80 80),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z436,Z4722,Z436,Z436⟩,⟨Z1224,Z5578,Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z6741,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3258 u123 123) u125 125),Z7338,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z631,Z4856,Z631,Z631⟩,⟨(R Z1578 u27 27),(R Z5695 u100 100),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u126 Z2390 126),Z6862,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R (R Z7488 u80 80) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,Z7771,(R u1 Z43 1)⟩,⟨Z884,(R (R Z5196 u90 90) u100 100),Z884,Z884⟩,⟨(R Z1789 u43 43),Z6010,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2655,Z7016,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z314 7),(R Z4506 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R Z5377 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6514,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2924,Z7216,Z2924,Z2924⟩⟩,⟨⟨Z477,(R Z4768 u90 90),Z477,Z477⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5609,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2175 108),Z6773,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3317,Z7378,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4886,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1597 91),Z5740,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,Z6889,Z2429,Z2429⟩,⟨Z3611,(R Z7588 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4223,(R Z7832 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5253 u100 100),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1837,Z6134,Z1837,Z1837⟩,⟨Z2683,(R (R Z7072 u28 28) u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z335 7),Z4581,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5405 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z6606,Z2038,Z2038⟩,⟨(R u121 Z2961 121),(R Z7251 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4813,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5636,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6804 u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3373,(R (R Z7424 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R Z4946 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5773,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2463,Z6916,Z2463,Z2463⟩,⟨Z3691,(R Z7630 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4311 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),Z5289,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,Z6266,Z1925,Z1925⟩,⟨Z2832,(R Z7131 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R Z386 u80 80),Z4663,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1197,(R Z5529 u100 100),Z1197,Z1197⟩,⟨Z2070,Z6715,Z2070,Z2070⟩,⟨(R u108 Z3116 108),(R (R Z7297 u28 28) u80 80),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z581 108),Z4835,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1484,(R Z5666 u100 100),Z1484,Z1484⟩,⟨Z2330,(R Z6840 u28 28),Z2330,Z2330⟩,⟨Z3427,(R (R Z7452 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z770,(R Z4992 u100 100),Z770,Z770⟩,⟨Z1712,Z5829,Z1712,Z1712⟩,⟨(R u57 Z2516 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3866,(R Z7691 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40471 ok40471)
