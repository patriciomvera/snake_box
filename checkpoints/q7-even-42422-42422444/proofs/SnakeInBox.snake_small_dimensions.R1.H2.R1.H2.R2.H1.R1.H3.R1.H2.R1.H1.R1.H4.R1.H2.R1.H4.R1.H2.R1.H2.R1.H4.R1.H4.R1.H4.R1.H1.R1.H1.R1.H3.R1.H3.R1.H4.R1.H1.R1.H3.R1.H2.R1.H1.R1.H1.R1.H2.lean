import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31590 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060728922) (lf 155653) (lf 155653)) (node (lf 161631833481250) (lf 900814490588217388) (lf 161631833481250) (lf 161631833481250)) (node (lf 7449731143) (lf 8412724209487914467392) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 1130534361507938372) (lf 17248821441) (lf 17248821441))) (node (node (lf 42334217805837) (lf 8486367048604578218008) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446929) (lf 8855301945472603127860) (lf 62126769446929) (lf 62126769446929)) (node (lf 2039961) (lf 123151745499212) (lf 2039961) (lf 2039961)) (node (lf 3260715) (lf 107761535320076) (lf 3260715) (lf 3260715))) (node (node (lf 99516339658901) (lf 810733700873879580) (lf 99516339658901) (lf 99516339658901)) (node (lf 1414164371814629402) (lf 8486403093894271664182) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 131948912394330) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 8191264180520473935898) (lf 3457381) (lf 3457381))) (node (node (lf 10537312397) (lf 1026906483659063324) (lf 10537312397) (lf 10537312397)) (node (lf 56629748359235) (lf 6040420410) (lf 56629748359235) (lf 56629748359235)) (node (lf 7584210993) (lf 1130494776001740822) (lf 7584210993) (lf 7584210993)) (lf 963869285364187188))) (node (node (node (lf 1335435) (lf 6641530511643681980440) (lf 1335435) (lf 1335435)) (node (lf 96768164659336) (lf 1008900880974168108) (lf 96768164659336) (lf 96768164659336)) (node (lf 7584096329) (lf 1008916274136842312) (lf 7584096329) (lf 7584096329)) (node (lf 3383707) (lf 82472499068936) (lf 3383707) (lf 3383707))) (node (node (lf 1695889) (lf 1035911484024651800) (lf 1695889) (lf 1695889)) (node (lf 8855301943827497320592) (lf 1080962874132234292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1567305452923486236) (lf 126450951569484) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3506487) (lf 8191120062033862934548) (lf 3506487) (lf 3506487))) (node (node (lf 10256777044239291965458) (lf 900805692213379100) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 69823216705567) (lf 8412679167994082541622) (lf 69823216705567) (lf 69823216705567)) (node (lf 15503777959) (lf 125352782151780) (lf 15503777959) (lf 15503777959)) (node (lf 3408241) (lf 7453277330577507614758) (lf 3408241) (lf 3408241))) (node (node (lf 123155772539024) (lf 1080949679992946716) (lf 123155772539024) (lf 123155772539024)) (node (lf 8486466154191170060422) (lf 7114276922) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023603) (lf 1130511268944838682) (lf 2023603) (lf 2023603)) (lf 1080963975187660854))) (node (node (node (lf 4630814725) (lf 774702705905336344) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 9150666019036560490540) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728709) (lf 1026930672914874440) (lf 1728709) (lf 1728709)) (node (lf 3260687) (lf 104462731952136) (lf 3260687) (lf 3260687))) (node (node (lf 11879456909) (lf 8412724187497681911832) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856932) (lf 1008905281033994292) (lf 169328347856932) (lf 169328347856932)) (node (lf 123160269340878) (lf 117656200626262) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178821) (lf 6493992586751244533782) (lf 3178821) (lf 3178821))) (node (node (lf 10268893333) (lf 8412580074508629049372) (lf 10268893333) (lf 10268893333)) (node (lf 141300197744817) (lf 8486529194683838267446) (lf 141300197744817) (lf 141300197744817)) (node (lf 2040049) (lf 1130500272620437512) (lf 2040049) (lf 2040049)) (node (lf 3416479) (lf 111062083518506) (lf 3416479) (lf 3416479))) (node (node (lf 15235080355) (lf 7379517379178834346028) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 8456585274) (lf 13490495625) (lf 13490495625)) (node (lf 7986798679) (lf 16845684774) (lf 7986798679) (lf 7986798679)) (lf 963880280480464968))) (node (node (node (lf 1122313) (lf 819738702179123224) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 963869282075623476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967038103) (lf 9150620998433449492552) (lf 14967038103) (lf 14967038103)) (node (lf 3244315) (lf 7231799293808627335180) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 7379472334386467536924) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 100064014319670) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789603) (lf 1080981566769725526) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 7453376400973216923670) (lf 3211601) (lf 3211601))) (node (node (lf 50031738707987) (lf 85767947386908) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235342531) (lf 1026926274868150330) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929871) (lf 1130512367516958732) (lf 62129856929871) (lf 62129856929871)) (node (lf 900805696441352220) (lf 130854635290686) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 99517413499043) (lf 94566456180780) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167996997) (lf 1026926274868248640) (lf 5167996997) (lf 5167996997)) (node (lf 2056429) (lf 1130507971886301232) (lf 2056429) (lf 2056429)) (lf 131950724382796)))) (node (node (node (node (lf 548883) (lf 1117015861950873696) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 1008900880974053420) (lf 12282290339) (lf 12282290339)) (node (lf 16040714443) (lf 8486529200181396406336) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 1130525565817438282) (lf 3195139) (lf 3195139))) (node (node (lf 9887797121271134789636) (lf 900803493458673688) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11216124835161333661712) (lf 900818887560986676) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6376087627) (lf 131948912263244) (lf 6376087627) (lf 6376087627)) (node (lf 3211569) (lf 130851279847436) (lf 3211569) (lf 3211569))) (node (node (lf 12147957909) (lf 810733703289798684) (lf 12147957909) (lf 12147957909)) (node (lf 12953559197) (lf 900819989488533558) (lf 12953559197) (lf 12953559197)) (node (lf 65428391780391) (lf 131949851967578) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408231) (lf 104464611000356) (lf 3408231) (lf 3408231))) (node (node (lf 4228112411) (lf 1116978477548650524) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 7114162234) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175194289) (lf 1130507970141470742) (lf 16175194289) (lf 16175194289)) (lf 1026919680415924276))) (node (node (node (lf 1597603) (lf 8264843990133075312664) (lf 1597603) (lf 1597603)) (node (lf 1342104577746755618) (lf 8412724198492798189612) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 12396716463577138528272) (lf 1080973869248512072) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3260681) (lf 6272631650169745866760) (lf 3260681) (lf 3260681))) (node (node (lf 1695879) (lf 83571340050456) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 8412679166894570913844) (lf 3557187619) (lf 3557187619)) (node (lf 69825498701911) (lf 131948912394316) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473723) (lf 108861583835156) (lf 3473723) (lf 3473723))) (node (node (lf 819738705199775878) (lf 1008892084880883740) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105565935550638) (lf 963870384271835190) (lf 105565935550638) (lf 105565935550638)) (node (lf 9076870067985174806694) (lf 1117019159881777254) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 108862791794726) (lf 3359091) (lf 3359091))) (node (node (lf 1335331) (lf 6715425585324827770924) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 1026943867054456890) (lf 4899528773) (lf 4899528773)) (node (lf 1859795) (lf 1130534358689366042) (lf 1859795) (lf 1859795)) (lf 9328754746))) (node (node (node (lf 13221568645) (lf 810731499703140376) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 7084369478396991160372) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 1117002666804461640) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 122054918258696) (lf 3195157) (lf 3195157))) (node (node (lf 1204243) (lf 1026904285038542872) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1035926878798266420) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843423) (lf 9150593984532266614870) (lf 1843423) (lf 1843423)) (node (lf 3162439) (lf 6494019608349008805910) (lf 3162439) (lf 3162439))) (node (node (lf 1253527) (lf 864776898818342940) (lf 1253527) (lf 1253527)) (node (lf 1153027620231151792) (lf 1035927976967716918) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61030076604459) (lf 1130512367248523272) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441023) (lf 104465416306736) (lf 3441023) (lf 3441023))) (node (node (lf 29140078338083) (lf 8412535047308448284716) (lf 29140078338083) (lf 29140078338083)) (node (lf 50032947060803) (lf 7896107289032050409536) (lf 50032947060803) (lf 50032947060803)) (node (lf 16577781975) (lf 1130514568285077542) (lf 16577781975) (lf 16577781975)) (lf 1008916277022687304))) (node (node (node (lf 1188989885655097348) (lf 83567984459800) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16040468655) (lf 1035926877187293236) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 109959619362888) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195173) (lf 7453178237092054122508) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 8264916049926136627228) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 864791190053584950) (lf 135802505322663) (lf 135802505322663)) (node (lf 1876069) (lf 123152416637018) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 6272640667264605274138) (lf 3359063) (lf 3359063))) (node (node (lf 10404369013426501148690) (lf 85769021128732) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 55530236715075) (lf 105561572507706) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076833871) (lf 1130485979774369812) (lf 61030076833871) (lf 61030076833871)) (node (lf 963856091224653852) (lf 130855037943876) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 11611185285) (lf 864785692495446060) (lf 11611185285) (lf 11611185285)) (node (lf 630853) (lf 1116998268757835840) (lf 630853) (lf 630853)) (node (lf 1941693) (lf 1130534360165761072) (lf 1941693) (lf 1941693)) (lf 117656804606038)))) (node (node (node (node (lf 1138821) (lf 125353654730852) (lf 1138821) (lf 1138821)) (node (lf 11208532105) (lf 1116987273641558060) (lf 11208532105) (lf 11208532105)) (node (lf 1071978770998051014) (lf 1035933474525855808) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3260675) (lf 6272523563778688778248) (lf 3260675) (lf 3260675))) (node (node (lf 774698310208405636) (lf 900803495471939608) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849709) (lf 9150485879449511854132) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 1035951066443415628) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 8191264172823892541452) (lf 3375413) (lf 3375413))) (node (node (lf 12147925125) (lf 7896026204447548293148) (lf 12147925125) (lf 12147925125)) (node (lf 1564735) (lf 1026920777310109750) (lf 1564735) (lf 1564735)) (node (lf 13208400238163494748198) (lf 9150621011627589025888) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391851) (lf 7453367401470543560740) (lf 3391851) (lf 3391851))) (node (node (lf 6375858207) (lf 1008892085552283676) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504854519879) (lf 117653784674362) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 974899) (lf 1130525562327777302) (lf 974899) (lf 974899)) (lf 100064618446902))) (node (node (node (lf 1409359877) (lf 8855139800492854706200) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 8855464070661142249516) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 8265105225299742343240) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 7231871349203642138632) (lf 3195149) (lf 3195149))) (node (node (lf 1140957193) (lf 9150548914451132366872) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 1026919677798596660) (lf 12282405043) (lf 12282405043)) (node (lf 69825364418639) (lf 131949851967564) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277119) (lf 7453340371076686266388) (lf 3277119) (lf 3277119))) (node (node (lf 963870385950048390) (lf 1080949679992553500) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819284142) (lf 100062672404534) (lf 12819284142) (lf 12819284142)) (node (lf 16175128777) (lf 1117024657439916144) (lf 16175128777) (lf 16175128777)) (node (lf 3408249) (lf 7305793449980110340134) (lf 3408249) (lf 3408249))) (node (node (lf 2886000675) (lf 810742496027377708) (lf 2886000675) (lf 2886000675)) (node (lf 1477220814650114056) (lf 1035953265466703930) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2023543) (lf 16845668388) (lf 2023543) (lf 2023543)) (lf 125353654517818))) (node (node (node (lf 11074183301) (lf 8412526029114077249560) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 8264961099116549947444) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672278) (lf 1008916274808094792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211543) (lf 7453367386077380771848) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 8855473066865280729112) (lf 1812127763) (lf 1812127763)) (node (lf 99517749035156) (lf 100060658876470) (lf 99517749035156) (lf 99517749035156)) (node (lf 7181475939) (lf 8855464093750886432854) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 107762206408726) (lf 3293511) (lf 3293511))) (node (node (lf 10268876937) (lf 8265042150715703230492) (lf 10268876937) (lf 10268876937)) (node (lf 5570601027) (lf 100064014712886) (lf 5570601027) (lf 5570601027)) (node (lf 1630361895557480490) (lf 1130485979237498892) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 900803497418096664) (lf 122057602613296) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 55528894341157) (lf 864785690750566444) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500821782594) (lf 8486403099391829803072) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 2039929) (lf 16845717546) (lf 2039929) (lf 2039929)) (lf 1117002667811340360))) (node (node (node (lf 13490004101) (lf 1035911484024504344) (lf 13490004101) (lf 13490004101)) (node (lf 12819226791) (lf 7379562419573154644020) (lf 12819226791) (lf 12819226791)) (node (lf 2040023) (lf 117653784674380) (lf 2040023) (lf 2040023)) (node (lf 3211559) (lf 7453232280287582666764) (lf 3211559) (lf 3211559))) (node (node (lf 83417800140907063963435012) (lf 9150359765465805717532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974220161190) (lf 864791191127326774) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1603336999258325028) (lf 125351439925338) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162463) (lf 8781397861293667696666) (lf 3162463) (lf 3162463))) (node (node (lf 10403070090) (lf 963856088204754972) (lf 10403070090) (lf 10403070090)) (node (lf 11953832472922519257092) (lf 1008916274136809530) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13503584177088541540430) (lf 16845537300) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 1116978478823964700) (lf 122059347443786) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 15369281669) (lf 864785693569187884) (lf 15369281669) (lf 15369281669)) (node (lf 647243) (lf 963875880487796800) (lf 647243) (lf 647243)) (node (lf 1720444884563640382) (lf 16846143582) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 123154631229530)))) (node (node (node (node (lf 1204359) (lf 1117024658043895920) (lf 1204359) (lf 1204359)) (node (lf 11879620745) (lf 963864885371519020) (lf 11879620745) (lf 11879620745)) (node (lf 6510190665) (lf 1080969472141819968) (lf 6510190665) (lf 6510190665)) (node (lf 3449251) (lf 7453115184498247565320) (lf 3449251) (lf 3449251))) (node (node (lf 148439304486928) (lf 963853888912982040) (lf 148439304486928) (lf 148439304486928)) (node (lf 132504104607917) (lf 1008905279020564532) (lf 132504104607917) (lf 132504104607917)) (node (lf 745501) (lf 123153758814284) (lf 745501) (lf 745501)) (node (lf 3522869) (lf 90169885884436) (lf 3522869) (lf 3522869))) (node (node (lf 47832447000599) (lf 8486322014807327686684) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356211743) (lf 1116992771199696950) (lf 35738356211743) (lf 35738356211743)) (node (lf 16577847527) (lf 9150666047623862812768) (lf 16577847527) (lf 16577847527)) (node (lf 3285391) (lf 7453250308979743342630) (lf 3285391) (lf 3285391))) (node (node (lf 15101075613) (lf 8486529180390187106332) (lf 15101075613) (lf 15101075613)) (node (lf 127007486173379) (lf 1080981565829988410) (lf 127007486173379) (lf 127007486173379)) (node (lf 1666396739890462770) (lf 1130496975293464602) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008906381149601846))) (node (node (node (lf 2483134469) (lf 774702704831594520) (lf 2483134469) (lf 2483134469)) (node (lf 95668988559498) (lf 8855473077860397006892) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728707) (lf 8855401035659521736776) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 7453250292487068925960) (lf 3326221) (lf 3326221))) (node (node (lf 139273) (lf 83569997987864) (lf 139273) (lf 139273)) (node (lf 12282388627) (lf 98964502954036) (lf 12282388627) (lf 12282388627)) (node (lf 105785658223678075989245982) (lf 1035945568885227606) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408193) (lf 84672461881366) (lf 3408193) (lf 3408193))) (node (node (lf 153933305790484) (lf 864776895462899740) (lf 153933305790484) (lf 153933305790484)) (node (lf 21475369008) (lf 8486511180285328752694) (lf 21475369008) (lf 21475369008)) (node (lf 1974501) (lf 1130488177992351752) (lf 1974501) (lf 1974501)) (node (lf 3506553) (lf 8781650069469870669862) (lf 3506553) (lf 3506553))) (node (node (lf 12013838499) (lf 9150395803058917769260) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 126450951569466) (lf 13490512009) (lf 13490512009)) (node (lf 8121147447) (lf 1130525563267301412) (lf 8121147447) (lf 8121147447)) (lf 105562445021248))) (node (node (node (lf 1122439) (lf 819738698957897752) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 819754096684089396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134471) (lf 9150611991234194735176) (lf 14430134471) (lf 14430134471)) (node (lf 3326231) (lf 6051207673089068548108) (lf 3326231) (lf 3326231))) (node (node (lf 10403094675) (lf 9150666008041444212760) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1035927976698921014) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913024067) (lf 1035945570495938646) (lf 6913024067) (lf 6913024067)) (node (lf 3195211) (lf 130851950936086) (lf 3195211) (lf 3195211))) (node (node (lf 50029725442067) (lf 8855337961075482624028) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 900825483422728250) (lf 14161584323) (lf 14161584323)) (node (lf 131957302001836) (lf 1130496974353940492) (lf 131957302001836) (lf 131957302001836)) (node (lf 1116976279532273688) (lf 107764890763326) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 10773348923200854310916) (lf 94564040261676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13826089154) (lf 900825487046672448) (lf 13826089154) (lf 13826089154)) (node (lf 3080313) (lf 1130514568553513002) (lf 3080313) (lf 3080313)) (lf 123154631229516))) (node (node (node (lf 1400971) (lf 83571339903000) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8265006135112823734324) (lf 1450033) (lf 1450033)) (node (lf 2040033) (lf 117654858416204) (lf 2040033) (lf 2040033)) (node (lf 3326247) (lf 8191120057635816423436) (lf 3326247) (lf 3326247))) (node (node (lf 10268876947) (lf 7084360458003596869660) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 900819986133090358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125909316706469) (lf 126450951569498) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 111061009776666) (lf 3514795) (lf 3514795))) (node (node (lf 1946378253) (lf 963856089278496796) (lf 1946378253) (lf 1946378253)) (node (lf 15369543813) (lf 1080973869248479290) (lf 15369543813) (lf 15369543813)) (node (lf 131957436039342) (lf 1130525562193559572) (lf 131957436039342) (lf 131957436039342)) (node (lf 1116987274648551468) (lf 7453376422963449479230) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 125906229436549) (lf 7896107278036934131756) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302214727) (lf 1026926274868363328) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 1130514569895690302) (lf 17249018081) (lf 17249018081)) (lf 9060565082))))) (node (node (node (node (node (lf 286725) (lf 9329164378) (lf 286725) (lf 286725)) (node (lf 161635054706722) (lf 900814491930394668) (lf 161635054706722) (lf 161635054706722)) (node (lf 7449862223) (lf 1008911876761583680) (lf 7449862223) (lf 7449862223)) (node (lf 1157561459784024256) (lf 1130514570432561222) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 9887652997286160605188) (lf 864774698452910104) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1369129474381414416) (lf 864790092957876276) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16711753881) (lf 125351037190220) (lf 16711753881) (lf 16711753881)) (node (lf 3309867) (lf 108861046964236) (lf 3309867) (lf 3309867))) (node (node (lf 10537345173) (lf 8264952078723155656732) (lf 10537345173) (lf 10537345173)) (node (lf 1414162721943142426) (lf 900819988146356278) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808365639) (lf 136347495776346) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506533) (lf 91270471270436) (lf 3506533) (lf 3506533))) (node (node (lf 12684861581) (lf 1035913683048022044) (lf 12684861581) (lf 12684861581)) (node (lf 56630151028807) (lf 123151745384506) (lf 56630151028807) (lf 56630151028807)) (node (lf 202317723713584) (lf 1130496975025029142) (lf 202317723713584) (lf 202317723713584)) (lf 98965375369268))) (node (node (node (lf 1597579) (lf 7379400274593406222360) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 94565114265644) (lf 1400875) (lf 1400875)) (node (lf 6510157841) (lf 1026930672914759752) (lf 6510157841) (lf 6510157841)) (node (lf 3178761) (lf 7453160220494521352200) (lf 3178761) (lf 3178761))) (node (node (lf 1433739) (lf 83569997873176) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 98964502839348) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1080990361923141708) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 96766955749396) (lf 3522871) (lf 3522871))) (node (node (lf 100615582834835) (lf 85767007715356) (lf 100615582834835) (lf 100615582834835)) (node (lf 11732417495893935570974) (lf 8486466144289054965814) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 127008828350631) (lf 1080990361923174502) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441009) (lf 8781442903887011250214) (lf 3441009) (lf 3441009))) (node (node (lf 123158188490904) (lf 1116978477548781596) (lf 123158188490904) (lf 123158188490904)) (node (lf 8486466157489772093574) (lf 131948912263226) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056419) (lf 1130512368456482842) (lf 2056419) (lf 2056419)) (lf 1116992772206690358))) (node (node (node (lf 9463472261) (lf 8855211858086892765208) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 1080958477025542188) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728661) (lf 1035937872303833160) (lf 1728661) (lf 1728661)) (node (lf 3293455) (lf 107761266884616) (lf 3293455) (lf 3293455))) (node (node (lf 1187977) (lf 8855446045267516456984) (lf 1187977) (lf 1187977)) (node (lf 169328347856916) (lf 8486529193584326639668) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967029966) (lf 8412724221582542372950) (lf 14967029966) (lf 14967029966)) (node (lf 3195205) (lf 90170020102166) (lf 3195205) (lf 3195205))) (node (node (lf 84122774184073) (lf 8486367050803601473564) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248559295) (lf 1026920777712959542) (lf 17248559295) (lf 17248559295)) (node (lf 1974473) (lf 16845438984) (lf 1974473) (lf 1974473)) (node (lf 3359103) (lf 122057199960106) (lf 3359103) (lf 3359103))) (node (node (lf 12013887651) (lf 819749695282135084) (lf 12013887651) (lf 12013887651)) (node (lf 1646729) (lf 131949851967546) (lf 1646729) (lf 1646729)) (node (lf 7986798647) (lf 1130507971215212582) (lf 7986798647) (lf 7986798647)) (lf 109960223211592))) (node (node (node (lf 1188963496839159812) (lf 8855256894083166552088) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11879702699) (lf 98962086772788) (lf 11879702699) (lf 11879702699)) (node (lf 16577650887) (lf 1035937873914544200) (lf 16577650887) (lf 16577650887)) (node (lf 3277083) (lf 7453160222693544607756) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 774704902915325980) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 7379562420672666271798) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007363) (lf 1117010363788755030) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 8191246163922941165590) (lf 3244369) (lf 3244369))) (node (node (lf 10404224882845128286226) (lf 1008892084881031196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 15235375299) (lf 1035933474257109050) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574823) (lf 1130514566540247052) (lf 69826572574823) (lf 69826572574823)) (node (lf 900805696709787676) (lf 108864805060676) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 125905692565667) (lf 7379562415175108132908) (lf 125905692565667) (lf 125905692565667)) (node (lf 630859) (lf 1035933474257207360) (lf 630859) (lf 630859)) (node (lf 2056381) (lf 1130512369932877872) (lf 2056381) (lf 2056381)) (lf 136348502523980)))) (node (node (node (node (lf 548899) (lf 1117015862219309152) (lf 548899) (lf 548899)) (node (lf 12282355879) (lf 1026915279751970860) (lf 12282355879) (lf 12282355879)) (node (lf 14966972615) (lf 1026926275271098432) (lf 14966972615) (lf 14966972615)) (node (lf 3219847) (lf 1130534361910591562) (lf 3219847) (lf 3219847))) (node (node (lf 95118293049477) (lf 900803494398197784) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369155863667154960) (lf 8265042163909842763828) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 6376087579) (lf 136347495645260) (lf 6376087579) (lf 6376087579)) (node (lf 3244337) (lf 7453340366678639755276) (lf 3244337) (lf 3244337))) (node (node (lf 99516339626117) (lf 819740897981153308) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 963870381587398710) (lf 12685058221) (lf 12685058221)) (node (lf 61029808136231) (lf 136347898544218) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 111061680865316) (lf 3424615) (lf 3424615))) (node (node (lf 6375596059) (lf 85770363420700) (lf 6375596059) (lf 6375596059)) (node (lf 56630687948871) (lf 131948912148538) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177905) (lf 1130511268676403222) (lf 16175177905) (lf 16175177905)) (lf 1116991672695062580))) (node (node (node (lf 7158066364012550996100) (lf 8412417942723020161048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966025822242) (lf 8855446056262632734764) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 12396716473472877428752) (lf 1117002666804346952) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3293449) (lf 6493992579054663139336) (lf 3293449) (lf 3293449))) (node (node (lf 1695919) (lf 963853889181499416) (lf 1695919) (lf 1695919)) (node (lf 3557187603) (lf 8486466143189543338036) (lf 3557187603) (lf 3557187603)) (node (lf 69825498701855) (lf 136347495776332) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522875) (lf 111060607123476) (lf 3522875) (lf 3522875))) (node (node (lf 963853893275631750) (lf 1026906483658801180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12886466742) (lf 1008906378532306998) (lf 12886466742) (lf 12886466742)) (node (lf 16175128805) (lf 1117024657037197418) (lf 16175128805) (lf 16175128805)) (node (lf 3391859) (lf 111061815083046) (lf 3391859) (lf 3391859))) (node (node (lf 2617548835) (lf 810742494819418156) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 123152416636986) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 1130494776941264932) (lf 1859763) (lf 1859763)) (lf 9328869434))) (node (node (node (lf 10000375941) (lf 810731500911099928) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 7379517383576880857140) (lf 95119232770189) (lf 95119232770189)) (node (lf 65427317907527) (lf 109959619231816) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227925) (lf 130851011411976) (lf 3227925) (lf 3227925))) (node (node (lf 1543675923) (lf 8855464059666025971736) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 1116991671688314932) (lf 103915996881045) (lf 103915996881045)) (node (lf 2105569) (lf 1008923972731666518) (lf 2105569) (lf 2105569)) (node (lf 3211591) (lf 93468555034646) (lf 3211591) (lf 3211591))) (node (node (lf 10268893321) (lf 900805692481929244) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 8855473083357955145782) (lf 1597507) (lf 1597507)) (node (lf 58830516477995) (lf 1130514566271811592) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473791) (lf 107763951239216) (lf 3473791) (lf 3473791))) (node (node (lf 55528357404707) (lf 819749697295401004) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979623499) (lf 900825484630753344) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781943) (lf 1130525563401519142) (lf 16577781943) (lf 16577781943)) (lf 109960223342664))) (node (node (node (lf 1188989885655154697) (lf 963853888912834584) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11745452199) (lf 1080962874132086836) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 9150666034429723279432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227941) (lf 90169349013516) (lf 3227941) (lf 3227941))) (node (node (lf 15944596496403) (lf 8412490002516081475612) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802505322647) (lf 8265006136212335362102) (lf 135802505322647) (lf 135802505322647)) (node (lf 55531981545509) (lf 1080987063388209242) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490135) (lf 91269800181786) (lf 3490135) (lf 3490135))) (node (node (lf 85772310036618) (lf 1080949679992700956) (lf 85772310036618) (lf 85772310036618)) (node (lf 55530505150531) (lf 109956263641146) (lf 55530505150531) (lf 55530505150531)) (node (lf 69826438291535) (lf 1130494775867523092) (lf 69826438291535) (lf 69826438291535)) (node (lf 85771235835932) (lf 111063962566726) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 15369347237) (lf 8265006130714777223212) (lf 15369347237) (lf 15369347237)) (node (lf 5167947789) (lf 105561572606016) (lf 5167947789) (lf 5167947789)) (node (lf 140754267504828) (lf 16845881406) (lf 140754267504828) (lf 140754267504828)) (lf 1008923973335646294)))) (node (node (node (node (lf 1204357) (lf 126452897759334) (lf 1204357) (lf 1204357)) (node (lf 1368229) (lf 94566456328236) (lf 1368229) (lf 1368229)) (node (lf 7583948877) (lf 1035933475868033088) (lf 7583948877) (lf 7583948877)) (node (lf 3293443) (lf 6493884492663606050824) (lf 3293443) (lf 3293443))) (node (node (lf 774704907479523466) (lf 8855337958876459368472) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953460911) (lf 900818889976905780) (lf 12953460911) (lf 12953460911)) (node (lf 50033349713947) (lf 123152416637004) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391797) (lf 7453178241490100633620) (lf 3391797) (lf 3391797))) (node (node (lf 6641530511650192507012) (lf 819740900128636956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738356244535) (lf 1035927976699068470) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911075) (lf 1035951068054077536) (lf 16040911075) (lf 16040911075)) (node (lf 3441003) (lf 7453376408669798318116) (lf 3441003) (lf 3441003))) (node (node (lf 10537345169) (lf 8855446047466539712540) (lf 10537345169) (lf 10537345169)) (node (lf 12027736550504854511682) (lf 1008923970718318650) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 811091) (lf 1130534358420930582) (lf 811091) (lf 811091)) (lf 100064886882358))) (node (node (node (lf 2483101701) (lf 6641602569237720039448) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 9150611975841031946284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151171) (lf 8412679177889687191624) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 7305658325498614562824) (lf 3244301) (lf 3244301))) (node (node (lf 3288473613) (lf 963853891597418520) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 98963160776756) (lf 12148170915) (lf 12148170915)) (node (lf 69825364418591) (lf 136347898544204) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309887) (lf 7453376399873705295892) (lf 3309887) (lf 3309887))) (node (node (lf 1253401) (lf 1116978477548388380) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 1080963973643976758) (lf 1581121) (lf 1581121)) (node (lf 1974503) (lf 1130480481410842632) (lf 1974503) (lf 1974503)) (node (lf 3424633) (lf 8191237165519779430438) (lf 3424633) (lf 3424633))) (node (node (lf 3422871587) (lf 7896017206044386557996) (lf 3422871587) (lf 3422871587)) (node (lf 13490512069) (lf 125351439925306) (lf 13490512069) (lf 13490512069)) (node (lf 8523817079) (lf 1130507971080994852) (lf 8523817079) (lf 8523817079)) (lf 126452897726522))) (node (node (node (lf 13221666949) (lf 8486313005409049673752) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 8412535051706494795828) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104419007622332438) (lf 8855446071655795523656) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227927) (lf 7453376393276635529224) (lf 3227927) (lf 3227927))) (node (node (lf 3422773267) (lf 1035911485635477528) (lf 3422773267) (lf 3422773267)) (node (lf 846776247694688404) (lf 963870381587251254) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6778806339) (lf 1026938371241181270) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 108861718052886) (lf 3342663) (lf 3342663))) (node (node (lf 1253513) (lf 8412616103305648078876) (lf 1253513) (lf 1253513)) (node (lf 5033746499) (lf 9150666024534118629430) (lf 5033746499) (lf 5033746499)) (node (lf 16175177957) (lf 1130488178260787212) (lf 16175177957) (lf 16175177957)) (node (lf 963853892201398296) (lf 7305793455477668479024) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 55528357404677) (lf 900814488306401324) (lf 55528357404677) (lf 55528357404677)) (node (lf 12175328513094859710530) (lf 900825485704495168) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 25233924214) (lf 1130507971483648042) (lf 25233924214) (lf 25233924214)) (lf 109960223506504))) (node (node (node (lf 7379382255801213173892) (lf 83569997725720) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 864790089602433076) (lf 16040452263) (lf 16040452263)) (node (lf 1761433) (lf 1008923970718318668) (lf 1761433) (lf 1761433)) (node (lf 3227943) (lf 8781397853597086302220) (lf 3227943) (lf 3227943))) (node (node (lf 10182728842672787832836) (lf 774704906270769180) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974220161174) (lf 8855301946572114755638) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1603336999258325028) (lf 1080989262411497562) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211615) (lf 8191120065332397817882) (lf 3211615) (lf 3211615))) (node (node (lf 1286173) (lf 8265105201110486532124) (lf 1286173) (lf 1286173)) (node (lf 13490495683) (lf 1026930672914726970) (lf 13490495683) (lf 13490495683)) (node (lf 131957436235982) (lf 1130507970007253012) (lf 131957436235982) (lf 131957436235982)) (node (lf 900814492802809900) (lf 130856782774366) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 99517413499013) (lf 8855301941074556616748) (lf 99517413499013) (lf 99517413499013)) (node (lf 647239) (lf 8855401031261475225664) (lf 647239) (lf 647239)) (node (lf 1720444884563509310) (lf 16846274670) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 125353386082394)))) (node (node (node (node (lf 1335431) (lf 1117024658312331376) (lf 1335431) (lf 1335431)) (node (lf 1450149) (lf 8855401020266358947884) (lf 1450149) (lf 1450149)) (node (lf 7583932489) (lf 1116998269160849472) (lf 7583932489) (lf 7583932489)) (node (lf 3482023) (lf 81372987424776) (lf 3482023) (lf 3482023))) (node (node (lf 1187979) (lf 83568924131352) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 1026919677798481972) (lf 132503030833297) (lf 132503030833297)) (node (lf 794701) (lf 125351439925324) (lf 794701) (lf 794701)) (node (lf 3359031) (lf 91269397528596) (lf 3359031) (lf 3359031))) (node (node (lf 10256632915856673923090) (lf 819740901202378780) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 69823350956087) (lf 100064014467126) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911047) (lf 1080987064327864416) (lf 16040911047) (lf 16040911047)) (node (lf 3309935) (lf 8191120071929467584550) (lf 3309935) (lf 3309935))) (node (node (lf 15101075609) (lf 1026906484061798428) (lf 15101075609) (lf 15101075609)) (node (lf 127008023044291) (lf 123151745499194) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056439) (lf 1130500273828397082) (lf 2056439) (lf 2056439)) (lf 1008906381418037302))) (node (node (node (lf 4630618117) (lf 8264916047727113371672) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1035922480751755308) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 9150548940839411433544) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 96766150443016) (lf 3162383) (lf 3162383))) (node (node (lf 401425) (lf 1080947480969560088) (lf 401425) (lf 401425)) (node (lf 819754100241744018) (lf 8412724202890844700724) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123160269340878) (lf 117654858448982) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440961) (lf 7010456384819777716246) (lf 3440961) (lf 3440961))) (node (node (lf 1261021641035644936) (lf 7896071240443822080028) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115691421873) (lf 1008906379203444790) (lf 106115691421873) (lf 106115691421873)) (node (lf 2040037) (lf 1130493675550572552) (lf 2040037) (lf 2040037)) (node (lf 3539321) (lf 96768432144426) (lf 3539321) (lf 3539321))) (node (node (lf 15235063971) (lf 810742499382820908) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 1080990361923141690) (lf 13490512009) (lf 13490512009)) (node (lf 8523800679) (lf 1130534359360454692) (lf 8523800679) (lf 8523800679)) (lf 105562445267008))) (node (node (node (lf 1237127) (lf 7379517368183718068248) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 864790088797077556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134423) (lf 1026930674659786824) (lf 14430134423) (lf 14430134423)) (node (lf 3490073) (lf 6272568601973985820684) (lf 3490073) (lf 3490073))) (node (node (lf 12013707411) (lf 1080947481909264408) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 100062672142390) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181459523) (lf 1080981565830152278) (lf 7181459523) (lf 7181459523)) (node (lf 3244363) (lf 7453340372176197894166) (lf 3244363) (lf 3244363))) (node (node (lf 50031738724379) (lf 9150485866255372320796) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 105558217064506) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 1130500272888872972) (lf 1957999) (lf 1957999)) (node (lf 83571944439832) (lf 108864402407486) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 11611185315) (lf 1035922479140782124) (lf 11611185315) (lf 11611185315)) (node (lf 13826089098) (lf 963875879145537600) (lf 13826089098) (lf 13826089098)) (node (lf 2040055) (lf 1130525563669954602) (lf 2040055) (lf 2040055)) (lf 125353654517836))) (node (node (node (lf 1663115) (lf 7379562404179991855128) (lf 1663115) (lf 1663115)) (node (lf 35737416605713) (lf 8412580087702768582708) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843353) (lf 1080981565829988428) (lf 1843353) (lf 1843353)) (node (lf 3162411) (lf 96766418878476) (lf 3162411) (lf 3162411))) (node (node (lf 99516339626131) (lf 7379508363183486566428) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 7896107283534492270646) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676933) (lf 1080990361923141722) (lf 15906676933) (lf 15906676933)) (node (lf 3375461) (lf 122056126218266) (lf 3375461) (lf 3375461))) (node (node (lf 10537361557) (lf 8855401011470265925660) (lf 10537361557) (lf 10537361557)) (node (lf 1026930679425286276) (lf 1117002666804314170) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080995317645164718) (lf 1130534358286712852) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1116987274916986924) (lf 8191264200311683235902) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 8412526040113556504708) (lf 900814489514475564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989323) (lf 105560230543424) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 1130525565012131902) (lf 17249018049) (lf 17249018049)) (lf 9329000538))))) (node (node (node (node (node (lf 548869) (lf 1026943869403299936) (lf 548869) (lf 548869)) (node (lf 161635054829607) (lf 963864884029259820) (lf 161635054829607) (lf 161635054829607)) (node (lf 13893198023) (lf 8855446067257749012544) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 1130525565549002822) (lf 3162371) (lf 3162371))) (node (node (lf 9887797112474236461060) (lf 8855301930079440338968) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1369155863667154988) (lf 900818886621462580) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1117015867253129368) (lf 126450683035724) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3391789) (lf 111060070252556) (lf 3391789) (lf 3391789))) (node (node (lf 99516071190661) (lf 8486313007608072929308) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559221) (lf 8855337975369133785142) (lf 12953559221) (lf 12953559221)) (node (lf 61029808365607) (lf 8456585306) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539301) (lf 93469494558756) (lf 3539301) (lf 3539301))) (node (node (lf 846763051944411276) (lf 85769021243420) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687899719) (lf 125351037075514) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194349) (lf 1130500273559961622) (lf 16175194349) (lf 16175194349)) (lf 1008905281637974068))) (node (node (node (lf 1335443) (lf 702645109854011416) (lf 1335443) (lf 1335443)) (node (lf 58826892337187) (lf 1080958476085837868) (lf 58826892337187) (lf 58826892337187)) (node (lf 7584096273) (lf 1035937872303718472) (lf 7584096273) (lf 7584096273)) (node (lf 3211529) (lf 84671522357256) (lf 3211529) (lf 3211529))) (node (node (lf 1695883) (lf 1080947480969445400) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 963869282344288308) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 1117019159478976588) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 104463537258516) (lf 3359035) (lf 3359035))) (node (node (lf 118209782161559) (lf 963856087936090140) (lf 118209782161559) (lf 118209782161559)) (node (lf 11732696719070832541726) (lf 963870382929657910) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 131407143297191) (lf 1117019159479009382) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457393) (lf 104464745218086) (lf 3457393) (lf 3457393))) (node (node (lf 123158188490896) (lf 85770363551772) (lf 123158188490896) (lf 123158188490896)) (node (lf 8486466157489704943750) (lf 136347495645242) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056403) (lf 1130514567479771162) (lf 2056403) (lf 2056403)) (lf 109960223064122))) (node (node (node (lf 10000343173) (lf 9150359763266782461976) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510458380) (lf 1116987274044571692) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1613973) (lf 109958277054536) (lf 1613973) (lf 1613973)) (node (lf 3326223) (lf 108860778528776) (lf 3326223) (lf 3326223))) (node (node (lf 11879456905) (lf 1008889887871205400) (lf 11879456905) (lf 11879456905)) (node (lf 1387137825643986964) (lf 1026919679543509044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843297) (lf 8486511197877514797142) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 7453223278585886048278) (lf 3227973) (lf 3227973))) (node (node (lf 10268893333) (lf 864776897476165660) (lf 10268893333) (lf 10268893333)) (node (lf 12953559217) (lf 8855464076158700388406) (lf 12953559217) (lf 12953559217)) (node (lf 2040009) (lf 1130507969201946632) (lf 2040009) (lf 2040009)) (node (lf 3383707) (lf 8781505956480817807402) (lf 3383707) (lf 3383707))) (node (node (lf 15235113123) (lf 7896026213243641315372) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 136347898544186) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 1130511269750145062) (lf 7986667575) (lf 7986667575)) (lf 109960491647048))) (node (node (node (lf 9740205143287027277828) (lf 819738703521300504) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879702695) (lf 1008905279020417076) (lf 11879702695) (lf 11879702695)) (node (lf 14430036119) (lf 1080973869248757832) (lf 14430036119) (lf 14430036119)) (node (lf 3293467) (lf 6272586616372495335436) (lf 3293467) (lf 3293467))) (node (node (lf 14161240211) (lf 7895981168451274506268) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 864791189114060854) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504007331) (lf 1026943867054456922) (lf 15504007331) (lf 15504007331)) (node (lf 3293521) (lf 8191264178321450680342) (lf 3293521) (lf 3293521))) (node (node (lf 10404368998033204142098) (lf 1026906483658948636) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8338874188302428700867) (lf 105560230330426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826572574799) (lf 1130525561656688652) (lf 69826572574799) (lf 69826572574799)) (node (lf 85770967285788) (lf 111063828348996) (lf 85770967285788) (lf 85770967285788))) (node (node (lf 125906229436579) (lf 864785691555921964) (lf 125906229436579) (lf 125906229436579)) (node (lf 5167996941) (lf 105560230428736) (lf 5167996941) (lf 5167996941)) (node (lf 2105581) (lf 1130514568956166192) (lf 2105581) (lf 2105581)) (lf 136348770959436)))) (node (node (node (node (lf 1161964990027153412) (lf 123154363039840) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 15503646887) (lf 1035922479140929580) (lf 15503646887) (lf 15503646887)) (node (lf 16040714439) (lf 8855464081656258527296) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 1130534363252768862) (lf 3227907) (lf 3227907))) (node (node (lf 6346382602072256233604) (lf 8265042148516679974936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835161333661712) (lf 8412616116499787612212) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107586587) (lf 8456454220) (lf 6107586587) (lf 6107586587)) (node (lf 3309873) (lf 7453367388276404027404) (lf 3309873) (lf 3309873))) (node (node (lf 10537312389) (lf 7379517370382741323804) (lf 10537312389) (lf 10537312389)) (node (lf 12685058205) (lf 100061598548022) (lf 12685058205) (lf 12685058205)) (node (lf 13208400242012121219142) (lf 8855464099248444571744) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457383) (lf 122056797306916) (lf 3457383) (lf 3457383))) (node (node (lf 4228112407) (lf 8412724189696705167388) (lf 4228112407) (lf 4228112407)) (node (lf 12027664488512367419458) (lf 136347495530554) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1153054011731837104) (lf 1130512368188047382) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 100064886734902))) (node (node (node (lf 1089541) (lf 8486204919017992585240) (lf 1089541) (lf 1089541)) (node (lf 1342130966965354539) (lf 1008900882987483180) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 12396716473472877395984) (lf 109959619117128) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 3326217) (lf 90169080578056) (lf 3326217) (lf 3326217))) (node (node (lf 927837190414745734) (lf 8265105198911463276568) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3959873587) (lf 963869284760207412) (lf 3959873587) (lf 3959873587)) (node (lf 52232909938767) (lf 8456585292) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211583) (lf 122055723565076) (lf 3211583) (lf 3211583))) (node (node (lf 7896026202252887867526) (lf 1035913683047759900) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12886466734) (lf 1026920777310224438) (lf 12886466734) (lf 12886466734)) (node (lf 1892581) (lf 131949851967594) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 122056931524646) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 7084360466799689891884) (lf 2885984291) (lf 2885984291)) (node (lf 4899528713) (lf 1080987063388209210) (lf 4899528713) (lf 4899528713)) (node (lf 1728691) (lf 1130496975964553252) (lf 1728691) (lf 1728691)) (lf 123154362794042))) (node (node (node (lf 11074117765) (lf 7896017195049270280216) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 819754093328646196) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641372183) (lf 8412724213885960978504) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277077) (lf 7231979435594699227144) (lf 3277077) (lf 3277077))) (node (node (lf 1812111379) (lf 1026904286380720152) (lf 1812111379) (lf 1812111379)) (node (lf 103366241173668) (lf 1080962875072053300) (lf 103366241173668) (lf 103366241173668)) (node (lf 1859683) (lf 8486529212276024311894) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 96767089967126) (lf 3227975) (lf 3227975))) (node (node (lf 10268876937) (lf 7896107269240841109532) (lf 10268876937) (lf 10268876937)) (node (lf 4765294659) (lf 1035927978309894198) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 1130525561388253192) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539327) (lf 108863462883376) (lf 3539327) (lf 3539327))) (node (node (lf 55528894275619) (lf 8855256905078282829868) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 8265042170506912530496) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577650871) (lf 1130534359494672422) (lf 16577650871) (lf 16577650871)) (lf 109960491778120))) (node (node (node (lf 9731907717) (lf 83568923983896) (lf 9731907717) (lf 9731907717)) (node (lf 12819226795) (lf 1116991671687921716) (lf 12819226795) (lf 12819226795)) (node (lf 1843415) (lf 1080973870188331080) (lf 1843415) (lf 1843415)) (node (lf 3260709) (lf 7453223273088327909388) (lf 3260709) (lf 3260709))) (node (node (lf 29138736029715) (lf 8486276978811053899804) (lf 29138736029715) (lf 29138736029715)) (node (lf 135801968320663) (lf 8412580088802280210486) (lf 135801968320663) (lf 135801968320663)) (node (lf 195719848542276) (lf 1117015860944044122) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178845) (lf 7231871359099246788634) (lf 3178845) (lf 3178845))) (node (node (lf 10470252682) (lf 1116978477548535836) (lf 10470252682) (lf 10470252682)) (node (lf 55530505183301) (lf 963880277192015930) (lf 55530505183301) (lf 55530505183301)) (node (lf 13503521126143666995278) (lf 1130496974890811412) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 1026906486007955484) (lf 122059079008326) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 12148056197) (lf 8412580083304722071596) (lf 12148056197) (lf 12148056197)) (node (lf 630797) (lf 8412679173491640680512) (lf 630797) (lf 630797)) (node (lf 69826438225983) (lf 16845946950) (lf 69826438225983) (lf 69826438225983)) (lf 1117010364392734806)))) (node (node (node (node (lf 1335429) (lf 1117019160485757030) (lf 1335429) (lf 1335429)) (node (lf 1450151) (lf 963864884297777196) (lf 1450151) (lf 1450151)) (node (lf 6510207049) (lf 1080969471202246720) (lf 6510207049) (lf 6510207049)) (node (lf 3318163) (lf 76974940848136) (lf 3318163) (lf 3318163))) (node (node (lf 774704907278172292) (lf 9150485864056349065240) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460909) (lf 963869282075770932) (lf 12953460909) (lf 12953460909)) (node (lf 794715) (lf 1080987063388209228) (lf 794715) (lf 794715)) (node (lf 3424565) (lf 6272631656766815633428) (lf 3424565) (lf 3424565))) (node (node (lf 1237015) (lf 8264961085922410414108) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 100062672289846) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007367) (lf 1080987063388291168) (lf 15504007367) (lf 15504007367)) (node (lf 3457387) (lf 6494019617145101828134) (lf 3457387) (lf 3457387))) (node (node (lf 12953297049) (lf 9150593952646429409308) (lf 12953297049) (lf 12953297049)) (node (lf 127007486189767) (lf 1026938369496236090) (lf 127007486189767) (lf 127007486189767)) (node (lf 811059) (lf 1130493676758532122) (lf 811059) (lf 811059)) (lf 963870384875814966))) (node (node (node (lf 4630585349) (lf 6715389545532692463640) (lf 4630585349) (lf 4630585349)) (node (lf 95669055742090) (lf 1026915281496997932) (lf 95669055742090) (lf 95669055742090)) (node (lf 5839151123) (lf 8486466154184659615816) (lf 5839151123) (lf 5839151123)) (node (lf 3260685) (lf 6494019600652427411464) (lf 3260685) (lf 3260685))) (node (node (lf 139277) (lf 1008889885857890328) (lf 139277) (lf 139277)) (node (lf 12148170899) (lf 1080962874132348980) (lf 12148170899) (lf 12148170899)) (node (lf 105784551419033653416149022) (lf 1008923970718351446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3350935) (lf 8191264177221939052564) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 85770363158556) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 100064014581814) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040039) (lf 1130484879457419272) (lf 2040039) (lf 2040039)) (node (lf 3449251) (lf 8191246172719034187814) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 810742496966901804) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1080989262411497530) (lf 13490512069) (lf 13490512069)) (node (lf 8121147495) (lf 1130512369127571492) (lf 8121147495) (lf 8121147495)) (lf 9329000506))) (node (node (node (lf 13221798021) (lf 8855247886883911794712) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 8486322028001467220020) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248573974) (lf 9150593976835685220424) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3277079) (lf 81373255860236) (lf 3277079) (lf 3277079))) (node (node (lf 5570256915) (lf 1080947480969691160) (lf 5570256915) (lf 5570256915)) (node (lf 103366241058964) (lf 100061598400566) (lf 103366241058964) (lf 103366241058964)) (node (lf 6778806307) (lf 1035945569153761366) (lf 6778806307) (lf 6778806307)) (node (lf 3457353) (lf 111060741341206) (lf 3457353) (lf 3457353))) (node (node (lf 1269787) (lf 8486403079600620503068) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1080963974583681078) (lf 13356277955) (lf 13356277955)) (node (lf 16175177901) (lf 1130493675819008012) (lf 16175177901) (lf 16175177901)) (node (lf 83571944144920) (lf 7453376415266868084784) (lf 83571944144920) (lf 83571944144920))) (node (node (lf 55528894275589) (lf 94563100737580) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328519692063703115) (lf 8855337980866691924032) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 25233924214) (lf 1130511270018580522) (lf 25233924214) (lf 25233924214)) (lf 117656804573260))) (node (node (node (lf 1155211) (lf 1080947480969297944) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 7896071253637961613364) (lf 16040583343) (lf 16040583343)) (node (lf 16711868569) (lf 1026938369496236108) (lf 16711868569) (lf 16711868569)) (node (lf 3260711) (lf 93467883945996) (lf 3260711) (lf 3260711))) (node (node (lf 10182836931262867980292) (lf 6715425576528734748700) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986125593821334) (lf 9150449851752004452406) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 195719848296484) (lf 1117018059967332442) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277151) (lf 104463939911706) (lf 3277151) (lf 3277151))) (node (node (lf 15944730714125) (lf 8412679153700431380508) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 1035937872303685690) (lf 15369543875) (lf 15369543875)) (node (lf 131957436235950) (lf 1130512368053829652) (lf 131957436235950) (lf 131957436235950)) (node (lf 94567328743468) (lf 7305793463174249873470) (lf 94567328743468) (lf 94567328743468))) (node (node (lf 125906229502117) (lf 864785694911365164) (lf 125906229502117) (lf 125906229502117)) (node (lf 778319) (lf 963875881829974080) (lf 778319) (lf 778319)) (node (lf 1720444884026638398) (lf 1130511271360757822) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 125353654517850)))) (node (node (node (node (lf 1597575) (lf 136348502573176) (lf 1597575) (lf 1597575)) (node (lf 1351817) (lf 9150548925446248644652) (lf 1351817) (lf 1351817)) (node (lf 5167980561) (lf 963880277192048712) (lf 5167980561) (lf 5167980561)) (node (lf 3514795) (lf 7453151213295266594824) (lf 3514795) (lf 3514795))) (node (node (lf 1187975) (lf 1008889885857775640) (lf 1187975) (lf 1187975)) (node (lf 16174817457) (lf 1035926877187440692) (lf 16174817457) (lf 16174817457)) (node (lf 794653) (lf 1080989262411497548) (lf 794653) (lf 794653)) (node (lf 3408183) (lf 7453232284685629177876) (lf 3408183) (lf 3408183))) (node (node (lf 10256777031044749778962) (lf 8855256896282189807644) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 69823350956063) (lf 963870381855916086) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911015) (lf 1117015861346893920) (lf 16040911015) (lf 16040911015)) (node (lf 3342703) (lf 96768163708966) (lf 3342703) (lf 3342703))) (node (node (lf 15101075601) (lf 1026906485403975708) (lf 15101075601) (lf 15101075601)) (node (lf 7896134315035445444742) (lf 125351037190202) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023651) (lf 16845586458) (lf 2023651) (lf 2023651)) (lf 1035927978913873974))) (node (node (node (lf 2483200005) (lf 8412490000317058220056) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 1080958476085968940) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 963880279876485192) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 7453277314084833198088) (lf 3211535) (lf 3211535))) (node (node (lf 9731940489) (lf 1116976278525394968) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 8486511179185817124916) (lf 1482805) (lf 1482805)) (node (lf 15034212566) (lf 1080981565830021206) (lf 15034212566) (lf 15034212566)) (node (lf 3522881) (lf 8191048005539336503318) (lf 3522881) (lf 3522881))) (node (node (lf 153933305790472) (lf 864776896402423836) (lf 153933305790472) (lf 153933305790472)) (node (lf 12953575613) (lf 8855446061760190873654) (lf 12953575613) (lf 12953575613)) (node (lf 1876169) (lf 1130494775062216712) (lf 1876169) (lf 1876169)) (node (lf 3187075) (lf 107763548586026) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 819749694074175532) (lf 11476983971) (lf 11476983971)) (node (lf 1646789) (lf 126452293746746) (lf 1646789) (lf 1646789)) (node (lf 8523800663) (lf 1130496976098770982) (lf 8523800663) (lf 8523800663)) (lf 109960223096904))) (node (node (node (lf 1368199) (lf 8412535036313332006936) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 900818886352912436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14967038151) (lf 1035937872572366920) (lf 14967038151) (lf 14967038151)) (node (lf 3162395) (lf 6493929530858903093260) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 1116976278928293912) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 1080963973643714614) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 1117010363385987158) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 8191210135125922136086) (lf 3342667) (lf 3342667))) (node (node (lf 32437673615379) (lf 900805695837372444) (lf 32437673615379) (lf 32437673615379)) (node (lf 13624729795) (lf 963875879145439290) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929895) (lf 16845471756) (lf 62129856929895) (lf 62129856929895)) (node (lf 819740903148535836) (lf 111063425695806) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 12148056227) (lf 94565114003500) (lf 12148056227) (lf 12148056227)) (node (lf 13624688778) (lf 105559156686912) (lf 13624688778) (lf 13624688778)) (node (lf 2105593) (lf 1130534359763107882) (lf 2105593) (lf 2105593)) (lf 9329000524))) (node (node (node (lf 1155085) (lf 864774696439644184) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 8486367063997741006900) (lf 62126769446957) (lf 62126769446957)) (node (lf 2040009) (lf 1117010363385823308) (lf 2040009) (lf 2040009)) (node (lf 3195179) (lf 8781442889593360089100) (lf 3195179) (lf 3195179))) (node (node (lf 10537312403) (lf 810733699934355484) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 8265042165009354391606) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369543845) (lf 1117019159478976602) (lf 15369543845) (lf 15369543845)) (node (lf 3391845) (lf 8191210137324945391642) (lf 3391845) (lf 3391845))) (node (node (lf 10537361549) (lf 963856090620674076) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 109959619084346) (lf 1630279) (lf 1630279)) (node (lf 131407076245678) (lf 1130488178931875862) (lf 131407076245678) (lf 131407076245678)) (node (lf 900818890580885556) (lf 8781560010671462629438) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 1368103) (lf 8265042159511796252716) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1080969471202115648) (lf 7449731147) (lf 7449731147)) (node (lf 17248952545) (lf 1130534361105285182) (lf 17248952545) (lf 17248952545)) (lf 131950724382810))))) (node (node (node (node (node (lf 286739) (lf 1035951068658057312) (lf 286739) (lf 286739)) (node (lf 1324114369164140578) (lf 94564040409132) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14966972619) (lf 1008911878103760960) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 1130534361642156102) (lf 3187075) (lf 3187075))) (node (node (lf 9887797121270329483268) (lf 864774699795087384) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1369155862660481040) (lf 7896107282434980642868) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6376087635) (lf 7114276940) (lf 6376087635) (lf 6376087635)) (node (lf 3178801) (lf 122055186694156) (lf 3178801) (lf 3178801))) (node (node (lf 10268876933) (lf 8855247889082935050268) (lf 10268876933) (lf 10268876933)) (node (lf 12953559213) (lf 9150485880549023481910) (lf 12953559213) (lf 12953559213)) (node (lf 56631493189671) (lf 1117024657037197402) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359079) (lf 96768029491236) (lf 3359079) (lf 3359079))) (node (node (lf 2080595991) (lf 1080949679992815644) (lf 2080595991) (lf 2080595991)) (node (lf 56630151012419) (lf 126450682921018) (lf 56630151012419) (lf 56630151012419)) (node (lf 17248952559) (lf 16845553686) (lf 17248952559) (lf 17248952559)) (lf 1008905281906409524))) (node (node (node (lf 1597587) (lf 702645110793535512) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1116987273641672748) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644405983100600336) (lf 109958276939848) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3227913) (lf 7453178234893030866952) (lf 3227913) (lf 3227913))) (node (node (lf 1433735) (lf 1116976278525280280) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 8265105214304626065460) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701915) (lf 126452293746764) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 107762072190996) (lf 3391803) (lf 3391803))) (node (node (lf 118209782145171) (lf 85767947239452) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691372719) (lf 8855401025763917086774) (lf 106115691372719) (lf 106115691372719)) (node (lf 135805189808295) (lf 9150666050922397696102) (lf 135805189808295) (lf 135805189808295)) (node (lf 3482023) (lf 107763280150566) (lf 3482023) (lf 3482023))) (node (node (lf 123158188458128) (lf 1080949680932519964) (lf 123158188458128) (lf 123158188458128)) (node (lf 1646665) (lf 8456454202) (lf 1646665) (lf 1646665)) (node (lf 2056371) (lf 1130525562596212762) (lf 2056371) (lf 2056371)) (lf 109960491499578))) (node (node (node (lf 11074084997) (lf 774702707247513624) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 819754092120686644) (lf 97318390292645) (lf 97318390292645)) (node (lf 14094467220) (lf 1080973869248626760) (lf 14094467220) (lf 14094467220)) (node (lf 3178773) (lf 111059801817096) (lf 3178773) (lf 3178773))) (node (node (lf 1450129) (lf 8486529178191163850776) (lf 1450129) (lf 1450129)) (node (lf 169328347742228) (lf 8855473082258443518004) (lf 169328347742228) (lf 169328347742228)) (node (lf 794719) (lf 8855446079352376918102) (lf 794719) (lf 794719)) (node (lf 3342661) (lf 91269531746326) (lf 3342661) (lf 3342661))) (node (node (lf 10268893321) (lf 8855301932278463594524) (lf 10268893321) (lf 10268893321)) (node (lf 17248559281) (lf 1026920779055136822) (lf 17248559281) (lf 17248559281)) (node (lf 1117024664420122824) (lf 1130511267736879112) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3408255) (lf 7305793452179133595690) (lf 3408255) (lf 3408255))) (node (node (lf 1351717) (lf 8264961094718503436332) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 900825483691229248) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130743) (lf 1130512369261789222) (lf 16712130743) (lf 16712130743)) (lf 1008916276754251848))) (node (node (node (lf 1188989885118226436) (lf 900803493190123544) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12819243183) (lf 1026919677798334516) (lf 12819243183) (lf 12819243183)) (node (lf 16577650839) (lf 1117002666804592712) (lf 16577650839) (lf 16577650839)) (node (lf 3326235) (lf 84671790792716) (lf 3326235) (lf 3326235))) (node (node (lf 7748434236364146507923) (lf 774704903854850076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 7896071254737473241142) (lf 105015642742935) (lf 105015642742935)) (node (lf 1035953273856082082) (lf 1035951066443415642) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 90170288537626) (lf 3342673) (lf 3342673))) (node (node (lf 10404369013426501156891) (lf 1035913683047907356) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1613893) (lf 1116998268757737530) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 1130534357749841932) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235721244) (lf 122058944790596) (lf 85771235721244) (lf 85771235721244))) (node (node (lf 12148121765) (lf 7896071249239915102252) (lf 12148121765) (lf 12148121765)) (node (lf 5167996997) (lf 1080969471202000960) (lf 5167996997) (lf 5167996997)) (node (lf 2105533) (lf 1130525564072607792) (lf 2105533) (lf 2105533)) (lf 9060728908)))) (node (node (node (node (lf 1106053) (lf 1080989264223535204) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 94565114150956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 1026926276613275712) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 6051162634893771505672) (lf 3252619) (lf 3252619))) (node (node (lf 702640716170477700) (lf 8486403077401597247512) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702701) (lf 8486403092794760036404) (lf 11879702701) (lf 11879702701)) (node (lf 6107521051) (lf 1026943867054456908) (lf 6107521051) (lf 6107521051)) (node (lf 3326257) (lf 7453376395475658784780) (lf 3326257) (lf 3326257))) (node (node (lf 12147990677) (lf 819740899189112860) (lf 12147990677) (lf 12147990677)) (node (lf 12684992669) (lf 1008906378532192310) (lf 12684992669) (lf 12684992669)) (node (lf 13208400242012121219110) (lf 1026943868799320160) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 7453340379872779288612) (lf 3359083) (lf 3359083))) (node (node (lf 6375596055) (lf 8486511165991677591580) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106405347394) (lf 8456339514) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 974947) (lf 1130514567211335702) (lf 974947) (lf 974947)) (lf 900819990092513334))) (node (node (node (lf 872488965) (lf 702645111867277336) (lf 872488965) (lf 872488965)) (node (lf 1342130966965346338) (lf 1026915280154820652) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1728595) (lf 963880277460566088) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 91268592222216) (lf 3178765) (lf 3178765))) (node (node (lf 1187857) (lf 963853890255241240) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 1008905279020679220) (lf 3959840787) (lf 3959840787)) (node (lf 69825364451415) (lf 1117024657037197388) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 130851816718356) (lf 3244351) (lf 3244351))) (node (node (lf 963870386017198214) (lf 85769020981276) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105565935550638) (lf 1035927976699183158) (lf 105565935550638) (lf 105565935550638)) (node (lf 16712081639) (lf 136347898544234) (lf 16712081639) (lf 16712081639)) (node (lf 3375481) (lf 130853024677926) (lf 3375481) (lf 3375481))) (node (node (lf 3422855203) (lf 7379508371979579588652) (lf 3422855203) (lf 3422855203)) (node (lf 4899512329) (lf 123153758814266) (lf 4899512329) (lf 4899512329)) (node (lf 1126035161941164210) (lf 1130500274499485732) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 123154631229498))) (node (node (node (lf 13221601413) (lf 810731501850624024) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 7896026217641687826484) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672326) (lf 8486511190180933402696) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162391) (lf 7305766411889671651336) (lf 3162391) (lf 3162391))) (node (node (lf 3422724115) (lf 1035911484293300248) (lf 3422724115) (lf 3422724115)) (node (lf 103366241173652) (lf 900819985864540214) (lf 103366241173652) (lf 103366241173652)) (node (lf 6913040483) (lf 1026938369899003990) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 104463671476246) (lf 3260743) (lf 3260743))) (node (node (lf 1253525) (lf 900805693421453340) (lf 1253525) (lf 1253525)) (node (lf 5033730115) (lf 1080963973644107830) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 1130534357481406472) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 702645113813434392) (lf 111062486171696) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 29140078338053) (lf 819749698637578284) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979607107) (lf 8412616123096857378880) (lf 58829979607107) (lf 58829979607107)) (node (lf 1117028512710705334) (lf 1130500274902138922) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1080973870792310856))) (node (node (node (lf 10268778629) (lf 1026904284635545624) (lf 10268778629) (lf 10268778629)) (node (lf 16040452267) (lf 98964502691892) (lf 16040452267) (lf 16040452267)) (node (lf 1761481) (lf 1117002667207360584) (lf 1761481) (lf 1761481)) (node (lf 3162407) (lf 91268860657676) (lf 3162407) (lf 3162407))) (node (node (lf 29139004497941) (lf 8855211860285916020764) (lf 29139004497941) (lf 29139004497941)) (node (lf 855784546461073558) (lf 8486367065097252634678) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 195719848542244) (lf 123153758814298) (lf 195719848542244) (lf 195719848542244)) (node (lf 3195229) (lf 7453232287984164061210) (lf 3195229) (lf 3195229))) (node (node (lf 85772310036618) (lf 85770363306012) (lf 85772310036618) (lf 85772310036618)) (node (lf 55530236715013) (lf 109957203165242) (lf 55530236715013) (lf 55530236715013)) (node (lf 13503584177088541573198) (lf 1130500273425743892) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 1116978478555529244) (lf 130855172161606) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 15369412773) (lf 8486367059599694495788) (lf 15369412773) (lf 15369412773)) (node (lf 1695823) (lf 8486466149786613104704) (lf 1695823) (lf 1695823)) (node (lf 1720444884563640414) (lf 16845979722) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 117656804900950)))) (node (node (node (node (lf 1597573) (lf 136348770959466) (lf 1597573) (lf 1597573)) (node (lf 1368201) (lf 8412679162496524402732) (lf 1368201) (lf 1368201)) (node (lf 7583948873) (lf 105561572851776) (lf 7583948873) (lf 7583948873)) (node (lf 3350935) (lf 7231754255613330292744) (lf 3350935) (lf 3350935))) (node (node (lf 253969) (lf 900803496814116888) (lf 253969) (lf 253969)) (node (lf 16174686381) (lf 98962086920244) (lf 16174686381) (lf 16174686381)) (node (lf 745549) (lf 1117015860944044108) (lf 745549) (lf 745549)) (node (lf 3473717) (lf 6493992585651732906004) (lf 3473717) (lf 3473717))) (node (node (lf 47830836387863) (lf 8412535038512355262492) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956091) (lf 1080963973643862070) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007335) (lf 123153758896224) (lf 15504007335) (lf 15504007335)) (node (lf 3244399) (lf 93469628776486) (lf 3244399) (lf 3244399))) (node (node (lf 12953297041) (lf 1008892086894460956) (lf 12953297041) (lf 12953297041)) (node (lf 118211393151171) (lf 117654858416186) (lf 118211393151171) (lf 118211393151171)) (node (lf 679987) (lf 1130494776270176282) (lf 679987) (lf 679987)) (lf 100064886997046))) (node (node (node (lf 1409392645) (lf 7379472332187444281368) (lf 1409392645) (lf 1409392645)) (node (lf 94569476931722) (lf 1035922479409578028) (lf 94569476931722) (lf 94569476931722)) (node (lf 1761491) (lf 963880278534307912) (lf 1761491) (lf 1761491)) (node (lf 3293453) (lf 93467615510536) (lf 3293453) (lf 3293453))) (node (node (lf 3288473609) (lf 1026904284635807768) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1116991671688183860) (lf 12282388643) (lf 12282388643)) (node (lf 105785658228184424664121374) (lf 1026938369496268886) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375425) (lf 6272586621870053474326) (lf 3375425) (lf 3375425))) (node (node (lf 1261021641035644936) (lf 7379562406379015110684) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 21475369022) (lf 8412724203990356328502) (lf 21475369022) (lf 21475369022)) (node (lf 1892553) (lf 1130485978969063432) (lf 1892553) (lf 1892553)) (node (lf 3473785) (lf 8191264187117543702566) (lf 3473785) (lf 3473785))) (node (node (lf 11476967587) (lf 8486313016404165951532) (lf 11476967587) (lf 11476967587)) (node (lf 1646791) (lf 125352782102586) (lf 1646791) (lf 1646791)) (node (lf 8121147479) (lf 1130514568150859812) (lf 8121147479) (lf 8121147479)) (lf 136348770959418))) (node (node (node (lf 7231862348606289805445) (lf 810731504266543128) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 8855256909476329340980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14967038163) (lf 1008916276150272072) (lf 14967038163) (lf 14967038163)) (node (lf 3293463) (lf 7453151215494289850380) (lf 3293463) (lf 3293463))) (node (node (lf 10134659219) (lf 83571340296216) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1026920777309962294) (lf 1499191) (lf 1499191)) (node (lf 7181492323) (lf 8855473100950141190230) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 122055857782806) (lf 3162443) (lf 3162443))) (node (node (lf 32437673631771) (lf 900805694495195164) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 1116992771602710582) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 1130494775330652172) (lf 15906676909) (lf 15906676909)) (node (lf 1008889888475185176) (lf 8191246178216592326704) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 10773132750418740527108) (lf 963864884029112364) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175328519692063694914) (lf 9150485886046581620800) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 25233924214) (lf 1130512369530224682) (lf 25233924214) (lf 25233924214)) (lf 9328869452))) (node (node (node (lf 1269899) (lf 1116976278525132824) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 864790090541957172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843401) (lf 1035945568885194828) (lf 1843401) (lf 1843401)) (node (lf 3309863) (lf 7453250294686092181516) (lf 3309863) (lf 3309863))) (node (node (lf 99516071190675) (lf 810733698726395932) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220062870) (lf 864791192469504054) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369789637) (lf 125352782102618) (lf 15369789637) (lf 15369789637)) (node (lf 3318163) (lf 108861986488346) (lf 3318163) (lf 3318163))) (node (node (lf 1946378261) (lf 8486466129995403804700) (lf 1946378261) (lf 1946378261)) (node (lf 13490495621) (lf 109958276907066) (lf 13490495621) (lf 13490495621)) (node (lf 1080995317645164718) (lf 1130514567077117972) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 963864887317676076) (lf 7453367415764194721854) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 125905692565637) (lf 900814488574951468) (lf 125905692565637) (lf 125905692565637)) (node (lf 909391) (lf 1008911876090445888) (lf 909391) (lf 909391)) (node (lf 17249018097) (lf 1130512370872401982) (lf 17249018097) (lf 17249018097)) (lf 126452897726554)))) (node (node (node (node (lf 1204363) (lf 136348771008632) (lf 1204363) (lf 1204363)) (node (lf 1450121) (lf 963864886713696300) (lf 1450121) (lf 1450121)) (node (lf 7584096333) (lf 109957203198024) (lf 7584096333) (lf 7584096333)) (node (lf 3547567) (lf 5682272789415183171592) (lf 3547567) (lf 3547567))) (node (node (lf 1433745) (lf 1026904284635693080) (lf 1433745) (lf 1433745)) (node (lf 16174686353) (lf 98963160662068) (lf 16174686353) (lf 16174686353)) (node (lf 630813) (lf 125352782102604) (lf 630813) (lf 630813)) (node (lf 3424567) (lf 6494019607249497178132) (lf 3424567) (lf 3424567))) (node (node (lf 10256777044238889312274) (lf 819740902544556060) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 69823216705591) (lf 8265105215404137693238) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577781959) (lf 1080989262411546724) (lf 16577781959) (lf 16577781959)) (node (lf 3375473) (lf 7231916401692590342182) (lf 3375473) (lf 3375473))) (node (node (lf 105563586494608) (lf 1035913683316555804) (lf 105563586494608) (lf 105563586494608)) (node (lf 8486430125394151096454) (lf 126450683035706) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023635) (lf 1130507970409906202) (lf 2023635) (lf 2023635)) (lf 100064887128118))) (node (node (node (lf 4630683653) (lf 8486276976612030644248) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 94566456573996) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 1008916274136957000) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 8781442887394336833544) (lf 3244303) (lf 3244303))) (node (node (lf 1187981) (lf 83571340165144) (lf 1187981) (lf 1187981)) (node (lf 29140480991253) (lf 8855446060660679245876) (lf 29140480991253) (lf 29140480991253)) (node (lf 15034212558) (lf 1117010363385856086) (lf 15034212558) (lf 15034212558)) (node (lf 3547567) (lf 6272631657866327261206) (lf 3547567) (lf 3547567))) (node (node (lf 153933305774088) (lf 8265006121918684200988) (lf 153933305774088) (lf 153933305774088)) (node (lf 12953575601) (lf 1008906380545622070) (lf 12953575601) (lf 12953575601)) (node (lf 16712081609) (lf 1130496974085505032) (lf 16712081609) (lf 16712081609)) (node (lf 3219847) (lf 108863060230186) (lf 3219847) (lf 3219847))) (node (node (lf 12013854883) (lf 7084369473998944649260) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 131948912394298) (lf 13490495625) (lf 13490495625)) (node (lf 8523800631) (lf 1130500274633703462) (lf 8523800631) (lf 8523800631)) (lf 109960491532360))) (node (node (node (lf 1630343) (lf 8486322012608304431128) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 98961147248692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16577716439) (lf 8855473093253559795784) (lf 16577716439) (lf 16577716439)) (node (lf 3195163) (lf 82472767504396) (lf 3195163) (lf 3195163))) (node (node (lf 12013723795) (lf 774704901707366428) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1116992771199549494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 9150666042126304673878) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 7453367393773962166294) (lf 3178833) (lf 3178833))) (node (node (lf 50031738740763) (lf 963856087936237596) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 105559156588602) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574827) (lf 1130507969470382092) (lf 69826572574827) (lf 69826572574827)) (node (lf 85771235573788) (lf 122058542137406) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 15369281699) (lf 1080958476085575724) (lf 15369281699) (lf 15369281699)) (node (lf 113263322349706) (lf 1008911876090331200) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105595) (lf 16845766704) (lf 2105595) (lf 2105595)) (lf 131950455947340))) (node (node (node (lf 24740152582149) (lf 8412580072309605793816) (lf 24740152582149) (lf 24740152582149)) (node (lf 62125695672337) (lf 864790091615698996) (lf 62125695672337) (lf 62125695672337)) (node (lf 1646745) (lf 117656200593484) (lf 1646745) (lf 1646745)) (node (lf 3244331) (lf 104463000387596) (lf 3244331) (lf 3244331))) (node (node (lf 12147925139) (lf 7896017197248293535772) (lf 12147925139) (lf 12147925139)) (node (lf 1414164371814629418) (lf 8412616117599299239990) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1062975421309026468) (lf 126452293746778) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424613) (lf 7453376403172240179226) (lf 3424613) (lf 3424613))) (node (node (lf 86322065875085) (lf 1008892084881145884) (lf 86322065875085) (lf 86322065875085)) (node (lf 47833655337027) (lf 117653516156986) (lf 47833655337027) (lf 47833655337027)) (node (lf 1974385) (lf 1130493676490096662) (lf 1974385) (lf 1974385)) (lf 98965375254580)) (node (node (lf 56628540137507) (lf 8486403088396713525292) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989319) (lf 105561572720704) (lf 6375989319) (lf 6375989319)) (node (lf 17248952513) (lf 1130512371275055172) (lf 17248952513) (lf 17248952513)) (lf 136348770959450))))))
set_option maxRecDepth 524288 in
private def p31590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5c10250a5a162376c248818b216608ec31e863f0c16183c32f86d90ce6081410182d7000e002c392833102ca0f4405181730102024c6ac509380f209b411a9093077640bc02d8043214942f60d89085217308ac33890b78e7e19f238bcdf32026377c69185810e2d417e82f86728e2f42c480190b707fa15242b687170c1e19cc85c90bba10a372a85cd0bb0a6642e467c50bb9a0242e684284911b2d42de8588fc1200636946e48e09210a100c0c590b58ce6183c31f90b381760262858c40b20e942be0268090a137157c67f507380f60f6a691cddf017641cc80990031bbe348c6f95073a02637cc6ef9073212636f46eb8d3f080202dc84d8d59075a429a856c63b0e7a18ba84dd0732026424c69f909b1bad42760278090a1370eb484e509380f209b411a909b205d41ce849805b20e601e41368235047240bc00a90a5817a4292855c07500860232854cbbd0abe2ee2851c05b214642960a38072a147178c845c043008a0612839cdf31bae100484990130b36168c294805b1bbe17842ef858d0176160467d8bbb18be422c1d4809f1baa052c8395093a026166c2d185291be6377c2f085df214a40bc80490a31ab2375c05984010b1a160467d8bbb2126422a853c02f20a6019c10186230016181c364838ea147400c8098df32146377a852c3a72026400c6ef8df307864274851c0bb1a4542861fe84011c05185e36980990c2e1912829c66f0cee181c30a86230da2414a84ed0132136166c2d18529200637cc84e8ddea13f18fc04c509d8bc2177c2c69098a13701d413682350496088284cc0bb1b32375c69f84010b0233ec5dd815f212f026431d863f0c0e183c31186cd20a7414c03350958e5a1b32849c26d1ba1422e801832d06620ccc16b828b0d0e181c31d866f013208148455091849608d2847c66f2109423633b86f70da1348e2cd85a30a5217842ef858d07ee16046918cfb1776089c14386870c0e18ec3378099210a422e0af8d96a113101c2615087840606a411c50858362080a841c22b210308ec048507f844e2eea83ec543073d41ee0128238a0f3080480381a91b9e09b411c5077833212fa83ac469098541ce0248072a0db37947e08de2a02737cc1389013205e41b4198820d1bbe357411f85e10bbe16342c08a39147a159c5215071847e02cc800506f9f823812836d013205e40246e8506b819203447c68d98a0d3368c7e08da4a0cf018c000811a85130a2404c50658e7e1a2282ed05d0131418e3968652a0c3194c82fc72d0c7d4176320905b9f62046a809c21320250a26321828920b318543465057a0aa369c0c78d7ca0ab061c0c58d90a0a700141c750518a92363a826c0750121404e1388075208601742f185e104b20cb4198833305ce02fc0569037209a361c6ef8d9d030e404a827c567136d404e1f78075200202dc8098d42a09b377c8268db09ff701d40c08ffaa09b08f46e8464f8e7a193a825c063209302647fecffd0c45411e2268120a08b1c643315043837a08e2820c2d7066640d281fcfbd050540f604c90010c7e0ccc307832b0ce60b5c100503ba00e0ccc16b832aa07301d4047503782fa408a81ac2831f7a0802819c73d0cdd40c639f865ea05f178c2f0825d04c201e413681b7047140b639e86c8a057197c814c73f0c79409e1339025867e0cb2811c07702d93fd62d3859b00b6017417a8ff4a043181c80fc62300c5407606b8128a037046c80cc0630c9e1cf431150178e7e192280ac7450e51402603c9008a027010c0484fa580f63e92808c65703620804807c6150ced40363a387118e821c42805c67701321854321500984da08d2801c0772005401e0d88200a00b132425f500381ba05c2800c2831fff02643438ffd8e7a18ea7fdc04b01193fe61ff83fb1fef381c7e08e0a9feb029c1984725813e0cc230dc61b0e493fce0f78fbe9f1b01dc0b846a38b663e32348c2750659187e30f86a283831a4435241bf837e07042d74ff19fb23fbe3108742824b049417a4fed8b6a174a7f5c5b30be53f4e7e986a49fd30a9c7f3c5d705863f9639886938e821a4a30cc7330c321aec19a46e98dd21886310872f0bad3f8e2e08385089d3f8615882ce9fbf03a41614fdd8b66175a7edcfa900553f662df85f28d6f1adc34dc7450d351a5634a83370c321aea7ebc7430d231d143484fd5854a0b0a505c11905b923ae514849b1415196e24e88ea8c3b187432d4fd38e8a1cba7e8c6190d3e0b727e7c7450dd13f367e385ae9f971cd434a4fc98b0a17aa7e3c025004e139a7e2c11908a108c613682309f870a0419c46c186e20034360873d0c09036e16480db02253f0603d840506ba0f7a7dfc30505993ef63378fbb8e7a1a1a7dcc3070bd53ede05081a09f6b0164061814d00e53ece3678fb18e3219527d7c39f1f5b145428f85ae9f570294054802a9f5306e40dd85ae9f4f017c202839c9f4b101c1ef4fa3881e02b27d0c0c3028e06821dfc0c300b2054c1df80728de31cf43784f9f813a0692150c0c705413e76364873d0dbd3e6e6a584911a993e6618785ea9f2f0c242f54f9584de08d27c9c1bd04613e462ea84ef1f1f1cc437ec7410df93e362ea85f10e5e3e2e3a287429f1316dc2eb416b81ca05aa7c3c5b90bad3e1621c843b00553e0e156831305fd3e060de826b041d3dfe20d8421192d) (ReplayFast.packedGroup 6 0x1dc80190eb1f1a009417a8239050a377a6d7c16d204e36bc2d3859b21b2367c87b829521ca43d287bd0d91b3e36bc2d3859b147e0c7c87289caa1eb43d4189831f182d43d65a8831715e143668018daf0b4e166c17990d9052a28fc87a89caa1b3169c2cd82f31b5e43645788c1721eb0c7c6f550d98b4e166c1798daf1bd60c5c1898b509b5f169c2cd8bc113ba0a545b290271b3a400c17990f482db05b481390d882db43646d7816d1b3943ce18d8ada82db2f042d3859b20060bcc56d816d21e62d920b6c7b5053a2efc0b681991756107c5c450d99b5e436487b8d9ca1f73f9416050f98e5a189c03150f7a0062f042f185a70b36177c1a482f316ca43d656d90f3863637aa86fc28b0afe15ca86ccd9d0476402486b8dde9b5f08ec2d3859b21be40246ce900321d6435c17a821521b2373c12082131b5d43c62de84a90be5437e86f8deaa1df0a9c16050eda0e637e2874c07721d143ae86d8330a1d308dc0128f8ca1cf06a411b50dfa1be3672872c21505e1437e86f831f0626305c682807702da066424a8d16a1c31a6435f873b1f0d437e801831121be0c5c87050e38b6641da870d00300ee169c2cd82f316622bc40b68199092a2cea86fc5a70b360bcc5a8417f80ee05fa86ec077005e00c46af8d7302ff03640bf816ea1b709d413382fca1b340dc6ad50d7a006169c2cd827905fa09d419882f5206e084c85a506b855a0c7c1804743817e3fea352c7450e863faa310c2a7060218843524f9b9b3215246d24d4d9f3634e250eca27095e2872346c27905fa09d41989009050a09e417e82750b4e166c16b82f5065a0ccc346840d0dcb146c2be468d8176400c141868b0e5a19cc34686e5200e3702372cdbd040206ac10e8dac8d1b0a0c345872d0ce6189c3469007040234fc6eb8003075a019a346c2830d1a1bdc3728d971b8e34f46a6857f0af20fbc20790010316372a6a6c3f3075a3ffc216818b098a372c146c40f097d0a1613c82fd04ea1a44199833105ae083417385750afa15fc206840f0426085c05d8285051a1a2c396860d0ca63534823cddb1bae41ac0c790469a9b09d42be840f081a10241449057031e3e347028d4d1b72382406481ad00660d4c006428581760a146c6868b1afe34dc1d6872d0066189c033461587fe0fec30a50ab817a42aa86ac0d91f19416e2be85330af10a262ba857d0afe0fbc144456ba0b6190433a80990ad6081a869c099205219f2861c73d0cf542d685a90c31ab143466ec8fc11bad40f603c826d046a08e411d81a92079433e82f9006a19b1cb433950cb9b0635b469f90c9826a046a863c0b7016634ca85ac243047e36b2849c72d0c4d40ee6a58fc11a91362e2a48dc88c2b37247e08dc68a070264830812085fb404c6f98ddf05fa140c30a8d8b1b913fd6224844d0986372a6c5cfc11b8e10046c080bb0b4e166c17a832b0e2e0ccc05590930c0f026431d86070b021a1c145461585fa37cc6ef90130b4e166c7fa82f50e4a1c5c05180ab04da40ec7e083df002e009c1a583571f1a42d46c68d8b1b06100428590850cee1854368838f074e0eac69b815300e542d67e08dd11bda36740d884010a16061c85a8202a077140c6f7460b836208ac33d867d0c0e182c343867120760a0a862c2c120ef3f942ea50718cfa4194143450385fa361c80982fd0e2e02ac2cd85a705ea0cac2818187031e367483b8df08a07404c17e871704da166c2d382f506560ccc6f983fd1bbe37448388d5d206e140c6ce460f82e60592281cdf320260bf438b826d1ba2152428183fd1bbe17842ef858d0176160430750c3847a35527dac0451f6943060188062a127061c0c78d971b9641de83b90228e2f169c2cd82f506610bf68098df30e2e0bf48498ded217f142c6e050a59b92142c70142fd85fa140a80ac73f0c613ffe7ff82868a07404c6e042fd9be6404c801871705fa14148528df30362377c80a85031be615a42ae85671bbe17842ef858d1a122f0c05d815f207940566f98ddf0bc2177c2c680bb07ee16043078567044e2f0a307c1b11a022efc80a815f0c0e0264343863f0516183c19986730656142616b90068a0b365c6d2850b1f82368a17ed0a520061c5c6ef90131be617842ef854905fa365c2858da32162369c2c0858d1a0234b4257846519b5140e115867b0cfa181c30586870ce2401c16b832b0666160414242fd9be6429438b8ddf20260c4417e8549217e372c8588dc70a06152424785e30bc214240e3823d04b2288a17ecdf3214a152438b8ddf0622141486082fd047a123c28450158c7619ec04c815f045d142668285631a02150429c8d0319e213bc7f584939f161bea17ec5050a1206c42a485e30bc208ac33d867d0c0e182c3438671200e0b5c1958333050a158c51f8d05178209640f5849305fa071c69084ef0b32405437d50c18e2e37cc8528549217f17842ef84911a0a158c2c68d00a14b400c38b8df31bbe404c6de8d990a16375c7e090b1017637646ed83fd0316124404c863b0c7a18fc303860b0c1e1a1c36c8673214a080416b832b06660a2c2b1855d1a0942962858dd71f8237641fe85e10bbe002c1eb855d0ace16346844d23809a023238bd0031be6377c8098d231f8242c438b90931b7a376c6cc8dd9080602ec8588ddb0316429404c90010c7e0ccc307832b0ce6)) (q (ReplayFast.packedGroup 6 0x36dc6da8dd69b6f442c1a982151b9e16041d6842d225e0e321c9d1b5031246948db83931b56123c70190b1081642446c74dab9b6a371a1c9c0790312026431f872d0ce61b3431d873d0c460df41e48dc9214a080c10281a90016000c16b82d904720e4c0318d8f014e11248d343c9813218fc39686cd06a60f246d580ab098611248d74dab80f218f439f86090c761cf43118239035206dc6d58033001a019c06683ab1b890f261a98079013218fc39686cd0a160e4c22484c3015608e40d4900a82b301e404c91a504c6091c1248235047208ec0d481591b6a0f247014db58816355622e84c2879318f439f86090c761cf43178db51ac200cc1e44159813218f439f86090c761cf43178d550066425c6e48d5706a605626aac63d0e7e182431d873d0c5e36dc6aa8353005e05660ac8082a36f062404c863f0e5a1b346ec8dbd236e375c858840b2122360a8dbc50b232546d68d291b11c160fc46ee8079037a37340c480990c7618fc39e872d0c461b346dd8e072162102c6c990918986034416c84490a0536ee1a983ad00f20e340338449005e00cc2618d671b7602ac84851298c7e1cb4339863b0e7a188c6ee8079037a37348948263035644b411c82010266006c01282d705b204a46c951b1881e46c4892c273224946c620784c3236211748d9c3f307e2380a8d8c40f0312026431f872d0d9a19cc8d891b31bae421c137912aa367103c2618449031242c43728dbd2356360a372c26f0dc9421e6e38dd700f209bc84351b1881e130c224917d06a646be1d6838ca35b103c88a51ab81a20b6428151a5891637c284bc50b20151ece05c818905f638348d28fc11c0a10043d98de7212e46a62ef85e10b0216345e18567177d1ece7e091a51c1a381420080990c761cf4311863f0e5a1b3433982151c1a381420085a30b36372c29481b10a16081c3d9838f07220b5c16c80050892364403291a7826604ba8d2cfc1075a38128cfc50b1771092613182488793466404183c902b30564006456fa33e16042b791a380f60eb48cd855d2345466e03d919aa34710b4252919ca337466c8c851a185ae0cc28c2d18507bd467e1d6807b095e46761c6919b86960f728ccc02f010d465e2859096a27f01e40de82391b92006c01481a9036e36dc04c80330c76402c39e8501227e42928cad0930cfd3ef61458fbd200d464e1f88353232142ee2be850107e202e404c863d0c7e1cfc396865f0cfa1b3433991532322381429290baa3230eb41c7466fa00e19bc82991878e7a140434391870ae9427611d909ca31f08e40db91691b71356e05b80b11ab5463636f8428a3170e340329189889204cc09551878afe0a2a8c2c01d0159460e03c826f047200a420483dea3031404805517d9bb201e413780b922f945fe03d840907b545f611c83ad036e36dc8b4c099006645a28bdce0d089a364a6fecd931bfa03448bcc2fb02d145de6c48d8f22a6456a8bacd910922363a8b9c72d0c1945c66fb8dfb1f8212446fc516fa1a212446ed515787be455c1ab8df4a1b345bc5d3816901a243628b7d11705f6360c6ed85ed089a12e28b6c5ed064945ae04c91698c761cf48b3c62300cd45961d6813500c9458e09a811ca2c300b4033515f889a363a8aec16d1f3636a28adc54907ad456604c91578c761cf431180350756019a8aad0930dc5454e17d8009001605a41e7822ea2a317b4068849102ca127425b514f889a140a850d0a11c0e0fe4705514d8c7602628a5c1b1201541a61fd83ff20d1452628d8de2a28f0a5c11a506fa0de382289fc623227d45162a48ba0a2870edc1cf500ba016080a890d121013145061028fbd051544fe1cf83a700cd44f63a0872b8e56166289dc1b105f608ec1145123a2462ffe189831b174d2ba65748bff063e2d7a89cc641013137166e284451ad544de17d8322a26b424c345513388ba37da898c355073944be22484c5097944b60198062a25714042be51299bba091c6dd5127a222020a292c5250af905fe01780311aae05fc6b551258a3a15f280dd0670dee19dc10080070006406a833c62b0cae419a7fcc4031ff1417e82f8204a2472cd418b8ad4a2431904358c7190d614086810863aa23f378416c8d84a23b099c1985029801a02648148608a23708a488cc6f70d05445e88b8da8848f06dc123511785f63772332c1890cc91b1639686c48da71ad4369424980ea092411a511584d2444e2c485788ccb0c8c0b186b30dee1992888d0ad0131443e31e8098a0570bec04c902b02c544366e782fb1bc1442e03c81bca21343ac19c424780f2091c11b5107826a35c2882d0930c65440e133832ca2030c5c19a50ff8e8e1a9e3a086a6a1fb1c6434050f7810643d634186f70c6d348e03a80c1049e348a879d0271b3543ae39986ba837b06f41358238a1cb1bdc30950d99b2217b46c94ffd81323ff403247338e6a1cca85cc6430131410e6cf90031b113eee6c38dafa0063672142c2a7058505b66d7816d1b3a37ac80185e30bbe3eec14285a70b360bca7ddc5a70b360bcc19990f521e62f02142c349050919ee33d8fbb0505182e0d890b9200d0a1687a8b6482db436c1968daf02da43646cd82851b2e1a34817807521b60ccc19882d70176182c1418d990d1608e439681a90ce60802142c68d205e01d486d90430509436686d85a70b36) (ReplayFast.packedGroup 6 0x18f439f86d902b244ec8e891470bda3414625839519fe15742a18d08a28f06241f780ab014a05648a351d18c7a1cfc36c865f03120fbc05080a502b23fdc89483d105f60f841f281671c02359c0b9804f011d451e8c78e0922b6376a25cc5ed097144ee31d873d0c4646f286cc0ab014a05642d1859b1c0a381c29485ed174e341467f82fb0aba375c8a38d089bff06241f780ab014a10242068e031b8e026431d863d0e7a1cfc317865f0cfa1b642c483d1000a454c6b0cdd7049208d46b0823b010d162605080a507c20f946ff8d610492013c6eb913b012104c60ac85a30b360df41f983ad0b12445429481311bf6370c6f9818b0a16026467f8cf90c7618fc2af873d0e5a1b7c366842d09524672098c589222a0eb41f9815902aa169c2cd8189013218f431f86410e7e1cb438c865f0d9a1bd48ce8449018e474403d83df003a009c056826321b20bc409851d18c7e1cb4366863d0e7e1b642cd837d0b4614a41f9815923a246448eb90a50a160f446abd15b07ca36f41248d56a3af0fcc0ac859b06fa168c29491d10c7a1cfc36c83ad1c1644a41e882fb07c22dbc1de8e00a3a30d4c1c48e091c1617b467f519d86fa0e341c8834b06a646ec8528e0a8b130eb41f9837d02b2168c2cd85891bf6370c0c5919d1be614a4285809919fe33e431d863f0abe1cf439686df0d9a10b42548390a33b02ac1f984091bf20f6630b83d92325425e6af82491ba516261d683f306fa06242c48411013218ec31f873d0e5a188c366919d0892425c8e88133028201940028031232235ec2858d6aa3a302a4052812b239f009c1ee50978312026432087190dea18f439f865f015602940ac815521b245ec8c78239089a06a484b8d80a33b18fc39686cd014a0eb41f9919ca35300940a4812aa34b052405491498b4e166c178812ea28318f431f873f0e5a197c3668393071916260c483f30132102405583f30c7a18fc39f872d0cbe1b341c9919107b314042c48574872706240ac800906a605a417d917c82b302e40ac83d9224a45048098392a283409c1c943d9a34a05641ec839305fa130c2d3859b04ce0cc423082f4a17f0264830811c87b3056488a83d90726191613a832d066215e42be833305ae15fc280851b229245046e3439387b246940ac84c3072644ca1ecd0bf234a056425f84c5098611241c983f3075a0f648e68df3202637842c0842d0dc61b9c39686b50d9a19141c8809902be46a28e6c27323a10f661d683f3217e46940ac84bf098a130c224839323aa37cc8e6815f013246841ec51cd8b360df42d18529239a473a8eac3ad07e6474413a826f1ba6370c0d891d5071a0d2c1a991bb1bf1475636486d10e7a1bdc36f8677085a080c2bf85010ae542fe10a90bea3a70b9c19851d187e615e42be857f1f3b14047ce51bb80f60f7a85fc39302b244546f990bf0a16409c6e150bf82b246942618449097e13141be91151be60eb485f83d90802166c2d185292376473e20090a91f3b0e447ce842c87b310041be863f0e5a1b341c6839106960f6485250bf875a0df40ac91151be610042cd85a30a52469425f84c5098611241a9838d0d921b3439e872d0dbe18fc2168427079642fc8ddc15f013142fe2bf8bc10ac6472a0acd1a5081637b41c991a5081e101c85f81592026123c6fc51a18c7e1cb4366863b0e7a1b7c1d6835323260e3428584491b7e12f42c091baa17f08540acd1a502b2101c8d08def234a103c2cd840b0b4614a46f98549217e2ee28d0c393234a103c6f98159080e0fbc055815f013218fc39686cd0ce637040d8850b2326081c8d08df882b34694207839302b2473c88590131ba5473e8d2840f0bbe17840ac858d075a37cc203840b07de02ac05281550b46166c2949099046a08ec1e4815f2396473628591a91b7d472e8548bba87930f246f285811ffd42660308dcf1b7a142c84c415982b2442c6e84159872646942078df3080e102c05580a50b46166c2948159239a472c8e78249204e374a8e7c393204e357a8e5c3e5239547366ec90a51bf208d4854832d05322eea8e5cb89171e159c5c34159a34a0fbc0af815b239647240ac82491ba105668d2840f1be6101c1f781591ab1472e8d2840f1be6101c1f781591bb14726017835307ca021431986310e5a1cfc36686e1225d0e4e05c8392a38f0b642a48ada872746948488392a38b0fdc8e1d1251fed469e1d78426872746948d383ef09860fcc1c9852588ba380a1e3c2730a490e4e1c991a705f60f1c1e68b88a34f46948d3848f238336d470151bfa372130c22e8e06a227099488951ab831246aa8dcc40b081e381a8d3c1890132469c24791b90c761cf436f83ad042a37942c08497085146f60028066a377131421651b9a34e0df41c98189091e37248d7d0a52295469e8d291a7235e382c8dac40f2249469e8d38deea35f0e4c0c480990c7e1cb4366863d0e7e19f432f863b0e7a1b7c31182fb234a454c1d6912f071a0f2c1f2844922c21ed411684c30476028420780911acd469e1c98189013218fc39686cd0c7a1cfc33e865f0c761cf436f82fb234a454c1d6912f071a0f2c224822f098606c42078dcca25f0eb41c6912f084d0e4e8d28393212301ec6e2c40707b50e4e8d291b1072636d48504393a36a06248d280990c7618fc39e872d0dbe1b341c9910b1bb2))) (q (q (ReplayFast.packedGroup 6 0xf5c2bf84d7085a153c254870f18961d1429f872f0ba6342a7fdc409014202ac05283ad0262026431d83930e7a140436f85750afe10b42148d611bf237841f283e11ffe357c84e8df487b7028405581311b9e36f404c91d90c76140439e85750c461a1c2bf8067050e00bc018823b1ab23fec6b6413182620f6c1f783f307ee0fc48e147b385f617b45d3460f8132355c31e43db8262099402e81590c1e0f6c0c48187204e031c8978d89015a130c234807500f61eac6fb8d5f1bf2055c8e443dba04e183c09883db0f66449485d8dfb1b6a37da85dd10b02b2200c26191bf20e636dc17d8ba10a9247026dbc45d1bad200e7028ddb1c1a3f0417d91451c111ece09883db013218f439f86d9221605643d9880322511ece307911302610f6e3078131221605641d6915707b6026431e873f0db21ecc6e98df3228e43b23d9c63f0e5a1b3431e873f0db2197c098910b02b21ecc261844920e60e346db800922f11ece0ac8e0d1bb61ecc8a38e0887b704c4132910b21760f6c6fd50bb875a130c25f8449098a47321edc1591bb642ec17d83db1c11455e3078131221605648ad80990c7a1cfc36c88031ba637cc8a38df900f6455a401c60f02620994885805d02b2055406380ad0f56200c2f69116a3130f943eb515b82620994307857d0a02017406380ad00f60e4c04c43db8f560f6a307d0270c1d45462068deca28f0d4c8ad513f871a00241a981211b1d417e6828ce9095232ea6ffcba7173612a45c8460f9bfe183c0c4912f081637da307cdff0262442c82f8159013218f439f86d90c1e44a66e98df71be63f048a38df88c1f04c4885905f0132190438c86f50c7a1cfc32f8dff014205648d284b90c1e0bec5d08ba70a92159c5cf85211c0a101c701460f9bb6102c6eb44b9a21601742f684b9174e12dc22482fb098a43448a88d83029204ac0d080c90c1d37fe6ff81891bd537fe82f8159013244fc31e873f0db244a46fd8df3080e37e41a98dfea25304c482f80990c7a1cfc32f863b0e7a188c89f83ad02b244a417d915982d200040335129a216376c2038db78c7e1cb4366863b0e7a1b7c88591291b6e376289fd05f1bd602641be84a3082202940ac913f05f62e9c8ac85ed1c020d5c1ee513f8c821c6437a8159225217b4899c4c7096d417e098910b02b2103c204840d225e417c1cacdf71bae380c17d80990c7a1cfc32f867d0db20e52897c189031637ea82fc099075a1024207813104ca442c31d83930e7a140436f85750afe10b46f88409075a37446f58d6182b2450417d84a9174d0e4e31f872d0d9a18f439f865f232646441c98df88263409c09846c9a0be02622c4c2fb072b454c0b3849f07a104c62c483951b8604c40ac8d61098612fc88a8449098a37cc89985a30b360df41d683d50a1614a43648cff19f21cf42af86df085935860ac840b081e101c6fb8df31bf2142c1a991931bfe1b2c6abc73f0db10e561ca858987de0fcc1fb83f1222a3fda1cac131072a130c22e84c3089244540c480990c7e1cb436683d51b8e46ac2308d8c87ab0eb48ce4395831204c40ac840b081e101c04c863b0c7a18fc39e873f0e5a1b7c36c86cd072a371c6e48dcd06a6355c89743958312026431e873f0db219f431d873d0c5e101c20580ab014a05641ca83ad2372380c2c483d507a215240028d60872b062404c863d0e7e1b6433e863b0e7a188c2cd840f0b46102c2948407015205641ca8e030b1237f68de83d0872b062404c863f0e5a1b3431e873f0cbe18ec39e862302b20e5417d8169173e0324004800101a2142c1c680652312364a1cac1890132465c894413182b204c41ca91d11bfa37ec6e18df70316017c7e08df9222a37cc04c863b0c7a1cf439f86230db237fc1a5800b237a0e9c89f51d187ea0fc48374dfd872a04c40ac911523b6017c6fe8dcb1b9a17b45d3880305f636f48d4c2632277031c0564dfd9f82062404c863d0e7e1b640ac913b23ae474417d8ba7235206240ac863d0e7e197c17d81690192017c6fe814923bb119409551d18c821c6437a863d0e7e1b640c4815923a244a28ebc3a700be06241a5800b227f46041cf513b9f8218f439f86d902b244ec89f82fb174e37cc8d4d15b23ad44fe7e0805f0c821c6437a863d0e7e1b640c48159225246a42f684b718964774131913f05360f4420f8d08a3bb43441e883b307c237528edc5a30b36381470385290bda33fc5d38d051002157417d8d091bae098c14d51d9813218ec39e862300ce000c805429b80f208d414d80aca1b3031c0d043958262056405280ab07de0e546fd8df703163f042068df91be6026431d863d0e7a1cfc31786d91bfe001486c8dd3228f15241f183d4a1b3092411a8d5f04760f940434dffa2b60f446e983e50492357a1cac3ef026205640c48dff013218f4320873f0e321b6437a90d91f820e548d2914723a20bec8ad8ba723af17b470451d1a35217b425b8419191946a67048ddb07a209241f28d64a28f04c40ac8dff07de062404c91a521b218f439f865f0c821c6437a8fc1228e0e541d3863f0e5a19cc054834b0012002c0b482fb235211241d08501040546a60c483ef015602a405291ab097236446ed823908ca46a28d2c63d0e7e19f432f81891fee44a48a991d0a28f06241f78dcb1b92373425c844922a246946c043959f82) (ReplayFast.packedGroup 6 0x554297840b100612e41e4452f9c0e375c2c082fb1745112e0de81310bbe1784069858d072605641ca840b225e05641c980d30262177c2f0858d037a0e547e080ab014a112c6f98df90b0234047ff8549047608d46e9444b82b20e4c06981310bbe17842c68395081602ac05283d7047208d40d4823b07b637341e38dca87b7026431f872d0ce605648008bff04010f5e04c863d0e7e1b6433e865f0c761cf431181310bbe1784069858d072605640aa8803078e0f267fb8ddd222e454c3378ba308360f421e3c5810bda34221cac5a30b36381c2948530837b04c42ef85e101a616341c981591bc2378c6f483db1f8237940de8d551bce17b41ca81890132190c37b871b0c821c6437a863d0e7e1b6431d873d0c4605642f684b70ae2108420f8dfc837b04c403c81bd1b7e06240ac80ab081608e46f381a90bda402c1cacd050aba3422069c39301a60e548a89124872b04c41ca864504ea0cc416b840f081a371c702818b207a02648678dd6872b378c20683c70c89034e1c9815901a6442c892840f08121034897839481a70e4c1e483d701a606240c3912f1bee05a683a8d8881a70e4c1e483d701a637dc6e186e51ba606c48c0857d0ae6028c04f857f1ffe08ec11f823d1abe42bc6d940d38726156c0ac80990c7a1cfc32f844b05f62e845d38169000e0354069852f173e135c2dd850d227a1c22297c51b2302371a225c3930792026431f872d0ce60f5c2978dd70896017c28d83a7075e0e7c1aa8dd48a5f09bc372857d0a02421a1ebc159014a02ac207840d225e371c6fb80990c7618fc39e872d0d0e19cc1eb85010aea15fc7ff828b0476448c11a82d7200e375a1ebcdc7210a421a1e4c55b026205646f08de303123f0420686e51bca0f1c6e7910d1b7e06c45d08ba7230202642a58b9f0c7a16ec39f850d0cbe1c240b4874101aa034c3954393826205642d1859b0bbe17841be83930b1a0f248098df30a5214c43878dbf0a16426c67c43c98262177c2f083930b1a0f241d6815907ae442c1ed852f225e37cc26184bf0b0214c422484c51f3914be1c983d7221605640988dba87af04c42ef85e1072616341e4837d02b2168c2cd852907ae02640c48df30a6237821ebc37d0b36168c29485df0bc216341d6863b0c7e1cf439686230d9a19cc1ea844909860f5c298917b00b614ba298c5810e1d14be2248dcd22f6019c03580030266080416b812e87af0df42cd85a30a5237846df8de91bce17b42858cfe87270f241d681590ab60e4c18882750af215f4298852f18961a8c6244393879244941c98189225e130c25f8449098a47521c9c3c9075a0e4c04c863b0c7a18fc39e873f0e5a188c32f86cd0ce619bc17d8dc323b2401c033806b0a020b5c00281330afa0e340538449023204bc6c4439387ae0f241d680990896460c137912b0725112e04c863f0e5a19cc31e873f0cbe18ec39e86870c4605646de8dd323b2019c2808001000615cc0b482010afe0c4c14543d7826237846e7918304de46c42258de6879304c40ac85df0bc20f2488583d7202616341ed8ffb031244bc6f98dd3080e160481acdf90a9234027fdc15902620f2488583d7202636ee2ef85e10b1a0f6c1d680990c761cf436f8df30b0210b424d84288cdf05648ac43dba21a37a45d08ba70abe2e8a1ebc3c90156103c1eb912f23a641521ebc409081e0f2488580ab075a0f6c196833106660b5c173866f075a04c404c863f0e5a1b34329913f1ac237c41eb915e9ac3379c2268d848cdf0df46ed8dd91b060d4c823844d0cb21b4c1c643db8812103c05080ab014a0eb40ac866f013218ec31e83930e7a1cfc28086230dbe197c2ba91610afe10b421483db1c1237ec1f282fb1aca059c3d9c173011d0f6e31f872d0d9a0eb40ac8d611bf20d4c1f0838d07b637d2337c409081e0f2488580ab075a05646e98ddb1bb20d4c04c863b0c7a0e4c8a0873d0e7e140436f86d90aea0f442bf83e1085a37541edc4a9077a312a1e4c3ad06fa04c40ac85a30b36177c2f083db0b1a14a41e481891be61c3c2c0866f1bc11c3e6848d010ace33ea337cdbf0e1e142c82943c982620f6c17e813107b60f2404c837d0b36168c29485df0bc216341d687b30cde372c6e18dcd080e0bec8d090a523951ece0ac866f1b861ecc6e6466fa3b2142c6f943c9826202ac0528155075a0f6c3378235047208ec014837d013218ec31f873d0e5a188c36683dd08220f246dd8e0a8cdf0df42cd85a30a52177c2f0858d213237721edc0ab075a04c420783db031644bc6e58de7065a0cc419982d70a7e19bc6ed453f8156029411c8235035208ec81a43db881e02ac09883db06620b5c7fd8dcb0132433c29f4ffb9ff602ac1ed833105ae0cb419984090262026431f872d0ce6377c1eb90071b910f5e04c863f0e5a1b3431e873f0db218ec39e86df075a05641a9919307ae0e3428084490aea0a242bf8227085a13146ff4ffb87b604c429fc0ab014a0eb419683330a7e08d411d80990c7e1cb433990010e1f02ac19882d7014a41e46df453f9b9e36f404c91d9230e18ea1edc40f015602941d6815907b6372c6fd918f23b2376c28082fb0aea150c5b743db881202ac05283ad1ff60f6c11c81b7089645a46d9444b8ab60eb40ac917d01320d4c31d863d0726450439e873f0a02112c36f86d90aea)) (q (ReplayFast.packedGroup 6 0x37a68018dd91b0606346ac4de59b2637746e6818d05b240446f0429184c601dc0b880d90192400c069816d08960f5c6ac90d120de37246c78d77036217b416c813515c2046c1138655139e1c64148867516aa15741034d5980ee05c406c80c92006034c0b683fd0a9236f46b68d83026a0b6408d86550e32190404c80b1206e35621ebc0d3089601dc0b880d90192400c7068de11ff2195438c864107ae02626e7c0d31b462e7c02f807923510f562a590050122152c069844b07aa0f1403d83df004e0d2c1ab8f8d1b4236a428283ab08020e3c366872d0c7e02e404c4dab80ee05c4064900301a6112c6c9917b1b9a0b6428183d7816236ca1eac09106fa4284069844b0a9605b42d3859b01720f5c03b900302e22ffc17c80c901b2098c3378dab013218fc39686cd0ca60f546f0844d20a10f5e05c837d2142034c6d48d971b4a142c1eb4b9f81a64572337c59b0b460df42948ddb1b162e7a2a5c21501a619bc2a5844b0122373a2a5c0ab014a034c0b691b91b6a101c2a585491c05373e05c83ef015602946e7900302e2009406480d90472378c7e08dc71b1a35d416c813520b9378e1f780d302da375404c863f0e5a194c6f085491b92363c2b58d769bc3364c6bd856b1b9937561f780611b7a360c16c809920c2432a6e7c0b907de02ac05280d302da368c6d48fc11f3636941238249046a36546a9823b013200cc1f290ad010d36de1d680b907de0f5c6c78d77006204d47fe466f812219bc10a81bd815602940b8802504720364064900301a605b42d3859b05f236dc20381bd1b7706346c98d8f0a6315246c141bd81720fbc069816d0a62362c04c863f0e5a194c0de850b1b2635ec2b5c2d9219114c61be859b0b4614a405c83ef015602941eb8e0b1b9214c46c7856b1aed36de1be80a502e2009c1ee84109b6740dc6b34dab81a6112c1be859b0b4614a47068ddb1b9636446bc850b0ad706c416c81350ad62d326c5cddd0a1636f25cfcddd1b7a360c2f682d9169919be05c83ef01a605b46d4866f22163e6c203844b1b4e02642f6863b0c7e190439e872d0e321b7c36686f5234644ca337c0d31b520eb405c83ef02da365c285866f1f3612e620384b88cdf034c12490a71aa512e60698da91b2e142c1be80b907de112c20880990c7e1cb4366919a8123034c13480b90122367c03b8171003244ec06990431b3e01dc0b880d91ae604d486e83ef0812103c2068df91bf637dc1a9866e8123024488a43d980ee01d403d8d5323123692048c09101a6103c225840d07de029405c80990c761cf43118b9e8123034c207844b081a10241f780a5097202e42cd85a501223694704900302e2363c23580c9089a33045c8831f0a0502461ec80d3081e112c1f780a9014a02e41348091200605c401287090a020f5a387c44d22c51c262d3859b05e6083a048c0d3081e112c1f780a1014a02e413483db07ae0f841f285011b42354c2ba804f052e02421ecc0d3081e112c20483ef014a02e438780d3081e112c1f780b904d20f6225cc0b904d2034c25c8d9f00ee05c400c913b01a6410c6cf807702e203646b9813521ba05b41f78409081e10346fc8dfb0e1237da5ffc07702e2006489d44b981724454069840f0896103420483ef014a09a404c863b0c7e1cf439686230ca612e45cfc0d31b46400c0b88d8d01b235d4574c031100704d403144b981a612e46d28e09200605c46c780c901b211348b18d768e57034c207844b08120fbc05284b90e1f36947048dc9200605c46c780c905b2453a384c3cf0cdf0eb422680650c8b0e3430bd02d0c4514be0698d9f1ba601dc297454b81a6368c2978dd68a63034c6d28dd90a5f41ec0b844b981a605b41e583da889706340c88d912006369a1edc3ad07ae0264280863b0aea1cf42bf918c87af185c8c940d38172034a1e4cdc31be6168c2cd85291bee142c67c439582e6067a1c9d12315d106f66c58dcc82b308dc11d8ffe8263026431f872d0ce618ec39e8687200e460418d90de81a704c40ac85a70b36034c1f783f307ee0fc48e88ff7238a19141c98fc1216237e46e481bd23610e4e1f983f123a2424470141bd85f2363c0b4c2fb05b22b52069c13101a60bf409885df0bc2034c2c6839302b206f42258169221614bc1ca8581078e2e8c40182fb1b6e130a1cac0d302d2442c0ac83930262177c2f0858d037a14bc0c480990c7a1cfc36c867d0cbe18ec39e862302aa0f220b4c44b037a04c42ef85e101a616341c98159072a0f5c0c4818702d244ba1ebc0d3037a04c42ef85e10b1a0e4c0ac83d71be6370c29785810a6201e42808fff201608ec87343d781a6026431d873d0d0e06f409885df0bc216340ac83d70b0234245d1831705150f5e1eb807901a6026431d873d0c4605641c981310bbe17842c681bd072a017c2258dcd07b6019c1d383af1c020d541ce844908ca46ac6c943db813218f439f865f02b200b40008003005e05941ed8d6702e608ec04a43d781a6026431e873f0db219f432f8159072604c42ef85e10b1a06f41ca8fc108960f5c2618dab237e46dc2348449235645da225c1bd0262177c2f080d30b1a0e4c0ac844b221614bc0c484b88a5f37cc6fb8dd30b023f0481a44b98132190438c86f50c7a1cfc36c867d0cbe18ec39e86232216028409885df0bc2034c2c6839302b2) (ReplayFast.packedGroup 6 0x357c0dec3e5010904c604880d3026201ec0de805d22fe0a246e2844a85133f0403d80d305120f6c6d1428980f60a4414483dba39e05c21e3c58108510a260698d9b1afa36a405b8401013218ec31f86430e7a1cb437b86df0d9a1c6c14491bb06960d5c6d083ab071a112422684c31b4d0a4606990031b3636a405b8401013218ec31f86430e7a1cb437b86230dbe1b3438d82892376009c1a583571b4200d41d5918a8513034c6d484011b3602dc2ef85e1080e16346d3856f078d06f609880d3037a112c203854a837b02440988fc100f60f1406981bd20da368c6e380b7200605c406c8708837b0244098817f00f60a240b88027037a0f7a144c17f078a034c6d48d9b1b2e141420080b7097246ec1ab8da1075647620bfcfc101a610248dd802706ae3e346d08d9b1b4600d41d580b702b3019c311873d0c760fcc04c413181a605b4098815922162e7c8018dbb026205648858b9f00ee05c406c80910a4a400c144817f1c06363c6bb8031026a408404c83ef1ff23554704417f826205648858b9f00ee05c406c80910a4a400c0bf809907de42841fd83fd1aaa38320bfc0d302da442c1eb863b0e7a188c0bf854915d235b20bfc63b0e7a188c5748d7a82b30a24098809101a60564801817f031a112c6da8d8c82ff0244098828902b201dc0b880d90a4a400c5ff813101220a240ac90030b4e166c17c829107e243a403b817101b203242929003013218ec31f873d0e5a188c3298de107b614bc0bf8d81100635aa297c0990c7e1cb4339863b0e7a1a1c317823b01a605b414390010aba448c80582050796000c0d582d9010e35fc1258d5087b736146b7856b1b7d0a4603b817101b203248018d591bc905660698da9173e366c6d28da31b2e0ff40ac818d089642c46be4159816e01e4069816d013218ec31f873d0e5a188c3438673052235f416c86c9040215740d48158852302dc03c8291004a08dc11d83d58b020a1a148c05f00f2034c148912d00c636540168035036e00ac1aa8da08523017c09991dc851304c404880d302da0a248858b9f200614946dd8b9f00ee05c406c900306fa42841ea82911b1e35dc0188135013218ec39e8623075a0192148c0990c761cf431180d302da400c03b817101b2408c0b98291239215246d943d5973e01dc0b880d90192400c1be90a101a605b41ea80990c7e1cb432983d707b615248bd91631af50f6e6b6870f1bb50f5e2988d9287ab363c6bb8e09026a113485f42898262099414481bd0a950a26048813104ca01dc0b880d901920094801852505124014098809104ca01dc801852502e2009406480d905120df485080990c7e1cb4329852f02620244132900300ee05c406485a70b360be4292837d21420f541eb90e904760df42cd85a30a5236ac8008fff0a1642a418986c887af447c6c28d610a050f561328077200614940b8802501920364144837d21420f6c33791af07ad0a2605582391bc504c614491250512152c048828907aa04c403b90030a4a05c406c80c90c2a130c22486e51b0235ac6e48135023a195438c864107e20262372c28901220f540988077200614940b8801901b2009c372857320fa1c22372c2890c2a130c224809107aa04c403b90030a4a05c406c8d5b04de032428086e5210a06c433b91810dee195c1f88d8f05b2048230ac09105120f540988077200614940b880d90e5605fc6c08d6b1b9604d430a904a8e57024414483d5026201dc801852502e2006406c8d5b04de009c372870922861cac0d88501230242141fd86771b2235e437b82d9026a419a6adc57d0a36371c2a587099b1a1c246ba46e59ada1c246c1413181a636946d18d971aaa034c6d186e51b3206c40b68d9b016e112c6d39069230204c42b9857f1ffe089c2448ba687ab0a24892828907aa400c2a580910a4a01dc0b880d920b609bc1ed8bff9b921cae6c78d770e130b6409a901a8a97034c802844a8a4b40dc6ad43db86a60fe403b817101b2032480180990c7618f431f873d0e7e1cb431186090ca619cc1ed85250a5f36046b58ff522c5149603b817101b2032480181b1001a00c46b4851d85b2401a1edc07702e203648018d6d15d2360a1eac28901a63694892809101a6366c80280d31b2e416c1378d9903620fe405b816d08960264805863b0c7e140439e872d0ae61a1c36f86730afe0a1c1458201044e0c6c1d6842907962e9a144c0d3014a0fbc207840d0172112c132900302e203641448d8d1aea00c409a904a851302ac052826502e2009480180a9051214743844291817235b46c1803122c90a26052826502e2036480180d3081e112c05c83ef013218ec39e86230512363c5748d7685130d4c1f7809101a6103c22580b9015602941328171004a08e480180c901b2375404c863f0e5a1b342d3859b05f21694206846b204605b41d68db70e560f6c1c6850122460e4c1f28d610512089c81b81991bfe3592132c0d31b390246069816d012209946cf90431be601dc0b890dd004e03646b98135052215246fc8fc107be37dc1f78407017237ec1d6818f1ff90a46132852f04c6374a132c0910a960a44885826517fe41cc5cf42918a96034c1ea829100f63f041ef8da3004e05c2148c3d50122152c069816d0b4e166c6e78077200605c45ff82f9019203641318291098637946f485490a49)))) (q (q (q (ReplayFast.packedGroup 6 0x42d46d88d711aba00f405980d884cb091c6ef407f805a05542d3859b20060bcc0b685df048e178c1a4807e8493003487286768263408c0bd8173206e400c0488d411a6e431c6998d35031a00dc12480830c621cfc31e81308493024411d823f21d234fa123c21f043101fe1c983cb1b0e01fc16c8dc080ff01fc572402d805a085c10cc0911a85081e869822e81a701e47ca402d9b3a37ac6f7802d091e034a03fc07f062e2c6a0b8c0bb0c0d05a6205852882bf051c29b807282630fc485940d38bc6169c2cd85df05e20d241c9407f95b6099456a402d9b3a0244069807f005a01e41318235047609241238189043e02446a580911a9e0ff4098407f805a01e41318239049202442d3859b0b4a05a4207840d00fe369c6d18d9f1b4a34e46cb8d5302be0f9417c8d7d08d60b642268b0a80ff00b40b4840d081e01e41318239044602442cd85a500fe35146fc90971bf637dc0af83e509223624235844d18e105a603c82630472006c14d857880ff01fc016807904c608d411d82390492091c8d691b302d2057c0b88dc91b1e380c6b18e0905b2034422680b50a0505c68d6859b0b4e0be4124807904c608e40d482350476091c0b880d1040e124414a8392840f38146dc8d6506a600e41f280b5010e00348b9863282e345d46a883e51702323418f8b0c82d302440988d4a82bf009400d85a70b360bc40a581288263024469d8d3300720f9405a80d9a222021a016c5a30b3600b403f915d0312061c8978df91b86374c6f98d89216215242948df70792142c0af8bb880ff01fc6cf91ad089501fe8d6912e805b024406c813122ba05a410c80d30b4e166c17c82fb005a37246c78e0b0362034416c8ae115b617b42b38e09040e102c261867708921bdc32b8120805b0bec1be85a70b360be40b880c5005a123c5d083d70a920b646e6402d85f61e3456a8adb079a12441eb8549079e03446e68e0d237206c426184492356048432a86530e321cb430886810cc200341148163005a01fc11d8173011a359a10cc09101a6166c09885a30a5205a48ae85a701b20be417d82191b92363c70590a505b22b6210cc169026245742d3859b01b20be417d821f02e3024469e8d37238e353a0b4c13122ba169c2cd80d905f2024469f8dd31bb236f46c18ddd01a20b640b4837d02e2102c26184490242195438c8675043236b40bfc1ab040105c66ed916f0bda2cd20b4c5a30b36375c2948d8b091e2cba098c5a70b36036417c809104d204c40b68d9f1b4a34e46cb8d7d00b2031416c8169081a02b40b883d882d3365c6be82d90b3616948d68da308d6369c2268489163904c606c813102fe017c1be840d1b6a09a42d3859b05f205a406280ad00ea0a246fc91712312357a144c2fb0f1a1eac3da87a922ea0f2c16c8dc882ff169c2cd82f91bd616942cd91ad08d60bec0bf9175051237247018e0905b21134569417f87262b545c8817f033621b408c8d86851345d42488dcb05b22b6c132c3cb15a105fe56a8dff1b960b646c841698b4e166c17c80911a7a34dc6a28d4d02d104c613485a70b360be40488d3f1ba637646de8d8300b2031416c8131081a02b43cf879702e30f2c3c941319b06166c2d291ad1bae11ac6ed844d09222c7206ccdd101b2457410f80910b46166c69e8d451a96353c17d8549174235348588529233e352206cd1151b3a103c6f78df107de031c6e8849101b21cfc31e86cb0ce21bcc04c813102e2112425a84c51f420f0c8514171828e016c8a44131892210341f7805b012234f46a28d4905f60d4c5d38131096a11240a48509025d04c6254813081b3124420683ef0db205c406c8df706a60f441f283e11abe37d402183be81b30fbc06c41718db219f432f8491012216246a2413188460e3206cc6d90cfa197c248858881a7087c6a240918122409c06c80d30522024206cc09101a6442c06c83db206e40bc13280d301220f6c80980d900ee09c402e9023065a0cc40cb80ad081e0b9c0988d85031e379a06cc09101a609c419882e7221604c482b91b5173d034e048817f00f6034c8018171004e0f7c055871681a705fc03d80d90262025c04880d31b2e366c1448d9904da0cb4198823906660b5c014853f07bd0a2606c80d31b36365c0bf809105fa04c404b809104ea102419683310af20ccc16b857f1f7905fe0bf80d901220a2417e44b98e3219320bfc0d90262025c04880d31b2e366c0bf8079201209b411c823b065a0cc40d4904082ff034c6d28131012e02445cf8d9904ea0cb4198833305ae3ef4803857f0cee15e42ba86f7081a140436891931b4504c6048813102fe0f6c148d17f202505fe09880d9012205fc17e4131812204c414890270a49099686b868c826302440988271065a01741328077204605c486a80c9032e02b41f78099012209c419882d70c7e1cb432984b9220e046a25cc0d31f750f6e8138090826302442d3859b02620a44801852505ea4472148c0b70122034c87942898122400c13a87168263024409890db20061c5c048413181b2034c6cd8da51b2e0fc40698091013240f431f8b9f1b321cb413a86730a120cc206cc09101a6169c2cd8267066236bc17a409181a604c46cf807702e2009c04883dd1bf1024606981312086367c03b817101b235cc09a902302e6024429290dd2182189439f8631206e) (ReplayFast.packedGroup 6 0x24609980bf016e02440d883111d5603340eb8f0b009a1bbc1e78505034d0f3e02680bf06660f3c075454b9f5207ea28ed09300cd141626586c70bd513661aa839e877705cc07940998776013411683d91d5605cc04c43bb9e1602dc11e86d88133033428e8031013105360a683bb01663a121ddce47043a141474286b51e15053605d814d0776391a0ebc1b1047a1b4401e90bd045619fc33590cd0c1a07640eb820109b20a942e183370d721bf489e835186a213b21ddcf2b043a02fc099804300e60eec1e0854b047a3c2a2a5c0bf026606c411580eb0cfe0ccc0cf81811d563c2c7b58f65019a00f437a414d817605321c5c0ab0651053679586e50299096e06b8128829b06c40a68e19047e42f411585010cfe446483190cd0c6e080416b825b0a7e388c0c380d1023a42e4224838b07de394c17c834b06aa003401d8e5084b738642a5825b1c39053636e821d029a3ed406181b104ae1be42828333217a08ac0cf867f02e6433410085c30a7a1514742883d108a1b542678f908dbb3a1411f81b10db91be636880eb047e39b236ec22b223218dc7558e850dba096e01b808284af096c2f482568dcb3cac37281b1017e1d0c0c0823b01d60ccc0cf814d1c8d1bde838822a8deb0d3430646e58dca391a36fc6df084d1bbe02680bf04a61b9e0c1808c8dcb1b9c37246ed817e4132375c02501be0b3c0fd46e7808602fc1e746e59e5606c4115867f0c961b7475580cd0dca087478546e5807a03ca36ec1771d551b660d680330456465403146d78132018a36ac039035a020c87a822a8da308f40d680ea8d6b00e40d6822b223218dc35a435b8cde0cda1acc35b06b216ba366c04d0d8f095482646c38cd619fa17bc17505ed1afe824851c8d7b1abc09546b582f2020a116c04b04591ace11790b70d591abe2e682f085ef033417342ef85de168417b408f811e3d02143c3cf050d14be846838e811f3cac04782d70362401c33890b7045e14bc7ae46218b721882355c05f1f5d057e02d815e8d3f02e48d3469987e64642344c0911a991a1639a870a8d071cd434f467d8e6a1bfa33dc7410d091836396860c8cd71cb4335464b8e5a192a33bc73d2299181639e86048ce71cf436b466f8d7e1af2334c6bf0d55198e35f86988cbf1be4375465d8e4e1c5232bc7270e19195639386d48ca71c9c38045998e8a1662326c7450e0d192635a871c8c871ad437346418d6a1b1a31fc6f70e3518f638c86f48c271cfc30946098e7e182231dc73f0d8518c639f86688b331ca42cc44a18dda1282309c6ef09410036309800c8c1b183400646098c120032302c6050019189e17d8189064508c603c823081b7014406d409580ea02521eec07b07b9083e02e820e847301e411c423380f208ca11ac0790469185603c8f92846f01e411b439f80be0e7a094c05b025104be02d812e80e70164039408d80ea0232049c075012504b602d812c8257016c095416b80ee05aa0b7c07702dd0e8602f83a08747017c1d1439d80be0e72308c0912075181e1ae8fa6877f01241df458980ba3e022b7c0911a8d15ae0488d408a4b024469f4509812234da1efc0911a650e060488d38845b06041ec408f811e3d72075c67b04550266312873f0c9203ca047c3df011e14247a78f410a7e016c04c8e931dde389c7348031036202dc11f822b0cfe19f4341872d0e7e1bdc31386730d1218dc28e90070506020c09980eb063204a40138380813314fc02d818905f608b40d8822f0cfe1cb404c81290266149204cc2fb036208bc33e873f0c7a19fc39686730c4e18340c4802701920b9c2a580b7013242141f785010ad605d4018800d00ce0e1c1d3839f1d1d15ae28083ef1cae00bc0068067070e0e9c1cf8eb28a9738740ba8e18845b39c474e823f019a05d4116829b02c514fe02d8141203914267a785091e8114c602590388a13023c1ef8f2b0362142409981410a4a1cb433f822f0a5f0bec77c45258c4e391c755851d816e4302284c1b100b604a40978013004e032406b83951d2614240c884611e0114267138031016e06c405f807500b6420c1c0c1b10cfe19f4396873f0c1a189c339863d001a019c842809907020e9c28083ef073e3bfa225c30704b10e5605f80750f660b9a047cf4f07be112c7a081b100b6030c0a381290192035c04785091cd23a4c059823f006e08ac33e86830e7e1bdc34486370506020c19983948a1306c41738e8502ea3aaa282c23f047a39b2047c05b028e04a400980c9003e06c404781731df20b9e0c482fb05ce058a047c0c3011d112e78c8eef03120bec22544ada0ca19f2225c05b028e04a400f80130192035c74e844b1ce202cc11f803702ea43dc116444b8186023c061817302c6198c38c8681210208b21efcf5d1e563d0477c81b105f608bc33f872d0ce6147476a43db808602f481c43d980ea02fc04743d789fa0dea1e7c07521010e961e783a50c46140439e908e879f018c0358035074e44c47bb43cd895e12b48908324879313240d042f980be0e92173c22f053743f433142918dee1aca144c189226e401c339872d0d5d0996795816d85b23b52098c6b50db9036639e865c805b00b46f7407fa00e089c81f402d9bd600b4811817b206e05542d3859b20060bcc0b685df048e178c1a4813107260f341e5807f2216361c0c682650422)) (q (ReplayFast.packedGroup 6 0x42f433c827f0c9215b237cc6f90bb135d639886fd09d935ce21b85cd0b5d35c63008fb89adf13442764d6d86da13b26b5cd6b0ca613bc2c785950baa3f941624d6b8d2e1cdc16285910ba935a615a80ff05a5359e2ae84d70a99359618d83369ac70d2413c858287573da472583ab1edd357e78b8f2b0a923cba405c4d109de1c9e39387048f571eac31f47af80ea01e42ab81f504bd1eae03a8079052a1dae0f382568ebf079c16a463f8c7e1dac3d781990ebe12643d5476b892a1eaa31fc76b08f21dac0cc863f0ef61dc403a80770fca02046af87fe8ed718fc3b5880a9abf056c7334d4d848639d23b5c76b061217ec6a685eb1abe028c2c58d6186620d226afc5fb1a9a17ac6adc53b0ab11e0e1f283e11cc11dae04d848103411d9e08c8ed68c7f18fc3c18d5b0ed6125c3b34d539cce0904773479b9f1617c23c1c1990f061e6a3c3c5530bd51e0e2dc8199061201d403b818501d2043c7f487868c7f127431f8783092a1daa3c1c07500ee0c240c280e9021e12546a987829abb1cc434982849ab7127c24c87d69ab3194c34b4d4b860e01d403c82991a95355615280ef05851e5e03a8077030918fe24a87968ae315c431f90b89aa743841424d51863e1a8a6a7c7310d2643ba6a6c0a300f60cc40164a0b844e153a2e2c5c51415202e40584950ffd144e28985ae9a97155412e4d49844e0c0c2a786a98cba1aa26a3c4d109dd187e2dc861e9a8b3f443a441c5838a0b7230fc2dd0bae071630f873a8387070c0e285ae9a8713242604d418356181204cc355013134fe0c8909e9a7b16ec2f84d3b881a0e8a69cc04700e51a96352872e9a6f13447c84d3589ea34ce7c785d49a4713442794bff8b06186c39b4b9f8df23e1a1c8c4cf09ae2d0a173c3f3075a0b9c1c841bd805e06f2041c62f01052cbe87c8632963b44140414ae980f209b40564ae181c63e3256ac6090c4921b602a802a8f67030c0a980728f53138c2e585ae8f3f028404f8578895b0a0c2568228880b102c1d1435d880a0d723c9c2b1061a0b3a35dcfcb0d751e36113855f1e891d1618f8ff08e83133c277473f8a1e1cf632686fa8e6b079c166472d82120b3a395c5fb0bd51ca62af85f086bb0d741cf45f78bee17aa393c66305811c763988fdc8e3717342354719860a07bc16a47158bfa17aa387c2a506360b72386c3050bd51c2e15882d08e130c1416747078e62175a380c5ff0bd51bfe27084df00551be687583368deb0a9c18146ef836e08ca36cc7330e251ad614a83488d6713442a8468184da0cc229fc075017e02b226cc35507660e72234c04f20710c9617d8324874b0e941cac18707290e961d28ebb031e3bf21d2c18d0312064475e43958316062476e4323a02a1b2a17bc38f05cf185c033422f81c605ba08dc18d05b2046a103c35508d21ad20b1c0b500760fac043406b80d63d0206cc04f209901ae17b806a811f0cfc0d3406b9df2023c0358f2b01b2409c0b1416d89ce16ba0b1c0c702c604cc0cf81731eba06c40c4820705ce032406883a51daa0fd409584691ee1058e0d881631eb9036681381b11eba03640998f5d02da06c4063819f02e61bd20b6c1b105f608bc34086b103120ccc19182d702da3aac09480cd00260e521d2cf5d1ed60fcc1034387878601ca0b1c2fb0d66058a1c1c36106be16ba1a2c30d0599081e17d820680d701ac17bc0b90df1099606680f2849f0d1c1a285ea80d701ac7a041d785620b32048c3b900e501ae795808f0df202440354099876a0e7a048c1d704ce0cfc04886230131075e133833f03ae44b43778f0a80d73be404780c700d5057601783af07d601940abd1050109036617b8e8480d71be479581b1011e0994035818901b23a2c01780630c46189481990c3202e401c11782d702ae057429f80f31d6103660c481b1049e1d0c75880cd0062018c31186252186405c117815701e501ae0478f2b0df209940d880d900d608bc17d8e8b005e018c31186252066405c80382d70db214fc758406b8cfe42dc84990cd221e018c035908507de00d401783a70706140474684d91d1d03660478f2b0df2099406c824f00ea016c0d887431d62033401880630c4640cc33b8605210a0fbc1a58387015a3de413483a51efa11a42018f7a81b306c417d80d9045e05cc33f90b71a46424c866910f225a018c035908507de00d41d383830a023c4426c8f128db303341e742f785ee3aaa132c1b104ca3b6c17d80d9045e05cc33f9093225a018c762802f0db10996132901b05b23d7236ccd231cc5093e11d824f0db23c3a37cc08f043e391a37bc00f20711bd617380cd1d55189e02d80ac84cb06240c38eda82c70ccc31382d70a7e099206cc0d90c46018c000800305cd036617d80d92186058c003822e8ddf0304026824f2099058e17d818902c51b0e0d6822b0d860762372c34d0719023e0478f4e8dbb04ac013839c811f023c7a046d585d60b8c2d746c784ea3e8a047c08f1df11ad6205839c8cd70a9c17f450587d602121e7c17501e50ca604f832c84a7095412985ea83af0244311414d80520dea075c2750af5023e047814d1e5602dc0d88e85047e00bc11586f70cfe4464849863700ce106c8cc409980c600bc7424091836240cc10082d70651023e0a680b71e5606c404780bf013204cc0488743030208ec0cf833301d5) (ReplayFast.packedGroup 6 0x390e18b8fdd1fa619aa71cd0e3050936b62da8dad1acd37f67118dfd0e9138ce87d85d89c6310242bc4e278b6636b26f7c2951bdd388e2dd85630bdd317e2af856718bd38762af8567158d0eee1dd8730998b12bc6624e0d8ace1a8a705c3850a1938262af82f69c0f0a541304e059aea3192701c55f0d45380632e874b0be137fe0fb84fe9bfb1ccc7ee4dfb8ac634f26fcc2990f0137de0f584fe8efb006c3be4df58b663e426f7c1eb04c137a600d87609bcf157c6a84de3863e41ac87f85f09b1302e46c447458b7e1d126eec18920551bae06b86ea9b9716ec6e54d91817236426c3c34f1b0d0b9e05c82e6879f02dc7de408f818e023a043c0cd079d00e601c80868a0b02d4282426784ce44ea0aec0b502b9057e061815e8eef0fc43bb4d8d81ba3632396c3050e59375e18d8fd88f5f02c48cc461586161eba135c26b0c29371e1ab84468017142c0054dbf813e02841198029237536de205845d09b11b9e05f86e69b5b1b642eb4d8f8b5a0bd2005c00b1b1d366e2e085b70b7a34a26c2c74109de13446504d7f9aea318c2ae8c689aeb158c2af8c5c8e7f00bc39f4b1d89ca00aa17bc5b305ed1e062ff858c8eef0d3c1f083d08ed3146c6c2473f81622c7403140e581ca3e322bac30f0bfa36fa2b9c573015615d2380c4cf0e82158c39f43c180920f0403946f7834235c40cf44158b6a133c6ba85d487af142c10142f79fde17ba143d00f0405046e869822880370164143805b00360eb4710401b9b8e046c0998287074e016409a8dd7003611242268d7f1c91006e02c811b1b8e04d409983a7013a0f5c71682f71b5a067c2658059043202a4053801d001e006c1bd846d09f61f542f58183061e38543bb823307ca46ec1208e3885ef0e9c00e800f082a0dec27d82f6882b0ccc02c811b1b8e04d410c83d7050e0fcc26481991c921bdc0c78e15082a093c6db8e3a882b03a42f482d508da1da4077878085ef046c0998d9b00b2086417b43d7874e007400783d685ef1c0402e80590236371c09a8e2f0266086402d8d9b0bd60d0c1778e4105b20bda08dc0591bba0e9c6e3805b1c42032c14383f30752390c20a818f089a378c71d811b0ca2405c10c809d003a003c1bd84fb09fa093c716803d01e605cc7cf8de588f6067a6f1c05900b6388405d90be882b377402c828700ba016c72484c9082a365c4048de50f320bbc1888de29bcb365c404805900b6388402e8e2f05b2378a08dcddd00b20a1c6e3805b1c42032c02e8e2f02361afc72484c9082a365c4048de38d4a20326eec3ad050d1b5e7b98f710a923d0a35fc18f089a0472143cdc700b6017c7698ddd026a00c405c901f1bba016c02f8ed301720a1c2648f6d031e0fd433b42879bba017c6e3805b1da604d405c82871eda063c1fa86d70d7e3d3236bcddd1b8e016c02f8ed3026a032c01880b9050e3db40c783f51bc6027419f81a502e61b5a6f1c05b00be3b4c02e8f291eb60b6482e42879bba371c02d805f1da604d425182870eae02a42398d428eab122c0b2474f8e9e12643aa4de184fa0ce26efc1830bd51ba6374844e9bbb017c02c8e44879f00dc1e746618c9619826edc5a9088d37662428dd3886e111a6e3cdd31b8e375a6dbc0b31b6e40026ebc05f00b2369c7224dd59c660ea47184dd3875e374a043c243010d374e1d68dc700be3d8a6e8c7370bb1373e0be90389b9b089c7c14dcb8ac614326e4c563063634f26e3c05f00b211146e2ce1b075a3aa26e1c5ad0b4211aa6accd5909e91a963528fdc9b7f15542f54db7814e016400d823b046636dc707823d1c2136f62dc8dbba0ee3f526dbc23f048638a26d3c3a91c8535fe2648db69007174c2cc872e884712743b743bb8d260b1a143c05f00b210547228da31b4e017c20a80591c8a3db402d8ed300ba3ca420c8423084204d401880cb1006188c312862b0c9e405480b905902363d6c6dd8e83050e0eec6bf428780be027400782871e9936ee02c805f1c8a00c400d8085233205cc11d82311afe3cfc11f8f4c9007016402f8e450062016c4018ed28def027437b4db98b2e16442274db79b2e12126dac5b30bdd183e30783d09b670c5c7f54daf86a60f426d5c6930581357626784ec8fbf35742ec441587520eb420a841908460e9c04e805b00b2006400782191c42390c2228e1b1b561f7c2ff8daf0bd60c1c184808d02de3854712803702ea02140c391109b5f007400784fb06f51f7e20c84210fbd36ae02c8dab1c9136b604e8133034d36ae04e8dab08e6069a6d5c0a9098136966d18e4485ef36943cc400b8016000c17b4d97815211c423e84c11b2e36a63e384950f85365e6cb8059075a39226d3c4451d51369621087a09b470eb41d78f629b430c8c0424d9f8aae17aa393c7270e81367631d83709b3702740d38309034136667248ed7026a3ab26cbc05f1ed91a86337874c8cbf197c3504d958f8204643c74d9380ba016c15882f49b2318a436783ad071a00140324d8fa0a6080a35bc6b7066d3636232814b0255362e0d582029b13109c28ec51d0dc502f602180bd00e5361e1f883e107a20dc436286da873f3eac1cf4d85881a0e7a6c1c0a1013e15f26c0c357237535fe063833f1afb13240d24d7b819a05d40b24d798166427a6bbc19122d919260c790b882830504095456d8a1615240d8900b0406))) (q (q (ReplayFast.packedGroup 6 0xac43d443df8ad614941ef512f86ea10e4223512da25a2e6c24b8b82a25b1254895c49b17013cee11e866a93d7279424d89ea9e0b0ca40d34d4d9e7635347824f679eb23d9c2f68f68a2530c6c18b89bca24b0c4c52c512386221a8a346cf491cfe090c7844525a0121a3411f85248a0b00ec28241b7836e08da890c0dd0251447e1ee84df06ae13fa88ec0cb0239446614c8260a22f09b411c41b5888e11b42cf85ad08763e1423d81b5222b04ac17a46958d2a0b02332c2fb0cc92f1613a857c8e1f16fc3874b57978a0c4c5ab5113862e0cda35ec6bd05dd3ab67569072838b16cc0e28fdc8383089c0e04af58b9643f42d74adf95be2bd2886c317159d44261898bc0a20f03346ee4acb85ea29b607085ae88bf29b41138aca88af115c22f8fa881f703ec01550ff85660ad40154b67861a0dd45b350fd856e43f2233c46708b616ba87ec2b900552d9e0878eba95eb2d9c18f8af4a10712a465f4ebb9ad20b4c159802a94ff3aec53f4801821e0b523f7c80d100212943f7443f8b9a10fc15c85ae9a2310c42578fe28beb17d469e8cfd094e3442092c5cd0249040608082d4917f16b417848ada10622d425788ac916722fc25288b295bf0c6c18b8ade8d071a0c3a450fb8b8e43da87cc0a1034d43de15c82f0838343bc18b81c0a1eb0c7c7af50f39a9e3f72876c3171bf543a62da8cd8a1cf108481b8c1ea1cb157c871c31b0d4535666ac82c0a1c32f24571811910f5437e578888302322fc286ecc27092e311286bca89092e2a12869c4d11ad9434665890cf892e3422865c5b30b6e3382864c5b30b722d526d5c1d11b55431e257903aa187125c5504ab3892e2aca860c8bd092e229a85fc355074142ee268854ca12f102484b4fc5895e3f1285cd0670ba542d630085590e1942ce0e88e339c6616546e850b186360cd27e2c4311f89382e2ae8e0aa15f1a842f850ad9aae1b82261c0a10985421e24a90868ccb03343325053a122414a854c49b1619429e2e485af163b138c58e50a59fde00aa6e8cdd109dd3c462ff8f109f733ee422350a383ba07b401550a1838e3efa21ec43d0f5137463298dd08e2716e4389479b9f9e1cba31ec79b0e3d12d689c863d0969427624b8c72a13712bc639509996560c6c677509780f6461283cc1d120f1423e2498d46a11b043c16750878936281a842c4a7095232f2841c4a7095222aa700ce01210313442a7480b83a2202a35dc3370d760b0a83ec49b184541ee1ac837aa0f30a9439342f987060be2834c5b720d112ee20784ba992f125c64b50218abe40aa713d0211c4d41de3769075809e061272bc55f1cad41c62dd8c34a0df09f42c1467f835a183433f82288ddb1bb40c2506d854a16e416d506989ae15747a7475180361d42833c5b30b7216d45a6506582560bba831c4e103be13fa830c01b1b51101e2038d80a0bb135c2ae854e9fe33fc4223505ba0b62ae42528aaca0b712a42538aa495332a6424d8495152d415e04d81a6a0ab16e42db8ae6a0a73f04094846aa0a322bc1e58898a09f061405f81a6a08f126c24a8b0ca087098c1195041892e33aa81fc5b70b722c7a81ec36500553f5e7eb82c2a077157c6da5037883e10646235035893631c27efc42f0b2e3f7a26ec4e109ba0e7a819c4af1b6940ae5ff8fdca0433f743978f8b0912200a80fc40d0739407625785ee9fbf3f7c223501b9442282624b8a08a0232cac24b8b0ea01b32b424f89a4a00f07442d98daaa00b0d5c1ee4f918b6616e45a84dab9fba3e4439885951b553ff67fe849b092a321a7fecce9092e324a7bbcf771ff9400e24d8c269eef12747bb4ffd9926127c4c84e8d894e3a327fdc49b092a320a7fcc31b21e13fde24e89fc9feb3fd424b8495192d3fd6676849b19153fc608184849fdf172c27285ae999312bc2538cc895332a6424b8aae9fd33f4424a8fe5893632327e8cc99092e33ba5efcfd117be125c5fb4fd1892a126c5ee4c8f991e125c6724fcb895e330a7dec367088d3eee342850c9f730d9c6994ed580a60dea713ce271da93ebe23d88a88cfb19f476a4fa78b9216ba7d1c3671f3f03a42234f9d9f3a25b424d89949f3b127c24e8c969f2b3e5424d849d12c93e6e7cd8bdf093e24fa7cdc49b093a24e27cacc8f093e26327c9cf931932127c4cb4f93893612744b74f8f9a1e126c64f4f819f022a6424f89029f03126c24e88fc9efb01547bdc051088d3de62b38ed5201a34f26fcc5551bf1186630c85d49a6734cc6b74f77892a2612401c5670b7617ba389c2a5100519f6389867d0e813dc625485ee9e9f0e147a785d69ec719343974f4f8e6e195c2864f45899e16d47c84f19854a170c2cc4f1389ae159c7054f11853a0d22787c5cb05e93c2e0e88e9d9d3a3e1a77fc54315253bf614e87809d773aec5414ef9a09e26ea773c55b0b193b760e88edb854a0b0276ac4d70ace1532026c04d20713b1614b82589d7b09e412c4ebb8ace29f2759c36309cd3ac68dd8ead881216321adc35b0e993aae0f582589d3b0a9487d4e07860e381a749c15b12a50eee1dd85d69c3b38743514e8f8ba63f742db85b91651371e03d802b0226371a746c4a9196d3a2e1898b9e9ce3006c3e94e6d80361f42734c31b173d1f2e00d87ca9ccf44242eb4e61852e098272bc5bf063617c2729c4d70b6a200a0e0c1c10cd5) (ReplayFast.packedGroup 6 0x20361f88428901301540fd4807821e1e4a3f7c5b50ace17ba3f3c5631aa1154e2b1874109261bf418887211ac511d65d4831f166d08c649f82310fce154c4ca8541132617942f4898f08ea0a542bf8d5a88eb0d241888dfb0e9611d429d898c8aa71f9c4c782310aa6264c4c887ef12c5201635187d120551fbe7ee87310e221c761f18d668aa715542a988e9131a26442b387ef0e391f9e29987e68ff31f4439447ef8e22420411389288fcf264c29a89950b6614b44c68fdd0e621c444c889630fab157c69983e121751f4618891568f8f12c489c479d862207f417844d5860a075a23ac4cf0ca6195c2768dcb075215144a84231927e11d439887370e5e1bf430d8f8b09aa14d42fd898f0a7626343ce85411326158c6fd87410b060c4413c8349060e08c23cec4750e6214ec4c68535131e1bf40e3874089ab135449447558836258a26ac4d5131a26543aa86a30a721e744c9475589aa263429c89930eaa1e762b1852d131d1d5649f84d5131a11d43988693063e24543ce890321de14e44c982a7132a38e4190872f1f1636d43aa878520551d56353902b07ea09fc11e910f060640c406687548f3b0c1438fc1ef03ad135649f89950b6611d43978f8b0e6e186c39886fd0e3e264c3ce88e91b56240c18287c71b6a17c42c183f5032209fc88790151252354448a81d71fc2071c3a184ef0e8234d426a898f201614141068e6e8f8f1c7c4c9855f13211e7649f871f132611d439b8307052a26442af865c8f1f06443c2471f88ea1cc437e85430a6625444c784cf1ada258a23ac78f13263f744ca85350a7615144c7898d12a2133c2b1847504f2160c39087230e0b1bf434284ed0752372a23ac78f13263f744ca8535131e158c29d898d099e17ec23a88e90f3a1c7c2c182310f8e13bc18287051252240c33190ee846323a40e88243047a240c1828fbf05aa0d241598743046239d238fc7210e3e1bf47c587411bf607441888903060a0d223cec79d13261e3e2a0878e8f3b1e744c781c70ac63f744ca85fb0a7626343a084930e0a1bf418886630e42160c13c8349060a24a487789028f3b14d43c74475860e0a543ce898d08ea071c3c787c78a6a17ec4c783490622124c2a08992892737ec249874088eb1e744c68295060e09847ee89950a6a17ec4c783490b76133c18880bf034211d44b985410a8a264c4a88dfb0ac60e147dd87488f3b14ec3c7cfdd13291e1605d83f52001197626886530cba456c27747678b7e35147ec43c781760f1a347c6430d1d1d4e0b2913100c9142e1fc83530719141e1a1833d0bd5120e05b80668153141c241813b1f121cbc7c580a90982142c3a987e68a1704ec05484c10fce3e243978f8b0036017c02e805b095243c47b68f2d0622142c177878f0f391d4e02e84a90fa243c2283c7d50275120e24187670fd9120e24180a90982141c09d805b0ece1e143a98ed700b204d472447678f8e365a3adc5bd1a8a43c23a9c05b0ea61d9c3d147538f16207402e805b05de0bd418882a31fae43c2241c7530fde04ec6cb84830eb51d4e09d87590ea6365a3e8c7d11e591fde35091128fdf11fc7364799813a069a283c13b0fce141c09d87990fde125400d85370f851fbe17b84950fee159c3fc478f8a6e1e3a3b2c49d09361d923f5c2a522851eb615383008a0f04ec28387ac8fab126c3ea47e789361f9a212c4251a811fa62ad82f68a17142c17b47d180b60b6476b47c782761eb63f784a9094e1fa23adc01b0f591d4e3ad84a90ea51e66283813b00361e646cb847d0f5b1f0425487d28f33006c3e885070fda04ec05480a700b6150c40c84c1103a1e1476b847f0eb204643d185cb102a15ec2b18f728f0b207425487ec8a0f006c2378da88277006c3e3813b08de1faa09dc13b22ca201a278c5ab0b3a0bd209dc13b0f32457c40485b7003617543e387310a7a1bf44028741038e141c27887848eaf0a9c2cc4507814e017402d82b105de3efc19644f1a2be20242ea87310dfa133c27683670e5e1eb41c4c693054e3f7c2cc413b827604643ab801b08fe1f1a09dc01b0f8e11fc406813b055a1eb209dd165100e448c1c491630a0e20340ff915f0eae20242db85d30e72187439886fd00361f1c89e842f086a04ec00d87c722d2350456a803509e214f44024d41806635048b3413b827603a48b05169817204f28b2c01b0a6e1f1a406c01b0f8e203429b8806a247017c02d8ed2901b1e648af880922c6203402f805d00b63b4c177850b2245453639883672299458e02e805b1d8d45861de844695ab2b54033515f803611f43e3515d855a0c4c16d515ba102071c1118258a2b340e41304d938b96364a8abc2790691376e2ab8ddb09fd454e05d811a9bdf070c11c4249835609240bf4d91860e37ba380c5bb0e0114be1f98d90864b06241924101861a040201cc0b30071050606b814087af142c29783d6a2a30ebc01a8064a29f0114039514d8dfa13d239ac30b0e69452618585eaa28f071c27a5145854e450e0778fe6a283246c89dc49f162909a6134913aa27f129c7ec5137824e0bd2091c12305e91a5615383170d2944ce2d5859d05e544c6818862496cf0de45b341038f2e040c82b5083813e069a664c2b91f19306e664908319d92d5e5ab8c1aa1d341cc016473f8e7e39026cdcd9b21d115ae6c1858c8a4b)) (q (ReplayFast.packedGroup 6 0x366e2d98d9a9fdf0c1c88c44dd89be13726bdc2b71fdd19b61aa866c8cc330bc62584a9187d11a605f8468810f35ec33080869b9f02fc6e74fdb80a23f6a6dac1871b690d06027835706f50cee19d83410bd547ce13786ee9b1f167c6c74571832217b42b851f1821a03f458e50eba1d63f728f7c5551f3147b618991e6a3d704648de475b82320c7c156875aa3d30c3c2fb51e7855a17125ffcbff0ba947961d48eaa956708341774a9f95662a7a8e9c5551ae1467e2678d6c9f13474c7c44eab899e143272dc557060e0a547554d31860e17fc8cf4d2f8b6a10541b38fed0e620e24397472783a21c9a695cd0902b6269a693cd2f1a4e159c6954d2f8abe158c6924d299a5234c42ae8d2e8d7b1af4094480d8c021c3203ec07d101a396a8f1c0c7034d47868bd8382a3bf11e486d51dd8442476e138820e9fef3fdc47051d988f227f28dfc311237d475e156913c932f074437e8693132e13ba8eacfdd23a71cec3379112a18b0c5c8784f099e063c2416c8ec2a07b0434222903c9dbf46bc2738fc7002a044a6acc2a71ab13b262da90c49ca30f947284ebf8f063b7a03ec07d101a3afc1218ec8a3a30e0c1ce51cf813e067a8e6c0bf0125472e2af9080a3930c4c18f8bd88c8b3ecc1f98644a38f026c0d250a5844e4172354c54f0d520bfa292c2b10a4a42920fac6ff03ea08aa8e2c30b03ea3aea873c38307411fa63f48528a06f439c81b8c8895d72bac24d8ae49a3b306c68e4f4b9c760ebc7a5436386c60f72730c55503d239828e1c30505a9470618284d500a23f82082c2b1020a0b428dfc22305fd46e62d991b8a37b176409c861d0e7104961588124a37333bc8dbc5b30b6e11b466051b58616079c0eb51b3883632028d8c97f093e32028d7c027002e044a8d6c5e50bd20d228d5c4a519c146a665c84a919cd469e67590851a11469624c823089833edc26051a38b3e16b417951a1844e0e1479f519f85320d228cec2150691436e4fe849513f53ffe11f8ffe8537436c196422b8aae13fa0b2d10f20d608ac14d8164838b0c7c15681190389466e113910ea28f0d9c8a35199888e0d9c27a4423884604ea8cbc5ab0b3a0bc28cac3f5032219da8c9c275015918d606582d9049102460228090800b0fd405a83e5092205943339045026218d41e88005010946461828fe0a31f00d41d780668243146c69d4001889a048428580010da618b47d9451d806a0ebc28e4fb3875a019a2bbc51b0aed18a60a4812a89073ec431480688007120c00182008a4f0b6410045238a46149c2d7412182423ecc285518da2520e828c5c3a90dc9462605c916a94db037c536486d86b221b28c3c0130f65019e05c8066a30b02ec1d6800a8a33132423545138a32144a8b9c499190517d62f885b30be92d8e4ce849919ed2d5e2aa829722e520ee7f68f6310752b6656c8adf16c610545ab4b6396c62ef41898b4c95bf2d1c6078313176d2b6656f8ad9082a46068c08aed063e2d828c0c31b062e2b5a56ccb6306360c5c56c512988c611642d74ec19cba26fc4e8831f13e9397689489cf0626278272ccadf16ad20ee2678510907320e424a883a901b2034120823d1cb9203672c823f1d8119b61af84468a3b02e428e880c897312e433646e187c220342a486e11aae0f4a406c3e110194436004838c938f29444e381d1166d41c618d910c9fa72c2c24f89109f4f315c24d8c2c9d4b16f48384e779112126c4464e6595f2127c4864d91886e3e9a3facf871fa63e0a3dac22700f601d403c8077010239dc73283cb02b61ed23f8c7db092e1fd23ecc5571b211f5e3f887d9092a1f5a3f8c49709361fc274bc0bb1a893846186810f0f2d375e0518e108d431a846eb4e2b81a23772714c241047e3a5a709c1351d4938461988e289c1f38447158e0f047a384a715c23f048238aa8bfc0a3065945f61138d4c9c5301d403c863f060e0a5435a85e504b91ad618386b49c23384471482431c6945ee0148027057545e60f381008bef15542fb51778b6e34ca494c9291736127449349298932125449451758936127c4944dff8aae0de46ff51738616079c12c50afa15e444a8b8c0c31a7145be1068546a2db14a42a34d4b9a9618fa8b4c0cb031e047208fc0cb023d06ce0d581b30581265e2ca82c08c2f185c28542318462265a6d0c0b50a160f946d05151831a4472462c0b922a122ce1f28d8888eb11d468748ad915a22cc4625167854e089c181508fa11e1ca275ec3131f060cd41118ebca2c713448b185d4a2cb117430351638e621cbc8afcd331f3f0d9c1c4414d802a0532162cf9f0589456e06181a084d3103c13451579bbe155c06c5139805e45aa898c2a90585448e24b895ea21f0c7c15682fe9faf157c2a74fbb9a8a4202609c2cf0bc616ba45fc59f117d2d8e6098b63063e2bba005c4010015359605880668b2f165c22946a18d4235921ebc40107ad39d6012811291cf125c4734db581a204726d5c0d102c9365e27e88089ac744d4141438f86a60fe41c74d5b805e01926a0c0131a810c06156830089f313e44044d45835a08f42564d41804e0dea68bc37b0052009c15d835895ab244c24b890e932b08f4800499192ba2544253894e931b0374095493f91ae11ec68b490384ae23a605e822088971554225481d919a11ec687481981ae04b240ac10905a9) (q (ReplayFast.packedGroup 6 0x3952053c0590f320c14053874f84360b52053c79900b2029c10d84d4814f1cf40078799013a016414a808d00b6029c3ac87790ede1fb43d181191cbe020604087e281b70d341b840a78f2a175c39c861d0eba1cf43a780e901b6029a3b0c4770ec1036e00d8139023211dc3e040a78e7a02740d04059814e11dc02c40a780b20ef409d80a71cce1d92053cf4900b3418406d8e6d014e017402c801b0efa08843e987a5038e43ca053c7990c02029c18291911ac1036e73680e920c21e6400c800f2026071c23d81990226036c23681ef0eda006c3a88d9523791db602e805b05ea364c2d888130fe612643b6501380ba016411042d39fa60b4a7ecc10f1fb13fe60aa87ac8f87157483747998f8611dc39e87989fdb11dc3e14fd9868a3f4e2d684468f87006c3de84970f853f2e2ab8f9897ff16d42ae8bfe8e7b006c23f873c8f23025c032475d8eba127c3c84f4988de11dc0544de9893a37a2733c10f061a36a622385ad059d1cf623d8da88e5b133c1c284ed0e7a372a211c5552291014e0299074803b0c1439691c31e923f842d682b5038e11ec2408473003a428c0ca813b1cce108a409c5d30e621bf469b87411025399e3ca85d31f96399a3cac5b70b721e527e5c7310dfa4662733c49d0ed900760ca848108f63e740ca8473060a3f8400e85b70b723f4a00ed1c303da065400e847b038e3d247338f950ba645343564f49860a04247f087aa9e03084c8b64ef384da03e2773c49b16d5399e159872c827f399c05b813e9dcb15742a64ee387ca1eba75ac07701592abe82d8eb5155d05c61fb81709dc302d405d8e7a9d7f404c0164e63926e056c5e540878b6e021a356cf85088d0fee3568ee107f63b8a356c3ff07f23b92192c189064a0bec356903102cd1e0e3c18ebf07d6398a216c3f70b0210b22a7c5d50e621c445ff823d0a9d359e37e87111ade0f9c6b342318936127c1184e139c2639023afc30b0ebd207640e896b093a3252191cd5b0646058a75acac1095e2a9a755cfcb1a1d38a625384a5187915361f0854c9a9f353c2e946d99fda1b6482e4d299c523952693cd271a513a862d684390876428c1a2435b86b637ea748c4971311332e8e8852897270e142e085e70bd21bec3268ee71d5524fe5c9846d127d325e18983369727332c64b87df172533b624e8cec973712645cd4e79a0e22df2665c46d061e0c2c7c04c9788da0c2c1878f8108e6325c665830f19db125424d896099d3126c4b34ccb893a325e236830f192e22d424c8828992f0c3c23680ef12fe2e6e24b896290cf2484077886697270c3c2368928966b01d412b4b31a1d60cda49ec01f022524e6598893d092e24e2598c499093e2f7258fc49107f612d257dc1db03d200aa56fd1751245264e8928a6e907716d441d493f88e20c3c7ce481d8936127c4c947ad86260c023cdcf490b023d82374c2152216095a295cd41088d113e8c08ade872b0c5c3d640f98b42169c2d68dee80bf0df423d847f08e6017c15982b7072a14ac81f86e901f22cac59f844f0f363f7207cc2a308f611cc23f805f05660adc1d083950a561ba481f813315f633bc62b893f0862174c398913d09a203e440e4afb88f611cc23f805f05660adc1d08395090214ac374903f06fa3f743978fcf089e2e6c18f902f0d49113e21884af089d1ba665a8ccb17262c7c553831f0c42122c352452b87420df4598852b0dd2021c2e9872f1f162cd457d841916152cd67f48b35063e2db420c8b7e966b17cc89f85f1234e157c82f46e98dd240da598c3a1203e0df464b85b70dd2174c398872f1f162cc46748b35095238242998b3299d33e2c6748ba714c62e742548ff91e1638245af89d91bf22e8a674cf8b0b6e330455c8cf709a23e7c8bb4cc1863e43c2598d05f1a0a2cc45d0831f1fb1325e04384950ba61cbc3988b91196e32ec5528b2989a2457a374c5b7086212943744395890211ec7fa40878b7216cc594405f80be11ec2398481010d03e62958c990836346a043c495192e42741be85b70862125c64c84af0dd1017e239847f074211ec02f8c3f0a6640da02fd1b300be11cc23f839d014a03e41d0848108f633040438cb519da16b467483950a563824675439599ca3ef48bb408788f611cc240847f07420e74052805f01f246cc6608ff505ee11cc23f8607073a102c02f847b0902407c05280f923660e8466090371fea028405580f90b5a04cc11c8e9115c23bcc1ca90fd1d4239e404381890d493a860278446872b3a4423d847315c23bcc240847f0b5a04cc1988395010e39e47508df923e90e560a483949d4303647f880929d233a848fb8eb49cf33a448fb8e789de73bcc78091f78a92106464351f59fba1cbc7c5849b18e22c347fc8bdc998333046858cef23ea108468451f58b5a3414223836722ee14ac67b51b388e611fc1d0848108f640be3309119234e40bc646841919dd40be33091b323ea14e481751f58a56041a8d9c4a9083231c28c5cc1b1a15446621091b2820f33941b68c8081f303e4083802aa05f339468e8cb522ee33a27b8c5bd1ee10f1e1fb83c69b5f0fe46d74d5b87e6462a048c15101210f7e81783de89f306ec27c444b8162356a14cc299089535960178d649b3717446cd4fef8aaa3fba565c2b915953f162db8f4e8adb16f47e24401880215b2375c0130dd5) (ReplayFast.packedGroup 6 0x16b4172846a966324fc12f4b09856204ac06b82ce951b0444546488b9116300257fc49d12992ba62578db29597126445d4a8d81fe00aa4b2c981092e2592292c5cb041a048c0828524951712645fc41238572048a4fdc497193d264607e802a92bb126c44f4959893631d2445c49b17c1216e158919110b6035c17a486795964452082c1ed0209216e3a784d49047309c3b3c49f12ad1ab68018c508d3b022c1bd430191c2127c4fb41b1814e256c05387f303320596053816482ef1c940d040a7814e05dc0d888670d3a3f7439886a70d5a208c18f830102b631043b3801d11160714617846d093a216a411cdc70d5b24843a2899108f6208c0e2846d12991a7643380a7036205dc4ae86ad0d3a0c444ae85b908f6225c38386931aaa253c549469d96fa2574156847b08da225c61e85c50d3a1a9c180815b1895253e1828f1090cf05dc73241b182ee06c44a7485b82b630fa0d8ce651cf23f7439886a703620c047348e628d5b127462b41b19cd22d620bbc177014e216c7d38fdd0e5e3e2c5748a85063e1ab40d8913f10ce1d9e18f8fdd0e621a9c54490f31e1619ac0e3876713f5219e18f8fdd0e5e3e2c89f87310b663114268886723ad06c67ee85b30e62314426891d710ce06c45454867885e043c7dc485b833205da3b3c223053105de77381768cbf198425384af1861188670887a283631a4c3538edd21de443c4fe81c7044615541878ec482ef2c2456791d515c5029e0538b0718de31245bd82ad063e125462a846d08f630ec44a8119095e1d9a0b2cb7b18de31240b2849508f631520b2cbd7160e22540b28c3b08da315425386a082cb0c7c2b6865f23cd029e0d880a710ce188442d82ad151a0c7c74287310d4e0c044ac831f1d0a1cc435383010d260ab40b2849902ee0b0c5444a8d8b7225745498fe7093a03bc62b847b112d216e4338b091496243471c8e0b01de11ec42d462198b62bfc546831f18821882433cacf14ba16e41528fe71bd21f8e23d8866836305cc05387e316e22cc475d8f6515f6059618f82ad0b723a1435287310e5e1a9c7c5869b221e41ac16e82db031603440d881649663066435647e382e6029c73c87e31d0a1cc439786a71f161a6c5b78b310b720ab418082ff05ba0b6c0c380d103623d240b28b9f17a9059635283010b721ca42458a89200e0592053ceb5189a37946ca80a7063e253e4ae849f1859029e00e8f850b72174c35287310d4e0c0424580a7129d3e164ae88971d0a12743978c570d36479c2368c3c9b2b3ad46268d951bc925664ac815b188d36567458d949e932e7c5ec4eb59cca313675a8de51e9216e4087830d0ba61cc43538f6520d605540c2875f18993d960cc8fa69e933ad4773cde51cf216e42e987310d4e0c047458bd90d4a122c5e54eb59d6a3aee0cc8ae89d6b39e45984de59bca2dbc5b8c19915092dbe5be8acf1cf22dc45b74ea1852a23a47034b719fba1cbc7c586a5227e12bc5b8846d16d93a4e85e906c98833a4c6204e858baa3f742dc8b0896632c245838b3115c539e673c8ae31cf247245ac4e799cf20c4c8388b089d03070c11b46ab87061aaa738cd41001d39b624f8c1c9297029c4a54d2f899e34ba72fc823093e2222728c2272101386609984849c2f47b47c189f9044e30da00ec10900391de621b87789297253c24b894a92070cd433582790446240a228c43109161142705c90d093a2bf26f4c921093a2dc24a8c2270d6507ce0f9849f093a30820f9c9510936252a0f0c30b088e0b4c21d843903e607840154de59242371e24f8b6a92b7256c24c8c4892a7254c24c8c409b2b24dc6c9c49f178d3586050819e99970b8411041a59bca0692626c199032e0654116848501b2374a612ce5f1d8609047654c23854e202a5b9cb7307ca0f847404b739eca0fac742401b80360f841f58e1896cf3e340c24b1d9856125c6244afb988e125c6144af586ce1c4e7ef8712815302a46114ae995fa126c57c4a859dce2dc2536cbc709362f32436c3130d6e479a409cc290936314a040c081189d1fce615849b18a91fb6545849b15091f8e5b98c59179e3a2c57f47d3931a413a3e7d121209d1f2e2d485ad19951f0683d800e8d5b41f462640c18182024a007c00f0d591ef60078eb48f4b003c7ed47a3801e3a823d0c00f15f51e6600791f08f2b003c81e478b801e47120fac00f03e91df60078b1c8ef3003c8534525801e14923b7c00f10d91db600791928ecb003c57a46ff801e1bfa134c00f04d106d600781b48ec3003c87f475d801e2d9a3acc00f1d751d4600790fc8e9f003c851473d801e371a373c00f15d1099e00782668a7f003c29f46c7801e1b1a056c00f015900ae007802a8277003c7c240fb809e1b9a054c4971881029e24f8499183d0276390906e8103126c612405d801e042c07d405b81ae04aa02cca6d0255006e7288e16801f3fb4007854520c1006626b8e0a801f00647a480590f32003c184810f0e9d00663cc800f0332006c09d80590f320a743e7841f0f79003e007846d027611bc6f4400f813a003c02d805d0f3201640538081067e0bbc3ca80a9053a00643d0409d801e029c7a48e7100b209e481087ca81031cf405380a908ee1d4200cc01b0ec21fac7a4877c801f003c00c873d014e044c04e80590f320a5404687590ef21dbc3c580ef0102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34d464e467b9262268448e88ef2336269a1b7c1432192175439886fd06de28c433d8e11021e1e8c22383671ade1a445a7467ba192175439886a71eba19ec5798add23aa2d52348cd2d03562efa33dd01f20250dbe0a190c90baa1cc4353846d0c3e12541b7461f9456345459e8d1b23362eb2277c8bb092a230a1b7cd0117fa2ccc5d18e6314490cd670881b7a0c212120bcc30d1001050e0bc81b7003a048e15885cb041a0bc417a81230e16440c0a182208247172c10682b105e245fc15885cb041a0bc414d8123020a14943a7877d06be1a4429441b782f20ac42e5820d05e20bd41888537066a0dbc18284d516121bac0db86a31c061a942ad8f8d08a201ec3fd848900d511468e0820d0b96216c3be843d873614a21b7c3350562172c10682f105ea0c4414d81c500b2263409585a9099a138c06b8e81065a1c2c05581c71fba380c35287310dfa46ec277806b091233c20e2c2b10b960834178829b22060ca419681c5014609fa19ac2b10b96083417a8335060a2c24403846d1f250cd615885cb041a0bc417a829b0622440c194832d014607140e3827f00b213346e886f9181d09fe15885cb041a0bd4093843d0e9d0716385914f044105e629b85d103621fa40bc801d038a09fc23d80870ba61cbc7c58d4915b62cec57890c51649071600e847b038a042487141c588422cfa0bcc7e90a6e140470585d10362021c2e987310d4e05e419a83050c0206641b78451038a4502228c92f093e2e220e2c31f20d61a9424588b9038a32ea1b7ce030fa2408219ac0870ba61cec337827f143e021c2e9873b0cde06ac5b2833513b906ae2e9872f1f9e1cc43538e8b20d62fc486f845117f505e604381ab02f22d445a38d3306da2c6a0bcc179033240320bcc3050ba61cc4353867b02f234dc0e38fbf048b169c85a41798c02334c4668a35176e046415682270c3e0c0c18881990692267413c8179048906ae04385d30e7619bc83681ab139e378457b41ab8ba61cec337872f0d361cc44fa8d451a6634dc268836f1bc2221c5b481ab17e9382e3f485371c1535267348c0317e233045b24d45982e1cec337872f0d360cd44fa427f9fba1cc438885b31c06157c810844f1d82420413f8d3704fa089c6a247e988da1fa250fcadb143e272a3f4c4730a6e174421b85c91bce0c34708810f1cce017416782d506ce138c1cd82a3038e41dc0aa912108d6128c78082130ab61fa47c78baf021634d42c78d491f213ef626684e309ca13b45468fbca1d7126c6004ff99ff23ad2871cbdf0b72174c39886a721c60c3473390771ff244b2871ce8b125106ae15691d7086a06aa858ca8d0e9e0b5250fcaf104fa44024fac9f513c2211c8f68a1e866b09f419a90b12211429e18b8e02a14716e42e987310e2234dc2688e0320423f5c18f8e968ff3157c39087470ff2160a850c4cd0b56428427745978232165c2e24de78ae23e4c4948de71eed427683e8985092e25a283ec499093e321a5d4c8c1180247b45d4507b9672126c5894c8f9ff6323a4aec95d118141d607681aa89b7157c7b84203925612745d441ab8d36046416f81ab040619c430484db086616627c2c5e50bce09620fccf85167907960878fd9088e07e40f25071969e27341138adc9ebf071465e4f5d923a268447789471b9a24c24b2c965093e45ca4b1c49512c53aee75d8a9a9dbb12744bd4e8d8b6e16e45934e61967a301464b8bac8eb3043c0f0837706e6079c3ac4c419d1a310256bcf5d1ebe3bd40028e7e8cc72b5c331873b0bae16e42da8b4095af43bc76d8ad695a70c3c0458e6094c300540ed915893af2e544eb8edd15a526ce54f8a7514c226cc6e68a4e964716d45914cc5a352129c662506d9a422d1a830c10f061a399c167905f86ee0dcc3b04ee789362b425d7ca13093628b2085cbaf09362e3a02ec10b03da077402e4915953e074474e90ef15b5042e186834505aa042c3b0405d861a01743b082ce8ae33b9c48a4403880615c282ecb5b23362f9248ac90f0936245282dc22715ad37962b390e2964716dc2dc8b2299cf125c24d8ce6905b3794416503f9232127c58940a78a72029a026c04d04b140f605f825c83cb079409d5037a21e3fa2818c5d1014d40be817896b092e261a817c49f0932322280fc49f1cd232c2809cbe7093e251a801c9cd15e6295c56e8dc716a928c668f8b4514622ed47318c0c9a5734ac5e14fed962e127c48e49079542127c4834fdb83de04027dcc37505662a327c2c49b162d3d960f788149e9315647cb4b5788462d5c8c1802c9e7723f424b89009e17127c24c8b0c9dcf127424f8b0e96c32c6c24f891e93db27b46074b2d9622125c59649ed93da302c8cd8b609d8b2bb45a391d515ad3aee24b8ab09d6b316c5d44eab966e3a1624d8b109cf3245c24f8b109ccb34546028b3d1456398c5d64d21981e348451a8bb71cc7089c3fa4a7994f2126c5394e0b8ba212126f4d19700b12af655e849b153925de63b849f12ed379624f88a0989b126424f8c84931f31344c7404d809a0972482c905093e2a726e3cfdd0e7619bc39886a7062e43cc79d91009b2b125c67f443f9f8e10fa62dc49b1709263e62d898e99d3070c12c4c5b893e3242626c49d19d1311621b846a98833aac6724c3f82820bba617cb0905e92b06551849b15812dc6022844696df) (ReplayFast.packedGroup 6 0x4e429c829101ea2c8c2e987310dfa17440d8813d05a618543fd849f0cc6216442e8d2f10bd198e591914515a1185647a8919122e34bc48542d3953e246c430914515b504f62e8813903620a4407a8b230ba61cbc34d82d30e2604f40e38d370cc6299c5548a7b23da214209ec13d0c8e1fa44378e8b10fd04f62e9849f052e1ce430e87370cae185426b883103fa088403080bd04ae088c53987f510921be416c813c906314441c28a94905b15541308715104302f410c47138e261fa43d1c82b12ea25048f6892a8e2723fc47c882123da23da169c5d30e5e1a6c39886930dfa2a7c4878dbd0e261e8c3e842918272174409fc13f090907d660490d317c504fe2aa82970bfa0cac5ab858c827307d448181eb01ea2c8c2e987390c3a1cbc7e787370cae0b4c416903f09ae23bc5828af314ae24745938863070a3d3c37c9145228603bc6dc85691aee04e409f82910c9120b62e9872f0d361cc4349882d125e20c46aa8aca906325ec4a3883123da24c2497ca811d1629aa416c1eb0ba61cbc39b865711de185474e8dbd12ee0afc41648ef89ae1b642ae8bff0446143c13c825703fa23a230ac8ef14f90b4e59185d30e6e195c54f82d31606246c5a48b4f10c22c941c2914316a216546e542d385a6185446a86471341185620d882285a7228c323896883eb240c0f581f506ea0de4222861483eb0c2c6b481f502220b4a487c99b1192355454f49038ba203d42a348ef9d1629a2389c99f01de233a275ce9d06ce13ac389485b968a2d045a18019164121066b790d3162e20cc589483d9812303400c8bec906715748f247eba33e2f923e8d19f11451f3e70890608f2b16845b747358bfa1632216c0bb08590076182801c83cb1cd470881e48f1717ec35a475d88861e52000c3ad00011b861f886e08aef02cc7ff440d881a15da322c3ad0c89185630a878a8c8f16e43f54005831600122e0c0bf22ad07d630a81f48033170400c40f58a6e03d2302c6fd216613446b789c5137a0d9c2db83888b231764397869b216621044f8428790321f3a0d7c8331b9a212207ac5330a5a17440d882870eba03d40d78591168a106c5884591850e17440d8875d01ea06bc2ec872f0a0216e474e86050b2221fc15f8bec8b2314042c8873b0cde1cbc39886a71b9a191c43782bf807a0afa323cde119a1164641e8591142d181674e85b90ba206c40d785d90c0a21fc2c88bec8c0b3a740e385b90ba206c40d785d90e7619bc397869b0e621a9c302915d062607f4481460590de2e542c8c03d0e5e0afe1529074835f176439886930dfa1cbc2688d6f1a8e434c3f48367057e3f7c2cc85b7161503d63ae85d103620a1c2ec873b0cde1ce430e87310d2636f43ef9131058616542c880f5168a2bb442e8417027e06bc6f089c8835f2bb42ec87310e2208ec5a38e031fae0c7408d40f58bb21cc43ef8dbd0dfa434c56840cf81d21cbc39886fd02e613446b78d4706d20d9c0208447085e16640d780cf01ea1814323475d82020a1c3ae8a8114f61f44524475d8ba206c43ae81010bb21cbc34d8a5310a22aa4400d1ed14cd1d762ec87310dfa0a1c86981010eba0a1e29685d10362040454f85d90e7619bc397869b0e621a4c28082871816333c5a188c91a3e16dc15281191f86171416f83190366105c8054287820217440d88801153e176439886fd0a0238cc0ea81cd057e0da442d8286908321044e58a1923da2772143c5d90e5e1a6c82a90df11062bc416f80ed050e00321b4c36909a613b242dc85b11772d3c20d8b1490b73a2c7348bc0901f125c6824801953e176439886930dfa36f41618b430b2a35b458a47fb94a6434c52647e98bb21cc434986fd09a22bd46b747d1a1462a0a3d1c0ef12f225148f6892e8ed7126454b475d954229cc52690e5154500767b2801c8e13206409682b50e111cd6708875c8287167c3e541018202050c21ec30b03ce20520a1c101028614dc1ecc2950ebe079c0bc81110e6a0f64374428f8b9216ac21e87608357098412f828f0471050e08091b503ce05e40a18101236a1d7c08881e702f214b429b85d10a6606c43d1873504f206aa39ac73503ce088405e80730ed6027c07c47a382021d7c0f3822d0dd11a467fe8d6f191d187e83e89688357021c2e9836f0e7619bc19c81b7202640840d58b64828711b40a141018a5a0402228c5ad087610e43a782d086df39e45b08451093e0dbc57244519222246c487836d22ed0dbe24f8b0b1f122b420e2d05d13c906de4a4849f17d5050e7c985711cd23e6a080c5330201048e2278b9e820306dc00e8101024606da080c1b7003a06dc0a181c508f63a3451885d30e621cec37e86a70cde0dbc7ae8101228e399a1b7c49d1cc1071623981b7828606dc2e582b1041a0bd40e2830509aa1bac15885cb041a0bd41828b0908da0ac42e5820d05e20bd41828b09100e13540e383111f263ddc2d986a31a6e156c4078450838b06dc15885cb041a0bc417a831102860a6c0e2812b10ce007c07090cb0ba61cc437e8fbd0df230320e2c5370389091646d8c1919c247b45e141b78d220dbc0a190c90ba2174c39886a7036e0914074810f0cf6127c5c58fed159612647af91eb19c109161228708836f1eac30f849d036e19ea348c143219211b42e987310d4e187c24d849d0cf6399c0bc8367038e)) (q (ReplayFast.packedGroup 6 0x185476d8291038e0d9c1d88061044209e419c461590022142067c5d30e621a9c3f480cf23d606ba307c7310d4e1a4c2c98a17155237344eb45938fd226ca2c8c229027a135c053813901ea2c8c2e987310d4e1bf4310810f03ca111c1b38d6f07263f142b38d208727285c6e68b94827b08a4053813901ea2c8c2e98393090e14e42e9872f0b2220ac09e88d1083622822c8ccd7083631da243c5d30e5e1a6c39886a706320f5c3f481af23da29a21ebc8c7027a2b0a1c9c72f0d361cc437e8621021e079422383671ade1e8a114c0a7027203d459185d30e5e1a6c39886a704522a7c2c8860f072614e4397869b1192333c8f68bb287271ce466d841b18f108a6310810f061a111c1b3860f03ca41dc20a81550f5a2eca0f2c1ef03c9029e09c80f51646174c397869b0e6e195c1878229014e2f4c5e88bc921c221ec26b848714e20a9478c82df086607fc2c98555052e14e41c98bcf07ae19722c9d03117aa07ac477448783ce079481840a7845204e407a8b230ba61cbc2e88487014e0c3c39d866f0e6e195c39886a7164640c40f5855703ca3af415f88ef16f10afe547888f057e30d2243c69b1f1603d42e88c5d186e224408c8487027e2a7c3878c68890f31946e48c68845304e407a8b230ba61cc437e872f0ba208a41fe84870b2614e430a84d70d860e147a783930ace221a361cbed21a62f6a30acb230ba61cbc25bc4b714f9164e2e880f51646174c09c822907fa121c39b86570cc60a942c98e530c2a00642188bfc8c2b20bc5f9459381ea2c8c2e987370cae04e411483fd0ba2121c331872f096f220409e8bee890f1cdc32b87310dfa384408781e7027e07840f283671ade20f21fecb230ba61cbc7e7869b1106437c5f88593182108a609c830f01ea2c8c2e9872f1f9e1a6c39b86570e621bf42e886c30fa208a414b853907fa135c25b8487070a3f142b3885707273f3c34d811908a6165c2188392896f1cc43498edb038e20b424244879552434c54a43fd8a720ff429c8b230ba61cbc34d831923da0afc534431995561fa466642298ba203d459185d30e621bf439b86570e5e1a6c7e781390d861f4434987eb0452121c76d81c711de39a446d42298fd603d43618b2309ae08ec2e9872f1f9e1a6c39b865710620e1408c91ed08a614442cb8455086207fc18c861509ae3f142b485670e621c4424d84b70de642dc11483e30aa120c64178e6919c120be26b85d30e6e195c2ae88ef0a1a106c0e381eb075234d463a47eb81ea1b0c3f588d121ca234a3f5c7eb01ea174459185d30e621bf439b86570e5e1a6c7e781390d861f4415f882b958e106c54e42bf8e621a4c3978edb057e3f523f5c0f50d86335c8728cd88fa3188408781e7027e111c0f283671ade1e8c3e88019070a2ed446583130b2d1f46668841b18e91e8e4638ccd23da2ec2361c139061e03d459185d30e621a4c2e886c30aaa0a5c09f8a9f1db6071c378c25904c2162447446c3827203d459185d30e5e1a6c39886a70d261bf43788a9f1db63f5401e860f0d861ce61c287390232228c20d88d48e731cbc7e787310d26114c7ef90bf0e2704bc76946c3847631e48cf86c31f062e5a378c72f0d3603d4310810f03ce111c0f283670c1e105464d841b1a3d183e66a860f119d198e53a8a7d00322a02243c855003221321fec8530fd2231a148c7310d261cbc7ef8f18827b3a7415f8dbc827303d409e813905222c8c2e987370cae44ec24f8af916162c4c00c85391fd90a4609c80f51222246448d890d09ae3f142b3891e8273121c09e813901ea2c8c2e9829107fa364c07a8b230a72174c39b8657093e404c5f1801917b50ff639b861b093e14e41fe866313ee1f0c6144663893e1cdc32b8e8b07fa18565c5801916fd0a46243813901ea2c8c2e987310d4e0a4449b88e11b9a2482243c615090e198c5e94615890e255a1fec73b0cde328c6f08a0c8523121c07a8b230522250c49d84d707f90a4609c813d090e03d459185d30c2a14e42e982910e6d185639886a711da3734496448781ea2c8c2e9872f1f9e1a6c30a848717e2220c86f8593870a165c22a84530b263d3c2f68c16890f03d459185d30e5e121c331c0f51646174c39d866f093e325c5c4461599aa233c608860fa3da2ee2243cfcf0d362514417899f12f20e142cb831b134904f62e8813d09090b4e4b18960827b04f4169436f95da434c57242d386de40c211ed19f162904f609c80f5027a40c411e82d315162c8c2e987310dfa434c43e85d30e621bf46b7836721a613445ad91d7085e111c07491eb17b508f6818823d1d1639a45db423d9646174c398873b0cde0b4c24f87110dfa351c1b484990df20ce418c823d1d810b4e59182d3126e25044a1893b09a20ff67a7856712910b4e59185d30e620b4c81885d30e621bf41fe882b21a620921fec5d30e5e3f3c34d87310dfa0ff48cf87a287fb135c262895f070a04647e2859708aa114c2b385690632121c25b86f109410b4e37e89551332434c4b3423d84f608f4359908107fa183a148c2910c36195c2ae801920de2392148c5d30e621a9c7ae413d81ea2c8c2e987310dfa04f45e98c110fd6302a09ecb230ba61cc437e813d1646174c3978fcf0ba23a2c0d88bb917662e5c20a8385023247ac1b3845301d210bc223413d919e22443e888c88273) (ReplayFast.packedGroup 6 0x14e4091413d838a2faa09cc5430271048e006846d027a04040d7812303eb3e4c6f2898e824706bc7c387310dfa399c1b38d6f024506be2dc800d035e11b444541af8ba61cc437e800d1ade0d9c73381ae839f0bf4016413d827a00340e785b90ba61cec33781f5089e0cda0fac7e90df239a44c941cf8b72174c39886a713da16e42e987310dfa35bc1b384370d4e1a4c22380e91faa26b452d8227221e2a0a09ec00d027a073c0fa82290a6611b4115849b1d162e12115cd0d21ca343a114c5d10a8e24fc09c81c71d3a2a6c24d846d157507d62dc85d30e621a4c37e8d6f09d640c48698e8b14bd073e237800c835f11b47cd413d801a11bc09e85b90ba614cc81881af14e61fa45f041af8e621bf4869841b181904f62dc85d30e621bf409e81f517a104f649f85b90ba61cdc32b87310dfa04f45f08d47038e23bc09c8be6827b24fc2dc85d30e6e195c39886fd027a071c2dc8d3708da43aa09ec8ef027240c48cf8c0c82730a5c2aa86f0814f162411040618f862812006c00d0a7a0182006c0a7001a018423b8b3b022f126c58a400d801a029c03084770ae103d67858ad4801b0034053806101ea2c8c2e987310dfa11dc7338367019f35bc755400d80c211dc06780a700c203d459185d30e6e186c398872f1d5600343028a551352150c3e18a56801b08ec05380f520f603d459185d30e621bf46b783671a8e010426880a70e221a4c08b81cd1a5e3f7c72982ab1dce2c3c1b583e7001a446c3594117814e018407a8b230ba61cc43888a4d0a863b9452b40cf814e018407a8b2315de2bc41c885d30e621bf45768d6f0e222bbc5728ee50a862bca053c0610a7a033c07a8b230ba61cc437e80a70272045c09e81af1ccd04f609c8117014e04f444541af86ce35bc445413d8fd229e208bc139014e033c03080f51646174c397869b0e621a4c6058c1117e2045c4f8813d1cce245208bc4cf17e21eec86f8c03074e1a6c1878117050e2a7c1528f190a860f0c76482df086a10cc60a84251c4104e605380cf00c203d459185d30e621a9c37e8139039e08a41158487077a135c397869b0e621a9c14881af23da08f6532849514c508ae087830d1cce0d9c6b78ff920ed08a61c98d6f0b260d9c73341cf8272029c067806101ea2c8c1878103022e0ef40e785d30452135c1488a988453174c39783d70fd22af20e7c5d30e621bf40e783671ade31d424d8cc2839f174c18c84d705222a9c24d8a94827b0d9c20a8c9b09362ea209cc0a71ff9045e1878758819f018406784771f35033e03080f5019e2c8c2e9872f0d3611dc08b81391052126c41240cf88ee033c4b9849b12bd04e624f849d1139045e8f68928819f127c24e8c72814f11dc030c0f51646174c39b861b0cae01840538ae316022c0c81880cf13821f0c29c8b04819f07ac29c88ef1609029e030813901ea2c8c2e987370cae029c09e80cf022e073c57380190a722bca0e7c0f502720184053813d019e045c29c8061027a033c07a8b230ba61cdc32b861b0272029c08b81cf045200648014229938a1f0c29c8b26839f135c59181eb0a7223bc5938fc50ace2d5208bcb230ba6073c1148117137e42cc576411789ae2c8c2e987370cae08ac1c285110caa1cc4349872f1f8a15a40d982010cea433480786b10c0a21744e4823d06ce42fc1d880b9213e045c389423d9f8a0e142e9872f1f9e1cc43498fdf07123f8c22986491aee09ec30c422b964242cc4e2422989ae1cdc32b87310dfa293c52989a9070a351c1b481cb03a6144452382010ce2182421a82af2279073e2e88b230ba61cdc32b87310dfa073c0ff822b04520dba115c367217e35bc59083851bda15d4242422989ae1cbc7e787370cae1cc43498fdf227a1d5c1548229070a3f147f18511040219d43588d770df108a637e8b2121a62c2a0ffc6fd0ff5073e591884110b5033e09e806101ea033c29c88ba819f2c8c06785d2827b018407a8b230ba61cc437e813d0a722d2c20d8b12827f155c0f5822b1bb6418c26f810d132104f65a48b4121a62c4a053c13901ea2c8c2e987370cae1cc438886fd0ba2188408781e5088e0d9c0538391019e35bc42d813f13922c441f1905b0aa1033e39886fd047a2d0a053cb411ade2d22030c13901ea2c8c2e987310e22029c03080cf027a29c45e989e317a21fa45e7853917aa42945ac413d81ea04e40538061019e2c8c2e9813d039e40c411485390e6e186c0ff42298e5e1a6c39886a71cc6385c41b41ff93a61f0c5bc41cf9646174c397869b0e621a9c4488e1716ed04f615f8c5c819f07948184061814e04e407a8b230ba61cbc03083fd019e12dc09e82290a72135c2e987370cae0e1428881ff1e9e15a400c872f1f9e1a6c331888513e63c6408c85971d3a073c21a843308aa183469f841d17cd08a61fe84d716463d3c53f84d71646174c3978f1908621fa45fc413d8e621c4435389e70b262fb45ae8539214a2fca067c5d30e621bf4310810f03ca111c1b38d6f18122fb426b8f4f0ace303a030c0610a7208a409e84d7014e03d459185d30e5e1a6c39b8657019e00647e285670489033e59185d30e6e186c39886a7019e157420d906f1409033e50d8dcd173101862c88229027a135c053813901ea2c8c2e9873b0cde1cbc34d87370cae195439886930c1e0e1428881fd019e))) (q (q (ReplayFast.packedGroup 6 0x18841d680630b223d5a30ac6151c5d100636b84010cfe366c2e986f30e621bf486988cd116e389c46344019abe1b5c3108e3b1c8a392c7238e3708561002310c3ad0cc2173e09a8ed28a23253c0ee853323b50f161eb83ab03de11e40d886c307560f5c29984790b9e0f120adc78312da2e345088c8b044e056c75b43c5860a0f5c6d482c907b21b0c1d5863f053a07744a781ed033a02341ef8453070610721d5d191088a07bc1eb86c3060a253c1ec91910e860a741ef8715062203fc31481dd046e00742a7847905620b5c0e383330b0a084c17a85b1075614445b983c50ece18842e987310dfa351c4a9462198de318433e8c588a2330ac616865b0d490eae2bf84c50c420eaa215c18b031e387a1d5c42b07de0fdc1d183aa885710ac5b9861e885710ac7a58d5f075e0f3c79e442b8036144405d828b0d1e10aa288c5111c791bce69b889e8de32dcc65546c38d860f641eb80550de1153e106854e8de30c142229191059e18fc2d38761101a0dd42ac46c387ae0c141ec8da90e8607bc182860104360d241ef85590a0d1ace20e81b08d632874522467f916222f425788dc886b2dcc58c43d7803a12142a083d687c73cd47998f371e723c6c1a680b90dc10f6600e83d887af007424285d107c60f5a1d8c4350761114e3b084528ceb106421088a48cc7109488c84212135113e22783d68cc33aa475191851d5d197e57c8c2d16d643d432dcc2d183e12bc60e465598c630d42578c428c43181c20e46199e1a09047a14615875a3ca2307c29d0a66138a302ceef1dda3bc43708ee88b2f1f343df87a70ee61d8c3da87c48b273c0c73782411e2d018e05b828b226a018a277c4ef1ba9164645788b9095e235a2c4c7370cae097a2b8c51f23a115a604f81a087330e6405645518b960bc22a7c3050562172c61745498cbe19847148c568a2338fc2a48e3489df0ebc1d68f3089d700c40178e54886b35fc21a44e3a3ba0d2225cc1770691113e1f1844e896f34e4039811105a9113e182844f043a3ed416a44a191b2337c5208b5302323092227c42f0c020864386801d07b2113c20e85590a5a34ec6938e4b075e3da2227c4fb0ab1107620e8da4885f007424243e388f210bc23c85350ae600741f1844f1afe128457f8c3089431c2476c8fb709823dcc1d1844d1edd113e6298c6d11262c1461c875b16f110be22785350ae600741f185350bf60c1425083491f6e0e8c182842e894300740bb442f8436087c16a84450756157c7c94425884a10ba227c44f1dba331a227c01d0bf60c142278487a1b20d22227c01d07b214d41f19009003a1c241fe83a3089e13ba22ac5ab09c61394229ca8d059d113e22981191d963b4c1c2844e88a72b745a591a11399113e83f8a38887b16f4789443598be31b2218c419195d10be6638d1b095e469a212d0852356469a20ecda31b4d0ff6055833087af0f5c4d184991a050f8e2e382b109aa0c141098c2e87af11e47bb43b19c0a31a21c9c6ff0ea235ca15fcf630ba9097e4a5825f06320c4c1c882bf1e2612644b7439198e212644af436f99ce321424a8c908633125c24f898b12e23c4c4c14313989a259a16fc29105a70b4c24e849919010b76210801918e50afe6468c1f1e263212154c2a9093e239a154c8e30932281a0fac2a9093e07d2154cb810932248a12fc5b7236e126489142458b66157c2a7422b894219cc1e842298f521df43b2400d845200320e2c1c71c6500360fc800d08f607147fe420380f201d412f41ff8cfe1aca0e2c00d08f607120fac497124d0716006822b038a3f6c11581ff020207d20e2c1ff0456003408481c5048a10f41018e630cb628a2122c5b90baa1cc42688d3306ce111c494842f23ad07162dc81ff04560714122800d22f208aa0e2cd33038a34da148c49f092e126c4bf42878172019213dc27b1e7508ae1148a99001a11ec0ff822b001a04cc14885b90baa1cec3378287093a127c64b8b82850f13a41438ade852308ac0ff800d026613a40b9912d050f3a742dc85d50e621a4c7ea803d054a1cbc34d86a71cc60c4c3d687f505ba03440d681d9097203ca13dc49f0ed508ae006847b0456323a122ceb51cc623aa115c7e9153108a623d800c83ff003423d8bde838b071c1b38fd8835f39b44a64139892e212a08bc10d01fa1bfa085c3c30431033e29681eb0aae14f4378400d801a042c067811708da2cea067c1c5021615c4006846d021604e4733836703ca176439886fd019d04e60e281af0272042c57585d90e7619bc0ff8a5923aa291a0ffc1ff0df2378472e41ffa0e22b747218b5483f3411c80841af801a11b429c81ae827304e40e2c46d001904e6006893f021604e40d781eb0aae14b429e86f104f207e45ff8b011672106458941af801a042c75584370bb21cc434986fd1ade0d9c223846f01d240c486981ff161e0a1477341398a6614e42ec87310dfa24fc09c81c71a8e3b1209ed0211c061e3c81d4123869a1912085c00d024611b47458e690215048e091800d08da300c24d8be48247048c006846d0345048e09e81af001a048c23685b90ba61cc435381c521ca2ebc6e6810a838b3994734849b196104f6006846d035e048c2dc85d30e621a9c006846f027a126c602841b1799048e2e8800d127e048c2ab81eb0a7a14b43788247035e3e642368602835f) (ReplayFast.packedGroup 6 0x163202ec09500ba0c3400e847b090210ba04ac0950a8607941b3816502b6025400e832b0a8214e46a08ad905420efc09642b58ede0b42096c46d025a006c16641e582ca007402e830d08aa026c0d24165888a0a840ad805d08f200742f4830d012a11dc29c816502220cac2f3800d1cb20ad423680a303c90ad610f856b00e50a8600e805d061a068a0b8c04900e5056e2998095812a11f400e832b059e14dc04a40a39ac20e8a04ac3a508f2056c00e8535012a14b40b24095812a087400e805d074a14d418580a3012a0b2c0ee81ef03da11ec007846d1a82017416581ed03ba003c1b381ef038e0c3400e81708147003405180a508a502561d28535003a025415080490f650a860068e590656111423682d108f60ad409682a0812b017429a801d07ae02547e982d0812b0c2c1868111001a025418243d7874a11b402e801d0a6a003472c830b06560c3403d860708f607941eb845588a2111a1ebc46d025e42ac0068e5906560444039879f1b7e03143cd84a0874b007402e830d074a12040d143a5803a0174186842e85f311cc0d1417987063eac17c40d1874a3b3c77a80d115ad056e2b9801d001a0cac0bc405d82b642340ad83d71c220172229c57908a50f5e22a815b0ebe0ad400b83d688ab043c0ad445380f20cac40b877b0f6e207c40d8e590f1910d687c8d4286cb167c2ce8364881b027c050857a87c7161c7e443d79f1a1bb2149c40d07c5029e1ed80a682b7056c23d829285933dfc1eb429382b60a4c2408f9c8527056c084881503de071c23980871b520d9c69a8f9482b7056c2a1815b08fa11dc164415b8526056a16ac09b033d0b3e2b9800d02f339646938f6082b7056c3af801d02f211e42228d61045a00348398304859b0034860415b82f20074236847902b60b541678da9038e07bc15a836702e304b419581711cb20a8600d90c082e3021c69a896482b705e423c846d003a0cac07f8445103235848e7816f0e86132c874800d046a39640ad878703de14b415082cd02e208820adc00d02ca079430384352182056c378444f88e23e72217c00d1f390d8e2a0848482f3068c00ec01d02f10c165b982b392da126464541e7831e3bea0bcc17908ee000a0adc15b16e6046463e417982f20d8c0f38003060a0b3c8c8863f0b5a417c22341798006150c087817883fb084c61f4179856605e42a7836303de0c140fe81c7068620747c98f950aa60dba211c81d1f26380c7fe41fd838e050417781fd103a3e4c7ca870106dd0ace001854305650f3e12d83fd097e11aa159c423079e000c23e82b288471f3c001440d998a33fc2528cd887c7331468943df983634748c584a519c50d8e001854300061f3c001854506c50f3e29b800286c7135400182c98a6e0ace40e8f9d03f23e4c49487e706dd0a3e7bb881d1f3a40847c9417988de000a09bcdef04ad000e00e8003060a0a4a031c07b00ea2dcc3df400380c6000c0f3817880c7000c182908d056a000c182810f1cce3e3483b401b9c263b3a001c00308da018a001c21900c611c400d83050e3e000c2a391b509aa018c13f859702023dfc40d401b803611c4031401b826e006c13c800306660a3c40983b10b061c8c39990b907ad0a3e40e8421234a44620b8c2b3041d04de3d58063060a04dc1cd84551b220ad415990b0826f006c10d830505aa111429686b28037000c031801d00361c647db8547060a0b540f687ab04260c14167801d051e15a42bc401b803a000c00d82b30592088409b8569041d04de001801b02221eac3b080630a5a0e6c0d884450839006e07f81110f56018c7f987790a8d000e2a0829d0005002e2e4877d0a51000e00e83050bfe0d242bf806308920ccc2b48fb7034214fc04d80af086e103416b84d52322470415885cd1ae63ea4074844521aa03fc22a86ff06c6139c1b084230afa402425f834b04261c6c08a801b026e000c1f186050316002c1ef81711ce5002e7918f211e2a1b8478f400380160a2c3459093219a000a005c00b1ea614747aa400b801619140178e7c826f13bc1d683af1e8e0f3c7a9401b80363e5485087030ca6187439b813711523f74453442b875a3b4a206c3050bfe12e2200c41d03e50f7e6b2862b20b20a2a1ecd053004e0f721d5c515225107960f283af0755079672683ad1ee9018e03183d90bf60c140878e6702f207941678d410b4e1c340cb86cd16cd0f660318199085d0f5e6358c2b083e31521e2c8931112107c44643ab8752393a031c01d060a018c149c0c3096d023633a88c308362272031c30507b20f5c300806309aa3efc16a863f0b4e0acc406808d1f72183c2ac408d87ae018c7df85a7101a0234110858b05260eac71883d707b2018c26a830505aa3efc04682210756181c2d3880d0b161d0c2d585a10a52424420e833f0762197c7b483eb1d110eae046806304420a4c1eb8fbf0b4e20342c5830507b20b5408887430b5a135431f82b308a608dc2d583650ab210342968405213a1b5c5b9865b089e366c2c485d2811b0f5c031830509aa180410a834900d709c419840638d86253c14e81ed07b20c141eb819d011a0f7c00e83ab0c7e144429987150b0a150438481dd08a60f141aa8357004e08dc0f7857f038e13141998445099206c40b78ee1080201ac30a80631c9238947228e210856113458f406389d6)) (q (ReplayFast.packedGroup 6 0xbca0bccc69083632b2088c1551b36175439b86570e5e3e2c7e7822b1b3617543978f8b02f20c3c2ab8155051e40ec810855f04f2096411186d90caa106c08882d518ed0a3e2ea872f1f9e0b42115cd9b05ba433c147822b092e311c67d8f13197908ae66d8d0115d23052049c1790a7205542628173003a11b46cd85d50e621cdc38886570c360c4c0498d9b0baa1cbc7e787370cae1cc438882d11c12157c1fa822b056a106c32a422b8e3a135c6d6850d06a60776244822a8127077404983198e3a3652168d0dd08360b42189d0d105ba125c6238cbd19f63c4c68042dd98f632c46548c291e26328a147cb9917762de46888ba282f314f40bc81550a72176439b865706260a3c0f9881d1eee0b744c7428f8ba217643978f8b089207cc40e8f9b1eee3e4c1478423131e1084711841705020c7471384b4862705e429c81f3083620720bcc47702f10bce63f8ca7003230b216acb8715d23212168cca1190e344463c42cd959a236c8a28bc2856b28345c38a9d1b8e2f8a08bc5a9022e111a150ca9f1376429453741558a7a055214fc02d033a1bda13fc37906ea0e4a0ebd0bf200a10420aac155052a075c29685d90e621c447f48ffd06de44b42b384d71416084213ac013021a2d9a0ebc1990a5a075a0aac52d03ae17440aa819904ea17942ef87d704fe13fc2d484df088e3fc408680fd072509fe0ca85df06f20dd43a884f71ae6121213ac1d703320c241a4831104373ff47f48e0d06dd075e0eb801d02f214e47c0881d03e63e4c49485b3011a451422a417988da14e40bc902e83af14e4199847b08e6366c2e987370e5e195c7c5881d1eee07cc7c982310abe0b7463b8f71192102562b48fb70129033e1878295032a033a0aac15503ae07e20d2ca4d093629420aac1d702aa003472d82230b72175439886a7206e44b20aac1d7034a0034184801d0b722a6415285d51b761cc47fe912d01d21a4c353821122ce055483b852d1fbe394c1b74211a10e406a0f7caa308362a4a0f6c29505f907764078cac83af06940cc800c818b031413041cf8aae09820d2c1d7001a069429c81cf1039075e00681a50a5a396c29c81cf04463ddc36c898e839f0a5429685571ae2447c2b981ce834b14e40d2881d1bce069600e81a503ae2a8458b896b0c8e11ec45241d7834a43242e987310d4e127c33d41a58a5a06920a2ce8f0e5e3e2c0eb861f072205144b790c712c1051624c847b0289075e20d894a834b11dc23681799296106c30f831320d20e420b6c42118ae106c64c4145961a2a5c323889a825b3d6c1d68e40824b24c424f8b8a8127284c5f58ca70f8632b202ec0931b060172088cbdd20662f6a084c9d5093e237a080c35901450306010802309cd028e7d4816c80bb03042c6401d814604042e4801d00ba0ac410682f1021245fc05182b1003a172410682f11e1e0a6c09381110ef1042600e80a30202172402e82b1041a0bc414d81250f261c2c16a827e8203028c29a80a3003a040402e82b10b9608342a8917f05360cb429280ab04ea0b32080c101066a1144080c47b00ba007405185cb056208341788f0f053614b4433911500b6139400f801305e5028e051880700b903fe10882a100e503de04d80728147028c07b846d089d028e02e80a30b8e040415880ff02124454109805d0146171c0808109056203fc88a82090222075c2f1854502f2085c22284790801028e07b812d003a03dc0a28101021201748da845301fe1d3c15884450146084c88a40a3814607741b24145828a150c0808109090a007402e814503ae17a414f81a483bb35848394145820203dc0a282d11fe9051602e81d70bd2044407f80f7236a114c37f842e82030174158801d1fc21c2c2f181dd03de07b408085c704260bc48bf82b4820301743858fe108d603dc8da845303de07b40ee85e30562003c15a83670b62150c4b2894b038e0f1437d864d028a086c0808b9306323292235c01d00ba1c2c0f7854708ee11fc0d1445588421d52229c8170ee21edc3bd87e50f6a1ffa228c0f71f3910be22284fe87af0acc24f8e90878b13cc69184cf1a490bce23b8e70828b31f424b8cbe820b05341ac84e68203349466e8b931ab903de07b91b500b9023604683c481ef040402e871f0bd207bc158870b003a10bc27f90630b3a137c1eb810501ee00ac8bf814505e50f5e08081ef00ba1c7c2f4842f20c613fc29e870b05620d1426f811101fe0f5a217c10103de0174222870a87af2a3426e809b0b2e01cc20e403380663eca12fcd291d290406080853304bd0a8619482f0853f0a7c150425f80ba097c2368807003a0e967c98f9b23aa24a212fc01d00ba366c1d285d30e6e195c39886fd100e04042a1896504be208c21783d717c910be24f919f133d0f5e6568c791f122e221d2c8071f263ddc1d2856706dd0f2e13b8626874b366c2e885d30e5e3e2c4948fe912720c5c2fa430d883a252a185c5e7042a1632182c4930f3a1c02080c10100ba201c00e85d1060a40bc49c82a904fa11b414743058ba2366c2e98737205e24e4154865704fa0a3c23b894b04be106c30f42d188ee151a167c73b0cde378215ac451001e304c7e382b4859b14dc3e542cba1322fda150cd830e6907966338c2b079631220b2cec10df1056e74b8582825b11dc7ce407d80fa04d470740958afa) (ReplayFast.packedGroup 6 0x7ec6cb801300a2088a0ebc255033a09040eb82d19f6a01cc0248013044704ac6c7844683af095402e8327033a02b40eb833f04820cf411085470332132438a91d30b0a06dc1688d8f0446111a168c6eb0c51090602e833f04aa06740cc81d70992151c2bf91d3239a4024770902304810a2679483ff1e59034e16b8e2f1c8238941448e3680bb0954264805d0b9608346f48ab280bb075c02e829d0a8d017612a86010d6a06640ce81d7235a151c2bf8efd01a6408c02e8ee104820bbc02d842284830ccc1058213015a04241f783dd05da0b447838f511cf6090435842ed85da0162168c1e705a10f767a18d4d0d610b464ca85771cd5095624281d788f2171c2a085350bf60ccc1ee832705a20e9416f8f97032e02b4272805905ea13bc11d829504420954770857307de12f457081d703ce13cc8008f4a89e712f42b983b10a923dca277c5410ab1139603983c116e10b461ee85c7055615042fd82e10426085416f83131e92095c168808b0f81132e7248f51016e132a26ec41d23be0ec42a486191d110f761ee82de89971b5c7a88f430da23c3225cc4250836198a25bc307067e013681e804c896b1e8412b44018b9a1002250c55703d6396c8858ea083af12f40eb42cd859a269a24cc53b07ad11ae2638e2280df01bc3d944558b8e11c415583a508a707ec4048f7a88a331045b1444f9caa34a41218e9e8863116c36a442fa35e19b2211c2ef117e14ac095441791e203bc4224401857244da02cc0591f8e04aa1eec5fb061246741e24053821a014c22343c5a1f64192190c3210f090e962e383778b5216b443340d78572035c1bb43998c7a41ba1c8ca0303a22a4a164c2c91a3210c46354377841a3c3a1b2c05103f50cd603c807504b90c6604582748627445c88582f085b7445c16d430187321e8216dc20d0b962acc87b812a85a70c9c05642d183020a3a038c0791669015e04581e900e20ddc08680568557009415b820922290aa612c910b044107761a781dc852344146b241a5803a0692137c5ff23dd08c66c390ba83cf08c40f38eb88463061c0c58ed6834b0aa47f4826f052208ec0d2849b092a2c341188b808523069424d8a4d14be0a443a242319fba1cbc34d87310d4e16cc18f916305a5069615481a51fba1cbc34d8f8b0e621a9c137823b066608c416882ab161e04f416d8b8285570694154826f04620b441558fdd0e5e1a6c39886a704762cec5d582db863e0b4e6978e930cd50b468208c9484630aa40d28fdd0e5e3e2c137823b06662afc09e8abf14a23f74397869b0e621a9c2d98a65063e0ab411842ab9fba1cc438885b30fa90a46253849b152d09be154823d953242cc10841a5845617fc14e81a50aaa47bc75682ab0059069615481a5047a16e456082912166458c4f0423d84de29620d2c54309d20aa4818823d034a14cc6a88fdd0e621a9c2d982d1200e458c6978a3685a32a7c8cd8ef8834b3f743988693034a0b44877423d9fba1cc437e823d200e277486989d485a313a40d289c70936401c4e142ab85fa0ff42998bc4855306641154291a16628fa137d0b3139d08c688787e7217a0b6a115c01d028a09ea0dbc14d101105160e28109828a007408483a5036e08ac551896f171e0a9c11885b708da31fa118cfe701de3eba115c1b702123f7439d866f0e621cbc2d98231093208ac8898b80846325a447e8b29124508ae5398b5b1c7203bc23d887c8437475452f41ff855607fa0dbc1b7093e07d410d822b1a6616dc2d98f9308da25f2115d1d5134906de084849f036e25142d98d3304370db4148847712950426084833304620b4a084c47b021205160aa8964821304240a281550ba208ac23b821a845709bc11590b31426127c479422b828a1354115429f8ac63f12137c14509aa09ea10dc601052a1ad40ce821b22de088210dc29507b601cc12b8015222d04260aa896504de051426a846d0a66086c23b8d9b02120b443834109a00e0c0414f8a0d1a5e042214fcfdd0e621bf4803849f233e23b2137c14509aa11b410d847704562ab42db85d30a660b44398421b853a18042aa8299060e1ad40ce8a61222d051623d815512ca086c0aa826f08da11dc00e814484f3007413d426f84f243242e987310dfa1a4c14f8d6f055211dc13742a9914a2c5c6aa896a853f23544d08d55169d09e600e890684df0db4818422b9fba1cc4154899704f5088e8d783a107ba104210dc53302aa09e414c8df90ab6419c0cd8307053a174c10d831104dd086e39886a70d261bf439b82230aaa0074351821b045619743358bc084df09bc0cd8555033a425c14f430b8bd20c2a179c49517350b7607e875c85ab00742a542b5807a18d2000c18f00010a3e10986e884f305541478543056a007413c42d18dfa0b5215acf9520ce174c39886fd05a20ad2147c15508ee00744b290670ba61cc437e828f05ab0b544cb82b485ab2a8c564919f15250b4683385d30e62007416842b594760ad450142d1932e3e0215ad19f142508ae00e822b15910a3e1548965200e09ea13ccf950552401c7c0422b803a2a8c8cf8efe843723344ce8ac51aaa2d1a0bcc55f0a990556296809280c7107403141118a421e52049c155012644b410d8bdf062e3fa2049c4770a720554049846d1b36175439887370e5e1c4432b8f8b1f9e08ac08881790632)))) (q (q (q (ReplayFast.packedGroup 6 0x50e1d58f2a8127024c261412386ae3caa05fc23b048608fc7818f17037208ca049c0c30892024c7938e2f08ba3ca401a81228127024c1f98db71e51024e2248121012611742308f291d8e02fc0618e2f0a5e3ec42648db51dd608bc0c981971e0902fe06180af9c5e04d41ad40939e4a02fc73780c31c5e00bc1a180af08c2024c7634121818602fc73781431e5238bc09083f3068602bc1b18d6486ef11246ad4363805e189431690150c86021424e84268243048405f8e6f07ca3cac1f584071e4d050e09080a11b8211741db8571080904860508dc106c60a4479483b706ee04841d181431f590dde1db846308b21aaa148c09f01423cb429f8e6f07be3cac1bb809f014214fc73780c71e3a0f7404f80a10a7e39bc0618e2f06860a443d743df818e3c7404f80a10a7e39bc0618e2f07ea0d0c1a983e507be3b8c319862f212a19cc28584a507a10f7e04f83dd8476090c11f8f030dde3c5a1b1cf2d017e39bc06183ab06c63caa1d5c0c31c5e00bc1fa83431b120dde05083eb06ed0e962228f2686ef360479340339c5e00cc7814373a12635921b1ce2f005e0fd4459834386c602841b9851b01860d0a1b9c363014237041b983771e4e026426c85010756119476383a5018e3c721d2c3a5017e39ba1d2cf2f0b023cb40c783f7015e100c7928ef30aee3c5a1bbc3af018638ba1b9c363074e02846db845d1e4e0e741d780170f6638ba1b1c0c30c290d6e2228e9a868738bc30a83af01323c9a196c309032e0b4c1a442ff844e157c17f86a90cd2163c3a687288653065403943218b861574268831f0ff23de42f886fd0e9213b434288331b0d0c0629a85410f1615cc0f640e79ac2473c3de862701cd0bd63a886ae848f091c13042eda32a1b7a0f0c10f03c1056e394874b0c3638040ad908e85b733f424b8ca485a316f42af901c859b007454f425f889e097a067c0151ce9029e2968e5b0fb20a540f580cf014d0a4e188878a84d70a9418d86ba84ab1fdc862417982f209520d7c2411d3905e61358c330a7209ac619853b035e30e461e8c3b02f230d47ee872f1f160a4c5e4846b033230c2149c29318790a860f5815485272db40bc8ea5062e42bc0bc8c350ace30da135c179186a30f45b6826b05320a4c61c4299862e0d6a149cc3d16da09ac8ea8541187509ae5b682a702f230f47528c35179209ac61d85d521e6401c39881c713f21a9c183829318723c448df8298852737f42b186a3064240aa135c2930a8230e41358c3685272db40bc8c35060e27e4147c1d121de1a5c329874084d705e461a8c3d0bf63a943fc8d67183902764cb809c84ab00745434241838e05520bcc535187605e4120852d1865090661b84d11bea30f20bcc535187630dc0e381551866134461e85b31fba1cc469987110a6630e40bc8c1c81ef004407b41f78baa3f742da8c6283c707dc0f1802a844713ac03242118f32111a105c1a5001907f67238e49092238920ebc1b5215a1dda0dac3f107c21a7a0bdc6730eed05b6327902d089a0ffc88686be81d710340d340d1885e0e8203ece25075a3bda02ece83075a385202cc4850a6a016424283a500b6017424284e506520f1202ec05b00b2121403e854101d60344222805c81a3171c068830f0fa60bd4664904e81a3115406840eb80b6068a068c22122060f1203ec3a301560cb41e2405986c601f402c4093831a45aa03ec05b090a085c10a8213034601f42e38209021a04ec105822d026d01f618787d3097a02346cc8549084a12e40b64059841a151c2e3821700b216b4873820d0882017620e84f280b308342a3805b05be082c10482330426085410b8059088a024a02cc4f30a8e171c02e8447217e40142ee8dc5097a15640b9832d00b23e346ef808d01a201f45ef8baf062e44b2049c4bd0ae643e40c083a309b9017615c8fcc80b7000429e80010a72016c00084a100ba14b40498d9b038e07c427e8199036a03a40fe85d306221cc43498711058e2a7c70e82cd05422b2202dc05b00010176000805b03321264000405b8a761212000c00f08ee0002007c0010786000429b800f0002016c0b49161067e30fa02dc215001f00042a2800f0a8608840e3805d064e0e9c0b4916101d6016c86a8197030202b425e83ef03ce05ec1ef8293155e366c7a28c411a9e2eda0bdce491ea23a1c05b913881d7071c07541698b3e0dda075c3111f6e408c0758f9d097a05a47a88f731df61a942c08d2a82d30a4c7a2845080af42cc560400f80ba0ba417080010686003c02b822d051d015e2a18f4908863b7c2d7400f80ba0d0c17482e104120c9c000854502d23e5c0bd80570276003c2d7837309cd05ee2a1855882d30ccc7db84c10a7e0a3c1358543042603ac839810907be132a02ec00102d222fc02e82ee82d300040bd81692346082c8d6821322c2381c0c08fb70a7d05ee0b491a30412114c8b087430416075c0bd8173032e02b413583ef1dc208443468d4d184a38ac6a941d78a8a084c0cec1091f3905a609580e100bb05048b04051881e05a2000c1d7041a09540ce82d100ba0cfc0eb85cb0556083412a819d0a02088402882db03d208ec19380ad07de0664300833305ae132409d82531dc2408c1118f0f03ce0ae4180873d04823d0c79f8e371e8200047654241a296400478e4223828218a46a081b480a3) (ReplayFast.packedGroup 6 0x1e04980d9009e40e41ab834109d200d474d83bf1c5e00c40b98091015e3ca411d807b000a0eb405c80650c4a405c31880f30192001c0f181d91e0502c630b8064811f02d401a8e9b006e001405f8e2f011e3cac59781bc811f02fc71780b1006a3a6c01b8005001202bc30a808e817f0efc058c0351d3600dc0028f2702ba14147178633212a192c07980351d36032c0668ec71dd6052c6c6898d06ee3ca2047c3ed011d02be1d9860680bf0d54242844100be16ba050c0351d360014224846522d23b1a048c00508da11bc1a084730a720232004c3bd1f82024c00480911c5d002622483571e52028405a8005006a3a6c01b806507e6188c816838d001202bc76384611e5a01ec0498149016210243b680be81633ca41f98005006a3a6c01b80b500ca188c79780b1017f465479240b1800a00d474d8037016a019431686432126048478e842d1af212ac44b40af800a14bc7d886bf1f4a3cb2050c0930c2a024623983c0810723148aa81b480cf00740894035874a02440508093006a019c717808307ea0fc479691651e550286049803500ce38bc79483f301060e92048c4770069020e0488035098a001404188c522aa1a7a048c091030239ba048c0910749025e0c38676812300d40b980050126019c0ae8e2e80cf11dc033408f889602c40ab40699c5e0014034408381260fac2988e6e80cf05448a7403580ce023c2228f2701060014048847302a238bc01a88c50c4a18ec06d83711e520d3c3038f2a812311147938083000a024c446914f1c5e00d446286230c4a193c31d80db06e23ca4004834f1e56181c8b288970892119479684ab023a3b1a041c09307520ebc79480911c5d019e03384451e4e001423f846f07d22262033c4451e4e00142248067074e0edc794834d011e0f0c717803501062312047c44507d23c9a033c4451e4e001404980671e5202443038e2f1e560ebc01a88c507c20d3c0414067888a3c9c1d4814f00cd020e6ce862480cf00140498dc11112121404683eb1cde012c29891e9209900ee82888aa8067001425e88ad1e5900be00e805b025d001601d8005239a04cc049803b00ce067c04180970c020ccc6e0800507b600bc794823b0dee094c1288f1d1ac600ca041c03b000a47346e080930266001401d806707b638bc05c8601066600bc79483f304a61bdc781824d04a2020a033c03b0266024c0d0403b805e3ca41f98005030205f474d8eeb007638bc30a813500623b1c033808f03163cb423084bc811f462471740839e3a265478b4067800a05f477581811d3600ec71784c91e5a062c018802f0c2a3ca405c8158807700140998039878602f2017c005026600bc1dc80bc805f0014017822d1d3500be717802f1e4e04cc09a8ec708ca0edc4c68eeb075e181c36e81791e56102c7968491189612a40eb402f800a04cc6e0822d1d3604d4763846503260ecc09781691f5a42fa002c093026600e479380051d8e0f040574005805e00e47938e6f016a04cc01d8141025e04ac4c68e9b05ae009400f8eeb006e059c0ba8005077e18540338179011e12142648f2d031602fc1758f250106028205fd02721ed023e09783c508f2023a033c039077a3c9a002c03b02823a6c7378133131a3bac0ba812b019200e479383b3040e181c79680051e5500ee7378133007600bc094801f02ce02d4099825b1d3600dc8908eeb02ea04a4064802500ce3c940c48ddd1e2e020e13180c680cf04a400f833f0716099a01dce6f00723c9c017803b00ce05cc74d8037089202d409980930782119422d84611e52185479682891b423cac03d8357017e048479282f50322015433b859301050486236808e817f05cc7378e9b006e17346e08263038640947928191018d019e74d840105ae04cc049819f06660cfc79286bd02de0adc77581750cca3c5c1318238807700e41d2402f80723c9c1df80391e4e088427e80551c5e00ec7378133012637041de84451d3604d476380bf1e520fcc01783e502460dea017c02f00ce189480a80b5010a36240b984c5034102fe1aa819308ca1104117403b8266024c6e083a7078238bc30a83550882111474d81351d8e064c232822e807339bc05a813301260fac01d83a707520ebc7948e2f043a01cc10f8f03002e3c7412180390ed218dc797905907a900ee73783eb0076048411f80bf04d201ec795834f06e109a671783eb0076059c8c78d890c4a405424e8504817f04847178e6f0c8202fa11fc1211c5e3c74737837307d618cc37187af00720f1c11d823f1e063cbc8f98f16845f3eb41d041219cde048400b8047045e3c0a119c6291d8d08be1f5803b0786087c78e80390c6618e43628643078e3cbc3b480db1e510486099812082cf0fdc1fa8f2f04d23cb20b1c09307823c9c4c684491b1a0f0c10e821f1e5202f47818f1d1cde090c191414380260e1a090c093070d02860508f16818f08cc11d9126817f18b46b240a185f60f3417d8167064a41143e340938242028404f853f018e39bc78e80bf012618cc04f80a10a7e39bc0618e2f02c63b8c7938d811e55024e1178e9b013e028429f8e6f018638bc0498f2d02420d0c84a9093089604d476380df0c52064c2248f290522142c0a1422f81263cb486a8eeb0316027c050853f1cde030c717802f01263cb41fa83432311064e06f84650c51)) (q (ReplayFast.packedGroup 6 0x48e217839c82433964096411f803a00da028c0a50efa014208ed0ef225903fe6a38a9e81e738440f040f1932e1ae46f040e781fe21bc078872f1f161cdc30d87310e221bf4079887501ce21ac43c887710e613442af903b1a8e472c2c184b1096609140d6915281ff14f402f80f310ea106c43440f38a7221bc43980f10e621bf42a1805f21a621a2078c8791fba21da073c46d2259038e00e847108fa0162048c0911bf503862a08afa81bb14ec054405f9122017c23c8e7681b7475c246832080bf017c06d8afb0a72397c44a80a9112e3f748598737106e0c3c2aa82970a6619742b3888e81b7225405080a9112e3f7426885b30abe1cc469987110a9a222204bc55f2042127435182f7093e025a06cc0e3057503261878318818f061c6d54047808e03fa05fc0a9014314ec0578b1d017e14e415080a0817f2c747ee87310d2602fc0aa81c721e61f8c16340bf8a720a84063852d0a722bec05f81f6818f0a8457d83090c02028429683b1100902fe398869301622df45ac89d304fa01f42968b748163090487740af8fe614e415080a10a5a3f74398871115f60ec417b84c7225a313c62890a513f9028657d8b7d140631a429682270db2318a04bc0bb07ea0bb2049cd4f2259024626787470e0a1d22047c5c30ac60c6c1cc4089863e0bfa042c037027a2a7a041cd5d0dfa1c8437d8f8b0ac637ec7118dc90f1e160a03ec563205501a623e84771fe901960e3810880bf007402ec139109d010e63381e51ef231ba01fc05d00fa05d46e2403d941e159c506403b8abe056a01ccd33153d00de8618ab4806b16d415f850e805300a400b81fa80670c5c3514009876a42fa003c93f039d001600283b7001100160198e2f006e3c9c1d780391e5a001c01a8e9b006638bc0188009000a120c0504039800e117400440078012001c1ce835f006e00d42234007806e3c9c0198e2f0012001c795800508163cb41d788c5010605e431184a502f500de0048355006e11241ce90bf1b8200e40c98149025e05a47d640398012102c79680331c5e02e41f780351d3600c40028ec7031e412a01bc0351d3600cc71780310012001405c80371b6e3cb480c80a0806f00dc0048dc1217e147c28a853500bd00de0038f2b000a11ec236803a8067002401a8e9b01260ee40a980bd1cde023c0b981751dd605ac272400980663ca40038f2b006a3a6c00280370a161b4c31680091c5e00c41434009801205cc0478e6f006e001c79580331e52142c3659017077e00fa01bc00902e6023c737818302fa0e9c30a908b0f65002601980091e52001c79580351d36001401b8fa11c5e185401880b9016100de00480351d36131401b814707b639bc047817502c63baa01bc0071e563ca41fc8e2f0c2a001c79580351d36001401880b901060194793862d0c86109c1f284691cdd00ce0198449001200d40498dc10c52052400f80e101be00bc0734033889200240038f2b006a3a6c0028173006e38bc018814900860244775803309923cb430a818b092202e43a94037889200240498147028604aa004cf2901263b1c0348009089a3cb40a983c902e600e40478e6e801301a400480351d363b1c06580071e563ca41a983f9015e142c04b86511aae40546d783d3007a3cb42488eeb017e05cc0be8e6f006e021405980890c123c7411d81a9044a410c78b40bf874e461c0b7403d9e52001c7958ec7001202bc04b86511aae36bc2858069043a3c0c01e848f1dd500f60038f2b006a3a6c0658353007a18241d38093017e35f401a8e9b007a405c80a800502e605f40788e6f0392022205fcf8d2046004c1944097800e3cac7948ec700120d4c1fc8069006a3a6c0658005023e1afc6da915105ae3cb47758f25043a3c0c01e809707a61b6c30681ad0d023c5a04bc09300ee1b1c0038096815f00d474d80cb000e3cac1a983f9000a024c36586cf1aae3ec41e9811f0d7e36d48a882d71e5a3bac79280770d8e025e3408d5e80d33b1c79480071e5600d474d80051c5e00c404b861500d2142a04bce2f00123b1c7948449089a3cb430a84c9006a3a6c01880071e563ca41a983f9000a02e403286230c5a40b43398643071e0f4c214855d09763cba004c0091d8d01a636786d31f6218b43c8911c8013001c79583e507c239bc793804f1b9e3bac00480b9077e38ba004c0351d36001c7958f2907f200141df8e2f0c2a00c403280970c45001e03480071e520edc3034007800a001c79380091c5e231484980b900d202bc76380911dd6031c0c580be818f0fcc84f40af80d2010c00280071e4e002471788c50c46193c35f80be808700d474d80c9019608ca01fc093008600d474d8f27007e001481c8dcf02e609947754069800e3c9c00280690c462314717800982a60022034c449000e3c9c816864f1ab63ca422e80a11e59002600480391cdd002600380351ba600d474d80091dd605d4047400981223b1c8448f2d031e00d474d80cb000e3c9c01f8005016a00241fa8f290c0e0e9c1dc904900d100261d483f30d7e113432c86d30dc9001e01a8e9b000a001c7378009015e3ca404780b502ea3bac1df8e2f0c2a088c31180911d8e05b405fd0891e59024606e8628800f00d474d800501260244027903902e60efc7178031000e0e9c05c80650c4a405c23f80f301960334763898d1dd5) (ReplayFast.packedGroup 6 0x4c0d8829d002e0424013802d13722844519841706da3a9a016cd4d04be03bc22f4027934623c48be8932802f3ed402540138a86085c10e85330a72009c00a8013002e012402284e70062010c20480bd00922dcc022802d009706646ec4043853a010c8d68780808703dc14e82fd00b60cf421885cd017a363c021835d16e62d9c01640438a323762018c21d0a8602f47f7829d004e005411b806d01ee085c01882d307960bba018c29d0a8614cc0138049002e02f410e85ff0b0a3ac45b98bc51e220c24016c1090565009e0618072801704f4003c93f08e6001c013846d209e00ac0538007127e009c2378003005a17240c28473086e014c223879708da00ac05c8d41068219b40948c45051a002c14a8ebf1a2d00b6016802b014e009c21b846f005a111c1df84710432028a016c46d08e200ac018402788da00b408780e908e200ac11d802706560ccc137804b0aae3fd40d285d90e5e3e2c02187df2259010e0428ac4804f111449f846f000e10dc029802d021e03f4238802b008609bc14a81811bae009c01584370b921de415d917b038612d2025c02d000e24fc21b8053021e03f4015804d00a20a5402540519bae1df2026c46f005a09bc22284710056375c013404b805624fc21b85c91b220aec0dc8ce8808711142378fb5021e03a4238802b001a39647ac8e41075e2f5c6378b0704d62a42016c00708e611bc015843708da11142cd8fb500860f3c1ec802c808715bc1c0817306fa119422e8fc10c22142434480c70cce04c43bb4031801a3fd2013c13f0a8d001e00380fd1f19001e00380271f19001e2378031086e111c14a80c906f607ac0be8006806311cc015912108de00c4015800d08e20cac72c8deb008611c423680511f95010e015832b086e111c0b9846f04760dec05c80491cfe006c39f403188e20034239846d086e111c00b837506aa420c3d9832f024206c2015c46f08e6012c0188471009a019c0158043014709bc2a34043a2e20862015c4370b9a00ac018804b009a11cc02381011ae611c40518361099a071c10e821305e2107418880a91ba2010c16d4067809a11cc02580310056173421b8067015635cc080801d1dbe111a055c5cd008f011c10c4067809a11cc001846d00ce456c10c406788e6012c018802b0b9a10dc6b981011dbe374a026c04b03d210dc01580ab0f5217340258473006211c4236837b088e03a40a087a500ce384402690568157012c04fc21d0431012e239846f009600c449f8437013e1784223824701560d0414d802c8157178414a882104c1027e04f804b006200ac2e684370f5202ac2f2844706f6013c05682950d6a0c9c09b40ad809610dc223802b013e1ea4018837b009e11b42e6908323c604da055c09f005610dc3d4804b006211c40558b31015a02e634e8446815b11b40ce40ab813e00ac6b98517086e35ec88b86ae813f24fc015804b006211c42a38555052e096413080bd0432173421b8d730386139c1ac844680eb17340828d72809700c4238804b0aaa151c10680750062012c21b802b0bc21ea42368ed5013e35cc28980ab008a03dc06b800a81571074031879903e501d6018804b08e201d204fc437005600c402585e108e23eb403ac5550a8d01561c181bf0a46139a025c93f00aa005402540558056027c6b9807509e2027c01580751ae611b4238893f0bd6442c02a8f84813f24fc03cc0c5043101d649f813d021a0314093893f040600c4238802b086e08641148547052e0aa2028c5390c0500c629e802b006235cc2708557127e10dc0f5805106f2111c025c04b0355014601580311ae6137c49f855703d6080c1c9846d024e11cc06284711b3e014402ac139025901462ab81eb055100c62ab893f0b4637fc2378473043207ac062402b805624fc018804f04ea00ac018805508da11c40ce4031805611b421b8447021a0b7a015c46d00a211cc841847100a200c42aa807508e611bc87c855700f215e42a382b7057200ac1cd8111001501e6028847321f212fa018c0510b4e00c47cc82f880a3169c01880511f3211cc2b480f9096e1ad2028c075056e0ae40158031056224fc239805102263edc0a1866d097e370a028c29500ea0adc0cb846f0aaa169c49f803100f211c415c802b0b56173421b83490daa0b8419380ad072e370c028854680f316ac2ab80750572169c13f8df680eb24fc03c846d0206396c49f846d020611c401182b1086e11bc1bd844701d2013603d8075052a01c45b981c70fca1f6c6b5877e806311b42f2893f00621d4419a8347020500c62f285a7127e11cc04f824f006215a407c804c8063169c2f2809f0a0e093c238802308e60d2c2378197015644bc336803105de442c1098f84806301cc2ff81730666179415c82d7127e112411d811505ca2d9c664812b01a60b2404680b9237a051c2a38031015a140417383ef1eb63bdc8838f3e828f02e400282770ae614041028679219a1b4c345869905063d32095c24b1d4102ae2f285a7013e093c15b80230a0e16ac2e6893f086e060412e8def221602ac177846520e60b7204fc4730bca24fc0d1812b0302027a095c4730346179449f904f1b9e027e0d391e3013e04aa081c103238d031605e80c500e5050e1718486828303f409ec46d05bd04e619d9132825b0a5c301411d823a2a62095c0f904b9))) (q (q (ReplayFast.packedGroup 6 0x2bec0148041017e1c9c0e882a3054e2b3c2e3830480a3007486b404988f22a62014c06f009202a4267801d0b76010402f8afb0ac641e40288a5d08e234f424982ad005205e43a381d3039644f406a84330dfa35741f486c080bf0074020848100be004c83c8a7080df010404780e0801f00ec00e87ed017e0104070806f0112280c00780f117b102260078089178e022403789f703a2309c0e08b6a811301040708089093601bc0208535012a024c2b1809c8127024c0204095a3b20102044c49b001e010423c8bcc80df00ec356803b1f4e00ec044806f184217a402085e10bee2bec238817909b61d343379113150901be04484e90076126c3e485e9008217842fb8afb057a11c40bc848100be01bc02c8afc80df04640374089801e0252037ce570d061c3a007c00f21b900ee23c8040801f01342bf8041001e14d41d8400f801e0124054400f8076003c0018089149601bc61189c080df003c020806f0a6a2c02044c041011201bc29a894b03320202037c041001e17a42f280990f160a542a9872507fa0cc40e386e704e2095c110806f0179022601d82ad09a2000c2f485e50142025c2e180990112154c3fc8029135e075406d40a18a6a010204bc2ad18c602244ff409388f2313a01dc03b0099014e2a08040807700ec04c40498a76010201dc04101ba003c02480030666010429a8b01151e16fc152880b00760a4c4ff404989d215fc199804100920c443c58558809316ec01d4017817601fa007c0170082000c4a584710aae17840ca81990fae003a00bc0410006178423880490ee6005a024c049008214d42388ea50a7602a40268d75000617a42f280530aa6074454f8a5d0ff21c447284053808214ec0548535000631745ba8c23151d013607080408093010406e8003152631a45be8c231405010658e801d0146025c05485d90e621bf402480ff15262a7c6b780410bb21cc437e872f1f161c442368179014e024c57d4049963a025c05485d90e5e3e2c39887110dfa028c71981d501420514029800708f605e402f8049009a2bec0538bd323aa2dda053cd6f0abe0b441184053963a025c05480a10b6642cc2ec87310dfa1cbc5008d6f09a20d9c1c48052814302a471981c7021202a42ec87310dfa31a46b7836709a2007471983910d261cbc0038fdf02f216dc3ab8b7c812f2c7405180a10a722bec00e8a9f014e23ec04b8a92814f066400e82a1135e2a7c29c8afb14e209f48108a928147028c05780a881472c74105801d0d5a1fb40518afb0a6602046978a8481472c742ec87310dfa35bc1b384d1003a1fb43978015014600ac0bc85b707122a12051c9fd083e27da04ccc2d092e00c204acbc7092e2f2a049c04908f6017a042c27b1d3a03d203ed12d23ce330a03cc5d90e621a4c03ac06521dd01b616390ef125a03bc438406b98ee125c65c40678ac6133c16b85d9006a37f403e8f450d461cdc0bf8657219a372c1f980bb1a7d015e2d682a30589015613e9021153d014e4e9801d16f602a45be900714b9011e2d380471b610146549831f14b901360e2804b83320422024c53303ee1cbc7c5801d00922a4c54f8a8f100611b40bc84af15110126024804b0bfa04cc0e88109009a27fc69789d2809b15548f7830f15a601e2024ce33003a2a4c7ee80490e61012e00e81c70a66012439881f680931bf434980ff1a8e43bc5bb40458a722e72021cab5144a42cc679403f9302127c6414031807e312c23b8030807f00c401f8d0b003a46dc2eb87310d262ae40218cf702aa071c8778ba6808700fc68591b70bae1cc437e8c8d233e33fc299841b1a1100fe23c80319fca33ba012c01d004900be0498a98805316fc6f140278e621762012c02b0001005e240805a802b007402b801d200e2a62009c1330a8214e42a185330026005400b802506123c440cc8219053a04cc1378e191bb206dc6658074804b005c09985410026150c0128e19086e005422385390a8614cc00a8219087e05bc2b4802b046a3edc14e80990a7e06dc084895b007e009a012c1330a8614cc0098017043214e4236805b01a20044011837b0619005e00b85410a72150c0d88d4b0266004c00a8533053a0ccc2bf80250052011426480bb1b320fd423680d105164164324842b1c4100a610c802f02523f1c06f8466804b04cc00b85690a82004c00a85330a8614e414e83330afe121421b8031060e0cf422380fb004a08840a6820e804b04cc7db8437088e026410c82130052114c27c8005004a06a40dc845702de119c0f391bb0036010c022cea31d9a04d471d4043808602cc05b8e1480870a2c3458687219a19dc29383fa806305dc788402d844206fc2714017826615040098015043214cc2a18539053a17fc0cc83091bb209bc0a681b709c5005600a85390a8606c400b82190a660a742838555005a01ac110402d843200a41b281b7037606e48c6841c802f14cc29c829d1e2234c418480cf06ca088410782730615005610c8533053a17fc00a91ad1f2e005c02d846d0129005e008893c802b086429c80150a0e15541b28021037606e46b9805a802b08b414e822105c20ba419e8311043214cc2a185390bfe0f8c1048219088a110c2d78edf01823acc02a832d08222dcc20e84a318561a946164013843a150c09980bd1fde030c0398015046e0f047da85410a72) (ReplayFast.packedGroup 6 0x3f0c01385d90e621cec337803913c201a40198693050a014c37e803f1c6607540e68a432052104c5094069862a0cda01fc369007d014e076847b108d00f626983510ead00e62ec873b0cde0ce401381650bb21cbc7c591d513be019c4ed820d0b660b5c140803d1fd617bc18e8565007100f62ec873b0cde0cdc013816523aa277c140806713b6083416b831d07ea00e63648004806701a45d740278a66009c0198030804f009c00a8997007100ce044849700a6284c4ea803d0065014e01c90b313a214cc69789ee807300742998091007229cc0298a7c81232a8c564805380a6105201cc21b08ee16cc007836d0071023e00e8037011e11dc0f7408f806e11dc007808f23aa106c539408f8836297a045c01d0bb21cc434980650239022624a8a08810b122c0184081832a027c2f08309052a096488582610116177c10c80c50692150c136871703da057c2b94045803a042c02d403589ae0b5c36c855d17fe06b401a80bb008901fe51b8a3d145e019c51f404580fe12b2006c01d001a02040e38084801b0034022801d03322a62022c045035e00340cc81f881030554022406f892e00c202fcf7d05a90116022800c80a312bc0184045834a00c44fd8045009a06947ee805100621cbc7e7846d092e31d42b6889e80a30694596404d834a323a022c195008a069408481c71d3a39e2022c003034a3aea021c49500630114021805f009a00c4001800f00a2106c0098cea80a300c402f8419001d010e0218481011100c60218479006100ee20e800e8063010c238848100762c345c08c81113631c43ad80308077010c29a803b009a0dba01dc043008a150429d801d0076014467987fd156a2e8c0378301032a0664071406f851e2892028c04308e20114021853b0bf6017c00e800f006201445528b91196e0a9c048872706221ad450a40518062010c29d805f001e10840288479020e1cb2028c043008a14ec037803a808b0114021854117fa017c007847908422fda024c37506f21d42022c01d008a01240214045808a1204021404580a2020401881d10d2a023c0228ba2811f0144078808080a3023c01d8007009a0ccc01d808f20ae01440218097012a024c01886951721024e049803104aa44aa04bc093206a024c01884a90d4242a2049c04d01120ccc65a809316560b2c15286b70b89024e028804d066600ec04790570086024c04ac1c7061e11f407185e10432032406240938086171c026833320ae014423e804701c5023e02680311442023c50a825513b1023e23880428113226c021849b08f222d2040c04d00a2323a02fc47d0085014629d8042809b11e402140458a82010e01880430afe017c022805f00a217643988693009a020487781c702aa47545fc408180be007402185391561017e00e805f00a2176439886fd0112023c54b90d30101023e02f80510bb21cc437e8d6f06ce134439785b30711022602f80510bb21cc437e8b8121a6003c23b912c80bf017c29c804280bf33c402880430a66176439886fd00be321c67c919f007d017e02f805100d34754896405f809a2fea021c05100860a8402f8069003a2ac2034c051006216cc02f85d90e621c44034801d156a1f5454b4069859a017e021823b00a201342ec87310e221a4c37e872f006216cc02f8bfd1a0233cc71984d11ade07541b38c891fbe47541b583e703fe166202fc05f17420134028803100be2d7c8108281173a010c02880310b6617643978f8b0e5240ec0c883f504761cc43888e33039a046c8e5405f80a200c42d9804d0bb21cc438891d517f22fec3ea8bdc8087014402680430112017c03489e9144600c42af803313b101a6028804d21662fe40348cf080bf023c018804300a217643988693011243bc5d0902100a217643988693011243bc15e804313b209f402f408f84820142044c04300a2013400e8a77153e26d4034c27d204200c2021c043003a2ad2021c051057a010c12080510bb21cc434980688103003c23b8a9880d343bc5d1405f809a29dc8778b5e809b017c026803b00d201be0cc8ce480d3017c7fd804d8076066400e8a99225a017c02885d90e621bf439780310b663ff40268690804b0654012405f80a200c400e805f02aa071c89690f31531017e0cc803a80a70db401f40518062014c034800f00a21934037805f05b501be01d8007197e10f4681405f80d2322c02f800e80a3003c645805119ea1bec8cf82db00bf14cc20d8d0680a7014c01f8ff480a7322c0288cf506da007455b8a2703a235645d2405180a214e4683405199163fd4020c4770836003a01dc0410076014423d882680a3127c01d804108f6226a01dc041007600fe23b800e807701441eb803b04f203bc02084c5237201941dd403b807601444c4801d120214b40a289808077014402989711312260c01d82d7070a010426291b90bae1cdc32b87310d261bf400e8901007e26042678d6d107606cc10086130ce100fe29c89870032261201dc01d120200fc01d405388da0102028c479008101362688f9e808b01145d1404199da46c201fc1af122500ee115803e801f00ec0074029803a016a007c0410a6a020404c804d0052010400789d300a211e47fb4051a1b60a640cc89e2801f158c2bf8501001e01444a5830f0bd615cc6f94051808217ec2fc8a85053229b2014c05100a6)) (q (ReplayFast.packedGroup 6 0x140a012c0010bf600b200ac001088a17ec10c847d006a06142e080388027000423e8e210026009476840139c420036000844508fa00d429a8009004d002e29a8000800f1504000c001001600c2000c001000e01bc00640078062001c01a849700260c5c00a400780de001a00ac5bd0fee01442f940018002005201ece2d1d8604d474c4027804e173c75440398682013c0be803106f612f41aa803783fa009c7b68ef709223daa01ac47108da0052019d14f0431002e24b800a8003066423c8000805f21b45de400f86fe003a015c3a9001d009e1d6800e804b0ebc00740218842003a00cc385001d005e1e184e4800300041eb401580023fd2009c00118f900360008be8801700046594007971a00060058021000e042400681c70bb21cc4349801d08da11dc23d852d001e004c00080b1004a01b416382c101de1654492829f126900062ec872f1f16001c000801d004e00da006c08b000f001c005c5390041001e018800700161fc4150849700021ee43f080330ee9002e0188021005605540f881df0276071c150800b001a17643988693003a125c00b847b003200bc2e58035016200545c48e27171d00d6000801d006e29cc4d88055154500be01785ae803305540e382a1001600342ec87310d26000400e804900ae11b401b8a9f003229ca017c1c7001a0004023402b82aa0a8400e84f9022d00662ec87370c36195c007852d00560064030402b8bb21cc4349801d0029002e00085d90e5e3e2c39886a70a7a001c00e84771d6a002c6008a9900723e3a005c0010015008601880010bb21cbc7c587310d4e001c00e849717c22e1454d8039193d00060008021000e323a010c001002f17643988693003a05540e3811c80030664236847b08ee005c000801d0212008404f805a8043042400e80210022029407b81fb024613f40314017801a11dc006853d009900060038001001a0a842378087005600bc0cc85d70e5e3e2c34d895d006a005c01e8f8f19823a1201ec00712b100d6003847500fa2cda017c001001a11bc043801d0212071c23b802e8057000423f800c800300040ca80650002066c2ec87310d26007408e4001854200ac00e8007006a071c0f480010f621e248798810800300ac00e8001008a1ecc10c4035860e0a5400e8071000217842cd85a704b20aac1894033859e1762013c027120a127c48488f921da23da013ca9d1546297c8768a72804b1764398869321de049200bc00718b5004e2e880e721de0172005c00709363e3c75a91d517c1001e037801309d2001c0d285d90e621bf4349822b100e02040058017038e13d46a38d8501fe0d9c3ee85cb00ae009a00bc295010201c4012400b801608ac00385d90e621bf4009843908760a5400b8071019204ea00bc1c70f42351c3ee400b800e0694115801309d2008401e40078456082c00385d90e621bf4349800b0b5a0a8c1588033002e35bc1b3844701d20a1453990a7154500ce52f8b8905863e8c6b7400b806a001c2ec800b098a1cc438886fd02e6005c6b7855f1c1242ec1fa81dc80171cbc7c587310e22004c005800700ce00cc5f24035995a176439886fd1a8e071c1a28aa30bb21cc437e8d6f06ce13445c785d90e621cbc009800b071216dc63f4027842216ba003c027002600d4003803f0a6601045f58bdb17c63f743978f8b17ca00c425787ee80830204137403f802600d401384e90fc22f9c0d2803d8102009201ac01d03ea01e413d4027806a009c5c74035804e00d465885331a5e329a01ac027003a2a8a013cfdd0e5e3e2c39886fd0026002c013803309a235bc6a38367038e0424079912d0b660e2454c403398f2324c8628b88804f3f7439d866f004e444c5c440279fba1cbc7c587310d4e1a4c37e80131ade351c1b381c7021203cc01385750a6600c42d284471c4e03a45c382851539009e5c58039006d005e5c48be523aa32b200acb8721de2a72009c0270026007400a823d003a1764398869303322a7c03a89dc802b007400985d90e62265c54f4013804e06942ec87310dfa351c0e384d5002e004c01980150212065441c4033804e176439886fd1a8e071c02540178066176439886fd0e5e007400b8037148616cc01a84d11ade0d9c1c489de806b00cc51e8017802e009c01981a50bb21cc437e833309d214043a0803500fd005e00b8027034a00cc2ec87310d261bf4029828501d200f451d8a3f041a35bc1b38447007e11ec23685a502d100f600b8027034a1764398869321de075401982850d4e1bf439782d709d216cc01e8069008201fa034c5d90e621c44033c55f1c1242ec244803080a7009c01985d90e621c4437e833313c227746a391cb1d2e4082020c20d000a182c37a80cd049100fe516841f1425005e01381a5003a00cc4dd8067136e083400289ab153e06942ec87310e220b5c19991cb002e4082019c027034a176439887110d4e1bf44cb8033007e007454f80ff1ade157c2b0855d03a6072c564820d000a29bc6c58951044e19c41f3834f1aae18241e882af02c20c0a01fc5d90e62265c08f40338bb21cc44cb811f004e00742ec87370c36160c05d8731132e1c4437e8333153e03fc7288fba804f00cc00a80272166023a01cc395010a36ca019c03313d600cc4f28027006601044f94033804e00cc04785d90e7619bc01380391486) (q (ReplayFast.packedGroup 4 0x2c5a6802f006a01aa014c00d008600a2020c00f00120232015c02b1da63a0c7b6818d016a14141fa9110807f3d640158f5a807b1c940094039894a12bc7e84003800603aa019c00321f100062e38000805b000c0d140298006301a012ccd3094e330a00ac0030869004e00181a6801f1204000400d88f20002004c5450001000e018800108f2000c17940058a760002001c001061211f424081970006005c03980e52115000e000800d006a11f400285350bb60024001803b23c20e82006c0010bb6002429a800508fa120401a80290556004400f8023073e018a004c001000a11f424085a5088e065c019400580020c2423e8481000a1cac0cb8171043100160008541000213ec29a80350bb6178418484450f2e11041b3847d0006120423c8197005205c4097800500ba00240128295042a0cfc006800f0026230401088ca80270744421883f0106211a007c83503a22172006c0010bf63c24432885d10c6154c42f4009800200d424085e1061211143cb802909f6176c220847d0006017c0f48d16800b000401a8481061217842228797005204bc23e819702e211e427d85350012176c22080030026003401c80151c2a386c72280b507e6001401e805f03b6036408040058002032c2ed81c7004a0cfc10a8e13000a0ad40c682d9001e) (ReplayFast.packedGroup 3 0x1a002c01a800f0012001c00284e90006000400e82ab097a016401880770022007c011807b01ee0e7c01b40078b4a08640618016800b00140048003003a12f4018800700b237c401c8024800f026c0094003806a003c097800d005e003c00480350032002c0068033007a0e8c00184451f6a00ea001c0350012003c01983a3005a05cc00a8027000e000c00d80bd077e00fc0158f668037366400d85ed1c95006600480290016003402080430032001c7e8802116a9010e0068009000e00d47e8802119c10106006802f800e010200cc1330892006408c8ed300660e8a014c0290016003c46940298052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31590 : (runProg 6 (evenMask 217) (s31590,get4 s31590 0) p31590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  intro h3 h5 h23 h28 h30 h40 h46 h64 h79 h80 h84 h92 h93 h102 h106 h108 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31590 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4646 u109 109) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5254 u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u7 Z1996 7),Z5632,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),Z6628,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z267,Z4833,Z267,Z267⟩,⟨Z1202,Z5349,Z1202,Z1202⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5725 u102 102) u109 109),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3522,(R (R Z6993 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z478,(R Z4944 u109 109),Z478,Z478⟩,⟨(R (R Z1470 u30 30) u61 61),Z5449,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,(R (R Z5832 u109 109) u117 117),Z2613,Z2613⟩,⟨Z3780,Z7385,Z3780,Z3780⟩⟩,⟨⟨(R u80 Z689 80),(R Z5030 u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1768,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1768,Z1768⟩,⟨(R u40 Z2888 40),Z6184,(R u40 Z2888 40),(R u40 Z2888 40)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5285 u109 109),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u40 Z2047 40),(R Z5656 u102 102),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3341,(R (R Z6754 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z322 71),(R Z4854 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1232,(R Z5370 u102 102),Z1232,Z1232⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z5743 u102 102) u117 117),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3578,Z7115,Z3578,Z3578⟩⟩,⟨⟨(R Z519 u3 3),(R Z4967 u93 93),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1569,Z5475,Z1569,Z1569⟩,⟨(R u116 Z2649 116),(R (R Z5859 u117 117) u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3827,Z7582,Z3827,Z3827⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z5051 u117 117),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1815,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1815,Z1815⟩,⟨(R u121 Z2957 121),Z6264,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4780 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,Z5310,Z1082,Z1082⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5681 u109 109),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3386,(R (R Z6839 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z363 71),Z4883,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5402 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5795 u109 109) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3632,Z7204,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z573 80),Z4985,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1641,Z5494,Z1641,Z1641⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5988,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3875,(R (R Z7646 u28 28) u92 92),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z853 65),Z5210,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3032 57),(R (R Z6412 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4478⟩⟩,⟨⟨⟨Z141,(R Z4809 u117 117),Z141,Z141⟩,⟨Z1128,(R Z5331 u93 93),Z1128,Z1128⟩,⟨(R u108 Z2222 108),Z5700,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3445,Z6909,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z428 65),Z4925,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R (R Z5430 u93 93) u127 127),Z1378,Z1378⟩,⟨(R u121 Z2542 121),(R Z5815 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,Z7272,Z3690,Z3690⟩⟩,⟨⟨Z618,(R (R Z5004 u102 102) u109 109),Z618,Z618⟩,⟨(R u65 Z1701 65),(R Z5515 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2828,Z6076,Z2828,Z2828⟩,⟨Z4074,(R (R Z7740 u28 28) u92 92),Z4074,Z4074⟩⟩,⟨⟨Z895,(R (R Z5234 u93 93) u127 127),Z895,Z895⟩,⟨(R u40 Z1925 40),(R Z5602 u102 102),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3197 126),Z6500,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4544 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R Z5261 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2019 71),Z5638,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩,⟨⟨(R Z272 u5 5),(R Z4838 u102 102),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1206 u23 23),(R Z5355 u109 109),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u46 Z2297 46),(R (R Z5729 u102 102) u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3546,(R (R Z7000 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u106 Z482 106),(R Z4951 u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u126 Z1542 126),(R Z5453 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2631,(R (R Z5836 u109 109) u127 127),Z2631,Z2631⟩,⟨Z3786,(R (R Z7522 u28 28) u92 92),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z719 7),(R Z5034 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1779,Z1779⟩,⟨(R u116 Z2911 116),Z6200,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4744,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1044 u5 5) u23 23),Z5292,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u40 Z2053 40),(R Z5660 u102 102),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3355,Z6794,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4858 u102 102) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),Z5384,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2407,(R (R Z5747 u102 102) u117 117),Z2407,Z2407⟩,⟨Z3594,(R (R Z7130 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R Z540 u79 79),(R Z4972 u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5480 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2665,(R Z5868 u127 127),Z2665,Z2665⟩,⟨Z3833,(R (R Z7590 u28 28) u92 92),Z3833,Z3833⟩⟩,⟨⟨Z811,Z5193,Z811,Z811⟩,⟨(R u40 Z1819 40),(R Z5566 u93 93),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2961 121),Z6292,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4380 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4785 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z5314,Z1105,Z1105⟩,⟨Z2189,(R Z5685 u109 109),Z2189,Z2189⟩,⟨Z3413,(R (R Z6845 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z387,(R Z4890 u117 117),Z387,Z387⟩,⟨Z1322,(R Z5411 u127 127),Z1322,Z1322⟩,⟨(R u108 (R u80 Z2487 80) 108),Z5800,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3642,Z7227,Z3642,Z3642⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R Z4990 u127 127),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R Z1654 u92 92),(R Z5499 u117 117),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2735,Z6004,Z2735,Z2735⟩,⟨Z3883,(R (R Z7688 u28 28) u92 92),Z3883,Z3883⟩⟩,⟨⟨Z869,Z5216,Z869,Z869⟩,⟨Z1876,Z5589,Z1876,Z1876⟩,⟨(R u121 Z3058 121),Z6428,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4488⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z4815 u93 93) u102 102),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u71 Z1165 71),(R Z5335 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,(R (R Z5704 u117 117) u127 127),Z2233,Z2233⟩,⟨Z3489,Z6926,Z3489,Z3489⟩⟩,⟨⟨Z440,Z4930,Z440,Z440⟩,⟨Z1385,(R Z5435 u109 109),Z1385,Z1385⟩,⟨Z2560,(R (R Z5819 u109 109) u117 117),Z2560,Z2560⟩,⟨Z3716,Z7320,Z3716,Z3716⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z5008 u102 102) u117 117),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1715,(R (R Z5520 u93 93) u127 127),Z1715,Z1715⟩,⟨Z2837,Z6104,Z2837,Z2837⟩,⟨Z4086,(R (R Z7747 u28 28) u92 92),Z4086,Z4086⟩⟩,⟨⟨(R u84 Z902 84),(R Z5239 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u46 (R u40 Z1935 40) 46),(R Z5606 u102 102),(R u46 (R u40 Z1935 40) 46),(R u46 (R u40 Z1935 40) 46)⟩,⟨(R u126 Z3208 126),Z6532,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4590 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4692 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z999 84),(R Z5266 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2024 u104 104),(R Z5643 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3323,Z6719,Z3323,Z3323⟩⟩,⟨⟨(R Z296 u102 102),(R Z4845 u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1212,Z5361,Z1212,Z1212⟩,⟨Z2310,(R Z5733 u102 102),Z2310,Z2310⟩,⟨Z3563,Z7024,Z3563,Z3563⟩⟩,⟨⟨(R u106 Z486 106),Z4957,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1553,(R Z5458 u102 102),Z1553,Z1553⟩,⟨(R Z2637 u52 52),Z5845,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3803,Z7540,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z725 7),(R Z5038 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u3 3),(R (R Z5551 u93 93) u109 109),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u57 Z2941 57),Z6224,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4326 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4748,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),Z5300,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2095 57),Z5673,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z6810,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z335 7),Z4874,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R Z5391 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2418,(R (R Z5751 u102 102) u127 127),Z2418,Z2418⟩,⟨Z3610,Z7139,Z3610,Z3610⟩⟩,⟨⟨(R Z545 u79 79),(R Z4976 u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5484 u109 109) u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2698 116),(R Z5872 u127 127),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3859,Z7605,Z3859,Z3859⟩⟩,⟨⟨(R u1 Z823 1),(R Z5197 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5572 u93 93),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3018,(R (R Z6364 u28 28) u92 92),Z3018,Z3018⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,Z5320,Z1118,Z1118⟩,⟨(R Z2212 u44 44),(R Z5689 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3424,Z6857,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),Z4895,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5420 u93 93) u102 102),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u57 Z2512 57),Z5804,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R (R Z7249 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u108 Z587 108),Z4995,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u1 Z1668 1),(R (R Z5505 u117 117) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6036,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4002,(R (R Z7694 u28 28) u92 92),Z4002,Z4002⟩⟩,⟨⟨Z882,(R Z5222 u93 93),Z882,Z882⟩,⟨(R Z1893 u5 5),Z5593,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z3071,(R (R Z6456 u28 28) u92 92),Z3071,Z3071⟩,Z4506⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4821 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1172 71),Z5340,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5717 u102 102) u109 109),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3500,Z6965,Z3500,Z3500⟩⟩,⟨⟨Z461,Z4935,Z461,Z461⟩,⟨(R Z1389 u92 92),(R Z5439 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5824 u109 109) u117 117),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3750,Z7331,Z3750,Z3750⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z5021 u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R Z1734 u42 42),(R Z5525 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2850 u23 23),(R (R Z6132 u28 28) u92 92),(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z4116,(R (R Z7756 u28 28) u92 92),Z4116,Z4116⟩⟩,⟨⟨(R u84 Z906 84),(R Z5243 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5621 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6560 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),(R Z5281 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u40 Z2041 40),(R Z5651 u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3333,Z6725,Z3333,Z3333⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R Z4850 u102 102),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨Z1223,(R Z5366 u102 102),Z1223,Z1223⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5737 u102 102) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3570,(R (R Z7085 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z503,Z4961,Z503,Z503⟩,⟨Z1559,(R Z5462 u102 102),Z1559,Z1559⟩,⟨(R u116 Z2644 116),Z5850,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3823,Z7572,Z3823,Z3823⟩⟩,⟨⟨(R u80 Z800 80),Z5042,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1803,(R Z5556 u93 93),Z1803,Z1803⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6248,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4776 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5304,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5677,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3380,Z6823,Z3380,Z3380⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4879 u109 109) u117 117),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u121 Z1277 121),(R (R Z5396 u109 109) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2427,(R Z5791 u109 109),Z2427,Z2427⟩,⟨Z3615,(R (R Z7178 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4980 u102 102),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5489,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5968,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3863,Z7631,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z845 65),Z5206,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1853 108),(R (R Z5577 u93 93) u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3022 57),Z6392,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4428 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4799 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R Z5326 u127 127),Z1124,Z1124⟩,⟨(R u108 Z2217 108),Z5696,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3430,Z6903,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z418 65),Z4901,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5426 u93 93),Z1358,Z1358⟩,⟨(R u57 Z2521 57),(R Z5810 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3663,(R (R Z7256 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨Z606,Z4999,Z606,Z606⟩,⟨(R u65 Z1694 65),(R Z5509 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2821 u102 102) u117 117),Z6056,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z4042,(R (R Z7733 u28 28) u92 92),Z4042,Z4042⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5227 u93 93) u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),(R Z5597 u127 127),(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6472,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4825 u93 93) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5345,Z1182,Z1182⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5721 u102 102) u117 117),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3506,Z6979,Z3506,Z3506⟩⟩,⟨⟨(R u106 Z470 106),Z4939,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1393,(R Z5443 u102 102),Z1393,Z1393⟩,⟨Z2596,(R (R Z5828 u109 109) u117 117),Z2596,Z2596⟩,⟨Z3763,(R (R Z7356 u28 28) u92 92),Z3763,Z3763⟩⟩,⟨⟨(R u46 Z661 46),(R Z5025 u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u106 Z1758 106),(R Z5529 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6160,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4246,Z7776,Z4246,Z4246⟩⟩,⟨⟨Z910,Z5249,Z910,Z910⟩,⟨(R u7 Z1990 7),(R Z5626 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),Z6580,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4634 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4648 u109 109) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5257 u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u7 Z1997 7),(R Z5634 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3315 u127 127),Z6632,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z268 u5 5),(R Z4834 u117 117),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5351 u127 127),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u108 Z2288 108),(R (R Z5726 u102 102) u109 109),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3524,(R (R Z6994 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u106 Z479 106),Z4945,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5450 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2625,(R (R Z5833 u109 109) u117 117),Z2625,Z2625⟩,⟨Z3782,(R (R Z7491 u28 28) u92 92),Z3782,Z3782⟩⟩,⟨⟨(R u80 Z692 80),(R Z5031 u109 109),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1771,(R (R Z5535 u93 93) u102 102),Z1771,Z1771⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6188,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5288 u109 109) u117 117),Z1023,Z1023⟩,⟨(R u40 Z2048 40),(R Z5657 u102 102),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3351,Z6758,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4855 u102 102) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R (R Z5372 u102 102) u127 127),Z1235,Z1235⟩,⟨Z2401,(R Z5744 u102 102),Z2401,Z2401⟩,⟨Z3579,(R (R Z7118 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨Z522,(R (R Z4968 u93 93) u102 102),Z522,Z522⟩,⟨(R Z1574 u23 23),Z5476,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2655,(R Z5863 u117 117),Z2655,Z2655⟩,⟨Z3828,Z7587,Z3828,Z3828⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z5052 u117 117),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1816,(R (R Z5563 u93 93) u109 109),Z1816,Z1816⟩,⟨(R u121 Z2958 121),Z6268,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4781,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R Z5311 u127 127),Z1088,Z1088⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5682 u109 109),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3388,(R (R Z6840 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4886,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5403,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5796,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3633,(R (R Z7205 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z574,Z4986,Z574,Z574⟩,⟨(R u80 Z1642 80),(R Z5495 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z5992 u28 28) u92 92),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3880,(R (R Z7649 u28 28) u92 92),Z3880,Z3880⟩⟩,⟨⟨(R u65 Z854 65),(R Z5211 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z5585 u93 93) u127 127),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z3033 57),Z6416,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4810,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u71 Z1158 71),(R (R Z5332 u93 93) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2223 108),(R Z5701 u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3446,Z6911,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),(R Z4926 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5431,Z1379,Z1379⟩,⟨(R u121 Z2547 121),(R Z5816 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,Z7275,Z3691,Z3691⟩⟩,⟨⟨(R Z620 u5 5),(R Z5005 u102 102),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u65 Z1704 65),(R Z5516 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2830,Z6080,Z2830,Z2830⟩,⟨Z4076,(R (R Z7741 u28 28) u92 92),Z4076,Z4076⟩⟩,⟨⟨Z897,Z5235,Z897,Z897⟩,⟨(R u46 (R u40 Z1926 40) 46),(R Z5603 u102 102),(R u46 (R u40 Z1926 40) 46),(R u46 (R u40 Z1926 40) 46)⟩,⟨(R u126 Z3199 126),Z6508,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4546 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4668,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z948 84),(R Z5262 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2021 71),(R Z5639 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩,⟨⟨Z290,(R Z4841 u109 109),Z290,Z290⟩,⟨(R (R Z1207 u20 20) u23 23),Z5356,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u46 Z2299 46),(R (R Z5730 u102 102) u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3547,Z7003,Z3547,Z3547⟩⟩,⟨⟨Z483,(R Z4952 u93 93),Z483,Z483⟩,⟨(R u126 Z1544 126),(R Z5455 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2632,(R (R Z5837 u109 109) u127 127),Z2632,Z2632⟩,⟨Z3787,(R (R Z7525 u28 28) u92 92),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5035 u109 109) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1782,(R (R Z5539 u93 93) u102 102),Z1782,Z1782⟩,⟨(R u116 Z2917 116),Z6204,(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4745,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1046 u5 5) u23 23),Z5295,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u40 Z2054 40),(R Z5661 u102 102),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3357,Z6795,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z332 71),(R Z4868 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),Z5385,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2411,(R (R Z5748 u102 102) u117 117),Z2411,Z2411⟩,⟨Z3596,(R (R Z7131 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R Z541 u79 79),(R Z4973 u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5481 u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2693 116),(R Z5869 u117 117),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3835,(R (R Z7591 u28 28) u92 92),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z814 1),(R Z5194 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R (R Z5568 u93 93) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2962 121),Z6352,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4788 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5315,Z1108,Z1108⟩,⟨Z2206,(R (R Z5686 u109 109) u127 127),Z2206,Z2206⟩,⟨Z3415,(R (R Z6847 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z389 1),Z4891,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R Z5413 u117 117),Z1331,Z1331⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z5801 u127 127),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3644,(R (R Z7228 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u108 Z581 108),(R Z4991 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1659,Z5500,Z1659,Z1659⟩,⟨Z2738,Z6008,Z2738,Z2738⟩,⟨Z3884,(R (R Z7689 u28 28) u92 92),Z3884,Z3884⟩⟩,⟨⟨Z871,(R Z5218 u117 117),Z871,Z871⟩,⟨Z1879,(R Z5590 u109 109),Z1879,Z1879⟩,⟨(R u121 Z3059 121),Z6440,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z4817 u93 93),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u71 Z1167 71),(R Z5337 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2241,Z5705,Z2241,Z2241⟩,⟨Z3491,(R (R Z6949 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z441,Z4931,Z441,Z441⟩,⟨Z1386,Z5436,Z1386,Z1386⟩,⟨Z2570,(R Z5820 u109 109),Z2570,Z2570⟩,⟨Z3722,(R (R Z7322 u28 28) u92 92),Z3722,Z3722⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5009 u102 102),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1718,(R (R Z5521 u93 93) u102 102),Z1718,Z1718⟩,⟨Z2842,Z6120,Z2842,Z2842⟩,⟨(R Z4092 u109 109),(R (R Z7748 u28 28) u92 92),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R u84 Z903 84),Z5240,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u40 Z1937 40),(R (R Z5607 u102 102) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6536 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4694 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5267 u102 102) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u40 Z2033 40),(R Z5646 u127 127),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3325,Z6720,Z3325,Z3325⟩⟩,⟨⟨(R Z297 u102 102),Z4846,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1213 84),(R Z5362 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2313,(R (R Z5734 u102 102) u117 117),Z2313,Z2313⟩,⟨Z3564,Z7062,Z3564,Z3564⟩⟩,⟨⟨Z487,(R Z4958 u109 109),Z487,Z487⟩,⟨Z1554,(R Z5459 u102 102),Z1554,Z1554⟩,⟨(R u116 Z2640 116),(R Z5846 u127 127),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3805,Z7546,Z3805,Z3805⟩⟩,⟨⟨(R u80 Z795 80),Z5039,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1791 u3 3),(R Z5552 u93 93),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u57 Z2945 57),Z6232,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4768,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),Z5301,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2097 57),Z5674,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,Z6811,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z337 7),(R Z4875 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R (R Z5393 u109 109) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2420,(R (R Z5752 u102 102) u127 127),Z2420,Z2420⟩,⟨Z3611,Z7152,Z3611,Z3611⟩⟩,⟨⟨Z546,(R Z4977 u93 93),Z546,Z546⟩,⟨Z1606,(R Z5485 u109 109),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5956,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3860,Z7609,Z3860,Z3860⟩⟩,⟨⟨(R u1 Z825 1),Z5199,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1846 108),(R (R Z5573 u93 93) u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z3019 57),Z6368,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,Z5321,Z1119,Z1119⟩,⟨(R Z2213 u44 44),Z5690,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3425,Z6863,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z404 1),(R Z4897 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1339 u122 122),(R Z5422 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2515 57),(R Z5806 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R (R Z7250 u28 28) u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z4996,(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R u1 Z1672 1),Z5506,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2809 126),Z6040,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4014,Z7705,Z4014,Z4014⟩⟩,⟨⟨Z883,(R Z5223 u93 93),Z883,Z883⟩,⟨(R Z1894 u5 5),(R Z5594 u117 117),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6460,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨Z189,(R (R Z4822 u93 93) u117 117),Z189,Z189⟩,⟨(R u71 Z1174 71),(R Z5341 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5718 u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3501,Z6970,Z3501,Z3501⟩⟩,⟨⟨(R Z462 u42 42),(R Z4936 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1390 u92 92),Z5440,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5825 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3752,Z7340,Z3752,Z3752⟩⟩,⟨⟨Z652,Z5022,Z652,Z652⟩,⟨(R u106 Z1740 106),(R Z5526 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6136,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4208,(R (R Z7767 u28 28) u92 92),Z4208,Z4208⟩⟩,⟨⟨Z907,Z5244,Z907,Z907⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5622,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6568 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4626 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5282,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u40 Z2042 40),(R Z5652 u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3335,(R (R Z6738 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4851 u102 102) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,(R Z5367 u102 102),Z1224,Z1224⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5739 u102 102) u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3572,(R (R Z7097 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R Z514 u3 3),(R Z4962 u117 117),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1560,(R (R Z5463 u102 102) u127 127),Z1560,Z1560⟩,⟨(R u116 Z2645 116),(R Z5851 u127 127),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3824,Z7575,Z3824,Z3824⟩⟩,⟨⟨(R u80 Z803 80),(R Z5043 u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1805,(R (R Z5559 u93 93) u109 109),Z1805,Z1805⟩,⟨(R u121 Z2954 121),Z6252,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4777,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5306 u127 127),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5678,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3382,(R (R Z6829 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4880 u109 109),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1282 u93 93),Z5397,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5792 u109 109) u117 117),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3616,Z7179,Z3616,Z3616⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4982,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1634,(R Z5490 u117 117),Z1634,Z1634⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5976,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3864,(R (R Z7633 u28 28) u92 92),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z847 65),(R Z5207 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1854 116),(R Z5578 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3029 57),Z6400,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R Z5327 u93 93),Z1125,Z1125⟩,⟨(R u108 Z2219 108),(R Z5697 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3437,Z6905,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z421 65),(R Z4902 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2524 57),(R Z5811 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3665,Z7259,Z3665,Z3665⟩⟩,⟨⟨Z609,Z5000,Z609,Z609⟩,⟨(R u65 Z1695 65),(R (R Z5510 u93 93) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z6060,Z2825,Z2825⟩,⟨(R Z4046 u127 127),(R (R Z7734 u28 28) u92 92),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R u84 Z891 84),(R Z5230 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5599 u102 102),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6484,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,(R Z4532 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4826,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1196,Z5346,Z1196,Z1196⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5722 u102 102),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3517,(R (R Z6982 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z472,Z4940,Z472,Z472⟩,⟨Z1461,Z5445,Z1461,Z1461⟩,⟨(R u116 Z2598 116),(R Z5829 u109 109),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3775,(R (R Z7359 u28 28) u92 92),Z3775,Z3775⟩⟩,⟨⟨(R u80 Z679 80),Z5026,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1761 u102 102),(R Z5530 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2876 u127 127),Z6168,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4248,Z7784,Z4248,Z4248⟩⟩,⟨⟨Z915,(R Z5250 u109 109),Z915,Z915⟩,⟨(R u7 Z1992 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),Z6592,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4650,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5259 u102 102),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2016 71),Z5635,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z6644,Z3317,Z3317⟩⟩,⟨⟨(R Z269 u5 5),Z4835,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5352 u102 102),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u108 Z2293 108),(R (R Z5727 u102 102) u109 109),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3528,(R (R Z6995 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z480,Z4947,Z480,Z480⟩,⟨(R u126 Z1539 126),Z5451,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2626,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2626,Z2626⟩,⟨Z3783,(R (R Z7502 u28 28) u92 92),Z3783,Z3783⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5032 u109 109) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1773,(R (R Z5536 u93 93) u102 102),Z1773,Z1773⟩,⟨(R u116 Z2905 116),Z6192,(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4740 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R Z5289 u109 109),Z1030,Z1030⟩,⟨(R u40 Z2050 40),(R Z5658 u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3352,(R (R Z6769 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z326 71),(R Z4856 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z5382 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,(R Z5745 u102 102),Z2402,Z2402⟩,⟨Z3589,(R (R Z7128 u28 28) u92 92),Z3589,Z3589⟩⟩,⟨⟨Z529,(R Z4970 u93 93),Z529,Z529⟩,⟨(R Z1579 u23 23),(R Z5477 u117 117),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2658,(R Z5864 u117 117),Z2658,Z2658⟩,⟨Z3829,(R (R Z7588 u28 28) u92 92),Z3829,Z3829⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z5053 u117 117) u127 127),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1817,(R (R Z5564 u93 93) u109 109),Z1817,Z1817⟩,⟨(R u121 Z2959 121),Z6272,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5312 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5683 u109 109) u117 117),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3390,(R (R Z6841 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z366 71),(R Z4888 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5407 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2454,Z5797,Z2454,Z2454⟩,⟨Z3635,Z7209,Z3635,Z3635⟩⟩,⟨⟨(R u108 Z576 108),(R Z4987 u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u80 Z1646 80),Z5496,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z5996,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3881,Z7659,Z3881,Z3881⟩⟩,⟨⟨(R u65 Z856 65),Z5213,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R (R Z5586 u93 93) u127 127),Z1871,Z1871⟩,⟨(R u57 Z3034 57),Z6420,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4484 u109 109)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4812 u127 127),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u71 Z1161 71),(R Z5333 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2224 108),(R Z5702 u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3447,Z6920,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z431 65),Z4928,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R Z5432 u102 102),Z1381,Z1381⟩,⟨(R u121 Z2548 121),(R Z5817 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3694,Z7280,Z3694,Z3694⟩⟩,⟨⟨(R Z621 u5 5),(R Z5006 u102 102),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1706,(R (R Z5517 u93 93) u117 117),Z1706,Z1706⟩,⟨Z2833,Z6092,Z2833,Z2833⟩,⟨(R Z4078 u102 102),(R (R Z7742 u28 28) u92 92),(R Z4078 u102 102),(R Z4078 u102 102)⟩⟩,⟨⟨Z899,(R Z5236 u102 102),Z899,Z899⟩,⟨(R u40 Z1928 40),(R (R Z5604 u102 102) u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3201 126),Z6512,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4548 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4670 u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z952 84),(R Z5263 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2022 71),Z5640,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z6708,Z3321,Z3321⟩⟩,⟨⟨Z294,Z4842,Z294,Z294⟩,⟨(R Z1208 u20 20),Z5357,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u46 Z2302 46),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3550,Z7010,Z3550,Z3550⟩⟩,⟨⟨(R u106 Z484 106),Z4954,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1545 126),(R (R Z5456 u102 102) u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2634 u52 52),Z5840,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3789,(R (R Z7528 u28 28) u92 92),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z722 7),Z5036,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u3 3),(R (R Z5540 u93 93) u102 102),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2928 u104 104),Z6208,(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨Z35,Z4746,Z35,Z35⟩,⟨(R (R Z1047 u5 5) u23 23),(R Z5297 u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u40 Z2055 40),(R (R Z5662 u102 102) u127 127),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3359,(R (R Z6796 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4869,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1248 57),(R Z5389 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2412,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2412,Z2412⟩,⟨Z3608,(R (R Z7134 u28 28) u92 92),Z3608,Z3608⟩⟩,⟨⟨Z543,(R Z4974 u93 93),Z543,Z543⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5482 u109 109),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5870 u117 117) u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3854,(R (R Z7594 u28 28) u92 92),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z817 1),Z5195,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1825 40),(R Z5569 u93 93),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2963 121),Z6356,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4790,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R Z5316 u102 102),Z1112,Z1112⟩,⟨Z2207,Z5687,Z2207,Z2207⟩,⟨Z3417,Z6848,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z392 1),(R Z4893 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5416 u127 127),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2507,Z5802,Z2507,Z2507⟩,⟨Z3645,(R (R Z7238 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z583 80),Z4993,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u1 Z1663 1),(R Z5502 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6020,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3886,(R (R Z7690 u28 28) u92 92),Z3886,Z3886⟩⟩,⟨⟨Z873,Z5219,Z873,Z873⟩,⟨Z1885,Z5591,Z1885,Z1885⟩,⟨(R u121 Z3060 121),Z6448,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4818 u93 93) u109 109),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1169 71),(R Z5338 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5706 u127 127),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3493,Z6953,Z3493,Z3493⟩⟩,⟨⟨Z443,Z4932,Z443,Z443⟩,⟨Z1387,Z5437,Z1387,Z1387⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5821 u109 109),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3742,Z7324,Z3742,Z3742⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5010 u102 102),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1724,(R Z5523 u93 93),Z1724,Z1724⟩,⟨(R Z2848 u23 23),Z6124,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z4098,(R (R Z7751 u28 28) u92 92),Z4098,Z4098⟩⟩,⟨⟨(R u84 Z904 84),Z5241,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u46 (R u40 Z1939 40) 46),Z5619,(R u46 (R u40 Z1939 40) 46),(R u46 (R u40 Z1939 40) 46)⟩,⟨Z3231,(R (R Z6544 u28 28) u92 92),Z3231,Z3231⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4702,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5277 u109 109),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u40 Z2035 40),(R Z5647 u117 117),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3326,(R (R Z6721 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z298 u102 102),Z4847,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1219 84),(R Z5364 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5735 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3566,Z7083,Z3566,Z3566⟩⟩,⟨⟨Z493,Z4959,Z493,Z493⟩,⟨Z1556,(R (R Z5460 u102 102) u117 117),Z1556,Z1556⟩,⟨(R u116 Z2642 116),(R Z5847 u117 117),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3806,Z7567,Z3806,Z3806⟩⟩,⟨⟨(R u80 Z796 80),Z5040,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1797,(R Z5553 u93 93),Z1797,Z1797⟩,⟨(R u57 Z2946 57),Z6240,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5302 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2099 57),Z5675,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3376,Z6818,Z3376,Z3376⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4876 u109 109),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 Z1271 121),(R Z5394 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2423,(R Z5789 u109 109),Z2423,Z2423⟩,⟨Z3613,Z7160,Z3613,Z3613⟩⟩,⟨⟨Z548,(R (R Z4978 u93 93) u127 127),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5487 u109 109) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5960,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3861,Z7615,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z840 65),(R Z5200 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1847 116),(R Z5574 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3020 57),Z6376,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4796,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z5322,Z1121,Z1121⟩,⟨(R Z2214 u44 44),Z5691,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3427,(R (R Z6891 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z405 1),(R Z4898 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5423 u93 93) u109 109),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u57 Z2516 57),(R Z5807 u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3656,(R (R Z7251 u28 28) u92 92),Z3656,Z3656⟩⟩,⟨⟨Z599,Z4997,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5507 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2813 126),Z6048,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4018 u109 109),Z7712,(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩,⟨⟨Z884,(R (R Z5224 u93 93) u102 102),Z884,Z884⟩,⟨(R Z1895 u5 5),Z5595,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6464,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4518 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4823 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z5343,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2278 108),(R Z5719 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3503,(R (R Z6972 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z465 u42 42),Z4937,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1391 u92 92),Z5441,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5826 u109 109),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3754,(R (R Z7353 u28 28) u92 92),Z3754,Z3754⟩⟩,⟨⟨Z657,Z5023,Z657,Z657⟩,⟨(R u106 Z1746 106),(R Z5527 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6144,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4212 u102 102),Z7769,(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩,⟨⟨Z908,(R Z5246 u127 127),Z908,Z908⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5624 u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6572,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4628 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4730 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5283,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u40 Z2043 40),(R Z5654 u102 102),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3337,Z6742,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z319 71),(R Z4852 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1226 84),(R Z5368 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5740 u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3574,Z7101,Z3574,Z3574⟩⟩,⟨⟨(R Z515 u3 3),Z4963,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1563,(R Z5473 u109 109),Z1563,Z1563⟩,⟨(R u116 Z2646 116),(R Z5852 u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3825,(R (R Z7578 u28 28) u92 92),Z3825,Z3825⟩⟩,⟨⟨(R u80 Z804 80),(R Z5046 u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1813,(R (R Z5560 u93 93) u109 109),Z1813,Z1813⟩,⟨(R u121 Z2955 121),(R (R Z6256 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4778,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5307 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R Z5679 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,Z6833,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z361 71),(R Z4881 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5398,Z1288,Z1288⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5793 u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3619,Z7185,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4983 u109 109),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u80 Z1635 80),Z5491,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z5980,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3866,(R (R Z7644 u28 28) u92 92),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z849 65),(R Z5208 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5580 u93 93) u127 127),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z3030 57),Z6404,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4470 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4807,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R Z5328 u93 93),Z1126,Z1126⟩,⟨(R u108 Z2220 108),(R Z5698 u117 117),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3441,Z6906,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),(R Z4903 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z5428 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),(R Z5812 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,Z7262,Z3670,Z3670⟩⟩,⟨⟨Z611,(R Z5001 u127 127),Z611,Z611⟩,⟨(R u65 Z1698 65),(R Z5512 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2826,(R (R Z6064 u28 28) u92 92),Z2826,Z2826⟩,⟨Z4062,(R (R Z7735 u28 28) u92 92),Z4062,Z4062⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5231 u93 93) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5600 u102 102) u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6492,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,(R (R Z4540 u102 102) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4827 u102 102),Z247,Z247⟩,⟨Z1197,Z5347,Z1197,Z1197⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5723 u102 102),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3519,Z6991,Z3519,Z3519⟩⟩,⟨⟨(R u106 Z473 106),(R Z4941 u102 102),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1464,Z5447,Z1464,Z1464⟩,⟨(R u116 Z2602 116),(R Z5830 u109 109),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3776,Z7367,Z3776,Z3776⟩⟩,⟨⟨(R u80 Z680 80),(R Z5028 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1765,(R (R Z5531 u93 93) u127 127),Z1765,Z1765⟩,⟨(R (R Z2877 u117 117) u127 127),Z6172,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4266,Z7786,Z4266,Z4266⟩⟩,⟨⟨Z917,Z5251,Z917,Z917⟩,⟨(R u7 Z1993 7),(R Z5629 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3304 126),Z6600,(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R Z4640 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4654,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R Z5260 u102 102) u109 109),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u71 Z2018 71),(R Z5637 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,Z6652,Z3318,Z3318⟩⟩,⟨⟨(R Z270 u5 5),(R Z4837 u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1205 u20 20) u23 23),Z5354,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u46 Z2296 46),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3545,(R (R Z6998 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u106 Z481 106),Z4949,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u126 Z1541 126),Z5452,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2629,(R Z5835 u109 109),Z2629,Z2629⟩,⟨Z3784,(R (R Z7512 u28 28) u92 92),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z716 7),(R Z5033 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1777,(R (R Z5537 u93 93) u102 102),Z1777,Z1777⟩,⟨(R u116 Z2909 116),(R (R Z6196 u28 28) u92 92),(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4743 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5290 u109 109),Z1032,Z1032⟩,⟨(R u40 Z2052 40),(R (R Z5659 u102 102) u117 117),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3353,Z6773,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z328 71),(R Z4857 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),Z5383,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2404,(R (R Z5746 u102 102) u127 127),Z2404,Z2404⟩,⟨Z3591,(R (R Z7129 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z535,(R (R Z4971 u93 93) u109 109),Z535,Z535⟩,⟨Z1584,Z5478,Z1584,Z1584⟩,⟨Z2659,Z5866,Z2659,Z2659⟩,⟨Z3830,(R (R Z7589 u28 28) u92 92),Z3830,Z3830⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z5055 u127 127),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1818,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2960 121),Z6284,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4783 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z5313 u93 93),Z1103,Z1103⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5684 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3412,(R (R Z6842 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4889,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5409,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u40 Z2456 40) 46),Z5799,(R u46 (R u40 Z2456 40) 46),(R u46 (R u40 Z2456 40) 46)⟩,⟨Z3641,(R (R Z7217 u28 28) u92 92),Z3641,Z3641⟩⟩,⟨⟨(R u80 Z577 80),Z4988,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u80 Z1652 80),(R Z5498 u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2713 116),Z6000,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3882,Z7660,Z3882,Z3882⟩⟩,⟨⟨Z864,Z5215,Z864,Z864⟩,⟨Z1873,(R Z5587 u102 102),Z1873,Z1873⟩,⟨(R u121 Z3048 121),Z6424,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4486⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4814 u93 93),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u71 Z1163 71),(R Z5334 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2225 108),(R Z5703 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3449,(R (R Z6922 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨Z436,(R Z4929 u109 109),Z436,Z436⟩,⟨Z1384,Z5434,Z1384,Z1384⟩,⟨(R Z2556 u117 117),(R Z5818 u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,(R (R Z7310 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨(R Z623 u5 5),(R Z5007 u102 102),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1712,(R Z5519 u93 93),Z1712,Z1712⟩,⟨Z2836,Z6100,Z2836,Z2836⟩,⟨(R Z4080 u102 102),(R (R Z7745 u28 28) u92 92),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩,⟨⟨(R u84 Z901 84),Z5238,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u46 Z1929 46),(R Z5605 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3203 126),Z6524,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4550 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R (R Z5264 u102 102) u117 117),Z969,Z969⟩,⟨(R u71 Z2023 71),(R Z5642 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,Z6717,Z3322,Z3322⟩⟩,⟨⟨(R Z295 u102 102),Z4844,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1209 84),Z5358,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2304 46),(R Z5732 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3551,Z7016,Z3551,Z3551⟩⟩,⟨⟨(R u106 Z485 106),(R Z4955 u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u126 Z1546 126),(R Z5457 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2635 u52 52),(R Z5842 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,Z7533,Z3801,Z3801⟩⟩,⟨⟨(R u7 Z723 7),Z5037,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1788 u3 3),(R (R (R Z5541 u93 93) u102 102) u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u57 Z2939 57),Z6212,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4747 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5299 u117 117),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2083,(R Z5672 u109 109),Z2083,Z2083⟩,⟨Z3372,(R (R Z6808 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z334,(R Z4872 u117 117),Z334,Z334⟩,⟨(R u57 Z1254 57),(R Z5390 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2413,(R Z5750 u102 102),Z2413,Z2413⟩,⟨Z3609,(R (R Z7136 u28 28) u92 92),Z3609,Z3609⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4975 u93 93) u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5483 u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2697 116),(R (R Z5871 u117 117) u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3858,(R (R Z7596 u28 28) u92 92),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z819 1),Z5196,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u40 Z1831 40),(R (R Z5571 u93 93) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6360,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4791 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z5318,Z1114,Z1114⟩,⟨(R Z2210 u44 44),Z5688,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3422,Z6849,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z395 1),(R Z4894 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5419 u93 93),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u57 Z2509 57),(R Z5803 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R (R Z7248 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R Z4994 u109 109),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R u1 Z1666 1),(R Z5503 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6028,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3974,(R (R Z7691 u28 28) u92 92),Z3974,Z3974⟩⟩,⟨⟨Z881,(R Z5221 u127 127),Z881,Z881⟩,⟨Z1888,Z5592,Z1888,Z1888⟩,⟨(R Z3069 u127 127),Z6452,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4502⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4820 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1171 71),(R (R Z5339 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5707 u127 127),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3498,(R (R Z6961 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z452,Z4934,Z452,Z452⟩,⟨(R Z1388 u92 92),Z5438,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5822 u109 109) u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3743,Z7326,Z3743,Z3743⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5011 u102 102) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1728,(R (R Z5524 u93 93) u109 109),Z1728,Z1728⟩,⟨(R Z2849 u23 23),Z6128,(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨Z4114,(R (R Z7753 u28 28) u92 92),Z4114,Z4114⟩⟩,⟨⟨(R u84 Z905 84),Z5242,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1977,Z5620,Z1977,Z1977⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6548 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4716 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5279,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u40 Z2036 40),(R (R Z5649 u117 117) u127 127),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3328,Z6723,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z304 7),(R Z4848 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1221 84),(R (R Z5365 u102 102) u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5736 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3568,Z7084,Z3568,Z3568⟩⟩,⟨⟨Z500,Z4960,Z500,Z500⟩,⟨Z1557,(R Z5461 u102 102),Z1557,Z1557⟩,⟨(R u116 Z2643 116),(R (R Z5849 u117 117) u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3821,(R (R Z7568 u28 28) u92 92),Z3821,Z3821⟩⟩,⟨⟨(R u80 Z798 80),(R Z5041 u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1802,(R (R Z5555 u93 93) u117 117),Z1802,Z1802⟩,⟨(R u57 Z2947 57),Z6244,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4772,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5303 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5676 u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3378,(R (R Z6819 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z340 7),(R Z4877 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5395 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2425,(R Z5790 u109 109),Z2425,Z2425⟩,⟨Z3614,Z7176,Z3614,Z3614⟩⟩,⟨⟨(R (R Z568 u16 16) u44 44),Z4979,(R (R Z568 u16 16) u44 44),(R (R Z568 u16 16) u44 44)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5488,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z5964,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3862,Z7620,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z843 65),Z5203,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5576 u93 93) u127 127),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z3021 57),Z6380,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨Z87,(R Z4798 u127 127),Z87,Z87⟩,⟨Z1123,Z5324,Z1123,Z1123⟩,⟨(R u108 Z2216 108),(R Z5692 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3428,Z6895,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4900 u117 117) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z5425 u93 93),Z1341,Z1341⟩,⟨(R u57 Z2518 57),Z5808,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,(R (R Z7254 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨Z602,(R Z4998 u117 117),Z602,Z602⟩,⟨(R u65 Z1692 65),(R Z5508 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),Z6052,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4022,Z7715,Z4022,Z4022⟩⟩,⟨⟨(R Z885 u20 20),(R Z5226 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1897 u5 5),Z5596,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6468,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4524 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4824 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,(R Z5344 u109 109),Z1177,Z1177⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5720 u102 102),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩,⟨⟨Z469,(R Z4938 u93 93),Z469,Z469⟩,⟨(R Z1392 u92 92),(R Z5442 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u116 Z2589 116),(R (R Z5827 u109 109) u127 127),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3756,(R (R Z7355 u28 28) u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u46 Z659 46),Z5024,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u106 Z1753 106),(R (R Z5528 u93 93) u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2874 u117 117),Z6148,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4218,Z7770,Z4218,Z4218⟩⟩,⟨⟨Z909,(R Z5247 u102 102),Z909,Z909⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5625 u109 109),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 Z3301 126),Z6576,(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z4630 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4732 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5284 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u40 Z2044 40),(R (R Z5655 u102 102) u109 109),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3339,Z6748,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z321 71),(R Z4853 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1227 84),(R (R Z5369 u102 102) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5742 u102 102) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3575,Z7107,Z3575,Z3575⟩⟩,⟨⟨(R Z517 u3 3),(R Z4965 u127 127),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1566,Z5474,Z1566,Z1566⟩,⟨(R u116 Z2647 116),(R Z5857 u117 117),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3826,Z7580,Z3826,Z3826⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z5047 u117 117),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1814,(R (R Z5561 u93 93) u109 109),Z1814,Z1814⟩,⟨(R u121 Z2956 121),Z6260,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4779,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R Z5309 u117 117) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z5680 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,Z6838,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4882 u109 109) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1296,Z5400,Z1296,Z1296⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5794 u109 109),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3620,Z7203,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4984,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u80 Z1640 80),(R Z5493 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2709 116),Z5984,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3868,(R (R Z7645 u28 28) u92 92),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z851 65),Z5209,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1859 108),(R (R Z5581 u93 93) u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3031 57),Z6408,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4472 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4808,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R (R Z5329 u93 93) u102 102),Z1127,Z1127⟩,⟨(R u108 Z2221 108),Z5699,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3443,(R (R Z6907 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z427 65),(R Z4923 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5429 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),Z5814,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,Z7266,Z3689,Z3689⟩⟩,⟨⟨Z615,(R Z5003 u102 102),Z615,Z615⟩,⟨(R u65 Z1700 65),(R (R Z5513 u93 93) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2827,Z6068,Z2827,Z2827⟩,⟨(R Z4068 u93 93),(R (R Z7738 u28 28) u92 92),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u84 Z894 84),(R Z5232 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5601 u102 102),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3195 126),(R (R Z6496 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4542 u102 102)⟩⟩,⟨⟨⟨Z259,Z4832,Z259,Z259⟩,⟨Z1198,(R Z5348 u117 117),Z1198,Z1198⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5724 u102 102) u127 127),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3521,(R (R Z6992 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u106 Z476 106),Z4943,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5448,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2611 u122 122),(R (R Z5831 u109 109) u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3778,Z7377,Z3778,Z3778⟩⟩,⟨⟨Z683,(R Z5029 u109 109),Z683,Z683⟩,⟨Z1767,(R (R Z5533 u93 93) u102 102),Z1767,Z1767⟩,⟨Z2878,Z6180,Z2878,Z2878⟩,(R Z4272 u102 102)⟩,⟨⟨Z932,Z5253,Z932,Z932⟩,⟨(R u7 Z1995 7),(R (R Z5631 u109 109) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3305 126),Z6604,(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4644 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31590 ok31590)
