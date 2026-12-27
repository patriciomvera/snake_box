import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s23191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144000075715575836) (lf 57349) (lf 57349)) (node (lf 11068532859376786292772) (lf 1103464382010146836) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15504007331) (lf 6494001593950499291158) (lf 15504007331) (lf 15504007331)) (lf 3490125)) (node (node (lf 614411) (lf 125355869110316) (lf 614411) (lf 614411)) (node (lf 101717107859607) (lf 666607513789169672) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114718439) (lf 999917870841004064) (lf 17114718439) (lf 17114718439)) (lf 85771235328024)) (node (node (lf 18143619768329) (lf 14227947604) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042086981) (lf 792708308187611144) (lf 55531042086981) (lf 55531042086981)) (node (lf 1121531563521802424) (lf 101166478770218) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 16644104312)) (node (node (lf 2617548835) (lf 9372062984415078187066) (lf 2617548835) (lf 2617548835)) (node (lf 9003002017000365523092) (lf 7969885229540465754124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3391773) (lf 999917871512141912) (lf 3391773) (lf 3391773)) (lf 1035930175722176536))) (node (node (node (lf 1138823) (lf 15435874344) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 134703328296992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61029942616103) (lf 7453376400973216923670) (lf 61029942616103) (lf 61029942616103)) (lf 3539297)) (node (node (lf 647215) (lf 1116987273641558060) (lf 647215) (lf 647215)) (node (lf 1531963) (lf 6493929528659879837704) (lf 1531963) (lf 1531963)) (node (lf 1007699) (lf 7969786163542802956324) (lf 1007699) (lf 1007699)) (lf 85769020735499)) (node (node (lf 102814874558611) (lf 17046683754) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277897) (lf 8191327221019652587528) (lf 13356277897) (lf 13356277897)) (node (lf 69826438225983) (lf 101166881767472) (lf 69826438225983) (lf 69826438225983)) (lf 1035933476740448320)) (node (node (lf 125905692565667) (lf 1144030862041055308) (lf 125905692565667) (lf 125905692565667)) (node (lf 53332287332377) (lf 7969687075554907602964) (lf 53332287332377) (lf 53332287332377)) (lf 3162411) (lf 774704900767809564))) (node (node (node (lf 4630618117) (lf 954868679756480552) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 1103500667773452336) (lf 11745452199) (lf 11745452199)) (node (lf 9076870067985174806694) (lf 972862187813208090) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387)) (node (node (lf 1812127763) (lf 12214599734) (lf 1812127763) (lf 1812127763)) (node (lf 12953559197) (lf 792708304429383688) (lf 12953559197) (lf 12953559197)) (node (lf 958565) (lf 8781623046772594769956) (lf 958565) (lf 958565)) (lf 11543830572)) (node (node (lf 103914386186381) (lf 1035927976699068470) (lf 103914386186381) (lf 103914386186381)) (node (lf 42336231399437) (lf 8191020978444014092300) (lf 42336231399437) (lf 42336231399437)) (node (lf 3383707) (lf 12348883006) (lf 3383707) (lf 3383707)) (lf 136348770959466)) (node (node (lf 1035923583015338118) (lf 1117009263874277460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810525) (lf 828753600833699860) (lf 1810525) (lf 1810525)) (lf 3440955) (lf 102265050841116))) (node (node (node (lf 1122439) (lf 125351037239336) (lf 1122439) (lf 1122439)) (node (lf 3959873587) (lf 1103503968992739416) (lf 3959873587) (lf 3959873587)) (node (lf 1941613) (lf 91266444738592) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 85771907383428) (lf 12885688384) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557171377) (lf 6494001586253917896712) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114800375) (lf 1071957877524906022) (lf 17114800375) (lf 17114800375)) (lf 622603)) (node (node (lf 4228112411) (lf 8412580091001303466042) (lf 4228112411) (lf 4228112411)) (node (lf 14295916691) (lf 76969974956044) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 972888576092618814) (lf 3293455) (lf 3293455)) (lf 12482723864)) (node (node (lf 58827831877675) (lf 1144039658134257764) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332690051105) (lf 8781623037976501747732) (lf 53332690051105) (lf 53332690051105)) (lf 3195205) (lf 8412580074508629049372)))) (node (node (node (node (lf 548869) (lf 9371981903129110954012) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 1103472078591655956) (lf 97318390292645) (lf 97318390292645)) (node (lf 57731139018789) (lf 7969741119849947774998) (lf 57731139018789) (lf 57731139018789)) (lf 3473749)) (node (node (lf 1663115) (lf 139649520484396) (lf 1663115) (lf 1663115)) (node (lf 828762948696850582) (lf 828743704423596040) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1958125) (lf 828753601907441700) (lf 1958125) (lf 1958125)) (lf 94560952975371)) (node (node (lf 48930482233365) (lf 15435874400) (lf 48930482233365) (lf 48930482233365)) (node (lf 15369543875) (lf 891787497708175368) (lf 15369543875) (lf 15369543875)) (node (lf 1007675) (lf 891806189405847594) (lf 1007675) (lf 1007675)) (lf 17046683659)) (node (node (lf 11476967587) (lf 1116998268757835840) (lf 11476967587) (lf 11476967587)) (node (lf 5973270551) (lf 8781623033578455236620) (lf 5973270551) (lf 5973270551)) (lf 3522845) (lf 1116998268757737496))) (node (node (node (lf 1204363) (lf 837769590141796392) (lf 1204363) (lf 1204363)) (node (lf 3288719399) (lf 1103475378200330276) (lf 3288719399) (lf 3288719399)) (node (lf 108203214782563847118569510) (lf 7969903249436533407766) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3457381)) (node (node (lf 1302663) (lf 1026915279752134700) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957843482) (lf 7305586267904576503816) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 111830139851395718072385586) (lf 909828290805055524) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1138728)) (node (node (lf 10671579283) (lf 837769592691966006) (lf 10671579283) (lf 10671579283)) (node (lf 1777861) (lf 5682263784414951669772) (lf 1777861) (lf 1777861)) (node (lf 140204310388959) (lf 7969885249331675054128) (lf 140204310388959) (lf 140204310388959)) (lf 139646433067019)) (node (node (lf 1026915284114751620) (lf 136347495694412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16644776148) (lf 765693303332274196) (lf 16644776148) (lf 16644776148)) (lf 3326251) (lf 864776894657396764))) (node (node (node (lf 11074084997) (lf 1144019866924613672) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 118759604838488) (lf 1450033) (lf 1450033)) (node (lf 66527500738601) (lf 7453250302382673575962) (lf 66527500738601) (lf 66527500738601)) (lf 3482023)) (node (node (lf 14161191059) (lf 139650191573046) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 972852292208558088) (lf 69823350956091) (lf 69823350956091)) (node (lf 2007253) (lf 828759099599880230) (lf 2007253) (lf 2007253)) (lf 94564442800139)) (node (node (lf 846763051944411276) (lf 8486457137089800208438) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 100344827939107644646129676) (lf 7969669056758351577100) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 3260681) (lf 909835988728627270) (lf 3260681) (lf 3260681)) (lf 10469212184)) (node (node (lf 26940786663461) (lf 1035944469642133588) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241820749) (lf 8191102047635353419796) (lf 6241820749) (lf 6241820749)) (lf 3244351) (lf 10469769244))) (node (node (node (lf 1122313) (lf 125351439925288) (lf 1122313) (lf 1122313)) (node (lf 12550824099) (lf 5460866824533992112136) (lf 12550824099) (lf 12550824099)) (node (lf 7315693645) (lf 96764002959392) (lf 7315693645) (lf 7315693645)) (lf 3416479)) (node (node (lf 116558702747780) (lf 136352327729216) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953518256) (lf 7453232278088559411208) (lf 12953518256) (lf 12953518256)) (node (lf 17114783927) (lf 8191246172719034187814) (lf 17114783927) (lf 17114783927)) (lf 14228217940)) (node (node (lf 6375858207) (lf 1026922976333365306) (lf 6375858207) (lf 6375858207)) (node (lf 48933972254741) (lf 738667311682322444) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326229) (lf 7969903275824812474438) (lf 3326229) (lf 3326229)) (lf 786456)) (node (node (lf 102816082665643) (lf 1103463281693196296) (lf 102816082665643) (lf 102816082665643)) (node (lf 12986944728738600517664) (lf 693636810148102166) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211591) (lf 954848888547278876)))) (node (node (node (node (lf 286739) (lf 94565113888808) (lf 286739) (lf 286739)) (node (lf 130303739125901) (lf 1103472078725873686) (lf 130303739125901) (lf 130303739125901)) (node (lf 125909316706469) (lf 7305676347593705472022) (lf 125909316706469) (lf 125909316706469)) (lf 3424599)) (node (node (lf 42334217805837) (lf 9371783753541599313964) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986125593821334) (lf 7969660047360073564168) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15973843120) (lf 6494019616045590200356) (lf 15973843120) (lf 15973843120)) (lf 85771235426332)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 1071931485487349768) (lf 15369543813) (lf 15369543813)) (node (lf 2007277) (lf 8781541985277836836906) (lf 2007277) (lf 2007277)) (lf 1144014369366392843)) (node (node (lf 12013854883) (lf 1144019866924875840) (lf 12013854883) (lf 12013854883)) (node (lf 1777753) (lf 7969669061156398088212) (lf 1777753) (lf 1777753)) (lf 3277089) (lf 1035944469373550616))) (node (node (node (lf 1597587) (lf 100062001020968) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 1103500666968145956) (lf 4228243499) (lf 4228243499)) (node (lf 135805726941351) (lf 8781623039076013375510) (lf 135805726941351) (lf 135805726941351)) (lf 3457383)) (node (node (lf 2214731789) (lf 9371972904725949218860) (lf 2214731789) (lf 2214731789)) (node (lf 103366643826842) (lf 675614717875765256) (lf 103366643826842) (lf 103366643826842)) (node (lf 2023651) (lf 891802890870964260) (lf 2023651) (lf 2023651)) (lf 116557561364520)) (node (node (lf 1286173) (lf 7822284278442500816950) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 6272559594774731063308) (lf 1663051) (lf 1663051)) (node (lf 17114710238) (lf 972874283515314224) (lf 17114710238) (lf 17114710238)) (lf 125351037239307)) (node (node (lf 56628540153895) (lf 1144039658134208588) (lf 56628540153895) (lf 56628540153895)) (node (lf 14967005387) (lf 891794094777696276) (lf 14967005387) (lf 14967005387)) (lf 3178801) (lf 1026906483658653724))) (node (node (node (lf 13221601413) (lf 126450682921000) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681342992) (lf 134705073340478) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1621361843598295080) (lf 999883785980330010) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3252619)) (node (node (lf 12013756563) (lf 12483035194) (lf 12013756563) (lf 12013756563)) (node (lf 96114251527134608856825886) (lf 6493992579054663139336) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 991351) (lf 792724800862027814) (lf 991351) (lf 991351)) (lf 12214255627)) (node (node (lf 8117414155484147122316) (lf 1035927976699232310) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7449731147) (lf 7305604284502109274124) (lf 7449731147) (lf 7449731147)) (node (lf 3195149) (lf 972888582535184458) (lf 3195149) (lf 3195149)) (lf 327704)) (node (node (lf 57727649128487) (lf 1117018059967332448) (lf 57727649128487) (lf 57727649128487)) (node (lf 1810589) (lf 972878684514615316) (lf 1810589) (lf 1810589)) (lf 3375425) (lf 136349911810076))) (node (node (node (lf 9740061023700435124228) (lf 139646433312808) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 34638307581975) (lf 6124949611188743929864) (lf 34638307581975) (lf 34638307581975)) (node (lf 1941677) (lf 118759604551712) (lf 1941677) (lf 1941677)) (lf 3539325)) (node (node (lf 100615985488019) (lf 15301640268) (lf 100615985488019) (lf 100615985488019)) (node (lf 5033746499) (lf 8781397851398063046664) (lf 5033746499) (lf 5033746499)) (node (lf 13872496543863466164312) (lf 8191327237512327004198) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 15301640203)) (node (node (lf 122056462254230) (lf 954865382698156090) (lf 122056462254230) (lf 122056462254230)) (node (lf 119311307530437) (lf 7453250294686092181516) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293463) (lf 972886378143219782) (lf 3293463) (lf 3293463)) (lf 16643981336)) (node (node (lf 837765199746654346) (lf 134699302060040) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1859683) (lf 82467533094934) (lf 1859683) (lf 1859683)) (lf 3342663) (lf 85769021128732)))) (node (node (node (node (lf 1138821) (lf 622632) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 134701180551200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003074083391570215076) (lf 972878684648833046) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408225)) (node (node (lf 94567463469188) (lf 94564443062316) (lf 94567463469188) (lf 94567463469188)) (node (lf 136352328261814) (lf 675614713043927048) (lf 136352328261814) (lf 136352328261814)) (node (lf 974947) (lf 828759099465662500) (lf 974947) (lf 974947)) (lf 819740903416971292)) (node (node (lf 10404224882845061103626) (lf 15435907174) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15503777987) (lf 891787499989942280) (lf 15503777987) (lf 15503777987)) (node (lf 1941693) (lf 8781623050071129653290) (lf 1941693) (lf 1941693)) (lf 102261695397899)) (node (node (lf 8338730055520019054755) (lf 9372062987713613070400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8120967257) (lf 6125012668180596998164) (lf 8120967257) (lf 8120967257)) (lf 3227943) (lf 139646433230872))) (node (node (node (lf 1409359877) (lf 1026922976333217832) (lf 1409359877) (lf 1409359877)) (node (lf 7449600047) (lf 1103478677137915946) (lf 7449600047) (lf 7449600047)) (node (lf 1108016365720846502) (lf 765696601867157530) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342697)) (node (node (lf 3288604689) (lf 102266795671606) (lf 3288604689) (lf 3288604689)) (node (lf 12953559227) (lf 693629113566707720) (lf 12953559227) (lf 12953559227)) (node (lf 1859763) (lf 8781541981979301953572) (lf 1859763) (lf 1859763)) (lf 126453166161960)) (node (node (lf 51129237069837) (lf 9150449851752004452406) (lf 51129237069837) (lf 51129237069837)) (node (lf 12175328513094792527882) (lf 7231790286609372577804) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3318163) (lf 108863999754302) (lf 3318163) (lf 3318163)) (lf 1144039659006836836)) (node (node (lf 88859811120685952352403462) (lf 139646433312844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122060556353690) (lf 7969732111551181389844) (lf 122060556353690) (lf 122060556353690)) (lf 3408183) (lf 1144000075715117084))) (node (node (node (lf 73735) (lf 116554675683368) (lf 73735) (lf 73735)) (node (lf 12953460911) (lf 134703328591940) (lf 12953460911) (lf 12953460911)) (node (lf 109412288176133265261609002) (lf 792724797103849504) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3449251)) (node (node (lf 46731190542357) (lf 136351925076026) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356162593) (lf 8191093033839028895752) (lf 35738356162593) (lf 35738356162593)) (node (lf 8523800631) (lf 909828290939273254) (lf 8523800631) (lf 8523800631)) (lf 12886007872)) (node (node (lf 2214846487) (lf 9371981917422762115126) (lf 2214846487) (lf 2214846487)) (node (lf 1728595) (lf 747674506507845644) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 1071975470918910040) (lf 3162383) (lf 3162383)) (lf 126450682626072)) (node (node (lf 57727112224777) (lf 1144050653250650208) (lf 57727112224777) (lf 57727112224777)) (node (lf 69825498701903) (lf 7453376399873705295892) (lf 69825498701903) (lf 69825498701903)) (lf 3506497) (lf 837755297698627612))) (node (node (node (lf 1138699) (lf 105564659515436) (lf 1138699) (lf 1138699)) (node (lf 11437512780695877238806) (lf 8190984947447971807240) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69826438324303) (lf 909835981346619424) (lf 69826438324303) (lf 69826438324303)) (lf 3441023)) (node (node (lf 819742003734659206) (lf 17046683724) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624729795) (lf 765686710423339016) (lf 13624729795) (lf 13624729795)) (node (lf 136905775325369) (lf 8781650069469870669862) (lf 136905775325369) (lf 136905775325369)) (lf 15436177510)) (node (node (lf 53330676293657) (lf 9371972912422530613306) (lf 53330676293657) (lf 53330676293657)) (node (lf 119311307415701) (lf 891813890684928012) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244315) (lf 1071965570348154950) (lf 3244315) (lf 3244315)) (lf 100060658843672)) (node (node (lf 26941055131685) (lf 1103475376589717516) (lf 26941055131685) (lf 26941055131685)) (node (lf 15504023779) (lf 6493992586751244533782) (lf 15504023779) (lf 15504023779)) (lf 3342667) (lf 9150539909450900865052))))) (node (node (node (node (node (lf 90117) (lf 8486529180390187106332) (lf 90117) (lf 90117)) (node (lf 11068532859376786292748) (lf 1103466581033435156) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1876069) (lf 828753600967917590) (lf 1876069) (lf 1876069)) (lf 3375445)) (node (node (lf 1155211) (lf 126455380754476) (lf 1155211) (lf 1155211)) (node (lf 135802102669479) (lf 6124985639985762959368) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040911023) (lf 118754235842592) (lf 16040911023) (lf 16040911023)) (lf 9060024344)) (node (node (lf 48930482233367) (lf 136353669906516) (lf 48930482233367) (lf 48930482233367)) (node (lf 11953868503918561476612) (lf 101164197068808) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136905573990584) (lf 891813892698193962) (lf 136905573990584) (lf 136905573990584)) (lf 16643981323)) (node (node (lf 2885984291) (lf 1026926274868248640) (lf 2885984291) (lf 2885984291)) (node (lf 9003002018649834291348) (lf 8781541968785162420236) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3440925) (lf 1071975465952804952) (lf 3440925) (lf 3440925)) (lf 102261695397912))) (node (node (node (lf 1204359) (lf 868392) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 134704670638112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57731273252903) (lf 7969885235038023893014) (lf 57731273252903) (lf 57731273252903)) (lf 3375461)) (node (node (lf 81605370723245044590002182) (lf 1144008871808434220) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 828744803935240200) (lf 34638576050203) (lf 34638576050203)) (node (lf 811091) (lf 792723701350400036) (lf 811091) (lf 811091)) (lf 94567328481320)) (node (node (lf 10537361555) (lf 139654620758136) (lf 10537361555) (lf 10537361555)) (node (lf 1777863) (lf 972852293282758664) (lf 1777863) (lf 1777863)) (node (lf 14093884496544902529118) (lf 891809487940730928) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 116553870311435)) (node (node (lf 125905692565637) (lf 125351037239372) (lf 125905692565637) (lf 125905692565637)) (node (lf 66526426865689) (lf 693635713455046676) (lf 66526426865689) (lf 66526426865689)) (lf 3195179) (lf 10469310492))) (node (node (node (lf 4630683653) (lf 105559559241768) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 1103503966308384816) (lf 16040452267) (lf 16040452267)) (node (lf 66527500755045) (lf 6493992588950267789338) (lf 66527500755045) (lf 66527500755045)) (lf 3285391)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 101164196823048) (lf 12684992669) (lf 12684992669)) (node (lf 958549) (lf 1071946878650482724) (lf 958549) (lf 958549)) (lf 11543085067)) (node (node (lf 121506572230797) (lf 1116992771199696950) (lf 121506572230797) (lf 121506572230797)) (node (lf 59928551710733) (lf 666609717644263436) (lf 59928551710733) (lf 59928551710733)) (node (lf 3178761) (lf 130854232637502) (lf 3178761) (lf 3178761)) (lf 139646433312779)) (node (node (lf 1035927981061849222) (lf 1026937270387376212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510321749) (lf 747678906165018644) (lf 6510321749) (lf 6510321749)) (lf 3506491) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 126450683084840) (lf 1237127) (lf 1237127)) (node (lf 12550856883) (lf 134704670769240) (lf 12550856883) (lf 12550856883)) (node (lf 7315742821) (lf 891806189405683744) (lf 7315742821) (lf 7315742821)) (lf 3219847)) (node (node (lf 116558702747794) (lf 125357211287616) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115490054320) (lf 828753600028393480) (lf 106115490054320) (lf 106115490054320)) (node (lf 16712130791) (lf 91266444935206) (lf 16712130791) (lf 16712130791)) (lf 1138764)) (node (node (lf 6375596059) (lf 8486367067296275890234) (lf 6375596059) (lf 6375596059)) (node (lf 1728707) (lf 891789696731185164) (lf 1728707) (lf 1728707)) (node (lf 3326223) (lf 118754235842622) (lf 3326223) (lf 3326223)) (lf 12885426200)) (node (node (lf 90067113590792198824411146) (lf 1144040757645885542) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332690018337) (lf 999880488116797460) (lf 53332690018337) (lf 53332690018337)) (lf 3227973) (lf 8486367050803601473564)))) (node (node (node (node (lf 155659) (lf 11543085096) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 134700107022356) (lf 97318390292621) (lf 97318390292621)) (node (lf 107598678076773038304280644) (lf 8191102048734865047574) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 1155085) (lf 819749695282135084) (lf 1155085) (lf 1155085)) (node (lf 1107986675685277862) (lf 666607515802435592) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16040960177) (lf 7969741127546529169444) (lf 16040960177) (lf 16040960177)) (lf 1105944)) (node (node (lf 48929945329673) (lf 868448) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182403) (lf 909801896486092808) (lf 125908377182403) (lf 125908377182403)) (node (lf 1007725) (lf 1071950177185021994) (lf 1007725) (lf 1007725)) (lf 17046790270)) (node (node (lf 12013838499) (lf 954868680561950784) (lf 12013838499) (lf 12013838499)) (node (lf 5570617367) (lf 5682272796012252938260) (lf 5570617367) (lf 5570617367)) (lf 3178785) (lf 1144019866924613656))) (node (node (node (lf 1335435) (lf 864791188308672552) (lf 1335435) (lf 1335435)) (node (lf 4228259887) (lf 1103478676735262756) (lf 4228259887) (lf 4228259887)) (node (lf 108203214782563297027211302) (lf 8191264178321450680342) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506533)) (node (node (lf 1433759) (lf 94565114314796) (lf 1433759) (lf 1433759)) (node (lf 11585104749883086422042) (lf 7453160220494521352200) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023669) (lf 972878685588357156) (lf 2023669) (lf 2023669)) (lf 100064886702120)) (node (node (lf 12550660251) (lf 8412553067204515938358) (lf 12550660251) (lf 12550660251)) (node (lf 1613961) (lf 666609712812425228) (lf 1613961) (lf 1613961)) (node (lf 140204243271902) (lf 891809490222497840) (lf 140204243271902) (lf 140204243271902)) (lf 1026937269984591883)) (node (node (lf 125355399856260) (lf 139646433230924) (lf 125355399856260) (lf 125355399856260)) (node (lf 14967087315) (lf 792714901499150356) (lf 14967087315) (lf 14967087315)) (lf 3391789) (lf 85767007567900))) (node (node (node (lf 13221568645) (lf 116553870311464) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605737) (lf 16443179112) (lf 35737416605737) (lf 35737416605737)) (node (lf 1621361843598311524) (lf 7305703371390492999706) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3359091)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956087) (lf 999873890375434248) (lf 69823350956087) (lf 69823350956087)) (node (lf 2023543) (lf 792724798043455526) (lf 2023543) (lf 2023543)) (lf 1026915282369413164)) (node (node (lf 990878240020267148) (lf 9150539923744552026166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12249124504285601103884) (lf 6125012663782550487052) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 3293449) (lf 972886383511928902) (lf 3293449) (lf 3293449)) (lf 1035913683047514136)) (node (node (lf 22542605918217) (lf 9371981933915436531796) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241820701) (lf 747678908983590932) (lf 6241820701) (lf 6241820701)) (lf 3277119) (lf 125354795368476))) (node (node (node (lf 22541666230281) (lf 1144039658134208552) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550824083) (lf 5534653800828964536328) (lf 12550824083) (lf 12550824083)) (node (lf 7315693613) (lf 107764488110112) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (node (lf 106115490054320) (lf 7969741112153366380552) (lf 106115490054320) (lf 106115490054320)) (node (lf 16577781943) (lf 8781541983078813581350) (lf 16577781943) (lf 16577781943)) (lf 1106016)) (node (node (lf 10671579287) (lf 1035930175722324026) (lf 10671579287) (lf 10671579287)) (node (lf 102762974726248130400632900) (lf 6494001588452941152268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3162391) (lf 8191264204709729747014) (lf 3162391) (lf 3162391)) (lf 15301640216)) (node (node (lf 102815948431523) (lf 1103472077786349576) (lf 102815948431523) (lf 102815948431523)) (node (lf 12986944728738600517664) (lf 8191048005539336503318) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227975) (lf 85768350040092)))) (node (node (node (node (lf 548899) (lf 12214255656) (lf 548899) (lf 548899)) (node (lf 103915728511141) (lf 1103478675795738646) (lf 103915728511141) (lf 103915728511141)) (node (lf 130307497435301) (lf 7969759134248457289750) (lf 130307497435301) (lf 130307497435301)) (lf 3490135)) (node (node (lf 80999653353768227677749252) (lf 864785691555921964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 136902151184567) (lf 8191020976244990836744) (lf 136902151184567) (lf 136902151184567)) (node (lf 958563) (lf 828755800930730020) (lf 958563) (lf 958563)) (lf 10470088732)) (node (node (lf 85231410240267290920763402) (lf 15301689444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182341) (lf 7453376393276635529224) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007261) (lf 7969903260431649685546) (lf 2007261) (lf 2007261)) (lf 1026922976333217803)) (node (node (lf 15235080355) (lf 8486529200181396406336) (lf 15235080355) (lf 15235080355)) (node (lf 6510288981) (lf 8191029990041315360788) (lf 6510288981) (lf 6510288981)) (lf 3227941) (lf 1117009263874179096))) (node (node (node (lf 1597603) (lf 1144014369366392872) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 134701181108260) (lf 7449468971) (lf 7449468971)) (node (lf 131407143297191) (lf 999881587628425238) (lf 131407143297191) (lf 131407143297191)) (lf 3178857)) (node (node (lf 3288473613) (lf 1035922479409578028) (lf 3288473613) (lf 3288473613)) (node (lf 103366643761306) (lf 8781325793804024987656) (lf 103366643761306) (lf 103366643761306)) (node (lf 2023635) (lf 972867685371592740) (lf 2023635) (lf 2023635)) (lf 6442778635)) (node (node (lf 18143888236565) (lf 864791190456238134) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829174317131) (lf 6493920523659648335884) (lf 58829174317131) (lf 58829174317131)) (node (lf 3187075) (lf 8781623053369664536624) (lf 3187075) (lf 3187075)) (lf 7114326027)) (node (node (lf 88858040197222780681601030) (lf 126450951569484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14967005339) (lf 972858889278324756) (lf 14967005339) (lf 14967005339)) (lf 3244337) (lf 1035913683047612444))) (node (node (node (lf 11074183301) (lf 7114162216) (lf 11074183301) (lf 11074183301)) (node (lf 11215908654132681310224) (lf 16442523710) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 61030211084331) (lf 7453376403172240179226) (lf 61030211084331) (lf 61030211084331)) (lf 3375481)) (node (node (lf 14161240211) (lf 125356808634426) (lf 14161240211) (lf 14161240211)) (node (lf 96114251527134608588390430) (lf 828752500516749320) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8121147447) (lf 101166210334758) (lf 8121147447) (lf 8121147447)) (lf 12483354682)) (node (node (lf 990895282651824268) (lf 1116992771199860790) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6375989319) (lf 7969687071156861091852) (lf 6375989319) (lf 6375989319)) (node (lf 3244301) (lf 111063023288394) (lf 3244301) (lf 3244301)) (lf 105557411561496)) (node (node (lf 57727112241161) (lf 1144039658134208608) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832803997) (lf 101165002719252) (lf 14832803997) (lf 14832803997)) (lf 3408193) (lf 139648446742556))) (node (node (node (lf 9740061028098481635332) (lf 1144050653250650152) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11437260579116744491030) (lf 6493884492663606050824) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15906676909) (lf 122058139484192) (lf 15906676909) (lf 15906676909)) (lf 3359103)) (node (node (lf 86871553228934) (lf 15435874380) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624713411) (lf 765686707604766728) (lf 13624713411) (lf 13624713411)) (node (lf 1693419988264583272) (lf 972868785957175334) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 15301959780)) (node (node (lf 35736342732825) (lf 1026922976333529146) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311307530389) (lf 765688909446594572) (lf 119311307530389) (lf 119311307530389)) (node (lf 3522841) (lf 8781623065464292442182) (lf 3522841) (lf 3522841)) (lf 17046683672)) (node (node (lf 837764100167843978) (lf 1103463281961631756) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6913040483) (lf 972859988789952534) (lf 6913040483) (lf 6913040483)) (lf 3195211) (lf 1116978477548535836)))) (node (node (node (node (lf 1204357) (lf 14227767336) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 134701985955872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1099008066820014244) (lf 999900282413105174) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3440993)) (node (node (lf 94568470126730) (lf 1026915279751970860) (lf 94568470126730) (lf 94568470126730)) (node (lf 16644513974) (lf 6051207670890045292552) (lf 16644513974) (lf 16644513974)) (node (lf 974931) (lf 792723698531827748) (lf 974931) (lf 974931)) (lf 85767007469579)) (node (node (lf 87421711769747) (lf 136354877866086) (lf 87421711769747) (lf 87421711769747)) (node (lf 126457193447558) (lf 8781541966586139164680) (lf 126457193447558) (lf 126457193447558)) (node (lf 1810621) (lf 101166881423408) (lf 1810621) (lf 1810621)) (lf 102263910383674)) (node (node (lf 1351717) (lf 116554675683404) (lf 1351717) (lf 1351717)) (node (lf 6510288921) (lf 6272586620770541846548) (lf 6510288921) (lf 6510288921)) (lf 3260711) (lf 1035953265466703896))) (node (node (node (lf 2483101701) (lf 1035930175722176552) (lf 2483101701) (lf 2483101701)) (node (lf 11879702699) (lf 1103490771766001706) (lf 11879702699) (lf 11879702699)) (node (lf 1071983720075411622) (lf 792718200034033690) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359083)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (node (lf 12685107373) (lf 7305604282303086018568) (lf 12685107373) (lf 12685107373)) (node (lf 1728691) (lf 7969903257133114802212) (lf 1728691) (lf 1728691)) (lf 136348770959400)) (node (node (lf 18143888187405) (lf 954863182198439990) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624688778) (lf 7305577262904345001996) (lf 13624688778) (lf 13624688778)) (node (lf 3350935) (lf 111063023042622) (lf 3350935) (lf 3350935)) (lf 126453166194790)) (node (node (lf 127005875298467) (lf 1144050653250650188) (lf 127005875298467) (lf 127005875298467)) (node (lf 122060556288154) (lf 8191093040436098662420) (lf 122060556288154) (lf 122060556288154)) (lf 3424567) (lf 94568469331996))) (node (node (node (lf 188423) (lf 116555346772008) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 1103492972668338246) (lf 12953460909) (lf 12953460909)) (node (lf 109412288176133265261412394) (lf 101166210138144) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473785)) (node (node (lf 83418980732527781374738436) (lf 139650460008506) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175926223028272) (lf 738665112659066888) (lf 175926223028272) (lf 175926223028272)) (node (lf 974951) (lf 972878685722574886) (lf 974951) (lf 974951)) (lf 12885426187)) (node (node (lf 4228128799) (lf 9372062982216054931510) (lf 4228128799) (lf 4228128799)) (node (lf 696403) (lf 765688905285763084) (lf 696403) (lf 696403)) (node (lf 3211535) (lf 130854232637544) (lf 3211535) (lf 3211535)) (lf 136347495235608)) (node (node (lf 57727649128457) (lf 1035953265735155812) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114587295) (lf 8781541973183208931348) (lf 17114587295) (lf 17114587295)) (lf 3522881) (lf 837755299040804892))) (node (node (node (lf 106507) (lf 11543347244) (lf 106507) (lf 106507)) (node (lf 11437512784544503480342) (lf 630578721601978376) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 13503516619794991923246) (lf 999907975236206624) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473791)) (node (node (lf 18143619768341) (lf 14227865684) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 828759097586614280) (lf 14161633475) (lf 14161633475)) (node (lf 136905708437720) (lf 1071947978162110502) (lf 136905708437720) (lf 136905708437720)) (lf 1106026)) (node (node (lf 87045020344130017658339344) (lf 1035930175990972474) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9003002018649834406084) (lf 101164465848332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277083) (lf 8191327257303536304202) (lf 3277083) (lf 3277083)) (lf 954863182198259736)) (node (node (lf 26941055131661) (lf 1103478675124649996) (lf 26941055131661) (lf 26941055131661)) (node (lf 15369789635) (lf 7305649325995941199894) (lf 15369789635) (lf 15369789635)) (lf 3391821) (lf 1026906483659112476))))) (node (node (node (node (node (lf 155653) (lf 1026906484061798428) (lf 155653) (lf 155653)) (node (lf 11068532857727317475340) (lf 134700106776596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59930430971973) (lf 747680005676646422) (lf 59930430971973) (lf 59930430971973)) (lf 3391829)) (node (node (lf 1269899) (lf 11543593004) (lf 1269899) (lf 1269899)) (node (lf 135802102669463) (lf 6272559592575707807752) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114718383) (lf 1071975465952673824) (lf 17114718383) (lf 17114718383)) (lf 2684551179)) (node (node (lf 48929945346057) (lf 139652204838996) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953940565910645915652) (lf 972878683709308936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1040507) (lf 972878685991010346) (lf 1040507) (lf 1040507)) (lf 16644137080)) (node (node (lf 2886000675) (lf 1035933474257207360) (lf 2886000675) (lf 2886000675)) (node (lf 6376071239) (lf 7969903243938975268876) (lf 6376071239) (lf 6376071239)) (node (lf 3473693) (lf 1071978764487688286) (lf 3473693) (lf 3473693)) (lf 1144016568389681176))) (node (node (node (lf 1335431) (lf 16643981352) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 134705073340448) (lf 1433647) (lf 1433647)) (node (lf 61029808136231) (lf 8191246163922941165590) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 1302667) (lf 954857685445673004) (lf 1302667) (lf 1302667)) (node (lf 11585104751532957909034) (lf 675614715057192968) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 811059) (lf 101166076117028) (lf 811059) (lf 811059)) (lf 1105960)) (node (node (lf 12550643867) (lf 837769591349788726) (lf 12550643867) (lf 12550643867)) (node (lf 1630345) (lf 1071931485487693832) (lf 1630345) (lf 1630345)) (node (lf 14093884496544902529086) (lf 96764003074096) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 125351037075467)) (node (node (lf 94569074278532) (lf 126450683084876) (lf 94569074278532) (lf 94569074278532)) (node (lf 66526963769369) (lf 738671705165398036) (lf 66526963769369) (lf 66526963769369)) (lf 3244331) (lf 819740897712603164))) (node (node (node (lf 9463472261) (lf 1026926274868150312) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 111063023444042) (lf 16040452263) (lf 16040452263)) (node (lf 57731273498665) (lf 7969732114849716273178) (lf 57731273498665) (lf 57731273498665)) (lf 3309935)) (node (node (lf 10403094675) (lf 12214681654) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 74770951700488) (lf 35738356244535) (lf 35738356244535)) (node (lf 2040053) (lf 828755801064947750) (lf 2040053) (lf 2040053)) (lf 11543863340)) (node (node (lf 103914386137229) (lf 954863183003811894) (lf 103914386137229) (lf 103914386137229)) (node (lf 12249124504285601153092) (lf 8781316788803793485836) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 3211529) (lf 972885284000301124) (lf 3211529) (lf 3211529)) (lf 139647305891946)) (node (node (lf 1035927981531652230) (lf 9150611997831264501844) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6510321741) (lf 7305658332095684329492) (lf 6510321741) (lf 6510321741)) (lf 3162431) (lf 10469605404))) (node (node (node (lf 1368199) (lf 136347495694376) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 118755511042136) (lf 12282388643) (lf 12282388643)) (node (lf 7315742797) (lf 101166881308704) (lf 7315742797) (lf 7315742797)) (lf 3375485)) (node (node (lf 116558232961156) (lf 126456722931776) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953551032) (lf 747672309095251976) (lf 12953551032) (lf 12953551032)) (node (lf 16712130743) (lf 7453376409769309945894) (lf 16712130743) (lf 16712130743)) (lf 14228185172)) (node (node (lf 4228112407) (lf 9150449853951027707962) (lf 4228112407) (lf 4228112407)) (node (lf 1728659) (lf 972854491231813644) (lf 1728659) (lf 1728659)) (node (lf 3195157) (lf 7453376426261984362564) (lf 3195157) (lf 3195157)) (lf 622616)) (node (node (lf 90068884478223274941366282) (lf 9372063008604333998182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332555800609) (lf 693636808134836246) (lf 53332555800609) (lf 53332555800609)) (lf 3342661) (lf 9150449837458353291292)))) (node (node (node (node (lf 286731) (lf 1026915279751708712) (lf 286731) (lf 286731)) (node (lf 103915460059301) (lf 1103500665894404116) (lf 103915460059301) (lf 103915460059301)) (node (lf 107598678076773038304280612) (lf 747680008495218710) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539285)) (node (node (lf 24740957921293) (lf 837764093791649836) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107986675685277846) (lf 7305577260705321746440) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1958065) (lf 747687705076613156) (lf 1958065) (lf 1958065)) (lf 1138712)) (node (node (lf 48930482233353) (lf 16643981408) (lf 48930482233353) (lf 48930482233353)) (node (lf 15369674949) (lf 999873890375680008) (lf 15369674949) (lf 15369674949)) (node (lf 893021) (lf 7453376411968333201450) (lf 893021) (lf 893021)) (lf 1035927979182309430)) (node (node (lf 15235063971) (lf 1035933474257371200) (lf 15235063971) (lf 15235063971)) (node (lf 6375923735) (lf 675621310113693716) (lf 6375923735) (lf 6375923735)) (lf 3211553) (lf 136347495530520))) (node (node (node (lf 1597579) (lf 100060658843688) (lf 1597579) (lf 1597579)) (node (lf 7449485359) (lf 134702523777060) (lf 7449485359) (lf 7449485359)) (node (lf 131407143526567) (lf 8191327228716233981974) (lf 131407143526567) (lf 131407143526567)) (lf 3359079)) (node (node (lf 95668115947654) (lf 1026915280154820652) (lf 95668115947654) (lf 95668115947654)) (node (lf 102816351084699) (lf 7969669054559328321544) (lf 102816351084699) (lf 102816351084699)) (node (lf 2007251) (lf 101166076461092) (lf 2007251) (lf 2007251)) (lf 102263909990440)) (node (node (lf 12550627475) (lf 8486340043499488362550) (lf 12550627475) (lf 12550627475)) (node (lf 1777801) (lf 6051198665889813790732) (lf 1777801) (lf 1777801)) (node (lf 17114775790) (lf 8781541988576371720240) (lf 17114775790) (lf 17114775790)) (lf 116555346771979)) (node (node (lf 1026915284114751620) (lf 1035953265466703948) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14967087259) (lf 101165002129428) (lf 14967087259) (lf 14967087259)) (lf 3457325) (lf 954848888546983964))) (node (node (node (lf 10000375941) (lf 6443073576) (lf 10000375941) (lf 10000375941)) (node (lf 91880723694654925561987088) (lf 134703328297022) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1621353597059760168) (lf 972878684917268506) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3424627)) (node (node (lf 12013723795) (lf 12482871354) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705591) (lf 74773770272776) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523817079) (lf 7305703377987562766374) (lf 8523817079) (lf 8523817079)) (lf 1116987274916986924)) (node (node (lf 990895282651873428) (lf 9371900852629469298742) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5302214727) (lf 6272586616372495335436) (lf 5302214727) (lf 5302214727)) (node (lf 3326217) (lf 108864000032838) (lf 3326217) (lf 3326217)) (lf 1116978477548142616)) (node (node (lf 57727112241189) (lf 9372062998708729348180) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241755165) (lf 765693307493105684) (lf 6241755165) (lf 6241755165)) (lf 3309887) (lf 126454307012636))) (node (node (node (lf 79790579942186610048679940) (lf 126450951569448) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 837769598262853778) (lf 5682227753418909384712) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7315497005) (lf 108863999754272) (lf 7315497005) (lf 7315497005)) (lf 3473789)) (node (node (lf 3691192343) (lf 14227767372) (lf 3691192343) (lf 3691192343)) (node (lf 4765294659) (lf 8191102041038283653128) (lf 4765294659) (lf 4765294659)) (node (lf 1144050661371723958) (lf 7969903258232626429990) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 786443)) (node (node (lf 14966579355) (lf 102261695545402) (lf 14966579355) (lf 14966579355)) (node (lf 102762974726248130400632852) (lf 828753600296828940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227927) (lf 909835983359918150) (lf 3227927) (lf 3227927)) (lf 15435874328)) (node (node (lf 102816082649251) (lf 74774642933768) (lf 102816082649251) (lf 102816082649251)) (node (lf 1585320401457348640) (lf 747680004065984534) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260743) (lf 1026906483658948636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 134700241584150) (lf 97318390243469) (lf 97318390243469)) (node (lf 1099008066820260036) (lf 7305703369191469744150) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3318163)) (node (node (lf 774704907278172292) (lf 864785692898099244) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12886417590) (lf 666607518621007880) (lf 12886417590) (lf 12886417590)) (node (lf 958547) (lf 7969759141945038684196) (lf 958547) (lf 958547)) (lf 10469212171)) (node (node (lf 10404098780955983101962) (lf 136354743648356) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026937276495052932) (lf 7969885227341442498568) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007229) (lf 909820590197129258) (lf 2007229) (lf 2007229)) (lf 1026922978950807610)) (node (node (lf 12013887651) (lf 9371972915721065496640) (lf 12013887651) (lf 12013887651)) (node (lf 8120901717) (lf 675621314945531924) (lf 8120901717) (lf 8120901717)) (lf 3162407) (lf 126450683084824))) (node (node (node (lf 7158066364012550996100) (lf 864793387331960872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243495) (lf 134702523793446) (lf 4228243495) (lf 4228243495)) (node (lf 135805189808295) (lf 738675003700281370) (lf 135805189808295) (lf 135805189808295)) (lf 3228009)) (node (node (lf 2214731785) (lf 1116987273641803820) (lf 2214731785) (lf 2214731785)) (node (lf 846779546229620890) (lf 693629111553441800) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2023603) (lf 7453376408669798318116) (lf 2023603) (lf 2023603)) (lf 9328918568)) (node (node (lf 18143888236557) (lf 8412580088802280210486) (lf 18143888236557) (lf 18143888236557)) (node (lf 12175202411205714526218) (lf 828743704692031500) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3195139) (lf 1071953475720249392) (lf 3195139) (lf 3195139)) (lf 1117018061242564708)) (node (node (lf 88859811084653856798556166) (lf 1144040757645852748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966939803) (lf 999880487445200916) (lf 14966939803) (lf 14966939803)) (lf 3309873) (lf 85769020833820))) (node (node (node (lf 13221666949) (lf 136347495530536) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783085) (lf 1103500669115629636) (lf 106114751783085) (lf 106114751783085)) (node (lf 61030076604459) (lf 7969903251635556663322) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)) (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96114251522628260181950494) (lf 738665109840494600) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8523800679) (lf 882806693175001126) (lf 8523800679) (lf 8523800679)) (lf 12482723851)) (node (node (lf 1302559) (lf 9371972910223507357750) (lf 1302559) (lf 1302559)) (node (lf 7449731143) (lf 693631315408535564) (lf 7449731143) (lf 7449731143)) (node (lf 3260685) (lf 999917876880851032) (lf 3260685) (lf 3260685)) (lf 6442778648)) (node (node (lf 26940786647049) (lf 1117019159478976608) (lf 26940786647049) (lf 26940786647049)) (node (lf 1826911) (lf 81370840285204) (lf 1826911) (lf 1826911)) (lf 3440961) (lf 819740899189112860))) (node (node (node (lf 9740061028098951421958) (lf 100067101294636) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11437512784544503578662) (lf 630578718783406088) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1957999) (lf 12348882976) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 100065692762246) (lf 868428) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161584323) (lf 7305676339897124077576) (lf 14161584323) (lf 14161584323)) (node (lf 1693419988264583256) (lf 8781623047872106397734) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 15436144742)) (node (node (lf 53328528777241) (lf 8486529196882861523002) (lf 53328528777241) (lf 53328528777241)) (node (lf 117112149942421) (lf 792710507210866700) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162395) (lf 999907975907491910) (lf 3162395) (lf 3162395)) (lf 837769590141796376)) (node (node (lf 837765199679471754) (lf 76973665943564) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7181475939) (lf 999881586956828694) (lf 7181475939) (lf 7181475939)) (lf 3260747) (lf 1144000075715411996)))) (node (node (node (node (lf 1335429) (lf 786472) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 12349038624) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1892455) (lf 101165136936982) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 647185) (lf 1035922479140929580) (lf 647185) (lf 647185)) (node (lf 136352328261814) (lf 6124994647185017716744) (lf 136352328261814) (lf 136352328261814)) (node (lf 974899) (lf 7305703376888051138596) (lf 974899) (lf 974899)) (lf 954848888546885643)) (node (node (lf 102815008792731) (lf 139653412798566) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630405) (lf 7969903241739952013320) (lf 1630405) (lf 1630405)) (node (lf 134156258083004) (lf 891813893100847152) (lf 134156258083004) (lf 134156258083004)) (lf 1116994971498381370)) (node (node (lf 55528357437477) (lf 1035944469373550668) (lf 55528357437477) (lf 55528357437477)) (node (lf 8120901657) (lf 693635710636474388) (lf 8120901657) (lf 8120901657)) (lf 3309863) (lf 1144040757645852696))) (node (node (node (lf 4630585349) (lf 102261695397928) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 1103489672657010736) (lf 11879702695) (lf 11879702695)) (node (lf 1108012517094375590) (lf 84666556350490) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391851)) (node (node (lf 1543675923) (lf 12214435894) (lf 1543675923) (lf 1543675923)) (node (lf 12685107357) (lf 8191047997842755108872) (lf 12685107357) (lf 12685107357)) (node (lf 1108019663920054450) (lf 8191327236412815376420) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 139646432772107)) (node (node (lf 85837127537679366701088780) (lf 100062001201206) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 51132458688581) (lf 7453151215494289850380) (lf 51132458688581) (lf 51132458688581)) (node (lf 3449251) (lf 118759604551742) (lf 3449251) (lf 3449251)) (lf 1117019160754192486)) (node (node (lf 127005875364007) (lf 1026937269984690260) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960373571738) (lf 6272640663966070390804) (lf 120960373571738) (lf 120960373571738)) (lf 3359035) (lf 8486276978811053899804))) (node (node (node (lf 319495) (lf 1117009263874179112) (lf 319495) (lf 319495)) (node (lf 105564995961004) (lf 1103500669249847366) (lf 105564995961004) (lf 105564995961004)) (node (lf 109412288167125515646877738) (lf 891803990382395424) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506553)) (node (node (lf 117108525670547) (lf 12885524544) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926223028256) (lf 8781388844198808289288) (lf 175926223028256) (lf 175926223028256)) (node (lf 7986798647) (lf 999900283486847014) (lf 7986798647) (lf 7986798647)) (lf 12886040640)) (node (node (lf 6375612447) (lf 7822284280641524072506) (lf 6375612447) (lf 6375612447)) (node (lf 1745107) (lf 792710503452639244) (lf 1745107) (lf 1745107)) (node (lf 3244303) (lf 909835981346619454) (lf 3244303) (lf 3244303)) (lf 11543085080)) (node (node (lf 1400875) (lf 9371981942711529554020) (lf 1400875) (lf 1400875)) (node (lf 17047478430) (lf 7969903248337021779988) (lf 17047478430) (lf 17047478430)) (lf 3547567) (lf 837755299711893532))) (node (node (node (lf 221195) (lf 116559775957036) (lf 221195) (lf 221195)) (node (lf 101717107957927) (lf 5534689829625983565832) (lf 101717107957927) (lf 101717107957927)) (node (lf 13503584176538181550126) (lf 1071965570347876384) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506559)) (node (node (lf 13745439023113) (lf 125358553464916) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 792708305369038856) (lf 15235375299) (lf 15235375299)) (node (lf 136905708437688) (lf 7305703380186586021930) (lf 136905708437688) (lf 136905708437688)) (lf 868363)) (node (node (lf 87046201075363972919787536) (lf 9371981919621785370682) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9003002018649834406036) (lf 891789696731430924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293467) (lf 972888577166475338) (lf 3293467) (lf 3293467)) (lf 1144014369366392856)) (node (node (lf 24741897609229) (lf 101164466003980) (lf 24741897609229) (lf 24741897609229)) (node (lf 15369789603) (lf 7969732112650693017622) (lf 15369789603) (lf 15369789603)) (lf 3440973) (lf 1035913683048071196))))) (node (node (node (node (node (lf 286725) (lf 9150620974244193681436) (lf 286725) (lf 286725)) (node (lf 11068532859376786243596) (lf 81372115107860) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59930430971941) (lf 7305658333195195957270) (lf 59930430971941) (lf 59930430971941)) (lf 3424597)) (node (node (lf 1400971) (lf 136350985551916) (lf 1400971) (lf 1400971)) (node (lf 100617327796375) (lf 6493920521460625080328) (lf 100617327796375) (lf 100617327796375)) (node (lf 139654017630382) (lf 6494001601647080685604) (lf 139654017630382) (lf 139654017630382)) (lf 9328459800)) (node (node (lf 18143619751945) (lf 15301640288) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295802051) (lf 101164197412872) (lf 14295802051) (lf 14295802051)) (node (lf 1007723) (lf 101166479114282) (lf 1007723) (lf 1007723)) (lf 17046757502)) (node (node (lf 11208532131) (lf 105560230428736) (lf 11208532131) (lf 11208532131)) (node (lf 6376071191) (lf 909804097522712588) (lf 6376071191) (lf 6376071191)) (lf 3490077) (lf 1035933474257109016))) (node (node (node (lf 1597575) (lf 17046683688) (lf 1597575) (lf 1597575)) (node (lf 3288719403) (lf 16442523680) (lf 3288719403) (lf 3288719403)) (node (lf 108203214782563847118798886) (lf 8781541974282720559126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613)) (node (node (lf 1433739) (lf 954857686116761644) (lf 1433739) (lf 1433739)) (node (lf 11585104751532957909018) (lf 7231799291609604079624) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 679987) (lf 891813892295540772) (lf 679987) (lf 679987)) (lf 327691)) (node (node (lf 102815008776339) (lf 7822257256844736544822) (lf 102815008776339) (lf 102815008776339)) (node (lf 14564253833) (lf 5534689831825006821388) (lf 14564253833) (lf 14564253833)) (node (lf 14093884496544902398014) (lf 7453376415266868084784) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 7114162187)) (node (node (lf 125355869642914) (lf 7114326092) (lf 125355869642914) (lf 125355869642914)) (node (lf 16711885013) (lf 747678904554356756) (lf 16711885013) (lf 16711885013)) (lf 3309867) (lf 837755296490520604))) (node (node (node (lf 10000343173) (lf 1035933474257109032) (lf 10000343173) (lf 10000343173)) (node (lf 1071953480082866342) (lf 134704671424600) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66527500754985) (lf 828753601236353050) (lf 66527500754985) (lf 66527500754985)) (lf 3342703)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244527) (lf 891787497707929608) (lf 35738356244527) (lf 35738356244527)) (node (lf 2007269) (lf 765703203097755686) (lf 2007269) (lf 2007269)) (lf 837764098019508268)) (node (node (lf 121506572181645) (lf 8412670160794827784246) (lf 121506572181645) (lf 121506572181645)) (node (lf 12249124504285601153036) (lf 7305586270103599759372) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 3227913) (lf 107764488405060) (lf 3227913) (lf 3227913)) (lf 85764591550488)) (node (node (lf 8486322024707295297670) (lf 9371972926716181774420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510321693) (lf 7453232284685629177876) (lf 6510321693) (lf 6510321693)) (lf 3211583) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 139646433230888) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 134705073422430) (lf 12282388627) (lf 12282388627)) (node (lf 7315742765) (lf 891809487940616224) (lf 7315742765) (lf 7315742765)) (lf 3391869)) (node (node (lf 954848892909928580) (lf 12885770304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953551024) (lf 7305658325498614562824) (lf 12953551024) (lf 12953551024)) (node (lf 17114783975) (lf 7969885243834116915238) (lf 17114783975) (lf 17114783975)) (lf 14227767307)) (node (node (lf 6375596055) (lf 102261024456762) (lf 6375596055) (lf 6375596055)) (node (lf 1744981) (lf 6493992581253686394892) (lf 1744981) (lf 1744981)) (node (lf 3227925) (lf 8781541999571487998020) (lf 3227925) (lf 3227925)) (lf 14227767320)) (node (node (lf 90068884532267569981440010) (lf 1144050653250650218) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1585320401457348696) (lf 6125012669280108625942) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162439) (lf 9371810766343270563868)))) (node (node (node (node (lf 548875) (lf 1035922479140667432) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 134700107366420) (lf 95119232770189) (lf 95119232770189)) (node (lf 107598678076771388835266596) (lf 8781397859094644441110) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359063)) (node (node (lf 42333143932933) (lf 837764095804915756) (lf 42333143932933) (lf 42333143932933)) (node (lf 1107986675685179542) (lf 7453151213295266594824) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1941681) (lf 8781397866791225835556) (lf 1941681) (lf 1941681)) (lf 126453166161944)) (node (node (lf 10330573015638421454868) (lf 17046683744) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14295801989) (lf 74773770518536) (lf 14295801989) (lf 14295801989)) (node (lf 1711434936395595868) (lf 7969885246033140170794) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 100064887128118)) (node (node (lf 11476983971) (lf 1116998268757999680) (lf 11476983971) (lf 11476983971)) (node (lf 12618104422856315781142) (lf 828744804740546580) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3244321) (lf 1026937269984591896))) (node (node (node (lf 1335443) (lf 954863182198259752) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 134701180764196) (lf 3154468903) (lf 3154468903)) (node (lf 127008828350631) (lf 972859989864153110) (lf 127008828350631) (lf 127008828350631)) (lf 3424615)) (node (node (lf 1140957193) (lf 9150611975841031946284) (lf 1140957193) (lf 1140957193)) (node (lf 103366643826858) (lf 8191029983444245594120) (lf 103366643826858) (lf 103366643826858)) (node (lf 2007219) (lf 1071957877390688292) (lf 2007219) (lf 2007219)) (lf 105562444922920)) (node (node (lf 6862900449933387776138) (lf 9150422830154240180278) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 118760544960648) (lf 6124985642184786214924) (lf 118760544960648) (lf 118760544960648)) (node (lf 17114775774) (lf 7969903263730184568880) (lf 17114775774) (lf 17114775774)) (lf 1117009265149542484)) (node (node (lf 125355869642884) (lf 125351439925324) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832722075) (lf 81368021467156) (lf 14832722075) (lf 14832722075)) (lf 3522861) (lf 85768349745180))) (node (node (node (lf 11074117765) (lf 125351037075496) (lf 11074117765) (lf 11074117765)) (node (lf 11215841098488869093392) (lf 134704670638142) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1621361843598311464) (lf 101165405372442) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3473779)) (node (node (lf 14161207443) (lf 116560715481146) (lf 14161207443) (lf 14161207443)) (node (lf 96111964126363120197550110) (lf 6125057697579801018376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8121147495) (lf 7969786164642314584102) (lf 8121147495) (lf 8121147495)) (lf 12214919222)) (node (node (lf 990895282651873420) (lf 1026920777310273590) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6375989323) (lf 693631312589963276) (lf 6375989323) (lf 6375989323)) (node (lf 3178765) (lf 1071965575314260038) (lf 3178765) (lf 3178765)) (lf 1144000075715018776)) (node (node (lf 26940786663433) (lf 1035953265466703968) (lf 26940786663433) (lf 26940786663433)) (node (lf 1810645) (lf 792714905257377812) (lf 1810645) (lf 1810645)) (lf 3350935) (lf 10469851164))) (node (node (node (lf 9739988966106397196292) (lf 1144040757645852712) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499191) (lf 630578716770140168) (lf 1499191) (lf 1499191)) (node (lf 1941733) (lf 111063023042592) (lf 1941733) (lf 1941733)) (lf 3506557)) (node (node (lf 84022336846697872777953286) (lf 786508) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 747672311913824264) (lf 5033730115) (lf 5033730115)) (node (lf 2039929) (lf 8781559997477323096102) (lf 2039929) (lf 2039929)) (lf 1138784)) (node (node (lf 14966579351) (lf 1116994970222952506) (lf 14966579351) (lf 14966579351)) (node (lf 102762974726248130400518164) (lf 747674510937079820) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3277079) (lf 8781560015069509140550) (lf 3277079) (lf 3277079)) (lf 868376)) (node (node (lf 783720904639398026) (lf 1103500665089097736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1585320401323098144) (lf 101165136347158) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3293511) (lf 1035913683047907356)))) (node (node (node (node (lf 1106053) (lf 12885426216) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 1103472078994309146) (lf 103915460010125) (lf 103915460010125)) (node (lf 1099008066820260004) (lf 7969786155846221561878) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375457)) (node (node (lf 85771370446980) (lf 954857684640301100) (lf 85771370446980) (lf 85771370446980)) (node (lf 136352328261814) (lf 5682272789415183171592) (lf 136352328261814) (lf 136352328261814)) (node (lf 1007735) (lf 765702103586127908) (lf 1007735) (lf 1007735)) (lf 10470121500)) (node (node (lf 10404224882845128286218) (lf 139653278580836) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12027736546106338197510) (lf 8191246156226359771144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941725) (lf 972870984980430890) (lf 1941725) (lf 1941725)) (lf 1035930178205564986)) (node (node (lf 15235113123) (lf 9371981922920320254016) (lf 15235113123) (lf 15235113123)) (node (lf 5973385241) (lf 693635708623208468) (lf 5973385241) (lf 5973385241)) (lf 3211559) (lf 136347495694360))) (node (node (node (lf 872488965) (lf 954865381221548072) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 134701315325990) (lf 7449468967) (lf 7449468967)) (node (lf 1108016365720846534) (lf 747682203089240090) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309929)) (node (node (lf 3288473609) (lf 1144008871808679980) (lf 3288473609) (lf 3288473609)) (node (lf 102816283967642) (lf 6125012661583527231496) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859795) (lf 7969885242734605287460) (lf 1859795) (lf 1859795)) (lf 125353654517800)) (node (node (lf 15944730714125) (lf 8486367065097252634678) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 666609714825691148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3252619) (lf 107764488110142) (lf 3252619) (lf 3252619)) (lf 1144039658134208523)) (node (node (lf 88859811120685952419553286) (lf 136347495776332) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 122060556353738) (lf 81370840039444) (lf 122060556353738) (lf 122060556353738)) (lf 3359031) (lf 1116978477548240924))) (node (node (node (lf 13221798021) (lf 139646433067048) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 1103503967650562116) (lf 11879702701) (lf 11879702701)) (node (lf 109412288176133265261609034) (lf 101166075904032) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424633)) (node (node (lf 1220629) (lf 12483117114) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 7305649318299359805448) (lf 1581121) (lf 1581121)) (node (lf 1040503) (lf 891813892429758502) (lf 1040503) (lf 1040503)) (lf 12483387450)) (node (node (lf 2214846491) (lf 9150620988537844842550) (lf 2214846491) (lf 2214846491)) (node (lf 7449862223) (lf 738667307118886924) (lf 7449862223) (lf 7449862223)) (node (lf 3293453) (lf 118759604682840) (lf 3293453) (lf 3293453)) (lf 125351036780568)) (node (node (lf 57727649128485) (lf 1144040757645852768) (lf 57727649128485) (lf 57727649128485)) (node (lf 8523620447) (lf 882786897804951572) (lf 8523620447) (lf 8523620447)) (lf 3473729) (lf 7822239228152575868956))) (node (node (node (lf 9195012228) (lf 102266124582956) (lf 9195012228) (lf 9195012228)) (node (lf 11437512784544503578646) (lf 7305541231908302716936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69826438324327) (lf 108856349278240) (lf 69826438324327) (lf 69826438324327)) (lf 3408255)) (node (node (lf 100066162565254) (lf 16643981388) (lf 100066162565254) (lf 100066162565254)) (node (lf 15235326147) (lf 8191120055436793167880) (lf 15235326147) (lf 15235326147)) (node (lf 1693419988130267224) (lf 999890383721447462) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 15435874315)) (node (node (lf 53330676293661) (lf 1026922976736215098) (lf 53330676293661) (lf 53330676293661)) (node (lf 121510599237781) (lf 101164465504268) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195163) (lf 8781650087062056714310) (lf 3195163) (lf 3195163)) (lf 864791188308672536)) (node (node (lf 1417261) (lf 1103472078054785036) (lf 1417261) (lf 1417261)) (node (lf 7181492323) (lf 82470351667222) (lf 7181492323) (lf 7181492323)) (lf 3293515) (lf 954848889352650780)))) (node (node (node (node (lf 1597573) (lf 15301640232) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 16442179616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61029942616135) (lf 999881586957074454) (lf 61029942616135) (lf 61029942616135)) (lf 3514795)) (node (node (lf 647199) (lf 94565114150956) (lf 647199) (lf 647199)) (node (lf 16644571321) (lf 6272568599774962565128) (lf 16644571321) (lf 16644571321)) (node (lf 1007715) (lf 7453277329477995986980) (lf 1007715) (lf 1007715)) (lf 1026906483658555403)) (node (node (lf 10671595675) (lf 16643981418) (lf 10671595675) (lf 10671595675)) (node (lf 14564253893) (lf 8191264170624869285896) (lf 14564253893) (lf 14564253893)) (node (lf 2089087) (lf 972878686393663536) (lf 2089087) (lf 2089087)) (lf 1026926277485690944)) (node (node (lf 10773096719422698307588) (lf 116555346772044) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 66526963769429) (lf 7305604288900155785236) (lf 66526963769429) (lf 66526963769429)) (lf 3326247) (lf 1144050653250650136))) (node (node (node (lf 1409392645) (lf 1144016568389681192) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 1103490772168654896) (lf 16040468655) (lf 16040468655)) (node (lf 1108016365720617126) (lf 891797393312579610) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441003)) (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 747672307484590088) (lf 12953559213) (lf 12953559213)) (node (lf 991349) (lf 972867686445547556) (lf 991349) (lf 991349)) (lf 139647305891880)) (node (node (lf 10478164982626875817996) (lf 1026920777310109750) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 59928551710789) (lf 7969660049559096819724) (lf 59928551710789) (lf 59928551710789)) (node (lf 3514795) (lf 122058139484222) (lf 3514795) (lf 3514795)) (lf 1144040758518464614)) (node (node (lf 819750800901554310) (lf 1035944469373648980) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 122059885199514) (lf 6494001592850987663380) (lf 122059885199514) (lf 122059885199514)) (lf 3391803) (lf 100066027552796))) (node (node (node (lf 581639) (lf 1144030862041055272) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 134703462809670) (lf 1466419) (lf 1466419)) (node (lf 109412288176132714901618730) (lf 999890383049900064) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3539321)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926222913568) (lf 6272640657369000624136) (lf 175926222913568) (lf 175926222913568)) (node (lf 974903) (lf 101166210678822) (lf 974903) (lf 974903)) (lf 1105996)) (node (node (lf 2080595991) (lf 864793389479493690) (lf 2080595991) (lf 2080595991)) (node (lf 14295916739) (lf 101164465258508) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 1071965570347876414) (lf 3260687) (lf 3260687)) (lf 12214255640)) (node (node (lf 58826892337187) (lf 1117018059967381604) (lf 58826892337187) (lf 58826892337187)) (node (lf 53332690051161) (lf 909808495569223700) (lf 53332690051161) (lf 53332690051161)) (lf 3178821) (lf 9150422815860589019164))) (node (node (node (lf 352267) (lf 11543511084) (lf 352267) (lf 352267)) (node (lf 101717107957911) (lf 5682263782215928414216) (lf 101717107957911) (lf 101717107957911)) (node (lf 110621361574202983892762670) (lf 972888576092618784) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3539327)) (node (node (lf 48929945346069) (lf 126458065109076) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 7305703361494888349704) (lf 1613893) (lf 1613893)) (node (lf 1121531563521802424) (lf 792726999885283370) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1138794)) (node (node (lf 1335331) (lf 1116994970223198266) (lf 1335331) (lf 1335331)) (node (lf 9002984002601856041108) (lf 7453376395475658784780) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3375389) (lf 8781623067663315697738) (lf 3375389) (lf 3375389)) (lf 864793387331960856)) (node (node (lf 26941055082509) (lf 1103490769752735756) (lf 26941055082509) (lf 26941055082509)) (node (lf 15504007363) (lf 6272640665065582018582) (lf 15504007363) (lf 15504007363)) (lf 3457357) (lf 1116978477548699676))))))
set_option maxRecDepth 524288 in
private def p23191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a2321c6750c9518ee33a863a8c5b19d431645cf8b9e191a31cc5cf0c7117962e785e48c2b185432246378c2a18da2c8c6430b21178633185e08a1f19c4287466d8cde143a333c6670a1d19ae336850e8c9f19ac28744a98c9e12a2325c64b0951390e05a80591c853a06151816104620b3a73fc05902ae02dc08381cf007204cc7214e6f80ba39ba6fec0c100b637f2717c0651c5d149e28285269cfb138c27d4dc1810e37026ddc0871b7514062628500882f131c20b41bf80ca06fa19dc0890675071e03281c6838701940e141c180ca07020e2c065038907d604381f483df021c0f741f1810e07c20f9c08703e50df6264837c81f3018c07c40958106025204dc083013503ce03180f2882b131c20a441b898e106a20cc4c708310e0e264838286ff13241bf437b89920dea1c0c4c9070113f626284fc825f02140974e5389c637226c3c0651b0d390e721806c8b5b19242d6414b857e086a0a4c14b0a36052271ec16100ba09c471e425185b2094218dc067063537ae2e585cd8c2a17322ccc23500ba05847298deb0b3219442e445f98b9e17e22bac6610ae939ee17382949cf302f407d80ee9cef00c418a4da1810e36822afc243090d028e2af80a29ceb01246d34e5f808a369a2b6c0ad005203ca2aec059014601642ae86510ada397c0774e7385b205ea738c5e70a850ce617883388a7714ec0514e6f845e37aa2f9c6630be539b6043823b0159156602c80a30ab219842a18071000e396a735c065047a02b2734c2710b39399e20181a89ccb028c2ae854700e1158e2b180a29cc70b5c12e433988aa0ce2730c2c502f5397e13781be8a6f016429b458f8202163a72ec5590145396e0d781b490530b244144e5980a6038272bc059039600ec0364e5584b60b9a729c2a3059d39462a385b29c1b040405a81cf045216726fbc059007a01ba6fac2d904a511f6290847c8b3b01642e586150b3a06cc00880071be9172e02c854b0ae2383229dc53b036d14d632185ca802b00540518df70a69169e30a85a69bf3021c6fc4e4f8186393207ac06301e93936031816f01e5178e32885e29c97062410f45f18b9e17c2724c5cd0c2a15f2723c1890349156e2ad80a29c8b175416f4e439c1e05ea720c4ef053538fe02c80af012601bc2a385529c7b030407741e38546078a71dc29f0519379e0328de69c7301fc0f14e23897e388a71bc24b05bd38d616482da8b7f19a42df458f80b202d40ac817b01de382c2c74e3380c201da2abc5a70c2a155a718c21504b9175632b85d49c5f08f40df4e2d89e638ae28786550cd2199a714c063018603d2713c48d05cd14fe29f860a9bcf08f46f34e259b6e0faa711c4cd09e5388623a84908caf196432b45618ac2028a309c6130c3e19f2302c6690c09387e22189768a4f135c1eb85269c3b110c6cf4e1b84c20b3415346738cea19cc6e845658aca198c2a24e19830e06922d0c6610b41385e0c284250371385632885989c1f163c2a3c6510a8d03de03180f68b7b19d42de45518cc615426d1c4a90a1e368c3254e098a82149a2d1c5970b2b198c2d1453b9c12166229cc05d1c1d14ce2f880a30a76158a004c5950b3a14cc29c85430bde00222f5c55d014514de05185590aba14cc29b85430bd6002600480709c2719442f54e118b3a18542f74e0f830a06d2706c06d000a03ba03bc04700ed381e70380a29c1719442b64e098ca21572703c55f0ade03ba2dac5390b69002600483169c0b11dc441456b8cc215aa701c319086d380602d803b016a04046ffc06d1bd3028c6f485428af7190c2bd40998106026204bc083012d37c66f885949bfb057c0774dfb8cc216522bbc6630aed37e60c481f48bcf19842f34df78cc6156a6fac0ef00da37ce2b58df18cc2150a6f7c5390b3937b633b863d8cd218f20d7c59d014614e42b041a7834e00740d74deb830a06ca6f4c6610ab1379e0c381be9bcb364c2784de3803e00cc0d245418ce61504332c6650a1d36562668d949bc3120429641918322064c25e44fb898a0e9c27d453f8a7e19726efc3c702ea0faa6e8c4cd1b9d37366e685bc87db143c1f68dd10ccd13fe27284c5052613fa6eecdd307d5376e6d580349bb3062402781a89baf13642934dd582f20b722e8c5d10b6f19d42db4dd38c0a374633486189b9f141429344f5897e13d2602c35b1b7d09de07682768c9b193425446078cb2181a5ffc4e10a592f9e5f38c0505462ffa6e6c6750ca5372e28c82e69b93131427d453d8a7a16ec13b4dc78c06183e33a860e9b8b0ac4159826903dd370e12c80ac9b83065c12181ee9b7f137c1cd80ed071d36f6160851c9b7709040f74db987ce36de32b86590c3536d626384150a2e0dea6d9c4d9059609d2000c007000208a40da8db1849e165433085b09b5f0aec15a45c58cc217122b7c6430add36b628786270cb219aa6d5c18b031a12f26d4c06709f6138c18d450189c614026d3c06100ed140e26285029b4b143c16d86670cd2174a6d1c6750cc9368612181f09b3f12fc279840d1b3b1954312c6690c49366e1008d998a1e16b4324866c9b2f12ec259816b0519365627985251b27194c6c8c6750ce5363e25f84d1073a13d26c6c4b7096610f421b8245037d362e25f84d309e90d861af8361006936262848261058a0a926c3c18f0482071a278c4bf09e1) (q (ReplayFast.packedGroup 6 0x2147454f4989c213f27a3c4e309f93d1601581be9e8702940448085096613841ee83be9e8339741f54f3f8c160daa79ec0e502a13cee31a8655073213d279cc4d109e93cde23a852c9e6b020c00c8087005606ac1104f238106021c10f821908e63c6a5d4c2bf0106021c12d8f22973712fc16686628de71aa40ce86f296b7021c5cd8b5b026a04dc5d44b5b9736020c0438b3102662d6a764c3c3097e0e7c336864f0c163b22798cf3105823a32798cf311e57022404283cf1e553cc67988f338d2e1a3406c86e89e633cc434b4b8b97162c9c09a8b8c84ef137c13b4f31805200640708f310ddd0db61ad839706d93cc6053802b037e00646d386a90d1a05d4797cba71502074c5db4dc78796137c076839701b20e3c6e3836c9e5b0f143274e8d810600a400c80851d1a0522795c35d07793ca600c802b03493c9e052802901f13c960418085186e2e6409d8b4a9d3f3a7c1104f2388e2087a61cc66b0c52102a5cdc083010e02145a68c3902762e6a790c64108b13a861a68ea09e37006401581aa9d6f3adc22c4baf8d8a119c37f4b618a123c6a5a7cb4f1e422ebc09b8b608a7b14f433c4b4f969e30f229fc53f06d93b36766864e973b3b8c1b54b4f973a04ec5a74f21826604d459b4b65826e2d9278fc241031e07026f9cdf71be603ba78ec23d1e293c6e23381e10cca16f41524f19832a065c25e4f1780fe089c2b04f15830e0702789c0990586025a788c081069e1772787c0b3017229ba786c20b01313c2e11d81ee9ccf07dc73346738ce6194a784c3f51b3d3c1e6ce84f2881f0fd4207449d897e38ac6c5427b967e0414593427384e6127413d455783f6155a71cc05301c9155e04985571c713c160af80c10225397630e866c8acb010c72e40db86d2036c03740bd817a030459440db8aca036a781c47101313c0602b80349dff060c0fe8e389dfb0ffc77dc4eb09793be6113818303f2079277bc355083e0c5a77ac16b019603e2779c45903ba0aba778c263055d3bbe1f9840c9ddb0d6c1c9836c9dd7187433e40e989ca13f2071c0e90036038a774c35d06f53b9e237851c9dcb372425884169dc7182c3364ee1879e0d741be4edf88c63aba76ec6050c4a102c251836a9db70f2418083489db30d741c042a985920aa222dc6650c76116a76bc66b0c82117276ac3d11da13b4e30c83e69da304941dc4db5861a36d2767c60b0cba13d2766c60706d93b2e26684f49d93195c1b6849b09e93b1e1fe83fb00693aa61e38ea89d8b0d741db4ec389660eda760c25701593afe15d851c9d7b12140564ebb8baa0b7275cc3951d553ade320866a9d6b38ac2784eb38982141c3324eb1848606240f74eaf810201fc7524ead8cae18fa755ce2b09e93aa603e807b1d4f05dc09f4ea587ea1172709c05d0bde384c6f785eb001a06d2751c08106a21772628c01b034915460bd85510125307e028809697d70a8c16a416782ce057c60f416797d62fa40b38c5097d705940b0816917d5307e0b18161183d3a861788e71862e39c40384659807e016c0588ea10cb215ac2a74ea18276024a167c22b05b20b3a74fc4c703553a7601e80b703b601c274dc22b05b215842e682ce9d3305ac065812e9c870b640ad8e429d2f059413880ee9d2b014404c4e9389161472748c3d30a393a3e72f81489be337c40da4e8d81ca3a2e1e9814e9caf060472b8df103653a2602680989c7b16947058e3c9d0f123c28e4215809e08526bfc2a302c2044a2c6c2630569085610a80988aa315442c64d7b9afe0d5c6bd4e85806606aa0a2c1450a393a0e0a380969cf3131428e4db19b6206d272ec36901b5396e2da82529c7f107418d4e1b898a0a6210ec045012d086610e85190431385e6d6840e9c23013c04b4e0d82ae04cc01c8e4285ef143c2ed82dc85eb0bdc17a84bc8b2701b46f98dfc833f067c2c985a49c1319b430e83e69c030d14300866c9beb030c0794dd7820237f22e3c5950b8d0a3e027809885130a2425a828e9b53384418b455d80ca157223ec35708f9365602e8e5a8a77017429d46758a0a3822004c05f001119c60ac8e0083c701fc0f1466f845637d219cc081067119a602f8e168ccf01ec71f46638a0a3652330c4c51b5119660ac8e788ca3019c056464d82b23832325c5091c35192602981a48c8f14146eb407180b201c2036c05900d901ce02c807280df0164037407580b201d222fc50708bd116e283845a88bb141c22e44598a0e116222bc50708ad103e260840e822701f408941b380ba06ca0f2c07f03c9045603e8114823301f408c431780be0c5a049c07b01250cde0408336822f01f408b41b980ba06e20dac05d036906de02e81b681df016c077433581020cd21b7c4c306dd0db6261836c83cf01fc0f344f3897e13ca291c5050a450a9628482a48557142415542a98a120aa2153c509054d13de25f84f686d7130c1b545258a0a1492205c4c108151036260840c80ef018c03b46458cb21932317c6590c5d184632c86108b7719642dd46278cb2189a31ac6690ccd17ee33485fa8b5719a42d545818cd2160230fc6510c69164e32885928acf19442b345dd8cc239722edc5dd0bb516be2ee85ae8b1317742c445738bba15ca30ec61f0c39182e30f860a8c03187c30045878c3e161a320c6490c8118c632486308bff19242ff46298c92) (ReplayFast.packedGroup 6 0x3aee1628ebaa05f0b2c75d502d897e1c0279dc4d11e7540ae018801f01c9391672284f49d4b118c7525029889221c2813c29f1459409626c82cb0a49408e305862aa0430bf41798414832f065c0c48416a01b403433c50098a0a402280fc3f909c610da80ec3f71dad406e29784b51f09406616f85d509e5405e00f81aaa02b14bc255851c9b6f36dc1f746738ce613d2809c3f708ee117a808c5271dd63612807c3b9095a3afa75dcebb1b15403632b8e22a01712fc2618902a01318d432a8e22a00f108c6f24ed78a0e3b5a802c4cd1b3d400e32a84f08947181431e836b09461172800c8fd12023ffe2608ff48e9305e43a44ffd848612427fdc18f048207d27fcc32308753fde270852e9feb141c23183f51dad3fce28284cd1d5538ae71584f69fe3133426988c89fdf2454231891e9fdb142428388d69fd7112440b445b8a0e116a7f4c5050a0e24827b4c39f07421dc219bc351066d0016115800486970f341a54e9f88863da2630c5111d3d1b063608c609e9b111c7a64beb84622faa5b2c46316c93f9e0b181189b8f0d6c6e34e0d820e38320f1c23103c519be05c866e86730d3419c4669846619a2333c0370ccd198e25f86629faf0f447eb4eb3879e3aca207c463081d3e0e0658f829e1f02dc7874fe58596191a776c3c31dd93f8e15c82b09d070134741421184223f867ed80989fbf0cec1ae8fdd85e60e02768c33b00660bec76881f29fb7007c19d4fd9884a001a7ebc12507753f5628c85171fa704941dc84bb05693f4612180ac9f9f14143354fcd896a0aba759c1251f713abe0c381be8dfb098c14546ed8dc21bf41e286ec8dfb11bc37884610dfa3abc31d8eb29f9706743534fc9896637227e3c445033a11ac7774fc5847a07127e1c02f003606aa7e0c187038510fe080843e9c8702dc0034009820e00e47214007800e00222e7c1850b9d039e02980e69883354c6ad84551a0d2d96180840e96a72d4c5b28c409f7f0fa45824fbd89b6134426b89e49f7713ac1fc84369f730d741dc4fb7897a0bd47dac401006937962668de50a4536ee0c78dba9f671e8c3dd819d0f953ec6238825c9f5f08f40e04fad872e0e6c1ce89c09f5711a42054f69899e0fcc7b484f29efb10947be4fa98a46364c27a4e5d9cba0fba7d3c1a50831154609d80b10aa13e96302836a96a704ec0998b529f4712dc1c04fa1891a10ea7cfc2710c993e762378f529f3707846c44f97830a365229cc22f0a71395e0e58e569f2b04947c9c26305613e362748f9298f731ec080868a9f170fd4231840c9edb0fe420b4b0196022bba2f9c5f30b2d10fe11a8e68887710fc258843a9dcf340c0fd8d1c96a32d4461f813716c52d4609d813316a137462638ee6956b13342914a6f85923742536ca6d14de04dc55a4a6d827604cc5364e718c0a18646c2c3c307d5001e00980071ce1360615e8f6c9aeb11bc20a4cf98bc21512175c2bf04b60baa678c4e5052613f2674c0fb15993206239851c97eb0d6c1b54bb59ca2093a00bcbf5176a005c6e44bb581522ed25fac01717ea018c6168b2118673204080806519e21a0c0e98d8097eb005c6748b2100c601946058bf5021a30cc3414ce98712005c59081050d0601940338ce903a635d2590c06700c601845908aaf07122c5a5dac4e107b92e4e582810315452b2e07d8aa287d30fa40808107171d0fa65d680fd17dd005e34583e901520e9c1ee8acb01520f74011801701ca018c0308b93155e03ec5494b9380c62ed40838b929867074c6194acb80c601845658bf5176b008c00b80fd020203945da4be383a62f8a67bcd8519ee33a420f8cf89b0b36146ba84211aed361621184251b0919fe2ed867e960307245804f6d87a204940a64c599f1a36fa55fc42315050fa67a48391074e0fa435246e5957e074456046c183a6076c62c43e989c213143608f8b07d21b943754c0585720b9a372c68b02ea1a4c36cc2c105cd0fa626284e10d820a4c37286eb07860fa430d86110d9e301434546c1852a3e4c7ca86d30db2008c00b80e51f2e1b9434584c30a123db437583c307d218847a085db08c238dc36082c31f330f4428e4f9780ca01847974f959f2a1baa5e7cbcf150e074c5df4f958db205e43454f9380ca018c13182909f23073c0e58c989f1f0fe421e4f8d8c1e185a7c5c48d17fd3a7e28a8e9e859f056c1674009801206d22e8c5d105b93e260fa81ef1f0f098c7c2c2bb05613e0e0b580f29f030f440a94f7f83023df611b81b498d30f4c1bd4c6198d2073c6304f7b89d214b22abc191037d0cde19b847b0c2a17da002c2a303f63dec08980050022155a7bdc57d0af6169c2aa81e3000e024a2abc2270aad3de617e84bc8b9f08bc0dc45a983ca16a42e7847a9eef0bf419d4f758cd6190422b4f7381e60a427b8c2b91de13dbe3b587cb01b223f27b6c69301b21b922b6c0630ad93dae03281c1005602b27b4c6550c4a102a7b3c4e11b913d9615c851c9ec71204273852a9ec3133c278432f86360cba7afc3f508153d76274852e9eb7115c6f685229eb313342784f578a32145c0a78f559d1205327a9c3f908290d2e23680910cd617fc1a54f5186120c4401a4e77803639da7a7c2cb05b9014602880949e9b06c466f4df19be201c27a5c3cb01b20db26f0c4e71bc12d861e184c304c20b345b04e8b8106))) (q (ReplayFast.packedGroup 6 0x3cf423784610662220443d88890c4e1eec1e4830109b2103c04788871ca60e443ae80d906de18242ff8344811f067c23883310542118423787bb1102023c43d440f88e211bc44083f51112118420784570c8219ec43f904387ae148a79ec5171e79023e1e4808ea07f130c4789011879219aa405c3c91fe9189e23784710a220cc4440887b10ea0c04131862709d60bee7bb833b05f612f2313c47108de22041fa887b08c2103c44184570c7e189c7d5844510153fae09583b9096614ba70ec3f3099e38727bacf75201d3f361cf89089d4b18f47524fa7873226f2702c61d173b0f5c1f346298bb638da306c3d7202115ce2618b9c821f03b43068573021d17f60bb81730ed1103e7028888833f103c3148fcd0bfa1f1c207819f1f9a17f47ae8f63066221f4476890111fa23fc45f8467079a141c2608fd31f4e240a7e9c4dd0982110c71645fd881e17f4261862906621f143e787cb07923faa314c3d11da23f4a2fec19f081e3d8c198862906930f2c47a8885115a244c48c830101220fcc1a485fd0c4e181c7d58443123e3d9c81cc39117e918a67b183310c02226c1e584c31ec64004314900f8a0e244448a83f70cd61384320852b08ea115a800c8f711e23e9e27090390a55180644d85070796130c3f5866d0c6a180432a8fa71fff23cc4788f61899e40023f5c88110f6411c441419f9ec23f4c3f5819f1ffe1f1a3f5c19f1ec21fac7ffcfd308b5067e7b08fd3033e1f1c0cf8901081e3f340cf840f0662226c283887d11da23f404884c11ff9067e7b08fd3081e067c3dd8fcd0f9e3fa419887c50f963fd61808465098619b43278ff50c02189c1a481fd16c93f4e1e882bd1fa5067e207819f1ffd3de617d8f789fff0cc47f48fcd133518a626186289137118c44d4feb88c618a20cfc40f033e3f3619d87f78066007c3fb4e0187ee11dc22b43af88ce119443d419f9ec20ebc0cf46298602141c700419f833e103c314850709860cc433686011f9a0ae473c891511ee221c180809106913f36314850720820cc47e686290a0e130c3368f750c0211d47f5830106893fae47c8fff0876124411e825c833f3d840cf83af8a360eba047c4c3011e3fd20cfc40f06623fac314850705423f34807808f86020fd428384c30cda193c7ba86010c4e08cc1a48b651f56024404781831dfe11240cf500f8a0e18a47e683312082130c04488f91ffe3dd423a843b09220cec73582fb02560ee27e6c4c306623f327fec66d0c020d1a7f5c6290a0e130c7fa8fcd8cda23c444086011f4f02441a34f3da0923f6c7f08f3c935f0ae47c948ad915a227e2358469113d22b6456846d135d226e233846511353d862078f609e7b0af40928f3c9ec30cec0198ef183de08ec7fe499b8986221448988f508da0c04048866d0c020d223fbc2fd05e63e9a207d00f081e1fa622d87eb0fd20f143fb47eb878e0f344cd445b87920f0c1e587ea881f0aec22d840f1cf20ebe1d782b2881f0aec22d8fcd081d3ae60bb82f6881f103c480900f081e1f1c807840f0576116c7f5850711be402c476890508ca143c47d85db02ee36741318f4f117d103e15d845b1f9a103a2c6c4431ec1103e207858d121518a6232846311e1163620785070986243448788ef099a119475c440f8576403c22d8feb081e18a43e7900f05763fac473891f02ee0e7c15d84c7124240bc75f88c5075e1632314c2bb08b6403c7f586291de21f0a7f5c25b1eb3086c708821e9de31f441cf87d3099a13d43298d911c421efc16585269c430aec778462988b6103c31488e911d6237423284cd073e141c2618eaa8c53130c3148507124623dc23286651b3a3644131903f118e246c23b90248c530e7c0bb8507098618a42328e5c9b3b0aec1574629873e3d6447c440f88b60cc4314890b0576141c261890711de118c20746298c52247c1cf84c31fd2244c490904511e918a622d83311b3a0aec28384c3122a3fbc47b840f8cda19ac18086010c520d24826840e9b3b403c1cf8e210f961f4c3e283f50602410c6ce4e21873e388447588e311ba0fd41808feb1b3938861cf83311c423d66266904a9c43141c26188f91c42245a6cecfab1b3a3d623f6c46508c61fb2827c60b06dd41360cd901b811608827ffc8f111e611dc7ba445b88b6131c7ff8ebf075e406a7ffc45b207e3ffc1048f77082d412e0bb8db709e94126018833aa07f0fe420a903d85e60cea80ad02106753f8e1b2812d0771116e15d903d08b6405429783af096a3f8a22dd03d03ba0cc47f4845aa003110c2794fff8abe124222dd0010986116c7ff88f51c430c042348e0088b7130c12d89131c42116a81ec1dd066240fc7fb903ca08f0c0474f503d9ec6400481e901d898640747ff88f512320c042348e9ea03b23c4489891108ca4072738c3d71ce23bb24e8c39313a140fe0ee900f066240042618fe9207e242c48987cf11ce248447a817707260f5c2348f40a07f130c7fa88e3120e0e4c81f5045899a11a4755504388921e8a81fd03f1fea1f2c483891702ee0f5c7a0445ba07e116a820c2f9067540fe2328fff11e140f648a8fff123d403e1e88125201d3f367e6852ea077118c31a503988ea3dd281bc50707ea118c206cdad08193dd628383f508c63dd281aceeb07cd40ce2828e5c9fbb022401a80e11fb940c625f84c11229) (q (ReplayFast.packedGroup 6 0x43561e2890ea1a7142446d496d88da119c4b650d188da0f1472e50cf8a4232f284fc0a704b9048e091909ea19b08ec0f850cb87ba0eea3fbc7f70675320e25f8c82a19302ac12e508388de105a676c4c71b7907ce0c481f2831712e40c5908298a300bc6284b1d99da2c740e78d2ea18f015c20a50c58582430e23784c71f312a467248bb3152204045c8400b801617727f9c25b044539265648aad020e2fca564c0fb01fa2b22175c29b05d5320e1d78ff283cb11540f24b23817e35fc7248bea93432684487464d99062c8c6988c2f0c9a33ca4adc981058a256a860c2c905b93e461e88f90a17f34f46aa85211ab13e461b2812312730cec1de492f823e0ee241ac4eb19c612f2415c92f127120a641a8829105507260e48ad31f223222850c0cf09793aae46c81e1123d349625f905b1d55338e1328ce295f7019485041c983922bea671c26700692c3e6928b0f039e338a41ac2cb059a20d285ec2450381364e2668d92a1770f7485cc0ab090d3ea62668fa890e3111c438493992ca0b3449c50b782460ef285ac3c507cd26861e189a0839307540e48ae2a1670ca4858cdc90a06139414a50af960e34840e78cdea15b0f4c1b0803501ba0df2855c4bb0515249e1cf8926a15334f468f82d918e11e16162878495f733247c88afaa14f0154072495d92ba0b34498492f85960b2449750a5818e032425e50a3a01a33240e98afa9b6706c46d949d590ca06c44ea50a180c60a2284fc3650771427626884f2a01b07440ed8ae2956b403455a4caf824a0ef2654c29f0511324e6498caf08aa32a284dc0ed183142662758438a12f0b2c16d4613852a13f2291c4d70c26148a84ac67f0a49424e242852c9e7712fc79d5091878a23c27dac3ff1f69423e22488668c27184c1c7434787ea118c1a3508d8c0a2e72339c4cd0ce50d1e224834693430f144d04b658b56174a1a2c301068a2d9245ac46b08c622d2431c4430892218a7cac2bd1f29422e1e488eea113370c1735073852a3d2280ec26b05613c861fa8458915b22b48398125057a3b5480e83dc8cd719ac1fa8f20a0e306c4213506da0e23d02456c2bd20d9226e44d88aca06f130481b4dad8a0e130c6d68b64a10f0534842c14f009a03922abc2450aad420e20a80570349364e27a8d930a49420606780f498b331641f3507f88ea2ffa83ec0fb07d541ee25f8ff2a0f318d45cec619173941de1d4832e8c5305e4314850ea0eb05e47a05073824a0af4835507187aa3fda837cf51082941b6092904ea0d712ec1585069878a0f0c47649e78a0a141c4f3506785fe35d2785c1891e1541961ea852ea0af11bc7b64efb896a14b26dcc17905bd267e237841a914f36e427a4897912e11b423288a6912f267c2338896875f0ebc82b88849157131c1fc8efa913322ac2328467113122ae4d3846d1155418e26984cf1291418612582daa03b029480e505fa0a20aba82ec0850561416e26684d3099e256282cc399073a1da2715c4bf1c55415e23688f4a0ab0ac4159808720a1414e042808705654146134826b00690546042808302a1413e15982b1010e12d46e282b3048614b2826c2af2097370425e48b7916e119423388a2916f22dc23689b89de740d429149b787ee11dc77948a1936e119423388a0936f22d423689b6a08f0f5c1cc9035156941162378e78a07f12cc1b88dc8a05f098c7b9501d815637126d5cdab0349406631a85d305bd39c61c98e709f6f00d41348fb6a02b0f5c6ef500f82ea3d02800c39106fd3afe2388ebe9fff11bc80a4ffd847a12427fac4eb080212f27f1c44910413f7623884149fab36ec1574fd3897e3aaa75ac4bf1d693dd60bb90189ebf11244164eb3833a2062047c19d1039009e0478eb306ba0f3c7f1833b0066009c00f8fdc9e7f3cfc3f983c50ffd3cfe1e683c713510f961658f3f07ca0f7c16e867f0c8d3cfe1658d8b205e194c1f08d910c8d26ae1e687ae8feb1fd44d583cd10011fd61e283c70fe93cf64e983c513613c1e78388ef079a1f22783c3c5078e1f12768c8f1079a1f2a752c3cf06ba37b602b8bbb80a60e023fbc46f0fed266e13182b69017118c7838f5e8fd738046f6836e8cf711ac31a46279e7e18aa304c6150bdd18061c885728bff06fc220452b9232111c411440f88d20c042b9436f88ee1354291434986023b721a3c19d1b3d067e06c8772811f067c230847108de023c1a38f5d1fee103c48087c71ec6141c47688fd11fe22fc48183cd1fa50d1e0cf84711e7a023c43e8fe911da1f1c1e6809108de23f426088ed08c20cc47fe408f833e11bc2388331011e3d8c207834706921f3a1a3c19f011e0d1c1b7440f8a2e3b447ea436f9fee3d8c237847108c20cc41b78507081e23dc4058914881f141c207880b0f8a3ffc7ea865503ba3a92207c7cb11e23f541e481dd20390dbe3f58886868f067c04783310796141c7b184c308de11c423083470c6a19541b78ff51ffe40021b7c3cb09861804807434787963d8c261846f08e211841a3888709c214ac23a8f74868f11c42378f6308c21faa047c19f08e20cc479e808f0f9e11bc23883cb1fd2266a1a2d04f0c55023e283819f08e23cf423784610662023c1a2880b08de11c447c87c5034e20640ce80e30eca03645dd83d711dd0d1647887cb012223c41e4903f0bfe0d1a047c19f08e2) (ReplayFast.packedGroup 6 0x2b1c16181350d2d1aae0418a77010e2bd40fe909f0d46075c57f45a3883a029c01581bf15ce0064881808715ea073435585a30a711aae0438af5030a021455d808314ee07f40f18b088d0f441c8859105088a029401486b501f21aac55480ed0d0d1ad635a8cf10d5e1a1c0bc8ac6a20b029c00c802b220a1ada885c735088a1aea884cb1b08422b9a883c6b9014e0064015910583822b9c0e6910383562b5a589c0a71ece394c2434741810e2bd40448b13163611543a0901f0e754406019803104d943fe2388e78a1fb141c23283cd0c691f6e1e283cd0fb542561649095218143de40e8907033a21fa873c4c911f5296618e8a588f2326fc1d2879082a3035c28985150992054479950ab89061242838c513095a32f2836c4eb052141ae26e9070a09b2c5c7e28490855b0ab41d9904ca00714246d24e9189920b0c7484edd833a3e2a668cedd200532362398416960305b41584adb991a2c0456d4c8d991a073c0e58ca2991b32340ea8cd091ab220c46a81e112310ad615e82b504d60392816c2811c51401e28b8519029d0096019802b004a007415e905e849b317c0ea824c9fb313241e7851c8deb0f4c37a4fb9808a02627c6c05506f50a96166826105493dfe26187668193031406483b89a730f4c1c04b4b827604cc5a549979a72108c6694963896642aa49bc99712c60b3449b4f4f82fe07ba7a2c3551fb1399612181f484eb13740d8827499df33bc0eb81cd199133be64c81d1191119fe33f8f4e97672ecc672841f19dd2ece21184211add2e7e5cf8b3a976339945974ba1967e2e8409a8bb2973f2ec409a8b9e9ccb2e6409a8ba69b5306141aa8da89cab067448a4e519186067443a4e43809236aa720cf450159384e0e78b6e98bf00ec62f4e0f83b601d25c9cb93021a040460c4ddf838a070414181909b2b0b040a7417b82b204040bd4c7b82022e52126ce5104992fa60ad8be898bf07540364c3385e20d3418b4c2d806e01ba60dc4d11fa50a9e13082a6981705bc07b4b4d8b6a19ba590c07f00fa2d323fec22704a51f8e7bd8f308e971ff43a581790fc526463b483d70ee51f9e0c78241037d1e6602380e48c730be418d459f88423dfc2cf86390899003e7098317001e004c6ca474f8e9e26443c581750fcd1d3e3a7880102e61e623a7c17902ee1d3a23dc60908f5052e238814a962f09140e24afb816e2ed4038470780ae06b2380c6050c320fba37ac36106f51bae15f8e548dbf3d9c1c8906c8cd7130433546d3872a43dc76546cf884a10846a646a58452390a349c1e911591a2e02c8e648cb706440e144cb810e020c10c86a2888300e405f8133016a0454873806e8853021c12080ac81b700e406d4279879e3ee2033c3d11cf1005e03382790852419400b44298d1610a413780ed00ca018c030829b0d4a2a8c60181d3183910a6367842907aa005c57d842907aa019c367801704f21bac03280631f1a0a44257868b07361c043698d8f0caa197430e8ddf0d260b041e8851d08c214248168635078a1b7a214c0671eba1b3a033c2790dd6019c032806308520e4432d8f390ca6364438383d71f5211d426586cf052212e422086f506de1bea265c6eb01520f74214865b0e0e0e4479c86531b22132c32d826f1c81132e03283d70996149a32dc6eb0e021c1c1eb80168a7b135c29e8526885310a43834631824a41aa265cc1b19b910a637580a907ba10a400b8b210e020e640318c331859129e33f90c088530f5c3754427878a18d20c0c355030236a21c5cebf115909e6375838b162e383c1ea8399099613d432d86530c6216dc2148c5f09d21b3c27386f5099609e4252853108ea129c21344298996139c37a84e90d9e0f541c68c0b073213d432d86310a6211d421484a7888e1a921c5cb1709d21b3c033806500c6317c1c58c0701da1a2a1c5c6eb1c1e2c5c62f84e90d9e0e6426584f50ca616dc63d84a7071609e263dc4cb1c1e1bac1cc8b1709d21b3c27a86530c1e36fc3454c5f89d21b3c27386f5181706c43524b178dd602a4033806300c20f7438383d71816309463d8b1698171bac38383d71c1e0e6480386eb0e0e0f5c032806301520f74605806115da1a2c0808c5ea00f019c03290070dea10ec23a8fa8a00f10948034c1b80c609c460d4e0f8dd61c0400b84e107ae1c1a0bdc0b502f6383c0374dbd87a636f287dc30d1ae933a607e8ce88a7f14fc278427584c20b1413a50f988e2096c24850f78caa43d63028bf49f4711cc7d18418a1e711bc878c30d1ea543be21990bc97d705845f54caf87a232ba790c4631e41048e1e88122a1bb11cc86e50d38a0a434a774c3cf1dd111f611c847c9c0f016c7034e9b82b63a6a6d4c4251b523df233dc4c10cf53bae1f38eeb1b9d43b615c82e4a1d705dc1e383ea84ab088c110825503e9433e0428083029d32f60428089077932ce04280830291325625984b501a90c2e1fd830b08293116059800496470b2433a4163988a2ee465990cf192a32f40b18b22a1d312e4258828ca1cf15dc2a250e5886212f23bac2c90ee9438e275843ca19f32cc8678cc0a1c3119486fc3c51e752bee14f8afaa1bb0ff40d08416a1873fec8618438832f065c0fa50c3890607d24ccc2c32185256e4ad8998a1b70ff484150d9850a12f2565c1e104010fa61f48ac315962a2286bc1f905b5)))) (q (q (ReplayFast.packedGroup 6 0x74c56e411382ce044a2a7c2c9059624a20b3c16702f205d43d44167908605cc3d741138eaa1d4c0bb874681272f3c0498a95039e2f2a049c16703a22a0a046cadb022602340498adb02260234568411395b6075c0ec81cd15c1024e0e88ace806f030408080b5006e04d4089809303ee398c2c741138182154c2a785551c1615d42c88dfd1cc2044a304c055018603922fbc3f90902139c0ef84368beb0c7420a4335897e3692002c083010a001419a8148800b001479583350d2e3ccc5ad85f50dba2ea436286b50dae078437f45f5866a3cac374868d09de021c04282d702e62eb414c85f513361b5a2fac173066a2d6c19a8083010a03645cb82a3169d171e6c58dcd1b11168e5a98ba08a6719fc7f243359e5600a400c80e4800b001438241df863a3e7209bc0a5011202148654005800a00b409b831a82cf074c0ed8bbe826f00141918e5281f312d425c8436802b0f1c75c4005800a029c04180290032021c015870501f20cd435481d3002a17bc09b8f231f6208840d58e8d01c2059c36b81df1e563ccc5de82a31785077e0428c371e4a2e64083868082cf029c0158167038104de354833501f2029c12e81d903b60164044808300f20064043802b010a06942e38c99193e310c64e8b6719220704140834d05e202bc20e8bf919360c5c0af82310a65005635481d903b60cd427280f9014e0064043802b010a13f400a813704ba06946218c910546326a09bc1db010600a400c8085058603840ef82130dba1a3434b817317562d7409b8c3a83bf1b7400c802901c2076404180850d1a1a5c0b98b57186a04dc5d24015802a168c36b401583b2076c02c80a70112020c03c8019010e00ac042825d034a171c6218c9d16ce324464f8281069a0bc4057803717f2266c64d871b02be0304363823103be005219ac33501f20a522e3c0a7003200ac12e81a501190cd67a184fc81f333c4798408d83a6076c0ec8c8680430f1c2848177203100160468021000a1c1423784e501f2372419a80830052006401580850292171c32480e506f2106a2f7c26320b917a62118b1a866b1be400c802901c200ac05381c1066a1a5a2e3c2c31d19168e043808504c636ba19ac083010a29b455f8334830704dc5ac4005811a00841fc90e3000a059e2468fba800b03e427580830052021c042846f1f3a415c794821f05861c1427e8e5904fa1a1c455903f1e662a2c5438a69150a2a040028a7e804302340b380a7014a00847208f8f09c61c120b3cf31011a03e405387050c2613840b3848703061d02203cee716f10cd65a88b9e8307029c243802b038e4424211833482732cb42048b38811b023407cc0191b4d023609c80f9011a168c37c84230a3e09bc05380830032021c0158085038206ac5678adf156e29c40c181fd15ca2fac2e381e2827303e40468139080e1cf439f871719e21c8416480a7003200ac0e086b903562b940e68ad4880f04e407c808d0b46108c2f484450d76029c0158cf103821afc356840715c917a6053802b0e6a1ce438a8cf10e3e0b240e08ae4827303e404685a3014e0064043802b010a098c6d781ad0df2108c09c86cb0de607045674139888a1aa207cc08d0b4602940148019005604e419a84230e1a1a3c07c86b9035603b40e68a9a88ff0b3433a4335814e121c053802b038e0224574808708fd04e6053802b038e02240438139066a2ba423fc5e915e2107c39d43358a3e02940448029010e108c38680f90d1e03b454f8aab156608bc1a682f108aa11fc3048ef682730cd4211870d014a0224014808701f21a3c0768a9f15560d3417883170bde37bc29c81d102710cd601480a5014e00ac0e3833501f22a7219ac0a70056071c0448ae9069a020c5388085156e021c56f805f00f203040af8ae504620a8c08c857b014602cc2468ae082cf029c01581c7014a00a40b384e10e7a03e4211841f153a2bc41c6852915d9059e25a80a70056071c0438085056e059c387873b0e8a1c6c21182cd15c9059e79380a70056071c043848702ce0cd42f484230e1a1cfc16687168bd32b7c22a8af0866b2bcc22a8b1082cf029c01581c701122c2c5558ae9176609c43864139891a2a82046cde10b46017c044808300f2021c042870502723c9c348865902ce17a454b8a6b153e2abc555835305e2023419c833515660d045898329154d023611882a30bee17d42fc85a70af6158c7f38117011a00440f145e982723c9c348841d010600a40438085071a29e455e8af7054608c435185e90b2a15dc77f8f0515b204c409b8e5915251a8e0448c33163d1a4632c8aa5071a2c3232cc0a507b904e627184fd010a021c4cd8cf102721c2c36b840785921b7209cc019005606ac04280871336020c53a8ab915e627b456a81fd080e04e43564407810e2bcc0418a7515aa07f413780a7005200640e681d715ca2bf4140825d1f622a941108ac50cb20b0c0708a8a8273029c04180870d6e1abc35184cb080e09247d89003044204e416186908d6b021c04286ab85720aca002c161026a0012343c0830d0e3c3c5394687816602c456045a38d0e168c355851b0d691aae65e84bb010a2aec0438af516120adc35546b5810a2aec0438af5004200b400c8b0920aa1aae151871c8b47021455d808314ee029c00c80870056168c67881ab15ae1aac10c8fb10442) (q (ReplayFast.packedGroup 6 0x11e45a2823f0aba29a45958b43020220ac2ce40a3801e2c9c01880a3165e09c412740a393e6028c59480d101a610d438d42cf9c2a38fc2e740a38176003c593816501460462127c31b083a173c2cd8535059e2caa0b8c26f0385028e0078b2702ca01fc02d86710af215ec2a380a300d62cbc0b887a883673a745a14171848a2d140b8800f16860c94534827b1c1d01ae2be85cd0b4e15e470a818504e2078c0d9824b1d01003e3d4800f168a0914597806b04862cc400d823f166604e4737826f0ee904e60e7877680d71ea40078b4501962ca459b824316620a8c34780bb00bb093c2cb400f8f5204e4599823b047a2cc4597844d0b2e017420e85390e1a003c534405d889a165c3d48139166608f4597805d01962ca459b823b16620a8c0c280cd056e1a3c03e86710e82156c38d8b3b084a3df43868a6900d61e0238dc031063511360658b290f5204e45998b3704762cc4151868f0176093e2bb8118827304e45978b3505021dd209cc71d0e2a19c400d802f0e360d543a08b3b083a0c741928b3914d22d0c74e81390a9616d431b824f1cce113238dc05d0e2a1a3c0658b2900fa19c42b085b50e351a3e065868f165120de5a1882b8016074c0308a688f53008c014878b801602b23a0c35506a21d023c2c1f51f0a07ba21ac42f086a12f23bac00b01ed1ce601781c08ce319c43c58b448ce30894017867103ea2cc41188b368ce300a411280230ce200c400d802f13e6414439c81c10e7710b48724739806200a4011801b20a219c406986bd9f0a36ec15b4671965e008c00587388c2b03cc59345cb82b22caa044c35506a22cec59e80890ca116ce00580f28b27099c06790d88abb002c11f873f00c10b4e11f80ac850702d4086806e83cb08cc0f2425382062cfa007c1d31685002e0058a69065a0c9459f8b3b070a0b4a005cb430016003605a8b2a8017094c0058b2f03a605540068b3b0846003c11a8b36801b002c59781d304a60554191831d167200f40068b45050608a429b42838506002c597805d02aa37fc03e8b2902d61572006c1d3046e00322b5cf1903e9094e0058b2f03a602741298b4106a60d3c59d90411679094e0058b2f02aa05bc5938253166d15763878b3688fb2c9c21fc271166d094e21f8b2a849b08b4129400b801602ac1268b3480171dd4593800b165510c60548a68801729a4080800a87630a0475742d3968205bc1c48b2685072cfc0868b2a849b0a043a3417186aa02f61918b3a81530404595400b968629a405a8155015602a405289f300162d140b8824d03b22cb459a81871d5e3c742ae828304fa09bc2168b3b097a0e345a0816d017a37cc59c83650e6909360b8800b168a29a405a8b3702aa02ac02c89f3049a09bc6f38b2d00762c5c0df87e700da107421884331662151c0c88b3b0e763a841a98b3d07622d02126ca69016a0934596803b0b262ca40b68b41071a0e1c59d8323167d09360058b4514d202d42ae8b3b071a01d45a0854302da15ac6eb8b2882e329a405a8b3702aa02ac599822b05b2076c0b8826f1cb6172a0b8ca69166e0b6411580b51d5e2cb412681f703f22cc40c781ee801729a405a8b3702aa02ac3c58171165205b45a0852100162ccc0ed82d30cde09bc2d98eaf0a8e317c596400b94d202d40b88b2902da2d041ab878b02aa02ac05480a500b227cc23e81d9165a2cd40c38eaf071a3c74137828304fa2cec21784bd01a61cd459c8df71be6002c2a1447d96820d5c23e826f1bce2cb433887e700fe2cc223ecb37168214841ab8475016a05542e5861508fa10742988f1d0d7a19c459642d3816a0b640ed8deb05a5157605584331e2914de2468b3282e31e2c0aa8a6900fa05c459d841f06aa14dc2ae81d9030e2cb20b8c0eb022205c403e878b14d227cc3c28033030e2cb418d81d9086a19c40c8835107622cf23c2c0c1015629a43c28155015629a4757826f1be60c7459c455d818201f40aa80ab0ab91e2e11c8b368f0b2cb401d81d90b261df613781be8eef369c5344775964e0cb459f832507122cea3a3c1bf005e03d209ccb2d0272167a3a2c0cd21411d0659e863916751cfe0028b4280c30184056473d82b608ac2ee473b80fe08c42f54739845208bc5998e6d16611cd617a8f008e43108c5a145a9846616a238fc07f1f2d1c760e88b428e372cdc38bc66f16551c5605c8b2a8d1f055c595400d88421a3c001c003001a37c2387cb2704f639a2386cb43039a39d4596470b88d611a445146f987460e944de46f390be0b2441b46e9926e25f416289588dcb25544ca82c512f11b7636e8935059a258236ec2cb059224aa365c93705960b2449646c58d8a163a363c433162d1b163c2878a8b1f163c3be46c198e22b0c0828bee8d7f20ac4ad454f8d7e0b242a782cb124d1afe4ae839f12660b344af46bb820a042c0868b8c8d730f4449741938066064c84183148d6f0bb477b46afa1de10cc019831a8d5b131412d829f0d471a1c5238697898a13241d44691898a409a347c23703a61562343c4c509921a1c1c9839912051a1e26290e7072a2432340c681195a337c0e58b068d031a040e981cd15a51a0664481d915c519fe33f868114e60744538468183a6076c5b5467f96ea384c53d4675a14642ba2c7c7750eed155636086e51599067e0cf87d28aa7062c0d34167839a) (ReplayFast.packedGroup 6 0x361213bc26104ed0d261e48348862f130c18b453f81b214fa2fcc4bf201117ce2638c808b9f0e7484d45cd9c4e14c22e5c461075e172616180668b673f1c41145a98ac624022d3c3af1fa5081e04883cd1b32081a2d2c22304320aec732459d98b6300c0808ae28b37134c2c7c4bf1c5915ee1c9860c87c30b2483d8ecb0ce6197c1f0857a8afb0e94765457b8bb6430202ec05d087115c61cc8f388ac70e4c05e455d91ce235c2acc2c90a4d14ee6e186d88a6f069c0d584711c9514d608485648883041c220449f8972099c1328f511ae904be097816d076d11f63e688ff01b21db2068c20901a101ce0ec840900e633e418240db817e036a0f1c14f009a05320c2c1851c7a078a205c64f093e102a23cc46908ca2782226c2bf014510fe0268096886b1d3c6384431873e3ad2214c4711ead1066231866a82cf059c67d8cc303962c920b3c16715e20764647437f935e3dc40658f1f05210d561808faa8673127c6cf431787960c5a193cf831b7641b218bc0d91d990b56018801f01c10b3e06c87c884f73f343c8400f801e2dd45b481f916e5094e28c82e2849f02d46f941059f7e04145c7810b1545041608280ff1511090625984bb0519079e16082e483731394032cf830519002e032800a836f08bc38f41b397261b020d7c30d06fe12dc6ba419188e610620b8c4b1096636d2054c2bd015105266798271185d04e64a784491061046604c8148817b0d6c18083c906d502a60358ed4814711c47ec406b96020f72030d08f13a5017625c84b10515004e2c786c505960b343bf400f801e33fc0fe8ca2801f07fc0fd8c968017061c39a4007800e01ac5978229023229a40e7871500ba002c0308b36801702f4007800b01e6046459380a300262d12051c11914d2001c0358b2f0452073c38a8f4480d701ac003811914d2028c1208b31166e02a409c85b10e2d04e603f8715023229a402c873d165502a61228b45166e0464534835516760c745a18b391d3a152c2da87168147076c5a1406b80ca2d0c00580050159001e59980071685018e22a85a8800f00140358007000a002c2108423168a2cec11f8650800f0464534800700ca2cbc0e98063164e046453480a90d05001e002811914d2002c00381d3049d001e002800700d7028c597400d83220702003c06b168a0464534800b046e39b4598800d0a7237ec2a1813916760d540034139823229a403a8071007a017459c831f04f501ae002806a82330c9459d800f00160cb459f83890c29012e0258da681a3012472340a3801639aa030cb2702ca1c3a006c00d14d1017600785b2804705747884013965629a401180130a6d008e39f800b05a6008a009c0650025008e5958a6916661e2c1228013965e3e7c59b400f80c22cec0098b29001e0d4c1a680d11681003e0d98b2f00ba2d040308b3b001e1c543d48b33014608fc11d8b45166210942e785f302e1003e0078b270b962cdc0308b3b001e2c9c0d98b2f04e2046401187210ce206cc5978029106e14ea08cc05d1682004c5948119035e2ccc0d98b2f001e2c9c02d8671003617ac70a81b7168a090c59881391cdd06de0308b3b0ce2109438e81b6835f06cc59780611676003c593805b0ce208fc11d8b451662109403f81af0b9d06ce02e8b410f5209045988245168a01fc338823d16661c540078b2700b62cdc0b285630bf205c60098b2900c22cec1da83391679046604080d1876a2cf2011c013165200bc03f8023166101760078b2700c20e3459d4023825a07d2009c01300ba2cca009c013168a008c014806b80160b4a02ec7a900262d140688b2f001e2c9c0af86710176090c59b8b31054601ac08c401381a22cbc0078b2700ba2ccc38a801280bb1ea40308b3b01a22cbc0078b2702be02ec11d8b31166e0a8c138805d0cd1004e21f806116760d540078b2702be19c403e805b0ac617c42b08def01a22cbc21281b900260c5a068c02f01a205c438a8faf166505c608880d103ce00bc1298241047a2cc459b8b3302e206ca129c0d10e71079e0308b3b001e00bc1aa8b45048a071c133836501a906ce0078b2700fa016c1518e9b16550346007806102220344122842d0062006c0118029005e27cc1b28835037d034664a80f9086e12dc06a408981a2034c21a406180c206cc597400380061562030c32514d2079c044826f001e2c9c02d802f1c5e1f9c5a18b3316621c540ed8b3702ca018478b82c50b6a1ff20f3c1e7064a29a20f3c00f164e094c05481e684a700a40058b4303b6074c599824f9cd62cba0f3c1e7013a01d20f3c0891686028c59981db03cd09363b4839307321e4a0f3c54b0b6a027438d80890046002c0d98b2f086610a45a28b3716620934162806083670224007847c8147003c593802900162cdc7358271165d022600780a30ade15241928a6901122ccc0f3827b063e06cc59c41e78e2a383c5a140a3801e2c9c2e5800f164e02ec0778431064e094c5954089801e2c9c05d8089047e08f411d8b45165e2cdc5988323168610842e78def064a15c4534827b1d2d0226014800b0ca1018603f800f164e19c405d8029005e002c0b280a31666079c597823d00c229a45958101049e381c0448b4508660702127c23d005e1df20f3c00f164e09c40c280a31666059403f805b0ce200c401482cf0b4a17242f581e705aa))) (q (q (ReplayFast.packedGroup 6 0x155409d867e923311cc74846a5869a1a92489c2c521ae3622485c4650b1d19ce1cc86728a5711a4295490186f2429a2abce9901963bd40b5902e897712e425a84bb087a155c07c48f584c22302473c3d30705235e25884b3074e36d2452c3fd030e105a38bc399072a22920b1cfb302c504d609a8716918b372c248436186c20e02126cfad049915de2bb8c21069e30922bbc353069a30aa08bc577022d22d61518964860b0da40218304915f3fec10f48a3897a0d961b283630069022618c80890069227e02781aa910b0f144d5485b8a0a14244c048439086057c0ac81651879210e421815702c22fc2421cbe917c920de0438fd0800308a405b800115f520ae05b81db176a3a72403c2b9055d1ede72682908f67201c3db84430f65201e2228449100d208e41387fd833a2222367cd5b0d9e337a3f0c39512090e864e683a113b101b601c80b5020e01b23bfc4730efe43747a847d9916a22bc23389de8f9f11ac234887a8f9b1bec3d4c33b05aa3f7a3c9c52f0c3a0f548754791899e111c27945d585921752045c08b0e351e2e60f85a48207040c53e45d585ba1754711477f8efe10523c0c19f12091dfe76381a308351df63b887d101b2240a3bbc967078e1f623bacbb719d22fda3b7c4c310351d3e25c826720dd1d060bc81750fc11cfe0bb90948dcb241c3e5817711c508c611a823119891b7636e86e48e7312e425a84bb1e32430a39ac12f07791c868298dc4869311a41a4457d82f215f21bfc26706fd11060ab84408e3f135c821471d88ce2b2a38dc3c71d4d1c5e0b08c448e2b083c6ec470f815e30b20a5c25b02951bfe2778fbc8d0711c434146fb879e3b12362c07b1641095615f82548d8311a46d6434587920d1207fc0ff15911a0e15f8ff28ce30ae4827465b87b63faa321c2651fe9185615c90548b97014c6ed45b381c2038c02a8ee88b1b037c06e8fb48a570f14180839f19a10d2e42d8449138502a61a5858d0152247c6f0852a8697242c49083d7069515f686085d50af90d2e054891f12160e6430a80a9123e0d2c339890a8b1b185448580a9123e0d2c1cc84d11b6e13c21a5c34b11ce163448545a9875e18d22bdc359096e419c1b5449587ae3baa054c0a91202242c47a83c50af60d2c47384950f9e05dc1f786190c0a1dbc06c8eec892b12542e580a91202130c48588f5078a15ec1a588e71cba16360bc876e892b13147f6838b87a20e2a054c0a90f9e125427d455d88e23a42054c34b11ce242c1ae876f02f20e9c27d8f67096a2484054855c8a670b1413b44958696239c48584e109ca248446283d70a650d2e2d48921092a16a4678891f069611d448589210c2a411a1a5c5a91242163448985b30c86246426a882312163fa430a86fb0dfe43e46788885123e12fc223865b18a20d2c6ba83af096e3b1c2188eb500a64004480434ba1f222142d98cf1123e12fc2d48fe90d060d2c3e7465b8b523fa42c6891308de1a0c3e7841b06970bfc1a588f48ca3070478e83fd082d190e7ce905707f213ac02b90f91c3210e2301c4911bce173618e843a8b6716a44908495918a136448585a912420f5c24a45a98b1a244c6f089190b522ffc48f8823088e3dec46281b108de1a0c3e790f9209a23d4442809b01222dba2d4cde112321a0c3e7890b0b52247c6788ff710461dbc4628b17181605d40d880ed17d916a62bd858d1226378448c84db12161854411844709e2197430e83e707aa14bc2e686eb0966146c3fb83b68b1b15ec30a890b0b52247c2c68fe912420f5c36288850cf62e722c6c5a9123e180c7b189190b1a195431286eb0b662212301c5a9123e1bec37f86430c061b02321cfed07b60ae4844460388d223d22d4c8230b5243b4321891912161a0c3e7876f02ea0a4c46281b101da194430184e10a5e424c60581c5181119463b78293118a03b432189190362242c34187cf02ea111427c86030a5e424c60581c51819180e260861512163fa430189208c87130434187cf0c2a242c6f08fe912421dbc0ba860387ae194444f8f408b53242c46b85a919e223143b78de10d1e24822d4c91909b616a467888c48b53235c130891907e63fb4260890b0cb60afc87f86710c86180c1e785a911e919c61ad86708cb7235c130826f12320fcc7f684c50982100c30a890b110a11ac23f892109c2208c0d381b1033a3f1c311864306b20d6c32d8901074e322a23fc3d708fd1c362408f7a8ca31854485865119e2136446246c59242185448584cd0ca11b0648586151e751a3e076853c8d070b0448586fb0dfe1bac17382e5115a235c86688230d060a4c462876f01da14f44908ff71bc22ffc6058919162e3af40d8816d17cd1a0e2bd86eb115a3fb430a891f09a2169a339ce251e7119c622689008cd711c412d85371fe519a6271901f1f1e3db41228eae876309141d8457b92160e6c3b7449592423fa43b78669123e15ec30a890b073624847f483e70c32186c3088cf10ca223141d78dbf092a18d22bdc4c512161dbc1cd88e70af605e448083cf0aba3afc47a8885115a43443e78091013627d22aec8e71216235c253855c8cd3242c1cd8d8f0cd2197229ec2cd04c214f22bdc90b0ede239c0bc857b1ce20b2406b80d911ae36043e746698c3a42d447a453382ee14ca328d0f908ea3bca30ac90b078a23d2306c1790742) (ReplayFast.packedGroup 6 0x53423c4405800610140f886f9088e25d435789da8df3000c41c88690d5f1424870827a880b000c2218449107621b4284846308f1008625f8241004210142238993200625d2202c83920062112010c4ef097e110c22488630f6620ec0108846874b0e9412086ae874b1014221844910c60e943ac4405880a0e940f846af89ea197430e86af080a07c43a083ee8d5f218c17083ee891312241eb81f089130f5c43141a99326111c422401f8066007c0d442e189de110c22487b302ee211a0a6c443089211a4428411d829a0ae4713814d135e0014170811d0a750b860018f7b051309040b184cd05c207c41cc83d7114d058e0b18288829b1bac001814d08ea12240f8889b04f6437c335c50912ed12262218449107621b43ac880f03c2363c7568f2088f711e40f88ed11e7511e6221844910c6437c42841f183e22182202c757088e1e6a193c2e11222111c40f42e188863f8a144c86b088e277213dc9ad088e213a120ced108861124442885082c7110c224886e829b00140b1814d0a7507c622389ce833f218c483414d85820b9c247814c81f30b041e8811f01f105361608fd907a211ec0a64163918a058c7bd90f905c2123c00190d311363f643f481e720f6067a0f3c27b088e110c37c875682c7079c193825921f207c40018005015a13bc172851b02c6090474c816f04f1090612082890382007401780e103270df4194838082c743e40d383270136096413780e303263a640b783a9049a058a0c9c2890382007401981931b4e41da193c253092103e67aa8d948007000c193800301f2101423c80e3058211ee81580e307a23e4408f908488f3000c23c84c905820f4c74386d888f303e416ac2d5086b0cec217c35d079e1cd406283bc880b1014001442d800a253c85580ac81f303e400183278dd60c9a07cc0030dd6101407c82c107a2053608f814c81f3226c38680f90fd20c62202c005015a253c24188c4864f098c4d783271ee10c66277824d0631093e1608f80833f093c030819f1d910ffe1e183c910990cfe15f866a8633434c146d07b1e76018207ccee10652248202ec4c906ba12f2001c0f907aa000c02e848109a2120c23a8005091202b454b816d06ba0f3c86983bd0f5240f47488ee911360e447e98fa90467435447c40f980ba120c0018005015a0d741e786b90f990176277829f0006017427580051bc20cfc1ee81bb06ba0f3c0b790e9051a10dc133831906462a1c01a405d89de0a7c00184eb00ba03e41468f8304f101767b184ef000a0a7c02e81bb00060c64191831d07fe416411943ff94f2239a02ec4eb00b90d8e26881651f5201844d088a686970924248428788f210144d841638b46058a127c85f0892271a0b2c395018211247d340c187322162001c00307aa13ac277826f069609341d4836309720a1c13e8c191bc20f740b68c4d018234f460c81651bc2093c21b8475091a3ea48548848849f31c460c8325063a2c140d9824f1a890d8e277834b037a000c2758005015a05bc71d434b800613bc19fcde107ba05bc65443378a321242119d0bf0869000e7b184d109de09341d4829f1aaa13ac002899507fe000c0de81bb1ff602b46828233091212343578d4b066e0a1c1c68c18866f13bc12683a9053e291c25e8d9706c60cec1dd851b07820f445458435113641ea119ca49083a356421b823320820c746a88d4508aa0bbc1a5833707920cfc7e9400389d61074002843921c6336c241848d064a41040568d1f160a19d46a88155016e08a41a7800287ff107425c83ff067635441a78a9f1ff610bc2168d051a963564119845508f630ca54fc4eb05152656275806490932124224899495370f740b683bc952f13ac6f08a6b07b91d160b7874480cb098c37e80650d792a2e10d889f043d2a2635690c8950f3e341be4a85913618d2541c5cb070129fe1ca839d0ecd29f6284867a94f703742e5420788da081a3c7c39d072a1e3a53cc0df130129de7c98f83052129d60dd90e293c3141428389e092ef141c4bb4a738186168a538c3d707323ea229fc29b1aad0e8e1d1853e94db0a9c32946478a2e1242166c1dd02950a9e1668d910b7a191c1ea82a7022209e2535c26302de05b435e82908c5311ac3144a6987b63fda156c2b909d23d747bd82ad1ee127d62648dbc93e7157445649ed83c23c824ecc4751ef518ee0bc8eba8b67188c31d8f20819303242d9418185e206022e8c2ff11cd09de16281790ba209da4e9c4e904c63dc47ae837f1e3e1eda18bc35b062d0d86268858e802f005c1b04837802e20da451c0171145022600b808886cb005c1b245cb802e172a3bfc0170efd185600b86148e9f005c3a7458d802e163224fc017093d273600b8fb48a77005c29d42d3802e0b4a41ac0171069270e00b8ec68deb005c37a49bd802e417a4d5c0171d79260600b90ac92cf005c6714965802e41524b0c0171f6d257e00b8f5092bb005c736495b802e3b024a7c0171b8502b600b80ac806b005c01a4937802e363216fc17305bd24d61dd83630675189e4968f3a893715cc24d8fd28a570f24180852b0932126c3138faa9267399429646018c02394a497c4cf0b1d014604a8051009a0e02318c2bd0c6232ba496c507015109ae13580e0925704b42d9492986aa408c05e4927837642623a2c74501e524861e78ed8923f)) (q (ReplayFast.packedGroup 6 0x1226284850710790c663f484d1113a0c9c7e942e18a12141c70f889c851b06a417081770f6104e609c816306260c6445b89a1115a434c0308003051a3492221c00312b2111c419431388de00141e990fb061a0c4c25b848913850c9e44c887b08ce26ca18cc06110b201841ff8c8282c7018419341398632058c0d78391027201843fa875482c704e4030816282730c640308139072206bc3ea41a9888606a20d7d0fb061a06bc1fe8649133d1f56282889b08f504e63ea8319061a267c87d83fd0006018482d883b078204e241dc46f0faf0c4c0d247d580c22504001905b02711eae23b80a886330c643d547b392a20e7c4a447ab80c21eac3f487548f5304b480e47558eae22dc001905b1a4a1d5443887a88f57000c030905b0fd204e683d8139088e1eac3aa885308da20423d5c7ab08ca1ed22e3c8990b8d0c660308858851b168c1cf883a82731ecc44c8755136501866f090590faa22b418c90f31136434c14687d702723cf40308449078a215a09cc13909a629b427a47d790c6112440a413980061f5c1e28138863322cc18c493588de33b2459d069211623ea401c803127a0f244a2411f815a047c49a86b890070f141e1893a8e2f0a6c1714335800622ca18ccde106321f5445690d3127e200c001880f01821c5c12583350a9e1f8249fc7d5115a000c49f8f9d05fe3fc427a8655190643d4482493fa1a6226c14643199bc20c6423787d501f210b218cc89b0faa22b418c48e788de0fe42fa843a9093000c36e893f0892212447382c5106524fe001882908921b72473c83f089225e23ebc0031ebe24fa3eac8e721e637847ce82ff0fd225521e5c3cb12760f343eb43cb87960f243ea495580063fc405489550fa61b4c3e3495594fe1d52473c8e7128324c42248ed092631e8c1e6881891cf226c473893108920e743b54931873a1d42473c8c5093a378445348c58006204c22488c2916720cc2248954914f1414283902913c12276284850712f5226623684651165171e4d985c71281126e30284bf0c6a126c28389c8910b16b410245c7913a26142e3896a8eab12fc27a87550ca921be0cd899e90db13bc175442f885e3b82435cd3d1052209a433c8a50349218e4b983c512d1126e431849a8d5f24c44a286af0fad218e250836a8a4b20a4292480190c60f2c1e1880090c73fc441c45c783c2171a42fc8e1078a23721b8c4c708220dc2426c5090a0e223a2f9c2c30be5211e0629006908b13a43db8f5c8ea7013c029815282431d4c2238786800704840018847108a131c2748411000a127c25e87ef1bc214bc42680cf1c99213678a8290908b0484001846f000a37844228d7490971bac6284847824200140018de108de420c422c4b907fa21843f784e91eba02b40b782909013044c22387bc8fdf12147bd4541878a150438f47a98a0a141c4f1478b8a2e1052060c39501811d5e3dc844710110c4e00d83130f520c2c2638005082a12dc2588a828eab141c31a90fd08ce21ea3a0d0dd0f16106a37fc0f10521122606e8d3887df044c1f7875486ff3e0c5394255800a257c4e184148243000c23784c7000a09541bf8121061a43ec18584b7096229ec69c41218fde095400181210dfe216427783a9053e29241ff800509121dfc39ac0311f21122664188b71fa5048612a8003000a12244d788ad02421dfa244c2550912096c36c44898fde1bfc1ff8859108d0ffe1ff848907860f14223884a87ff21141ff83c9088e26922d1c9d7088e219a1bfc255000611bc20d83091f22217a12ac25500060c3487d84b708de13bc3f7830b133e12c41bf8757079e0e021bfc005093e1d0471d42558fde13bc1d4837f04aa384439a86eb1f0613bc1d4885901c61fa42d187a3088e1ecc83d88088e6b1fbc27783a906fe1bac3f784ef07520dfc12a800310b2378c3a084b11aea0c447238f710fd221321bfc85909de1cd212ac00308de105c258841b10be436c3f788590fd20dfc60f8255109921860e090bd1ff9217e23780050836436c4af4859872a0e64422485181521194476484d8dfe211e86985a6908b26fc223885890730d6c41c483b9396111c42f48399d9e0daa3f7c00308de3d4c275831107f2001424f84c709de1fbc41c905721e60b04375828f18a238e47c047ef800611bc7a984eb06220fe4002849f098e13bc3f78839853e0a2c0dd88a28fdf000c87984ef000a127c375824d08de3d4c4558c1f21e6038c188905709d606944528f8f20da0c7c2ab85a30fa60d6487987e908de3d4c17f87ee837b13ac24181bd0871203e1cc83951315200e44c839f112d1fbe765907b0caa3e9444b47cd88ca02a23dec74b02e605dc3ca47b38f7a11b43f7437186e212f23abc0c301c2014c3d44741800a1d046ba805712ce1d5c148474188de12e43a047a9800a106c20b83131385062e25c818a8f372c145e8810718e11d5e23788a5217a43e40d2474187fa0a4485e8f1d09211cd614f86f981c62f44638847d088e044a0c5c18b082d1abe1eb90ea8ce708f46ef444388862392244c3c3078a2672202d06521d507c61838980823b11a42134003880a001400184e91eba424c53580ac800710147ca8003023a1abc0d48673088e07c40b18489100519ce2028f950006058c35781f1023a06a43d88489878e05dc0f884890ce51abe00181630a0a) (ReplayFast.packedGroup 6 0x67e1e18430830308f4328417f8a0e1062085c50b0671036e08580da82cb02e439e414d87921b020a3d053137904863ae8f9b0ec1047e3a487c882373c2405440a3849a355a02ac0550629018e8698e2a80c307e479040418752355a010c0010a12125c25085070fba25c41d187828003046c03084711d22018400184ef05d6000408d806108e207dc00184ef000a0a5c010904d0146018c3bf90fb061a02cc00d84b11c22369c02080af891a14b2020c67502260102031c14705c211ea010c11b00c211c4010806304263f62031c0a3000613bc14b80211c2200047e0811b00c207dc08f80af061a068c0898da7008331945af8ac318b631ac0208062815f434c25f819f0482051c0d48849051a0bda010c001023602bc12480b3028e028c424802081670c344cf40af8002018423880af066e1d0414440af8006000482d806108e2088c60f899f0749018e1148afa8003018408d855d0146046c030847121e2000415f825b21f2083c00e8097067d0006051811b00c211c48788de1083a07dc00184ef000a0a5c424800104ae12344ad8d4302aa018c669843b01660c948208ca5160634ec718820903a60d445bb8d01015e06da031c7e7037e3404019817f067634ec1a880628167350c2e68cd31a6e0734204859e8003000c05180611bc2046c23890f1109213bc14b8941083a07dc68d814d1c222ddc05980010a360cdc10684751a020484113839102ca06ac0bf818719a607446d84165861e014c1c140019c22346c23881f71eb214dc3f380490cea00020a6c003014601846f0811b08e243c442484ef052e346c4a0841d03ee32940eb814d0a360cdc23a81210722059478985a504322ddc0bf818f0166334c1148db082cb007418785a5087e0e0a0a6cd1b03ee3d6411187e7043a00060008cd28147018415d80a30235005e0708035060e005a0a3c14d04f61194434844713b5047e001844702c6334c0e88d1a8237018400184ef05d60b740308005023e1dfc018833b000613bc14b81650302216400184ef052e01841618dd1091a43740e180050efe11c41168313023607a4732821f028e09a46ba85f506560ca46a5867519b61e6c211875884d312dc25c84b101aa05bc297422d891a11d42778003052e0184002905b03d208b4223867502c60cb469e422d89ea194c6c88525104d0606030811f21ba000c002877f00620cec277829702ca070c00d826910b206041048da706360ea46a58d51160a356466d8d0505e2074c6d44181933e0cac18e83290d02352c6a88d5919b606046554165a1ba131c2388003083a0fe47ce90570bea0cac19484bb126e0594246873b0cea03046a58d51160a347c3528cda82cb11c40018602823f018400184ef05d6018416e82c3045a05941ff81e705ba01840028269050e0c4c24283d107b6047a143c47500c20b0c238855f02420094545426980c211c4248416580c20b741618165045b1ab41e88e8682cb01846f082dd000a059423a848307a2047c1ea8362841f399454541218006212445384ef052e04846c98329066a34dc269828680030004581416582ca11c4161800309de0a5c18c8e751bc207dc10788490242346c5818d43065208b44158d36841f191c16183270a6e06ac10782691b390c9e1618752863307dc001821b0fce3fe421d8cef063a0c940608318850f0a1c7e942dd80c20b743758de1000613bc42c829707521be216ec061000a0ddc3bf81e900c20ddc0018327000a1dfc00d803105ba025c19d834286ef0ddc00184ef053a05941d48c71022611240718f6f17a10dde001886d00c107a615d8031003626f44b2812783d2049c05642dd90b2000c7f884f50cbe176c1bb87570886168c475817705ba3aec0b18447107d0dde0018ff100c213d43298d91000a1dfc01890dd00360ddc6c98dcf08ea0f541b284290c8e0cec1db4429800a1dfc00d90dd06ca00c44ad812907df0cec1df43778006058c223882886873e7417f837704920d0c3f0880112090dde23883770906239c19b88ae86ef13bc14b8f9d21ba06fc19583290cea03044354343a1a61fa42778297097e0ddc407854f072a36945bb8d3b068623b21bbcff11d9620e432e865f0c3a176c357909711bd0c9e002877f0062006c86e8471057e096c87c8097043e157c732842d024e185218ccd591a3e3514582822d10550c4e238800512b626ac24841638d961ba209cc4af097504864248d3c80c3058c0308121115a0c4c170889b027106be21486d902da0c9a09cc19f08f2437c13d412180c2058c00184ef02720c6423790fb061a06bc82683fd133e0e4414e87d709a20f041bb832d18a213d407a865d07d2187409083ef101240347224319827201840d4889b000613bc14e8809143a11ea09cc0610272058c245819f07320c62245d0fb061a12c41fe899f0a5a20ec28d8e268633018400184ef06320a6c8764327891614c218cc2e10482226c24e88c482c701840b183ff00060c6442c84d1115a1d542e34163863201843f4809b10b2000c03084d109ea19540b184ef0fee0a5c3d88447064e3f4c24d8507148a27f41a089b28f63169c28389fd0f6a204404888528b8f22742e38fd283072ec45a58183186d0c660b190c5027200140b1846f098e0c643388f6502560eb44d5853086331fa403084d110b20c643aac4470b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc422d42f18042155c266845b10f600842ab87cf099a1414178887e8aaf245c47884cd0a0a155c23682f1120d155e45483c5113617e227ac8270a0a388c32a8427884e207222dc34701510e0e23688f08393167c3e9419185821c5a09bd1011ef1018e1608f9880833cac1ae88348043415c1c18063058600841868e8d03210086277824d00420004277829f0081018e4cf81c9026e008486d908308de0c44430845b213e018a22dc4b90fde270c29580ac826f0c441c1908321b612e425884c70e6a0f4409b84f4885f270c02e440584c629da1c1c0b307050f2e32e861d134e261c20287f087071fa40008383072b24b41b0438390a2116c1ca800109ee19543028bf505fe267a010d05701660082183c4b7060e34e2010c6eb00420724160846f2106267c86d8861097212c474a82910c123e02031c32b0a4900860598a7f0fd2072403183f91eda323423085570042306a031c1c900c63d74274846f2106436c3f784b910c20a440b7856c80c71fa400090830796436c25c868300c60e0c60242f3885e3b8477482f30869018e1d780628bd3211425c90828b9f0b54490455789d6098c7b889af1b76155c8364427884e20622e3c2c1057d10b61e285f883230f4c0c883071f4507260e4812105820afc09086eb0002415c45983af0152141c21645b38a0e242a0e4c12103920f2c34141c98166072447687e920ae418c000887d08da16ca1e5cc1f133d07260e483cb073e23021e5c1c9117a02a423280b30796173a0e4c5c720ae436c0e1812109de0ebc054825b0d06119410e81c91031173e000828c8b8f000409080b320ae436c0e185c70fd20a322e3d05700020e7c3e488ef103a24244cf81b1183e1a0c5b7809110fd16e6258852c8b6f0f6c4d5428d851a02a20e4c29b039116ce496858e8b4b05b405645a383fe2de22cfc09111f1153e379884085c31f3c2a7420d841a25b4170459b873640522a7c80d08da213a29bc7db0eed14ce0e98cce8a5713a437f44cb814a021c0538f6b1b4e132a292c087099513d64e188a289970014041800f011a132a100c20116ca418225dc5b31f1512867e286d88817102c57c42758c6a16e413a442d9c5610b42c7449d93a2271224dc4df09b6255a245c3931295030606088650726217223dc3c7067111e64e08301135111562608e16866b0cd40e344538a12141c4bf44439b4214b2051c3a9014510c63858430887f1264206442d899e134c3d94421884210b40bc87fe886326c423688b0885b1e2421087e4881f0f24207441988ea3d6a18bc397062d0ffe20c874c87470ffc1d18a948853182c2b1442182ea05cc4c744198f2e05dc3c4440d898210321d0c7bd0f0d0dde1d0879e84e335f41bb8d168307060c1388b4e881733fc0e78cc687ff1dd40838c7a874b247c04943a399d22ac20a4cd63029219321cec39d0842108c6a7439d99ae107c6704237846e2b9c20f8af0870709640f78806846f10842f4422f845e08dc11a8d0a86ef11546c1420984123c2a1b1c35d04d20bcc1de43439dfa273441a433989a20e6475a4335848a14b20d4c4f30caa195c31281a8864f14242cd431984ea2072110c08701060882189cb9b08a60a92187c4711e690bc61e2858e85d712d449942e188ca223216fc507097e40ea134c35d12710486054826902421d7a143c5070b1d04861438a7f02410a1e143812107220c34774428784d20484000876b09a60a1a16ec46511dd0a1e1c8880b05fe3ba2134c39d024302a4090875f000209a4090828705ba0b8427b865f0bb621d412582df0f7d0b8600084f70caa12fc3d290fd10590b761438121045a141c0008e2b1006000416e88ad117613dc32a85ab102621d445c824b0e3a066c05942dd89ee195431288131ca23e2c461428782420a1c00084f70caa12fc3df90fd11790a1e090828708ca22f2143c121050e000448c880305190a1e09080010aba230c27b8655117e0d2445e4269917604861348001024213bc14e8c750226355c14382e1023e0b72170d0f307510b76277829d1f823d344724269824213bc14e82dd115a09a417882e105d622b4277829d03e600048798d071f823d3446a42f189de0a7417882ea860f037c06e89c285e302cc09042eb80020baa134c2dd0002141c134885f1c550bae277804085c320543a8863b10390b760908919000213bc14e8040857f0f4c6e842879aae0906194899e841f06c4472412189a6000425f84f10caa04841208121050e0afc47e800109a613c4329860f0b6e1dac107835b01da0e3c1ea80271fad0afe09082870002134c27886530b6e27cc107419f83aa2bea090c001050e04840cf42298ea206743ae419f89de0a7408f8c7482430484269800108c6141c27783a904521da40cf8766845313bc14e85cf04523bd47148e8e8243000414384d309e219543128f8b0cbe176c32985b70b7e157445690f7024214cc0bc88771c6e2052146c5071c550a2640b819d10f10a1e471800109a6141c231827b90be163a134c46708ca224a120c7cb21fa23c211ecf070c6908b623384651115046677a8e29023108a62e78e290f35047e2fe811e841f1dac29988d2841b25b444741e9805207a20ebc39f0a55073625787388217125c08541618802249a01bc161006d06e62838eb6836f0a4c0dc41a98982102a039c03b00e5) (q (ReplayFast.packedGroup 6 0x13c2208bc0822b15e408a4145817239ca084c03d050501ce1958ae2809f337c0a28b6d00e604c42c68cd5009e01dc0ac8cd705da0de466d832d15c61c3c333854303ee179c77b8ce1091a04246644159864610ea0a2c073009a3c0c7418a350289016e01e800500b601dc05a815902f637dc2a185750bba089466980ad058e05b47828c4686f30e4402783788b1b013c194843b99b60de6281824c80e7038c027c3791dd20de466a843b19b20bbc1b38077065a0e9c5718cdf00e6322466c8077146a00043c68341009e2db221dc33b0876336c1968ae300ee0d9c1bc8cd519be0c8c66b82ed00e6322402981a91d0910ee1bc83911dd10de618e832b06f2337c00080770a0610ec24686750eb510ee66f850308760e74000891a80ef01dc62d4279891a33220f9c31d19ad04260fd81ff198a07cc644407784f22b8c03b8c0301f638cc5e0407784f22b8c03b8bc102120cb466d407784f201dc571427980d217bc0838bc10b3a190c2c6864704f2038a323c0c301ea258c35c458d80d21632321c0691f0616722f7cc5b0bde2b8a227c41d0002113a31dc22b19a517be2ce81071c9e2f022c6c59d020e37d45e0456b82ae05646238f831805155e507851c894f13a43db8ff689130d9485b803481470a7c0514483820e395a1d0c0dd074106be0d7853a84030b24100447b87ae40d438f4383872e0e4c3b443778982155a1bac3d51eb90a662778003085a0a621afc8251caa221a1a1d0fb07510b8625385588513066c07c4227800217e20ebc001200906860d181a10069074625884b903ae43a20e6c581173907263f0837683771e0400381c9111106ae58781ab03b6074c66541ab95fa074457241a99aea0fec19d419f80be02041a685ea818b054c0a780c50f3103763a582e102ea263201dc0010c4e13ac2ae8403113600ec06e819f080602a428381a9078a43da0d4c1a9070638aa0cfceb310f5037620181a701f213bc14f8cac807713bc01d82c305820a7c20181a7195a31d4144822902f243da01dc0dd01be189c264840309de067c1ba834303760a7c01d903d0c4e06ac0e6848883573104054403b89de100c313819f06ea06ec14f84c901be03741a183d30906190c749856b03560d7c6568d071a422c1c0fc822703aa00ec57d435f81be369a0ddc0dd099211ea0cfc627080613bc0cf81bb01f215740d341bb87a60dec1af80df053e258c0dd90cf1301067e06e80df0c4e13241b9819f0c863a2c2c68e030069067e264862701be03741b98343080613bc23d819e868717bc1a1419f853e120c201863b006610c40fa80df07a613246d38e93160e351c6838cad1a4200f411381f9033d18ee1b983d3219e037c264858d106911ee07c8f1b08f5189e21681208c2b000c21f4523800213342c741f3915a07ca1e1c39307ae0f0c1ad871f0a4619dc33e86050c3a41f41b6460f89864042027c04f1e2638447818f98820703d400d8da681ff2a4435d810301fe042454c41038d76040c540420184960802304cb1717fd180e0018662860f0c3418384148beb42f45ff45d5861a22ca2e8c2b10a360ef22e5c35d09923a946d5459f91c605e43b5456d835a1c1c5dd4557898623f2295c873088a279208ec4c1023913d628285091121132e7768dd30b35126605580f2836f098c0db89ae881f0d6c20744978a0a41e224ac4e90df90d0e131834283d707ac01244899ff60a2a0f8c1f10de911fe1948d5688f7172c218c033202d10b627783cb04b6064408543cb88060ce60d380f88217042c1e5810b117a134c045819b067213ca1e5c44910310ce632a86250859042e000810b079a11a4045819b087d042e00087bf09a611a4045819b021605ce783858e811705cc04580211da210c40018907125a0ce20b9c08b0042109a045c08b08f63c1c31388ee811710c40b9826308f6000c07c802108c2118c44d89a7130e1fc41e582bb099a388c7ba8655049216047c282230222022a0b9c47b02e6233478388ef0a123cea0b9c47b086203e42318173079726e427489a70ae20e641e541738862000c23d80f90f8a2374466876502e6175223dcf0708d210c41cac003072910c607c8120835312fc0d48499092e30e2213c7cd11e10bae284840c832b06541754363879e0d8a134c3cf04d1099e133852a864f235c27d4089810a0222178c4d708fd0b8616b87bc855b0ab44d7426589ae1252129c2650e9d03261e780c91dc1075e3398290833b006426540f98dd600040ce82c101f20f44867853a833b1bac1788021084e075c386889b04a606744988489125e20820cec89b0e1a3c1c7f6819d125e220a129c70d13a5075e1788021084e075c783843105c220541938812833b067421f41d7913602a428381d7103a11ec3d141d789de02a433884d104a60d1c43f887b03ae21f2218c4d1084e02a425f84f3068e195443d90fd0f75109e0108ed111360e52129c6b5057204ac7ec894f0536094a1c1c3910ba10bc6375802105e20e0c21384310006209c47c87fd121e0f1421fc10b087e163a216cf8b0151109e178838309ea11ac0018e230caa141425f8427000610b227ac0031c46195c28284bf10f611a4796887e885b388c32a86251dba02a21c1c021122e0bc401088810706000c478842d120d0bc60008021097e0bc417084f485e300842ab82f11112) (ReplayFast.packedGroup 6 0x1963b880bf00ca1db205fc0a907ea118c3b88627022a1d8c7b086550c7a036c3b980bf08ee034206dc0a907ea118c00084cf1b3e066c09d80db0eca022c180855d0ecd04563b884cf01520fd423186270002367c7b0819b0caa18f408a87731ef611d422c81dd1ee21d844f6814b0eb904563b88f610caa18f405483f508c600042678d9f033602fc23b82cd08b102fe3b884cd022a1d7205cc0b90eda1dac05484770a0a11a426085410ed102e628f87510ed611a426080b908921dc42718e5309f60e4445980be81731dac08d84690ec601943b884e30172184a08dc51f08d2046c2718e5309f60e443b388b30ed226441a48ed282371dc407c84cd0336046a11fc3a71ecd08e6179892b06f908c6118834f06ae35ba118cd6b06a235da114c27f01e908968638416843b31f416c8d5e84231f8c84f420b815211dc49141f3879a11b432741359a82313c63a8d071a4204d45bd41e5873a1b3a0f1c1891de105ee728881282cb208c48b415d9df60ada0adc35f1459055e26188be829f036445f41458336185209dc0a90002202a099c4f70f261972092c1b10021045605483470ea102e627284fb1b920e4405c410987f2105418f866881b7000427986550c7a02a4405812109d2141c3ae867b1e6e0fd42318457067a1d92032c121000202a42778763053e019482b8cad0ed608a423183f508e237843b98e230caa197c31e85db01a211d406d8761069638d206dc12109de0a7c4ca40d1809e11643b081dd1c410196054819b00ca1dac23183f503ae37843b9406589de0a7c09084eb0ec637843b980d108ea013c032876081a33e741fc84eb063a10da05cc76905ae22cc05c83a90ee23cec14f8a4881733dfc45980b9017f1da424b8772817313143b48f7f116602e449686de817302e43b0868d023e0af47cc8d81024a0f44815908703c6053c01782b50422122205cc7691efe1d9c45985090cca18d46c88655017215643b98f67017e1b7a05ccf69017102fe0bc8f7f0ece047c1c888b30a1219b4287860b0b5e2fd417f83d10eca0c043b585f30eba02a43a8824b10de1c7205cc7710172362c001875e817338ac3b8407780ee1394284837709fa37244598293072202e405f840f11f502fe4598509017e034446f8ee30ac5034628481790cda10a43b340bf9166142436f88b3017e237c475856307ae377205fc50905ee19b4164860b0ac6241205cc509120e238c2cf82e10dbe245a03bc469084d01ce864895c80df12dc208838080bf12c4309405b80020a1a027c2c90c05010e2718042808b00041b040439b9211bc82b8f9d07f20c4418f88670879008e48d86bf132e3502008cc5b0022057408a8cd9009e2f0403b802319aa010c022805b065a0c8c5718cd7016a01bc2a3819e80b7336c08a8cd90102008c66a8011069e0574022810915c60c941bc40458c7633242468ce10472334a011c045188e021402d816b00e6045466c8011009e2f0403b8059007202d4037854300460894056405b8022300c1c681f2808b013c5e0844100e5004608a8cd900220d3466b8045063a3352022ccdd00b6045466c801106a2338466d804f178201145718039050615242c885450bc2150c2d0809f06d20bbc181834106662db42208083188e05b441b80ad05a633141638cc902623be47088c88808b045466c8011069a05ea008c01119c2334c0ad805b19b6337408a8cd90102013c5e0804515c600e405a828302ae152411582310b22332441b813b02da2db4623820b0266036c74a8cd4808b00446708cd300b6336c66e811519b2013c5e080b900be01141158231199220dc068816d1912311c05f81330656337c66a840905de14d418285e50ad102e605c8278808b33740088ce119a6056c08a8cd90102013c5e085610bba16d42c5813b16da020c0228145026204cc04a8c4703ee05b4056823f04a233220a2c15b022a336404085dd0b1601dc0a2413b82b6013c5e08077027605160a2827882af01640ab401199a608e40ad805b19b6045466c8081009e2f040088ae300b200e405a81579bd20a0a008c15719a608e40ad805b19b6045466c808102122b8c008805f80be05ea008c11519b2020402d8cdb19a6056c11c810915c6004405880b916da332466f81650bbe179c35b817b864a335a0b2c11519b20bbc0278bc1060a102410a8c888023045466c808102b608e40848ae305de013c5e08369008601dc2f5855b1d46159c2f185950b160c0c1a08b6d008a08747dc813103ee05142b28cc900223c340f28cc48213016405a8de90211056633781650b61016e66e8329022a33641918cd7069a017c040804f178201dc66a832d15c6337c05a8df7000a150c2b585dd044a02b40b6816f188e300c099805a822b316c08a832302f504567ed903d19aa05645b680970262316c0278bc119b60bb462380bf00ee15942b3811485db0ed41768cdc86f30e1466b415985da33740ac83b5188d056662d804f178204ec08a856702b10bb666d83852082335a0bdc17b065a2b8a0bdccd7009e2f0417685430a92179c2c8817b026204ec5b68fdb012d05ee03b832919aa337c35b8ce1091a15ac0bd42ed816a013c5e0803900ee01ba0acc04f178204cc05f807719b605642b28ae302af0cac66a4115809e2f0405f815702290b1e03b823f02f733240a28cd282b3))) (q (ReplayFast.packedGroup 6 0x105a0b8c1a718a205c471c42bd857a0492166cfc31c710b1e1cd8064857b3f1417142b581b20192024ce5f00920cfa082c10500c90a96282846905ee14841f64283955a30241908423184509ce12b8485092109961cd8c5884a702a40008f8a83670f2431a4145903603643d1413b83660192084c1450115036e26884f11c0a197202bc0db00ae0e9c3b788b3102e0194413881902f202a428384650dbd015e09d90f302763e7417f839111662e743028bf50d623e7482b805707f2138c23784c5063e04241138253114504ee06d8391027613941d388b30652135c1eb851f08de106c20a84b907fa2184132847b07ce11d430d8291092218440758f8304120e3c4cd835b0a9d04ee1d3846f01b60e444598b9d0c0a04ec1398bf505fe017e02f841484e720bc165884082770e4413240db864e22cc1c880db104e1aa4270813a81b70c9c67883d71026036c40d835b18b1097e0bc82e084530334114423f818e039a113c40114e90806268849a83af3cac459411f8a0a1502020c4c9008103460018e22811f27544a9407780861bac027405b88e21722027c0a90a0e010c238804f1212016c4838463011e39f447d80650b9201da047c04f1212378448780a900b6241c23183f5121a000471181d70caa066c31288ef06aa022c01d88fa80b7141c4778465009e2424021847121e223ec7ce85d505fe378448786d306b61804486404f80861bbc20e804f00b6000c486881d088a241c23883270efe437447d806510c2023c048890e811f02a428288ef08ca1cd403bc3170f91016e027805b00ee243202dd073011e0f54027805b00ee243402186ef103a1114483877f0c2600c4259812d07dd023e027805b00ee243402182bb11c2230448782cb09ba3f9433b86790c0a16ec317881d088a06c46d9890704e612942388e79064e184c1e088fb096235d417f8bf501520e2423b842a80ef111c40e405b921e230447088d100b6409433c85bb0631016e3d5890e809f01dc4868121009e0b74054404f808601dc02d890d213a195431e890f11c202a41fb847708b2013c0ee8e2111a101de02d88e100ee23440218471121e13540548477212a172408f4077808611c426282bb1fb20e2c4708065023e01da02dc05b20e6016c021841d0dde023c86e85f501231fbc3bf82670159023e05483f711de016c2708907011e22cc47d8355060218ac30590391b91023e11f805a80ef23ec07182cf176d016e48684bf099e016c45984f30caa23bc054850708ca18d202dc0430aba1f2448684bf103a1e4432a88ef21fa02a2021c0a900b624340488909011e234403b80d10982010c4834077903a21fc0f0805b121a138c27e84670526238403b890720ae37840cd8201121d01de02d890d080639f403b88ee81a30244484805b121a034473e88fa81a3023c46888f5118202a4048890910fe078402d890d09c6141c1ad84df0086241c1fa86450b8218fc1528287121d023e0488909011e241c7ce82ff00b6243423783f9044a1bbc82b8e530722138c43f80a908ce141c2628c510aa6378c4b0837106b222cc2b988fa811f22b40488909015221fc477805b121a394c1c8808f1cfa23ec03282cf0689024640e80a90122241c87b80d1088a40dc16388d08123016c48684db01520fdc43f84670a0e0c9c45988fb11de130c307835b0c6a089c3208da30cee243c700825f08ee0dbc19881b907aa078446888ad136e024428d8ec2844f016c48684e1044e22b4048c87f11de1f24048805b121a13ec03288fb01c60b3c04d8006844f016c4868f6707222ffc24284751e92138405483f7083a21fc2338507098a23440f084590c7e190430384db09f623ec1ad8bf50af612a417f8ddf04be23d44cf8c51094d034643f81e108060fdc02d890d103a43dc2228fc70976188c23a84770c5a243c1418f7b1181016e43f80a908ce141c000805b044e2424267817280b721fc166822712120af402d83c101a2089c48484cf10fe02a400088ad07ee13cc468865503c218f422c8475126a3dec090405b844e2424267805b0151034615a82ed01a2431448340d181a210b2176c87f059a243c11389090dde048400185f911660b4c15ec2bd120d0b4e2378306859b11b447742279bc2089c40e887f120e243c266845a844f37841138f9c858f22b4783422790fe17540548467044e243a15ac87f0152119c48785051e0e148a068c4ef11de243400186ef015203447bd870d08ea242415a82ff060223ec0d7808b033612ec0ee8f710b9d06be0d789f481a323bc05483f508d22434068890e857b43dc70e42b5856a11a447742b59d3e2432144cfd508090a1e79b89ec850741fc835427f89ca13ea13cce5308de0422128c77d02163dba0a5c3f508a902fe23a847a8173047432a4065817202fc3b5806502961dc205fc0bf04a202e46f0876d0ee2133c3b48765078a16cc0544251817e1dc405c8de10eda111c3a840bf864e09e205cc2510ee602e43b880650ed643cc4c890590eda000405f40b98eca0c9c05c42798296094606d877282971384346813b97fe046e4d5811587b614ba06dc8b30ece1da41c1835b01b61dac08a908d06d50456180876481b711bc5ce860517ea0bfc7a9876d015211dc23d40bf8f563792032c4ef00ca13bc31380bf0eda02a41fa84630e1a1dcc068c28903ad) (q (ReplayFast.packedGroup 6 0x16c3888de10f221bda0a1c05b027a0004711413d8db6195409e8143089a1bc42d5807b00fe1b0c2358fcb0409050e37886e70bf61b84040807b08d23b6a0a0c62504a504f609e81410286064402d8001004201e403e807b0efe38440968b548323016c12d84ef0321050e02d846f0fee050c0f180208287016c000808100fe34520a0c05b00423dc41048c04827b1b54263813c827f0fdc22f413d80b61bb42848657097e018c34a86eb0d8607cc370406180b6000484e405b80c21b6c02d86c30d4e050403e807b00fe092c0a1813d0406143409f85870bb238da0a1c5fd028104f62d685d71c6d02f67c983ad1eb9016e02d869500ee02f409e87030e123aa42c486211fee0f5416390ea827b04f4030814300fa01fc36a82a90db5050e2e1858700b6018436d81eb00ed050602d8694827b02f415d870300b604f43508727079a43fc1e7873302861cb209ec07700b606dc15d85050e06020403f81cd02821a6c1eb90ff0fd604f437b8393173a1814251856305fe3e7434f4141810201fc75485850b1219040a041cd80b606dc23084651fb21a6c39181439d520e4c0e640bd80c21b6a02dc70300c2016c45686db017a016c03e807f0daa1c2415482c90b7e174c16d90c10286092c36481790d11050e3598dd50d09050622e84930a1d02f60a080bd00b6050c7f086c4828713842214141817a0ed47fb40bd80b6138403e808100fe02f42218c48817b016c05e84c50282050c376851c817b1384040807b00fe110c5b8406180c21c0c05e8064827b0f441e7869c817b131405e836711661bb403180770d2a01f403d817501b204f42c186071dd902f605e82b90dce1bb47ec4173828a019205ec0bd00ee1b543848cf102e506de1e383c50d3505ce03e807b0d2a1b440328f070c9605d42e18587027d04262328728817b0b0426286ed1f31018603b8703098a1bb40318695078e01f403d807f00ca05d409f857f0b7a018436a82ab04c233c43684061898a1bb4031869509c20ae40db852f1fb21b441ea8dc70dcd00ee0848061049e1f4c08480bd00c205cc119803b136a0f142b8865514fa27cc4be403b807602f2119c173017a0424030803b13ad05ce084806103ee05cc7b0865514fa22b446d4173821201841194109821203e40fb8403034d0426084800302e61334282846b04f504260b9885f02e6042446588bb08d612fc2828665054e02f20b9c10908d605cc83d828307322342141c4bf0a0a11ac31a86770ba641ec8608a6f035f0f8c03b4173821205cc00181af00ee0f141f2857d0ef106be46883c507ca24920b9c4cd09e6194c6c8846b0a0a163c0848077078a2334085c3e107be29ba084c4cd0a0a11ac084810b000605ca084c1f7115902f603081090fc201dc48285710caa181405e88f8821322cc23584ef049a41ea030c00100ee11ac82c84f70caa197c31285bf0c7a176c084828311660f140d7803b13e623344798eef122622f40328db91ef611d403041af835e217a141d05908d60a32084c46b02163c1c08440618152018412941af885a000c7bd8475049e02a4283905909ee195431e8f2113da07747b8867b0f821b5c0d788b2849f093c0cd81310115093e098810b000611ac21f83c700ed07ae754869483971fcc4c48177135105ee1f4806482a7022c14f80ff002231ac62b8ac318de2d7c0e5834110a9040e3be8bac81ff10841ff40ed83d622b2064c0e3000a3ccc5e94055830e227a026ce53049e03b407f8e5f059e1a0c064806500aa13fc081804d1c6605ec14185170a320b74222815308f90b7614185190a2e03fc12784ff0192019402a8e5f059e1a0c0818e3302f6054c7b7428389fe03fc12780ed0192019402a8e5f059e1a0c0818e3302f601342628283088a018c7b7428389fe03fc064806500aa397c12782cf0d06040c719817b098a018c23e424f81fe11bc14140ed80ca015427f80ff0206093c0768c2e850739d4772424f81fe0b3c032805501fe397c02684ff0d06394465f41719ae2339c0e98b1481ff019427f824f08de3b946e4828301fe1bac0b84283909603d2127c0c9050639dc85384ff049d0a0e27f828301920cbc81582dc850703d4018832e8193032436c80c907a60b042628e86849f03d416e40c981920f3c7e4823906c60dea11cc3b3047107c60718cf708fa2a4c5f18bc8833303b429e88d28233420411484bc81bf038c04bce5f01890136032805501be013404b80df00ca0bbc0768bf302ea01da06fc04d0f45025e27f80f5012e0dfa026c065009a01561cd8076809b01342e3804d1ca60b0403284ff1026208407684a11b9212c402a8c2f01be30245c884232056198461140df985e2fcc06b8e49020e397c141878b02a5015627f8118809b066402680df1dc101360cc82f300ca13fc08c8e531b9212c40f880530f32013402a41f181fe397c127419985e613fc08c806506060664853804b01fd066627f8e5309420b04746855d034e372425a84b103e222b4171819886070bcc27f811906063f24634430380ca03946d380fe85e7394c1608e8d005e006c01889811cee369c197411981ea1bac08c42ef89fe204a08cc01b02310bb64d58bfe85c7433436c417b834e2e445dc80ed02f50b7607f8064859f01240d3409781ea006c04b414f8ebe053c3df4055a0560cbc02a90a7108e) (ReplayFast.packedGroup 6 0x10e4044831f1f1209c204fc7e1120a2fd417f8f52813b069c04540498092056204ac0490d15002e1fc8d7506120254002831112ce13ac26383f90016089c82b8e751156104c12a80cf214a05ea005c095000a13ac26383f9063e415c73a83090622259c455809f00160a2a04ac3f92106077c6a6809d083a39d45838f9d061a0ca423f903d0a02354c61985f10a9a0254041872f16f60e5c387409583be353420e8f9d207a354c61985ed0ade0c4418483f91cea2c1c11384c709d6257c04a8834813f033c8528104813b0fe482c8d57065235d204ac26f0176033c06990a5183a313c5e9815f01fa03ba03fc19b0282195402a407d857602f46e840738572154c1574069a1ba11bc0cb8e6504ae124201cc51b05cd00ce07c86eb034d007e00f81fd03fe28e200fca2903f628aa004c0730072007c246800906a60f541a78069064601f40198285209203d2019c35307aa0d3c034832303ee01f40198fe100fe02541408f77023102561ea8353069e01a4191807d03ee00cc7f0807f012a10f408c85931eba42e4079409586a60f541a78f7700d101fe4ff8a3b03f628fa019c24303de00cc19d407d83ee347403e8eb11fc2168c653407d9a3a07dc681840703f20a3c653406980d20c8c6a440698646349c034801b0176033406780cb0186314c5ec807d050a03dc0558c791cfe1d1c672407d94b607dc25e8dc11a1a07ec5bf8e95012a35940988d5d1afe35b42bc85471d3901a61918d2700d23e0c07a8c5318f20a046728e7f17b238e465a81ff16fe3a0c1dd406da10e038a034c32303ee357452d8f83045203d46298c7904de0a041428ce5039e39fc2cc8bd91a1a0dcc825400980d20d3c1a9810302123544697807d00fe2f746b08c7f069e027404f80a11c1a041c036800918aa150c2a481310b8a164474c817d05420f64168407f83ee01fc7448b8480ff07dc0ff81fb19763ac4689407d80fe2c72038c071039e076c67940718a6634c200fc35307aa0d3c0389041007201f40fb83d506ae0d4c1a780711fc22e0c68881fb03fa34b41ab83531972123c19d9021003d01f61ea8353069e01c40fb833b006600c424c81ee80e335ec191823080730d4c1ab803901a230c201cc34f007230a41ea813e80730d4c01c8071091a3052038c1f701fd00e631c809d014207dc20e843300fa00e41918c2f1812020403885431bf614e408b82431825045e29c81b51e9e304a040c1d303b61234600407d83ee0c8c5c88e891692123460b81fb03fe304c7588bfc80e7020403e813d06a60d5c0a18d7305ae07dc18e811701863a245c48167198207fc0fe8d3300e634620b3cee91c71045e0a1835717c2045c642414385ae0d4c1ab809d03ee0c8c1948d4f18fa359c01e80710a8637ec10e8d2d028640b46758e2904de39bc0398d108287045c5ed413d81020d5c618835306ae03461918c2681030d3c1a983d5091a02040688c292082308a068c0d1027a04fe1918576827b07dc19180ff81fe30447588fe117f607fc5a340ff83ee07ec0fc8b47051e2fea040c48d069e0d4c040813d01fe0c8c68e40ff864603fc636413d9a9641046a84081891a0d3c04081091a5e31fc16c8d60822f041c032410986a60d3c820810383ee35a46948103170207fc0fd8cb71d62343a081c1f71fc10206246807d069e0d4c04083231eee349c6ae82d918f1020608b832305ae0d4c633813d06a631dc0fb83d51f06020461f826f0502042462e8c6303f6040c5b181310135045e16b8117064604f6040828121c503fe16c80ff1ab9045e191834f06a6045c69382d91ab9045e16b835301fe3e0c08b8081810213e414e411786a6312c69183d504de0a04666810919fa17f408141099eba157a081c09f054639bc08b859681ff0b640fb80ff1fc22df207fc1f703fe07ec6588eb11a11020670d811880ff0a04363407d85ae0d4c0fb824b00fa01fc2468081182e03461918c148103020468f8ca11a62074c1d88cce81030c8c68e8c9d18ce3ac467e8f830452312c15b8d23054601940bc88d080ff0d4c1ab807f1a660c8c696407f86a60d5c84f90c900fe074c7358cf5064633aa03fcd83064635e203ec06906a60d5c0cd81d900fa34d484f90c91cd6059a03ec48d03b234c41918d2a80f71df4001825080f32bbc58c8425164901860d888c680bb038c07f810280b70b5407140498152012402d800100f23b7a024c05b00920b5c090805d00fa01fc030874301a219542df82a90e3216043998ea91f2a1a8202ec05b0002017403cc63f0cae427202ec05b00920b5c090806100f61bdc2758507097e01f4040807f00f21cdc39280d108ca195422e85bf07e20aa4389826300ba06cc395407980b6012416b812107f2415c0de807900b60004040807f1bf23ffc68a407988de0fe41128f9d20ae131c02d804905ae0484275800100f2020403f826305ea228c19d81891a2901ee040807f07ee404c084845c80c3378437b80610caa18f402d804905ae048405489d9010201fc09f405580064272024c6a70db6016c024826f09a610b407c8055000206da02ac05b0db603e409e81a7089a000439584f1073e1cc2024c1430db6016c07c8191000606dc0d3825b0862016c001807f009201ec02a8715081501ee040807b06762e1a0dbc08100f6131c23780631c223ffc5c34191827a)))) (q (q (ReplayFast.packedGroup 6 0x17c03180231229018e270882509ce246c1f98445125223da02fc4e1104a139c48d88f700e224541f984451251015e270824c80671bac038803280830f3c1ae8de3013d00fe02b8cf109ca372401f8071008211bc19483dd1f3a01a202bc03f00e209e42378041098e017c031809b064e038c0268c0b209a062c19483dd082a06a40b684b70ba201e40658065028a015c0c18b8a80f311bc02f804d065209e401f807100820f7485c832d035209040f181550646131c031809b064e038c605904d09de100c03283a300f2033c23e844b000e18cc30f80b10bce02040e9822f151a067c5474081978e30cc5e24079874601e40e98081020203f45d34069815642e406140578f6a1e843d787a70f721eb45b087a4808301a40268057011e01a46788279009a00fc038824106460c9c6288e39008239d4237904d0176096424381f100ee0f5c0dd408fa18a01a203cc23700f101a6020803f08de01a40c088a51ea6415c18881a480d3017c272803f08de062c02090c900d231447b9406980be13941208dc880bf11bc02f82950652140a020c04100cf0134858404188de0ca420a81a9096e010428d83b6808300fc237818b092201c41948f9d083610540c68861096242e462880f3052239ec27e403f88e6266401f808f098e01f40348f5909620fe425b86eb0082019c74c81d10c2500fe04784b1097212dc263851b007e0bec1db408f9fba1bac859404f80fa1bac25f812100aa195432b804f011e14dc7f6864e811f142411e404f8dd60484027800109de142c04784e920b203e2047c00b0dd6013c82c850d000202a423280db11f1002e005802300bb01047ae400b80fa1bac06980230dd60a7c00540238046068c375807d052e048402090dd08e6023c35f8d41000a26641b2805d03423ffc1df83b70252146c4ad80691eb10176185805c811f1bac0208f6301de008a033c3ef20420efa011c6eb00fa0a5c090804121ba415c64681c309620fec297831b0045010603e80c702de05b4052803f012211cc020904500ce0eac3bf805b01a9010603e90dd018e02ac0fa816f007e02441ea86eb08e62664047812120b201040e0829109623f7460f821f0242131c74383c10125023e04780c7014a2664375807d21ba02ac0fa803f0122034c86e8473098e0fe47ce82251146307c18e84eb043e06fc7d040c7811e0f72049c0550cba18741f3804e811f17dc03e8069007e11cc1ed808f0442256c10d408f87b611cc139808f010602b2047c08f007e374404886eb098e0eac25e84e909c203ba047c47300fa01a401f821f096202ba01fc07d08e6146c1618069007e323420d84b70962023c60f80af0431023e81e8a9a807f11cc1098491007e0fe485d8fff08e600fc1fc90dd10c2024425886eb096e0b0c28d807d077a3a6414880cd01dd00fe23982130922146c04884c71fba40f401f84bd0a522a6a01fc03f034643741b2403f88e6084c24886eb0586085c03e80690a36024486e81f7010a00a405380050cb212042948f2b197a070409a80e7096e3f7419580c702423c9c14b808f108605241d180570aaa024c1d2867f03561b5c01f8551058a1a62063c0a500523dca048c103019211cc25c8417098e03fc73a90dd08e609cc6f081c10dd60244839877f052e031c0bd40c98972040c239807d032a3f7420b90dd098e07dc0428029000a09b47958999047e0324799804b01fe09f45ca8ba317962f345ea83a3030903e607c80a88207196425c8fdd0dd6131c02580ff0206127c14a4103897212d427e8343027503fe25c84b50e8901f603e8fdd061211cc11282bb20a625940a381270efd01f625c8f8505764174096877e80c301842638ebf097212c47c283ad0a5d018603e847304e643740df8fdd00c212042e6406188e601f413990dd037e1bac839806080af015c03b40f99e0e38ac23288dd02661f12077cfc100c30a5c090806081a7246c49184d500ee1f4447488d904161cfa05ec0bd102d03461ed8f5c80c3004448d8061104900e62ae8038819f11f40718f2e819b3d2403886eb0529032e02b8830817b083c45d408f87223d9c14b80c1011e0042038c0bd00e213841948dc880e3033405e8de1063a022410080cb019e00e44598071018220940008a650b4d01c60688001123609340b8841f084633d4575848d00e102066038a9d083e020460740d1849a14fa047c91b011e06c424540bd88de106c20a84b11e5202f2065c46f0656105425884c70836105425b8e42811311bc3f78089019e062c06580ad04ce129a044c4c7019e0224156829f0929022601c824d0111030e12e84908113022448688a10072114c80588b30185022601c88b320b2134404440cf88de22946f08860819b00e41d440cb9bc211bc01580291e5221842f440c386ea382205ec11b0a5902861ed80ac81133fb42d3403988de028405e80b30922121487d84b9096e43c41938039098e314478a80891c860a7c14580f502f502f605080ae8177085474a841a814312c487d409f84d20cec628812e80730c3401c408980a636aa01cc46f0112123401c841b082a01bc1fe8648811316e46ba404187f20224237830b044a0102044c5f71166015432b84bf011211847f4864e8113000c02a88b314fe01dc32a8605013e3e741fc8225037a131c27580a914e211d47ff8fbb02c2) (q (ReplayFast.packedGroup 6 0x206000898880ff00044d4407b800223a203ac00111b101ce00088c680db0004432406380021b3202ec00113750156000896e809f0004491404580021f7a021c00110a901060008886807700043e8403980022092019c0010ff100960008fee80431f9c01281c28003000401d80390b8e00cc000803b007201047b880211d4a1bac723404180761bac01c802100820002019c03b0dd600e4000802100663ca41694033807200040108041008600e40008021061a00ec01984ef05721ea479589211d4a13b4135842e808700e4879800180761bac054804f0a0e010c4598001008a388c2fc86550b7e0834189822c808b00cc45b88b30089013e01d803908de00840f18072808700ec37580550caa22cc01984bf1fd216a201dc0390076010c02783ae808700e401d804300ba0b0c15f885080bb2ebc169889680870d9c2778001014500ee0908033007200ec02180550caa12fc7f48634808722cc0eb82d2807704847838394807300cc01c803b122d00e6054803b0072010c3fd80011c46195425f90fd1345010e02180011c46197430e80598b360192021c0390fda00e4000803b1da217e201cc03700720ce40904039915a0ce402a865500ee194c6c880330076278425f889b0c6a0f1479e88630216260a019c0770066017401c808080670174021905900c600cc000803b0aba0164471406981a202b202cc03b09d204cc3e5404380860164456806300aa195401d84bf11364244047405980c613a402e85cb0115010e04480628077189c03f803b011600de161803680770f2c02c806921a6189c02a86531b2201d40368043007501a603a80690a1201ec08e807680f701a431384e900ea18f443d8287015101a603a803b80b2100c01d806911a204744464043807612fc44487cf0086042c31a40758caa0154313406d80b2189c01d889500aa13d405c889280b322b4201809c809303647a58397021d00f6282900e806f11c401b4003800604da006c003001900de0018f988053000c1c5401f80061cea00ec4c10c51006e131828880133afc001c03d001239d4004832d0d0e000c004801b098e1454262851114620d7c72f82228007132402e8475003a0f540148003156a007c3c040038d461314001829a80531a5c351801f0136283426384c9006e007c04d85130a2a14442ab401d803a007e26480090a26145404b401d8012026c1968325003a007c5338a63070a297a00fc4c9098e131403d401d8a26131c28a84c509921444506855700da11240604009803e12bc004801d09560f740b782910091007e0049071095616dc296401d8992006c2558515098a1444014805900ba378419a8d87003a061c10d8099003e221a02cc0290093002400d84af0a2a1314264806b05ce012434383a9149d012626384c50d7e189c36e4029803614442488009095e09140148087031e16943c240298012091423a83d50036131c2578515098a144401482af0436012400280030b4a0d7c1738a19142e28ac5148a2f05b222d2024ca33098e1314264835f00ba2ad40b24009898a13241d486870012024c02c801b14c229045278a5d06a6298c0ed8049144500f600d85110921002600d831d01261314264800914b228f401e8a548013024c0048075012a298c1c38a14812b024c00480750036025450983871481025604984ad0a26076c74e854b0c6e113c31c83b680eb132400d84c514862984533803d83b60302004c01b063a024c0048a4314ae299c52881db1d3a152c2da866f144900260498075095614bc50f8093003601d40758169013e00f40528a4114c602dc0ed822b15f6002404a40a5944e024c00d8a1b007a05a405b81db04563a7404a854b0c6e113c26384c5099207240f383d908f2114204fc31d144101d618e801b016a027c52c8a3d14aa076c0868075149a2d342a5409f803606bc5208a6303b63a742a58b4d149d026e26480e2812713142648687075227ba014c01b098e145428881870051007e00d801f13f627dc0fc89f8806f0a643c740299516069a00dc01b014e029404180290032021c01580850992318484f8f3104de05446d380f301ca282c50289e91402001c01b8a0280db1e3c24e401b80da006c0008a4a8037024c03684c50536000c513809b098a294c14d826f0a26131c28a8511050203cc6fa8a3700363f0c2ab82351b4e28cc4f880b50905024e03684c50a2612b454480930536000c513809b02d605bc1dc409b942a026c03240938a2a0b92036c0b1098a019428984c70a2a132435681a701260d7c03689eb1cbe037c062877d141101b650c84c50536144c28a84c9020e027c504816b01e201b2058c4c5098e02c4356835e81631ab426381a7129e1a4204fc4c70992041c0808a01059a284204dc5130a2a144408080fb13e238cc2ab4093898e13140d3815a81230364265407988c641d202ec0a900ba018c02a865511660b7a02ec05d00f20206031804f011101e603180550caa017445984bf0102017402b809100ee0e7c03c40918066000402b88fb11be41640994081900a141c3f6863480f300cc00080770f9604cc471405d80c6020402e8078811f19ac31a408181a201e4161830f0fde02b203cc4bf1166015432a88ad01122a14034c84d007619aa02bc05709d2018e019812080bf0fcc1fb89de80af015c27084e91206) (ReplayFast.packedGroup 6 0x5a01fc0e302e6013c5d6401b8f02053c165803f056a010a00bc0171a7d001600d800480b3006c1d04057803602f202ac01b01b90006304800080a7006c37240518036058a009c01b0025013e00d8112809b000400d861280973724000404989ca0002023c4e3000101161d380008087006c46f40418036237201fc01b0f8500f600d88e48077006c40b40398036238a01ac01b117500ce00d88ca803f000401f801f128d003600687c6805b000c413402b81d20002014c5030001009e00d88ea804b000413f8001074e140c011c01b0529007e234893a801b23ec00d88df0fd205dc00f800100ca000c01f800d120a23f4476811d1739007e0718505003e281a00dc001003601dc032802311da000c47c80910f8a0b040138f47004a23cc27288bd057a2062013c0010046019403b801b11da000c47c83d706b622cc14982651179009627e8000804700040328077004a000c01f8cf1122e008c4618027115a0662012c001015211940328077003622cc026839109820094001890507ae009c01e8cf10f8e22fc456868f119d009e0008077003622cc0268391017e43e2012c0a9000201341c8830106b61194283801b116615ca011c00100ca01dc00d88fd0f9605d40248cf11185007e0018780803700041d3804c80333d1c00040158f2a0f5c3ce400f960632940ea8d1a801b0e6c1cb88fa8017019c00040099ca60002003c03f0003001c00683cf06ba32f400090fb01660ff41fd806f1bda006421a4007801a0f3c1ae8cbd05a60006012800b0012001c0018001098202da005c00f0002130428280950c6a1864007803b00b201da003c07b00060034003801b00160ae400a86fb079e0d7454d4015a082009c09c806a8017006c0158015012a40c4005802d0065006e01586eb014a0054003800b005213ac00f8249003602a404f80952062022c1038d9b03c2011200dc2b90035007e00686eb000e00ac0d382e900460d7401c82e7011a0cdc13e801e8067017403f808f05e20152016c04f00ee01d405d8072802b022c375802b014a000405483f5001240c40058029009e01dc04d83c51dae3f3c00a8341110900ae00390f3001900a63758040800f1bac003800d005200ac7948c5100a60b4c070402b800e02cc0064029800e003418689210019001e00180990dd6027405480b1000240c40148007011500a605884450146010c23b811f00d9008e006804b1c66248200cc035025a24e200bc0ab07b9003603b8003009e22cc805800d049a125a00ac0a90132052a004c0091159003e001804e8013000c00480750066003c818804f0a0a1bac00686350cee01ec164852700ed003e004800f2016003437580b8801f1bac03b8075009e024c03d82d3007605dc170400d81521194045400b8dd6025a004c6eb0012000c04a807d000202a400581dd02fe40c401d807b009e022c03b81770549002e00186eb2062141c0008463012a19b42c386350cee00ec03d804f08e20aec15982af0222098c03982cb1fca0f5401386fb002a01dc0cd901b0e35002631882bb01da02a403e800107ea118c001804f06620cec01382fd05f20f541da87eb1f0a0acc7c380b1096a1a4c03985ff09b21062003c00107e6029420683c500ed001646f887d003a206a001c005000e000c006846f08e2001c00187ef1bc200ac00c81ad012633c47d8819c800b001c0018005007e02244cc800a800b001c00184e9000a005c0578083010e3c6c10c4005802e00140418007000613a422181a70012008c292800f005a018a011c48d0421005e0038003001b1fbc0344009800e000c6f088611eba001c001802b0fde0282003cde1000e002427487ef04c63d7435e83b3001900260038de10012424c0e24009800e37846c384b5001214641574009800e378482640078052005c15d80070046002424680af0a6212d4580400980120aec23883c100fa37842488f5908ea07740288ff7008d014623a8de10a5213ec023c0b1015240c402f80250371008e00380570229005e00380ab0cb6146c0958720800f001c0538485212612cc258805713e602a41e78023001243ec0c9805b066e091c02887a903da011c00b405b890a14c45ff87ef047605740d380a5052e0ed46494051a12612c402b90fb13e60f3c00484b300a2121429884b517fe0cdc12382b10f5207b41da856d047224040a94007800e02b2011c94f1809001e0118007012600b6270832d1b91008e03082bb061d001e04380850d56097400c802b0a4a06b401f80928007008c27084fb00e2000c39a80070a7641cc01140078032039465940038046138427d8003007e016c0408019005a020c0028f33062a2f7c371800706822f5a040c02305da01c6534802280071384001833a8047022c040802300e102066f080b1000240c42348081014a1bac019803900e601d403d850904e9020600084691bc202c41f98077007201d41e2844505d500ce459855d01290056000900b116602040a688fb11be00540194081816a0bdc04040bb878a0bc205cc07b016f013c03b80750116135c1e283d716450006000891480bf000402f400b8002002a05ac001039502c6000891a814b00041af40a3800214aa04fc00110b5027600087d88137000475540998002279a04bc001114102560008f3e81270004382408f8002250a045c00111ed))) (q (q (ReplayFast.packedGroup 4 0xfcc222892911f1003e00184c1001600247f480a90722118c007807700ca05e40088013004a000c4828317006e1f4a009c025001202a4231807711660e4426084968023009403b88b320662222007c02500063fa400588b300ee0074032400b8006001c01c8027001600940218391116601dc5ce86050ac60102000c049004600ac014800101ea38a460580450032000c0078011002a048c23e805517590046007800101ea302c00c80031a7e31cc028805903d222b2007c00101ea00bc00c80f70156071c018831b0006121c0f240018032005c03b800f006a019401d803d0002049434780210065003e008807700520114459800f102600a41c8806502f20fac30b8d911fca00b2007c01100ee00a402288b30026006c00788fe803700a4022839102ae014c3bd8505003e41d2007c03f00ee006c0074013807e004403b8029008a22cc032860d0c3218141b680d707d1004603b83d7005a003e007800180ae009c0008010801f00fc00b804f001e000c48e812504ee008446d400f80061e740928fc51f820084009800e80a7000c4a6404f8006232200dc1b10596006c008403f865a00a200bc029008a001c00b401b9f8a3f0400740178032038c01f8017175a0164029844517a5005e01f847d029e01dc0d88011000207143c0801b07ae) (ReplayFast.packedGroup 2 0xc026891700ca024412f87cb1f2a234a006c077004a000400388fd0006245c3d5800587860192000c02500221414000800f001601944598077000a007444187ab07850006032800100960e44012800b00ee05e44598701006e00940068563004a00347a587c480230094000804b0722003c0018905123a)) (q (ReplayFast.packedGroup 1 0x940008003104e206c00280768013009400580010006209c2828009116601dc054839100ca0f5c03c4001804a002c000800d000e23f4488804700ee) (ReplayFast.packedGroup 0 0x7004a0ddc000881f0006209c00488210f56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23191 : (runProg 6 (evenMask 217) (s23191,get4 s23191 0) p23191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h43 h64 h76 h80 h84 h90 h95 h100 h102 h104 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u100 Z2062 100) 104) 120)
  have u112 := (R u120 (R u104 (R u100 Z2073 100) 104) 120)
  have u72 := (R u120 (R u104 (R u100 Z2075 100) 104) 120)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5041 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1098 u30 30),Z6102,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2548 121),Z7216,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5202 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,(R Z6733 u80 80),Z1375,Z1375⟩,⟨(R u120 Z2856 120),(R Z7483 u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z3976 u76 76)⟩,⟨⟨Z551,(R (R (R Z5378 u26 26) u90 90) u117 117),Z551,Z551⟩,⟨Z1729,(R Z6837 u116 116),Z1729,Z1729⟩,⟨(R Z3121 u116 116),(R (R Z7643 u28 28) u95 95),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R u1 Z814 1),Z5586,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2187,Z7018,Z2187,Z2187⟩,⟨Z3452,(R Z7849 u116 116),Z3452,Z3452⟩,(R Z4821 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,(R Z6318 u80 80),Z1127,Z1127⟩,⟨Z2620,Z7272,Z2620,Z2620⟩,Z3764⟩,⟨⟨(R u7 Z316 7),(R Z5266 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1447,Z6753,Z1447,Z1447⟩,⟨(R u57 Z2943 57),Z7518,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4107 u117 117)⟩,⟨⟨Z631,(R (R (R Z5414 u26 26) u90 90) u117 117),Z631,Z631⟩,⟨(R u100 Z1848 100),Z6878,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z3231,(R (R Z7695 u28 28) u116 116),Z3231,Z3231⟩,Z4452⟩,⟨⟨Z897,(R Z5716 u102 102),Z897,Z897⟩,⟨Z2255,Z7064,Z2255,Z2255⟩,Z3517,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5117 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1167 71),Z6518,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2665,(R Z7303 u80 80),Z2665,Z2665⟩,Z3806⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5320 u26 26) u90 90) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1542 126),(R Z6782 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7563,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4190 u26 26) u90 90)⟩,⟨⟨Z686,(R Z5459 u102 102),Z686,Z686⟩,⟨Z1931,Z6898,Z1931,Z1931⟩,⟨Z3341,(R (R (R Z7739 u28 28) u95 95) u116 116),Z3341,Z3341⟩,(R Z4716 u117 117)⟩,⟨⟨(R Z966 u84 84),(R Z5772 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2348,(R Z7097 u28 28),Z2348,Z2348⟩,Z3593,(R (R Z4938 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5172 u84 84) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1248 57),Z6690,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2772,(R (R Z7421 u80 80) u116 116),Z2772,Z2772⟩,Z3866⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5345 u26 26) u90 90) u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1643,Z6807,Z1643,Z1643⟩,⟨(R u121 Z3045 121),(R Z7596 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4271 u26 26) u90 90) u102 102)⟩,⟨⟨(R u7 Z719 7),Z5515,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z2119 121),(R (R Z6937 u80 80) u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,(R Z7783 u95 95),Z3388,Z3388⟩,(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨Z1032,(R Z5859 u117 117),Z1032,Z1032⟩,⟨Z2458,Z7169,Z2458,Z2458⟩,Z3633,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5050,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,Z6114,Z1103,Z1103⟩,⟨Z2576,Z7223,Z2576,Z2576⟩,Z3712⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5207 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1388 u95 95),(R Z6738 u28 28),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z7491 u28 28),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,(R Z3983 u76 76)⟩,⟨⟨Z559,(R (R (R Z5398 u26 26) u90 90) u112 112),Z559,Z559⟩,⟨(R u100 Z1741 100),(R Z6849 u95 95),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7653 u95 95),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4311 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5606 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u43 Z2198 43),Z7033,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3458,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5088 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1135 7),Z6354,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2638,Z7279,Z2638,Z2638⟩,Z3780⟩,⟨⟨(R u71 Z327 71),(R Z5292 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1471 u30 30),Z6757,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2948 57),(R Z7525 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R u109 Z638 109),(R Z5424 u112 112),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6885,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z3254,Z7714,Z3254,Z3254⟩,(R Z4551 u102 102)⟩,⟨⟨(R Z913 u84 84),(R (R Z5736 u102 102) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7070 u80 80),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3525,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5126 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,(R Z6555 u28 28),Z1182,Z1182⟩,⟨Z2681,Z7337,Z2681,Z2681⟩,Z3830⟩,⟨⟨(R u65 Z422 65),(R (R Z5326 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,(R Z6789 u80 80),Z1557,Z1557⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4227 u112 112)⟩,⟨⟨(R Z699 u80 80),Z5468,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1949,Z6913,Z1949,Z1949⟩,⟨Z3355,(R Z7748 u28 28),Z3355,Z3355⟩,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨Z971,(R Z5779 u117 117),Z971,Z971⟩,⟨(R u62 Z2365 62),Z7104,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3609,(R (R (R Z4945 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5179 u84 84) u117 117),Z141,Z141⟩,⟨(R u121 Z1279 121),Z6713,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2789 62),(R (R Z7442 u80 80) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3875⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5350 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z6812,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨(R u121 Z3057 121),Z7615,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4276 u26 26) u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z5536 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2151,(R Z6957 u116 116),Z2151,Z2151⟩,⟨Z3420,Z7819,Z3420,Z3420⟩,(R (R (R (R Z4792 u26 26) u76 76) u90 90) u112 112)⟩,⟨⟨Z1051,Z5958,Z1051,Z1051⟩,⟨(R Z2476 u40 40),(R Z7179 u95 95),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3644,(R Z5002 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5069 u84 84) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1112,Z6178,Z1112,Z1112⟩,⟨Z2596,Z7231,Z2596,Z2596⟩,Z3719⟩,⟨⟨Z267,Z5234,Z267,Z267⟩,⟨(R Z1393 u95 95),Z6744,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7501,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4052 u84 84)⟩,⟨⟨Z599,(R (R Z5403 u26 26) u90 90),Z599,Z599⟩,⟨(R u100 Z1754 100),(R Z6855 u95 95),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z3204 126),Z7672,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4367⟩,⟨⟨(R u65 Z851 65),(R Z5637 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2242,Z7049,Z2242,Z2242⟩,Z3472,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5095 u84 84) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),Z6386,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2657,Z7289,Z2657,Z2657⟩,Z3789⟩,⟨⟨(R u7 Z336 7),Z5302,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z6762 u116 116),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u121 Z2955 121),(R Z7532 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4152 u84 84)⟩,⟨⟨Z652,Z5433,Z652,Z652⟩,⟨Z1871,Z6889,Z1871,Z1871⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z7728 u116 116),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,(R Z4651 u112 112)⟩,⟨⟨Z926,(R Z5742 u102 102),Z926,Z926⟩,⟨(R u109 Z2332 109),(R Z7075 u80 80),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3545,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5143 u84 84) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1206 u56 56),(R Z6590 u95 95),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2692 u36 36) u56 56),(R Z7367 u95 95),(R (R Z2692 u36 36) u56 56),(R (R Z2692 u36 36) u56 56)⟩,Z3854⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5333 u26 26) u90 90) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1577,Z6795,Z1577,Z1577⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7586 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨Z703,(R Z5489 u112 112),Z703,Z703⟩,⟨(R u7 Z1993 7),Z6925,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3373,(R Z7755 u28 28),Z3373,Z3373⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨Z977,(R Z5841 u112 112),Z977,Z977⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7133 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3614,(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5189 u84 84) u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1358,Z6718,Z1358,Z1358⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7449 u28 28) u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3879⟩,⟨⟨Z531,(R (R (R Z5367 u26 26) u90 90) u102 102),Z531,Z531⟩,⟨(R u1 Z1672 1),Z6817,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z3092 u64 64),Z7627,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z5547 u117 117),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z2164,Z6976,Z2164,Z2164⟩,⟨Z3428,(R Z7828 u116 116),Z3428,Z3428⟩,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1073 u117 117),(R Z6022 u116 116),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2507,(R (R Z7193 u80 80) u95 95),Z2507,Z2507⟩,Z3651,(R (R Z5008 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1123,(R Z6294 u80 80),Z1123,Z1123⟩,⟨Z2611,(R Z7253 u28 28),Z2611,Z2611⟩,Z3759⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5261 u102 102) u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6749 u80 80),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u57 Z2939 57),(R Z7512 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4064⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u100 Z1794 100),(R Z6867 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z3208 126),Z7684,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4407 u117 117)⟩,⟨⟨Z859,Z5652,Z859,Z859⟩,⟨(R u43 Z2248 43),Z7055,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3501,(R (R Z4888 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5109 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),Z6450,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2661 u116 116),(R Z7295 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3800⟩,⟨⟨(R u7 Z342 7),(R (R Z5313 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1530 126),(R Z6770 u95 95),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2962 121),Z7551,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4172 u84 84)⟩,⟨⟨Z661,Z5441,Z661,Z661⟩,⟨(R Z1897 u45 45),Z6893,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3326,(R (R Z7734 u28 28) u95 95),Z3326,Z3326⟩,Z4692⟩,⟨⟨Z943,(R (R Z5749 u102 102) u117 117),Z943,Z943⟩,⟨(R (R u109 Z2344 109) u125 125),Z7091,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3574,(R Z4920 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5150 u84 84) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1217 120),(R Z6622 u116 116),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2741,(R Z7412 u80 80),Z2741,Z2741⟩,Z3861⟩,⟨⟨Z453,(R (R Z5338 u26 26) u90 90),Z453,Z453⟩,⟨Z1614,Z6803,Z1614,Z1614⟩,⟨(R u57 Z3031 57),(R Z7591 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R u7 Z710 7),Z5502,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2083,(R Z6933 u80 80),Z2083,Z2083⟩,⟨Z3382,(R Z7765 u28 28),Z3382,Z3382⟩,(R (R Z4763 u76 76) u84 84)⟩,⟨⟨Z986,(R Z5852 u112 112),Z986,Z986⟩,⟨Z2409,Z7152,Z2409,Z2409⟩,Z3618,(R Z4968 u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5195 u26 26) u90 90),Z194,Z194⟩,⟨(R Z1365 u28 28),Z6728,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2839,(R Z7468 u80 80),Z2839,Z2839⟩,Z3883⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5372 u26 26) u90 90) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1698 65),(R Z6827 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z3107,Z7631,Z3107,Z3107⟩,(R (R Z4296 u26 26) u90 90)⟩,⟨⟨Z777,Z5576,Z777,Z777⟩,⟨Z2177,(R Z6994 u28 28),Z2177,Z2177⟩,⟨Z3445,(R Z7832 u116 116),Z3445,Z3445⟩,(R (R Z4802 u76 76) u102 102)⟩,⟨⟨Z1077,Z6054,Z1077,Z1077⟩,⟨(R u121 Z2535 121),Z7204,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670,Z5019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5042,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1100 u30 30),Z6106,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2560,(R Z7217 u28 28),Z2560,Z2560⟩,Z3707⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5203 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1376,Z6735,Z1376,Z1376⟩,⟨(R u120 Z2858 120),(R (R Z7484 u80 80) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z553,(R (R Z5380 u26 26) u90 90),Z553,Z553⟩,⟨(R Z1734 u36 36),(R (R Z6839 u28 28) u95 95),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7645 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5602 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2188,Z7021,Z2188,Z2188⟩,⟨Z3454,(R Z7851 u116 116),Z3454,Z3454⟩,(R (R Z4822 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R Z6334 u80 80),Z1128,Z1128⟩,⟨Z2623,Z7274,Z2623,Z2623⟩,Z3775⟩,⟨⟨(R u7 Z317 7),(R Z5267 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1461,(R Z6754 u28 28),Z1461,Z1461⟩,⟨(R u57 Z2945 57),(R Z7520 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u109 Z632 109),(R (R Z5417 u26 26) u90 90),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6879 u116 116),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z3232 u64 64),(R Z7698 u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4515 u102 102)⟩,⟨⟨Z909,(R (R Z5732 u102 102) u112 112),Z909,Z909⟩,⟨Z2258,(R Z7066 u116 116),Z2258,Z2258⟩,Z3519,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5120 u84 84) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1171 71),Z6522,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2668,Z7309,Z2668,Z2668⟩,Z3823⟩,⟨⟨(R u65 Z415 65),(R (R Z5321 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),(R (R Z6783 u28 28) u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7566 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z687,(R Z5462 u102 102),Z687,Z687⟩,⟨Z1934,(R Z6899 u116 116),Z1934,Z1934⟩,⟨Z3351,(R (R Z7740 u28 28) u95 95),Z3351,Z3351⟩,(R Z4719 u117 117)⟩,⟨⟨(R Z967 u84 84),(R Z5775 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u62 Z2360 62),(R Z7098 u95 95),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3595,(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5173 u84 84) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1274 121),(R Z6694 u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2777 62),(R Z7427 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3868⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5346 u26 26) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z6808 u28 28),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u121 Z3046 121),(R (R Z7603 u95 95) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4272 u26 26) u90 90) u102 102)⟩,⟨⟨(R u7 Z720 7),Z5516,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6939 u80 80),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3390,(R (R Z7792 u95 95) u116 116),Z3390,Z3390⟩,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨Z1044,(R Z5865 u117 117),Z1044,Z1044⟩,⟨Z2461,(R Z7170 u116 116),Z2461,Z2461⟩,Z3635,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,(R Z6134 u95 95),Z1105,Z1105⟩,⟨Z2581,Z7224,Z2581,Z2581⟩,Z3713⟩,⟨⟨Z247,(R Z5211 u102 102),Z247,Z247⟩,⟨(R Z1389 u95 95),(R Z6739 u95 95),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u120 Z2908 120),Z7497,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨Z561,(R (R (R (R Z5399 u26 26) u90 90) u112 112) u117 117),Z561,Z561⟩,⟨Z1746,(R Z6850 u95 95),Z1746,Z1746⟩,⟨(R u62 Z3181 62),(R Z7659 u95 95),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4312 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5610 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u43 Z2204 43),Z7037,(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3469,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5089 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1137 7),Z6358,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2639,Z7280,Z2639,Z2639⟩,Z3782⟩,⟨⟨(R u71 Z330 71),(R (R Z5294 u112 112) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1472 u30 30),Z6758,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2949 121),(R Z7527 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4132 u84 84)⟩,⟨⟨(R u109 Z641 109),Z5425,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6886 u80 80),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7716 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4567⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5737 u102 102) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u109 Z2322 109),(R Z7071 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3528,(R (R Z4910 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5138 u84 84) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,(R (R Z6562 u28 28) u116 116),Z1193,Z1193⟩,⟨(R (R Z2687 u36 36) u56 56),Z7346,(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩,Z3833⟩,⟨⟨(R u65 Z424 65),(R (R Z5327 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1560,(R Z6790 u80 80),Z1560,Z1560⟩,⟨Z3018,(R Z7579 u95 95),Z3018,Z3018⟩,Z4232⟩,⟨⟨(R Z700 u80 80),Z5471,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1950 u40 40),Z6919,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3357,(R Z7750 u28 28),Z3357,Z3357⟩,(R Z4746 u76 76)⟩,⟨⟨Z973,Z5782,Z973,Z973⟩,⟨(R u62 Z2367 62),(R Z7105 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3610,(R (R Z4946 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R Z5182 u84 84),Z158,Z158⟩,⟨(R u121 Z1280 121),Z6714,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2790 62),(R (R Z7445 u28 28) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3876⟩,⟨⟨Z493,(R (R Z5351 u26 26) u90 90),Z493,Z493⟩,⟨(R (R Z1658 u80 80) u128 128),Z6814,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z3059 121),Z7617,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4286 u26 26) u90 90) u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z5537 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2157,Z6960,Z2157,Z2157⟩,⟨Z3422,Z7820,Z3422,Z3422⟩,(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨Z1054,Z5974,Z1054,Z1054⟩,⟨(R Z2477 u64 64),Z7185,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3645,(R (R Z5005 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1113,Z6190,Z1113,Z1113⟩,⟨Z2605,Z7234,Z2605,Z2605⟩,Z3722⟩,⟨⟨Z268,(R Z5236 u102 102),Z268,Z268⟩,⟨Z1427,Z6745,Z1427,Z1427⟩,⟨(R u57 Z2935 57),(R Z7502 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨Z620,(R (R (R Z5404 u26 26) u90 90) u117 117),Z620,Z620⟩,⟨Z1758,Z6863,Z1758,Z1758⟩,⟨(R u126 Z3205 126),Z7674,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4399⟩,⟨⟨(R u65 Z853 65),Z5638,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u43 Z2243 43),Z7050,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3491,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5101 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),(R Z6394 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2658,(R Z7290 u116 116),Z2658,Z2658⟩,Z3793⟩,⟨⟨(R u7 Z337 7),(R Z5303 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6763,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u121 Z2956 121),(R Z7535 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4163 u84 84) u112 112)⟩,⟨⟨Z653,(R Z5436 u112 112),Z653,Z653⟩,⟨Z1874,Z6890,Z1874,Z1874⟩,⟨Z3318,Z7729,Z3318,Z3318⟩,(R (R Z4659 u112 112) u117 117)⟩,⟨⟨Z938,(R (R Z5743 u102 102) u117 117),Z938,Z938⟩,⟨(R u109 Z2334 109),(R Z7078 u80 80),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3547,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1207 u56 56),(R (R Z6594 u95 95) u116 116),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2723,Z7377,Z2723,Z2723⟩,Z3858⟩,⟨⟨(R u65 Z431 65),(R (R Z5334 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1578,(R Z6796 u28 28),Z1578,Z1578⟩,⟨(R u57 Z3022 57),(R (R Z7588 u28 28) u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R Z704 u80 80),(R Z5492 u112 112),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u7 Z1995 7),Z6928,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3375,(R (R Z7757 u28 28) u116 116),Z3375,Z3375⟩,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨Z980,(R Z5842 u112 112),Z980,Z980⟩,⟨(R u126 Z2393 126),(R (R Z7135 u28 28) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3615,(R (R Z4951 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5192 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1362 u28 28),Z6720,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2816 126),(R (R Z7450 u28 28) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5368 u26 26) u90 90) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1692 65),(R Z6820 u95 95),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7628 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨Z770,(R Z5566 u112 112),Z770,Z770⟩,⟨Z2166,(R Z6980 u116 116),Z2166,Z2166⟩,⟨Z3439,Z7829,Z3439,Z3439⟩,(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1074 u117 117),Z6030,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2509 57),(R Z7198 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663,(R Z5010 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R Z6306 u80 80),Z1124,Z1124⟩,⟨(R Z2612 u116 116),(R Z7254 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3760⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5262 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6750,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2940 57),(R Z7513 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4079 u102 102)⟩,⟨⟨Z626,(R (R Z5410 u26 26) u90 90),Z626,Z626⟩,⟨(R (R Z1817 u103 103) u107 107),Z6868,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u126 Z3209 126),(R (R Z7688 u28 28) u95 95),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4408 u117 117)⟩,⟨⟨Z864,(R (R Z5710 u102 102) u112 112),Z864,Z864⟩,⟨(R u43 Z2249 43),Z7056,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3503,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5110 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1158 71),Z6466,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2662 u116 116),(R Z7296 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3801⟩,⟨⟨Z387,(R (R Z5314 u26 26) u90 90),Z387,Z387⟩,⟨(R u126 Z1535 126),Z6772,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2963 121),Z7553,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4184 u84 84)⟩,⟨⟨Z663,(R Z5454 u102 102),Z663,Z663⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),Z6894,(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨Z3328,(R (R Z7735 u28 28) u95 95),Z3328,Z3328⟩,(R Z4696 u117 117)⟩,⟨⟨Z958,(R Z5752 u102 102),Z958,Z958⟩,⟨(R (R u109 Z2345 109) u125 125),Z7092,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3575,(R (R Z4921 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5153 u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),Z6630,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2743,(R (R Z7413 u28 28) u80 80),Z2743,Z2743⟩,Z3862⟩,⟨⟨Z462,(R (R Z5339 u26 26) u90 90),Z462,Z462⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6804 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7593 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R u7 Z713 7),Z5508,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6934 u80 80),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3384,(R (R Z7768 u28 28) u116 116),Z3384,Z3384⟩,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z989,(R Z5853 u117 117),Z989,Z989⟩,⟨(R u109 Z2443 109),Z7157,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3619,(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1366 u28 28),(R Z6729 u116 116),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2848 u56 56),(R Z7471 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3884⟩,⟨⟨Z547,(R (R (R Z5375 u26 26) u90 90) u112 112),Z547,Z547⟩,⟨(R u65 Z1703 65),(R Z6829 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7632 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨Z779,(R Z5577 u117 117),Z779,Z779⟩,⟨Z2183,(R (R Z6999 u28 28) u116 116),Z2183,Z2183⟩,⟨Z3446,Z7837,Z3446,Z3446⟩,(R Z4803 u76 76)⟩,⟨⟨Z1079,Z6058,Z1079,Z1079⟩,⟨(R u121 Z2541 121),Z7208,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672,(R Z5036 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5043 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1101 u30 30),(R Z6110 u80 80),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2572,(R Z7218 u95 95),Z2572,Z2572⟩,Z3708⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1377,Z6736,Z1377,Z1377⟩,⟨(R u120 Z2860 120),(R Z7485 u80 80),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨Z555,(R (R Z5381 u26 26) u90 90),Z555,Z555⟩,⟨(R Z1736 u36 36),(R Z6844 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7648 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5603 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u43 Z2194 43),Z7023,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3455,(R Z7852 u116 116),Z3455,Z3455⟩,(R Z4825 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z6338 u80 80),Z1129,Z1129⟩,⟨Z2632,Z7275,Z2632,Z2632⟩,Z3776⟩,⟨⟨(R u71 Z324 71),(R Z5270 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1469 u30 30),(R Z6755 u95 95),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2946 57),(R (R Z7522 u28 28) u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u109 Z635 109),(R Z5420 u102 102),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6883 u116 116),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z3233 u64 64),(R (R Z7703 u95 95) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4531 u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5733 u102 102) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2261,(R Z7068 u80 80),Z2261,Z2261⟩,Z3521,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5121 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),(R Z6547 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2670,Z7316,Z2670,Z2670⟩,Z3824⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R (R Z6784 u80 80) u95 95),Z1554,Z1554⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨Z695,(R Z5466 u112 112),Z695,Z695⟩,⟨(R Z1945 u40 40),Z6900,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3352,(R Z7744 u28 28),Z3352,Z3352⟩,(R Z4720 u117 117)⟩,⟨⟨(R Z968 u84 84),Z5777,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u62 Z2362 62),Z7100,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3606,(R (R (R Z4941 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5176 u84 84) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R Z6695 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2780 62),(R (R Z7434 u28 28) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3873⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5347 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z6809 u95 95),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨(R u121 Z3048 121),Z7612,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R u7 Z722 7),Z5519,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6942 u80 80),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3413,Z7797,Z3413,Z3413⟩,(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102)⟩,⟨⟨Z1046,Z5868,Z1046,Z1046⟩,⟨Z2467,(R Z7173 u80 80),Z2467,Z2467⟩,Z3641,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5067 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1107,Z6154,Z1107,Z1107⟩,⟨Z2582,(R Z7225 u116 116),Z2582,Z2582⟩,Z3715⟩,⟨⟨Z261,(R Z5224 u102 102),Z261,Z261⟩,⟨(R Z1390 u95 95),Z6741,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7499 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨Z564,(R (R (R Z5401 u26 26) u90 90) u112 112),Z564,Z564⟩,⟨(R u100 Z1752 100),(R Z6853 u95 95),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u62 Z3191 62),Z7667,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4352⟩,⟨⟨(R u65 Z847 65),(R Z5633 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u43 Z2207 43),(R Z7038 u80 80),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3470,(R (R Z4857 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5091 u84 84) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1139 7),(R Z6362 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2652,Z7287,Z2652,Z2652⟩,Z3784⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5299 u117 117),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1490,Z6760,Z1490,Z1490⟩,⟨(R u121 Z2952 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4136 u84 84)⟩,⟨⟨(R u109 Z644 109),Z5426,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6887,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7717,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,(R Z4575 u117 117)⟩,⟨⟨(R Z915 u90 90),(R Z5738 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u109 Z2325 109),(R (R Z7072 u28 28) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3531,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5141 u84 84) u102 102) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,(R Z6570 u95 95),Z1203,Z1203⟩,⟨(R (R Z2689 u36 36) u56 56),(R Z7358 u28 28),(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,Z3837⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5329 u26 26) u90 90) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1566,(R (R Z6791 u80 80) u116 116),Z1566,Z1566⟩,⟨(R u57 Z3019 57),Z7581,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4248⟩,⟨⟨(R Z701 u80 80),Z5472,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u7 Z1990 7),Z6920,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3359,(R (R Z7752 u28 28) u116 116),Z3359,Z3359⟩,(R Z4749 u76 76)⟩,⟨⟨Z974,Z5788,Z974,Z974⟩,⟨(R u62 Z2368 62),(R Z7116 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3611,(R (R Z4947 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z5183 u84 84) u117 117),Z162,Z162⟩,⟨(R Z1282 u90 90),Z6715,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2792 62),(R (R Z7446 u28 28) u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3877⟩,⟨⟨(R u43 Z503 43),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u1 Z1663 1),Z6815,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z3069 u107 107),Z7619,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R (R Z4287 u26 26) u90 90) u112 112)⟩,⟨⟨(R u71 Z746 71),(R (R Z5538 u102 102) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2159,(R Z6961 u28 28),Z2159,Z2159⟩,⟨Z3425,(R Z7821 u116 116),Z3425,Z3425⟩,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨Z1060,(R Z5993 u95 95),Z1060,Z1060⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z7189 u80 80),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3647,(R Z5006 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z6226 u116 116),Z1114,Z1114⟩,⟨(R Z2607 u116 116),Z7241,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3756⟩,⟨⟨(R Z294 u72 72),(R Z5240 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6746 u116 116),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2936 57),Z7508,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R Z621 u45 45),(R (R Z5406 u26 26) u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1763 u102 102),Z6865,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 Z3206 126),(R Z7676 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4400⟩,⟨⟨(R u65 Z854 65),Z5642,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u43 Z2245 43),(R Z7051 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3498,(R (R Z4884 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5102 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1146 7),(R Z6410 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2659,(R Z7293 u80 80),Z2659,Z2659⟩,Z3795⟩,⟨⟨(R u7 Z339 7),(R Z5308 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1498 u125 125),(R Z6764 u80 80),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2957 121),Z7546,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4164 u84 84) u112 112)⟩,⟨⟨Z654,Z5437,Z654,Z654⟩,⟨(R Z1893 u45 45),(R Z6891 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3319,(R Z7732 u116 116),Z3319,Z3319⟩,Z4688⟩,⟨⟨Z940,(R Z5746 u102 102),Z940,Z940⟩,⟨(R u109 Z2336 109),(R Z7079 u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3550,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5146 u84 84) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1210,Z6614,Z1210,Z1210⟩,⟨Z2735,Z7384,Z2735,Z2735⟩,Z3859⟩,⟨⟨Z436,(R (R Z5335 u26 26) u90 90),Z436,Z436⟩,⟨Z1579,(R Z6797 u95 95),Z1579,Z1579⟩,⟨(R u57 Z3029 57),(R Z7589 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨Z705,Z5498,Z705,Z705⟩,⟨(R u7 Z1996 7),(R Z6930 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3376,(R Z7763 u28 28),Z3376,Z3376⟩,(R (R (R Z4761 u76 76) u84 84) u112 112)⟩,⟨⟨Z982,(R Z5845 u112 112),Z982,Z982⟩,⟨Z2401,(R (R Z7143 u95 95) u116 116),Z2401,Z2401⟩,Z3616,(R Z4955 u102 102)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5193 u26 26) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1363 u28 28),(R Z6722 u95 95),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2825,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2825,Z2825⟩,Z3881⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),Z6822,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7629,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨Z771,Z5572,Z771,Z771⟩,⟨Z2171,(R Z6990 u116 116),Z2171,Z2171⟩,⟨Z3441,(R Z7830 u116 116),Z3441,Z3441⟩,(R Z4799 u76 76)⟩,⟨⟨(R Z1075 u117 117),(R Z6041 u80 80),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2512 57),(R Z7199 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3666,(R Z5011 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R (R Z6311 u28 28) u80 80),Z1125,Z1125⟩,⟨Z2613,(R (R Z7255 u28 28) u116 116),Z2613,Z2613⟩,Z3762⟩,⟨⟨(R u7 Z306 7),(R Z5263 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6751,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2941 57),Z7515,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4083⟩,⟨⟨Z628,(R (R Z5411 u26 26) u90 90),Z628,Z628⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6870,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7690 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,Z4416⟩,⟨⟨Z877,(R Z5712 u102 102),Z877,Z877⟩,⟨(R u43 Z2252 43),(R Z7059 u95 95),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3505,(R Z4897 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5111 u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),Z6502,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2663 u116 116),(R (R Z7298 u80 80) u95 95),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3803⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5316 u26 26) u90 90) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1536 126),Z6776,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7561,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4187 u84 84)⟩,⟨⟨Z674,(R (R Z5457 u102 102) u112 112),Z674,Z674⟩,⟨Z1929,Z6895,Z1929,Z1929⟩,⟨Z3333,(R (R Z7737 u28 28) u95 95),Z3333,Z3333⟩,Z4704⟩,⟨⟨Z961,(R Z5768 u112 112),Z961,Z961⟩,⟨(R (R u109 Z2346 109) u125 125),Z7095,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3589,Z4932⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5155 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6638,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2744,(R Z7416 u80 80),Z2744,Z2744⟩,Z3863⟩,⟨⟨Z473,(R (R (R Z5341 u26 26) u90 90) u102 102),Z473,Z473⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6805,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3033 57),(R Z7594 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4264 u26 26) u90 90)⟩,⟨⟨(R u7 Z714 7),Z5511,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6935 u80 80),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3385,(R Z7776 u95 95),Z3385,Z3385⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨Z1023,Z5856,Z1023,Z1023⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),Z7159,(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,Z3620,(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5198 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1369,Z6731,Z1369,Z1369⟩,⟨(R Z2850 u56 56),(R Z7473 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3885⟩,⟨⟨Z548,(R (R Z5376 u26 26) u90 90),Z548,Z548⟩,⟨(R u65 Z1704 65),(R Z6830 u95 95),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7636,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z783,Z5580,Z783,Z783⟩,⟨Z2185,(R Z7002 u95 95),Z2185,Z2185⟩,⟨Z3447,(R Z7838 u116 116),Z3447,Z3447⟩,(R Z4812 u76 76)⟩,⟨⟨Z1082,(R Z6063 u28 28),Z1082,Z1082⟩,⟨(R u121 Z2542 121),Z7211,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3674,(R Z5037 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5049,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1102 u30 30),(R Z6111 u80 80),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2573,Z7220,Z2573,Z2573⟩,Z3710⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5206 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1381,Z6737,Z1381,Z1381⟩,⟨(R (R Z2877 u103 103) u117 117),Z7490,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨Z557,(R (R (R Z5397 u26 26) u90 90) u112 112),Z557,Z557⟩,⟨(R u100 Z1740 100),(R (R Z6846 u28 28) u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7650 u28 28) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4310 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z5604 u102 102) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z2196 43),(R Z7025 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3456,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1132 7),(R (R Z6342 u80 80) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2635,Z7277,Z2635,Z2635⟩,Z3778⟩,⟨⟨(R u71 Z325 71),(R Z5273 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1470 u30 30),Z6756,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2947 57),(R Z7524 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨Z637,Z5421,Z637,Z637⟩,⟨(R u100 Z1853 100),Z6884,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z3234 u64 64),Z7712,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4539 u102 102) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5734 u102 102) u112 112) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z2282 100),(R Z7069 u80 80),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3524,(R Z4907 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5122 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1177 u95 95),(R Z6554 u28 28),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2675,(R Z7322 u28 28),Z2675,Z2675⟩,Z3825⟩,⟨⟨(R u65 Z421 65),(R (R Z5325 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1555,(R Z6786 u80 80),Z1555,Z1555⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7576 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4200⟩,⟨⟨Z696,Z5467,Z696,Z696⟩,⟨(R Z1948 u40 40),Z6910,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3353,(R (R Z7746 u28 28) u116 116),Z3353,Z3353⟩,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z969,Z5778,Z969,Z969⟩,⟨(R u62 Z2364 62),Z7101,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3608,(R (R Z4942 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5177 u84 84) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),(R Z6702 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2781 62),(R Z7437 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3874⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z6811,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨(R u121 Z3055 121),Z7614,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R u7 Z723 7),(R (R Z5535 u102 102) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2136,Z6948,Z2136,Z2136⟩,⟨Z3415,Z7802,Z3415,Z3415⟩,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨Z1049,(R Z5871 u117 117),Z1049,Z1049⟩,⟨(R (R Z2475 u40 40) u64 64),Z7175,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3642,Z4990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5068 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,(R Z6162 u116 116),Z1108,Z1108⟩,⟨Z2585,Z7226,Z2585,Z2585⟩,Z3716⟩,⟨⟨Z265,(R Z5231 u117 117),Z265,Z265⟩,⟨(R Z1392 u95 95),Z6742,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7500,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R Z4032 u76 76)⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5402 u26 26) u90 90) u112 112),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u100 Z1753 100),(R (R Z6854 u95 95) u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7669,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5636 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u43 Z2212 43),(R Z7043 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3471,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5092 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),(R Z6366 u95 95),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2655,(R Z7288 u116 116),Z2655,Z2655⟩,Z3787⟩,⟨⟨(R u7 Z335 7),Z5301,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1495 u95 95) u125 125),Z6761,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u121 Z2953 121),(R Z7530 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4140 u84 84)⟩,⟨⟨Z646,Z5429,Z646,Z646⟩,⟨(R (R u100 Z1868 100) u116 116),Z6888,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7719,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,Z4584⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5739 u102 102) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u109 Z2330 109),(R (R Z7073 u80 80) u95 95),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3534,(R (R Z4914 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5142 u84 84) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u56 56),(R Z6586 u95 95),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2691 u36 36) u56 56),(R (R Z7360 u28 28) u116 116),(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,Z3839⟩,⟨⟨(R u65 Z428 65),(R (R Z5330 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1574,Z6793,Z1574,Z1574⟩,⟨(R u57 Z3020 57),Z7584,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R Z702 u80 80),(R Z5488 u112 112),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u7 Z1992 7),(R Z6923 u95 95),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3372,(R Z7753 u28 28),Z3372,Z3372⟩,(R Z4750 u76 76)⟩,⟨⟨Z976,(R Z5838 u112 112),Z976,Z976⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7126 u116 116),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3613,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5186 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1341,(R Z6716 u80 80),Z1341,Z1341⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7447 u28 28) u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3878⟩,⟨⟨Z514,(R (R (R (R Z5366 u26 26) u90 90) u102 102) u112 112),Z514,Z514⟩,⟨(R u1 Z1666 1),(R Z6816 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z3071,Z7622,Z3071,Z3071⟩,(R (R (R Z4288 u26 26) u90 90) u112 112)⟩,⟨⟨(R u71 Z749 71),(R Z5540 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2162,(R Z6969 u116 116),Z2162,Z2162⟩,⟨Z3427,Z7822,Z3427,Z3427⟩,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨(R Z1072 u117 117),Z6014,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z7192 u28 28) u80 80),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3649,(R Z5007 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,Z6238,Z1119,Z1119⟩,⟨(R Z2608 u116 116),Z7244,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3758⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5258 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6748,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2938 57),(R Z7510 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R Z623 u45 45),(R (R Z5407 u26 26) u90 90),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1788 u36 36),Z6866,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z3207 126),(R Z7683 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4404⟩,⟨⟨(R u65 Z856 65),Z5646,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u43 Z2246 43),(R Z7053 u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3500,(R (R Z4887 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5105 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),(R Z6442 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2660 u116 116),(R Z7294 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3799⟩,⟨⟨(R u7 Z340 7),(R Z5309 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6766,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u121 Z2961 121),Z7548,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4168 u84 84)⟩,⟨⟨Z657,Z5438,Z657,Z657⟩,⟨Z1894,(R Z6892 u95 95),Z1894,Z1894⟩,⟨Z3322,(R (R Z7733 u28 28) u95 95),Z3322,Z3322⟩,Z4691⟩,⟨⟨Z942,(R (R Z5748 u102 102) u117 117),Z942,Z942⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z7080 u80 80) u116 116),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3572,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5147 u84 84) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1212 120),Z6618,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2740,(R (R Z7401 u28 28) u80 80),Z2740,Z2740⟩,Z3860⟩,⟨⟨Z440,(R (R (R Z5336 u26 26) u90 90) u117 117),Z440,Z440⟩,⟨Z1606,Z6799,Z1606,Z1606⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7590 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),Z5501,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1997 7),(R Z6932 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3378,(R (R Z7764 u28 28) u116 116),Z3378,Z3378⟩,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z983,(R Z5846 u112 112),Z983,Z983⟩,⟨(R u43 Z2407 43),(R Z7150 u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3617,Z4956⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5194 u26 26) u90 90),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1364 u28 28),Z6724,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2836,(R (R Z7454 u80 80) u95 95),Z2836,Z2836⟩,Z3882⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5371 u26 26) u90 90) u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1695 65),Z6826,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7630 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z774,(R Z5573 u117 117),Z774,Z774⟩,⟨Z2175,(R (R Z6992 u28 28) u95 95),Z2175,Z2175⟩,⟨Z3443,Z7831,Z3443,Z3443⟩,(R Z4800 u76 76)⟩,⟨⟨Z1076,Z6046,Z1076,Z1076⟩,⟨(R u57 Z2518 57),(R (R Z7200 u80 80) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3668,(R Z5014 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,(R (R Z6314 u80 80) u95 95),Z1126,Z1126⟩,⟨Z2619,(R Z7262 u95 95),Z2619,Z2619⟩,Z3763⟩,⟨⟨(R u7 Z315 7),(R (R Z5264 u102 102) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6752,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2942 57),Z7516,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4099⟩,⟨⟨(R u109 Z629 109),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u100 Z1846 100),Z6871,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z3211,(R Z7693 u28 28),Z3211,Z3211⟩,Z4448⟩,⟨⟨(R Z885 u26 26),(R (R Z5713 u102 102) u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2254,Z7061,Z2254,Z2254⟩,Z3506,(R Z4903 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5114 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z6506,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2664 u116 116),(R Z7300 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3805⟩,⟨⟨(R u1 Z392 1),(R (R Z5317 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),(R Z6780 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7562 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4188 u84 84)⟩,⟨⟨(R Z676 u30 30),(R Z5458 u102 102),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1930,Z6897,Z1930,Z1930⟩,⟨Z3337,(R (R Z7738 u28 28) u95 95),Z3337,Z3337⟩,Z4708⟩,⟨⟨(R Z964 u84 84),(R Z5769 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7096,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3591,(R (R Z4937 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5156 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R Z6646 u116 116),Z1235,Z1235⟩,⟨Z2745,(R Z7420 u80 80),Z2745,Z2745⟩,Z3864⟩,⟨⟨Z484,(R (R Z5342 u26 26) u90 90),Z484,Z484⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6806,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z7595 u28 28) u116 116),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,(R (R (R Z4270 u26 26) u90 90) u102 102)⟩,⟨⟨(R u7 Z716 7),(R Z5514 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2117 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,(R Z7781 u95 95),Z3386,Z3386⟩,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨Z1030,(R Z5858 u117 117),Z1030,Z1030⟩,⟨Z2455,(R Z7161 u116 116),Z2455,Z2455⟩,Z3632,Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5201 u26 26) u90 90) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1370,Z6732,Z1370,Z1370⟩,⟨Z2851,(R Z7475 u80 80),Z2851,Z2851⟩,Z3886⟩,⟨⟨Z550,(R (R Z5377 u26 26) u90 90),Z550,Z550⟩,⟨Z1712,Z6832,Z1712,Z1712⟩,⟨(R Z3120 u128 128),(R Z7641 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨Z811,(R Z5582 u117 117),Z811,Z811⟩,⟨Z2186,Z7016,Z2186,Z2186⟩,⟨Z3451,Z7839,Z3451,Z3451⟩,(R Z4813 u76 76)⟩,⟨⟨Z1088,Z6074,Z1088,Z1088⟩,⟨(R u121 Z2547 121),Z7215,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675,(R Z5040 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23191 ok23191)
