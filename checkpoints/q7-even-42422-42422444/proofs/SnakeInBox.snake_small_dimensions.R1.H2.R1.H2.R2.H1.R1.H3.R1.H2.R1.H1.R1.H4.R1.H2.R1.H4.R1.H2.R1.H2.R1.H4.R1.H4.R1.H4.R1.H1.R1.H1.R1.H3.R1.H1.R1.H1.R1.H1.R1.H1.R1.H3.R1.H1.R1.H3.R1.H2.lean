import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s26392 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123156845821996) (lf 90117) (lf 90117)) (node (lf 101166882275464) (lf 918839882871832640) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465227) (lf 7674539165976971395084) (lf 5436465227) (lf 5436465227)) (node (lf 3293443) (lf 936842187961401386) (lf 3293443) (lf 3293443))) (node (node (lf 1400971) (lf 123159530176596) (lf 1400971) (lf 1400971)) (node (lf 16174686383) (lf 1144030862041071700) (lf 16174686383) (lf 16174686383)) (node (lf 50033349713947) (lf 828750302298767380) (lf 50033349713947) (lf 50033349713947)) (lf 3178821)) (node (node (lf 10182981046450943836164) (lf 837764092583657516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823216705591) (lf 5903588682303826657288) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181459523) (lf 118757322981398) (lf 7181459523) (lf 7181459523)) (lf 16644104312)) (node (node (lf 4228112407) (lf 9150639001836842729524) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 828753600028393480) (lf 14295801989) (lf 14295801989)) (node (lf 1080992568866095278) (lf 891803990382395428) (lf 1080992568866095278) (lf 1080992568866095278)) (lf 1080966174479351866))) (node (node (node (lf 1204359) (lf 139650057355316) (lf 1204359) (lf 1204359)) (node (lf 129204227498147) (lf 8634058116775067467840) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 118756651335692) (lf 1712209) (lf 1712209)) (node (lf 3211535) (lf 118760007991358) (lf 3211535) (lf 3211535))) (node (node (lf 385041) (lf 125358956118106) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 1053962166686400598) (lf 12550824083) (lf 12550824083)) (node (lf 1843357) (lf 7674611227969055965204) (lf 1843357) (lf 1843357)) (lf 3178833)) (node (node (lf 86871553228934) (lf 8265096202707324796972) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019321196232862) (lf 7305577260705321746440) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369781444) (lf 828753601236353050) (lf 15369781444) (lf 15369781444)) (lf 1026906486276390940)) (node (node (lf 53330676293649) (lf 1008918473160097846) (lf 53330676293649) (lf 53330676293649)) (node (lf 14564253893) (lf 7453277314084833198088) (lf 14564253893) (lf 14564253893)) (node (lf 679987) (lf 909835981346619428) (lf 679987) (lf 679987)) (lf 128652189450326))) (node (node (node (lf 2483134469) (lf 116560715481146) (lf 2483134469) (lf 2483134469)) (node (lf 96768634470540) (lf 9372062987713613070400) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839167571) (lf 7231979437793722482700) (lf 5839167571) (lf 5839167571)) (node (lf 3277083) (lf 7453367415764194721854) (lf 3277083) (lf 3277083))) (node (node (lf 1695919) (lf 139653278580836) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1144050653250650198) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658223678075989245982) (lf 7674755343157132083220) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3219847)) (node (node (lf 120407194820755) (lf 9372062976718496792620) (lf 120407194820755) (lf 120407194820755)) (node (lf 4765294659) (lf 5903651732698609958920) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 7674737332057157451802) (lf 62129454243941) (lf 62129454243941)) (lf 954862086377865268)) (node (node (lf 2886000675) (lf 131948912230454) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 909801898499457032) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523800631) (lf 891813892429758502) (lf 8523800631) (lf 8523800631)) (lf 1053968765970890854))) (node (node (node (lf 1368199) (lf 128655746220096) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 9150593979034708475980) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 5903651739295679725588) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326247) (lf 118760544206918) (lf 3326247) (lf 3326247))) (node (node (lf 5570256915) (lf 9150539909450900865052) (lf 5570256915) (lf 5570256915)) (node (lf 105015911211163) (lf 9371981940512506298464) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321433) (lf 6494019608349008805910) (lf 15101321433) (lf 15101321433)) (lf 1106006)) (node (node (lf 10805813403) (lf 8265096207105371308084) (lf 10805813403) (lf 10805813403)) (node (lf 46734412128323) (lf 7010483398720960593928) (lf 46734412128323) (lf 46734412128323)) (node (lf 17114734827) (lf 909828290536620064) (lf 17114734827) (lf 17114734827)) (lf 9328836662)) (node (node (lf 10846928735012479320070) (lf 1144042956669141046) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 8191020978444014092300) (lf 44535388921869) (lf 44535388921869)) (node (lf 16711876792) (lf 999917875672891430) (lf 16711876792) (lf 16711876792)) (lf 116558702215196)))) (node (node (node (node (lf 155659) (lf 12080037940) (lf 155659) (lf 155659)) (node (lf 32438613270563) (lf 9371864829330008408128) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 6493974566855176880140) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 7453340386469849055280) (lf 3211529) (lf 3211529))) (node (node (lf 42334217805837) (lf 131955623329876) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817457) (lf 8634058127770183745620) (lf 16174817457) (lf 16174817457)) (node (lf 50033282596890) (lf 7453205263087864905748) (lf 50033282596890) (lf 50033282596890)) (lf 3162439)) (node (node (lf 117110136348821) (lf 94563771793452) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115691405487) (lf 6493884492663606050824) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 828750302701420570) (lf 15369789603) (lf 15369789603)) (lf 17046790270)) (node (node (lf 10805829783) (lf 1008908577555300406) (lf 10805829783) (lf 10805829783)) (node (lf 47834057990211) (lf 7674593206973476683784) (lf 47834057990211) (lf 47834057990211)) (node (lf 1974385) (lf 891806189405683748) (lf 1974385) (lf 1974385)) (lf 1026926277485690944))) (node (node (node (lf 1335435) (lf 14227767350) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 8486511185782886891584) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396644407632502292496) (lf 6494019602851450667020) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3326223) (lf 909835988728627270) (lf 3326223) (lf 3326223))) (node (node (lf 385055) (lf 136354072559706) (lf 385055) (lf 385055)) (node (lf 3557179428) (lf 1026943867054456918) (lf 3557179428) (lf 3557179428)) (node (lf 1008926177527169180) (lf 855785094202769428) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3342673)) (node (node (lf 1269787) (lf 1116987273641639980) (lf 1269787) (lf 1269787)) (node (lf 4362584096) (lf 666607518621007880) (lf 4362584096) (lf 4362584096)) (node (lf 1876164) (lf 7453250302382673575962) (lf 1876164) (lf 1876164)) (lf 1144000076588236828)) (node (node (lf 10625756967207516225552) (lf 1144026463994478646) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564253833) (lf 999900281473581064) (lf 14564253833) (lf 14564253833)) (node (lf 2023603) (lf 999910174259494948) (lf 2023603) (lf 2023603)) (lf 1026940571136852058))) (node (node (node (lf 4630814725) (lf 125356808634426) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 8634031101774372962380) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 7305793435686459179020) (lf 5839151171) (lf 5839151171)) (node (lf 3211553) (lf 7674755366246876266558) (lf 3211553) (lf 3211553))) (node (node (lf 3288473613) (lf 131957099724906) (lf 3288473613) (lf 3288473613)) (node (lf 12953526453) (lf 8855446081551400173658) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479630) (lf 6493947550754970746902) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 12080701492)) (node (node (lf 8043618172539877081226) (lf 981883680853508148) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3615931174303144902723) (lf 6493947543058389352456) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 1621361844068098150) (lf 909811794104107034) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1026919680415924276)) (node (node (lf 15235080355) (lf 1035947767908483126) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 5903624713299868942348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114800375) (lf 999900283486847014) (lf 17114800375) (lf 17114800375)) (lf 1080992562758418538))) (node (node (node (lf 1188959098322862084) (lf 116561923440716) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1564847) (lf 8855473095452583051340) (lf 1564847) (lf 1564847)) (node (lf 119311307415701) (lf 6493947549655459119124) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260715) (lf 999917878491463760) (lf 3260715) (lf 3260715))) (node (node (lf 14161191059) (lf 1144000075715493916) (lf 14161191059) (lf 14161191059)) (node (lf 104466155389082) (lf 9372063005305799114848) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025113761) (lf 909828289865531414) (lf 123710025113761) (lf 123710025113761)) (lf 14630871130)) (node (node (lf 10805813397) (lf 1008905279020646452) (lf 10805813397) (lf 10805813397)) (node (lf 46734412128261) (lf 720650714149552136) (lf 46734412128261) (lf 46734412128261)) (node (lf 16175128783) (lf 7453376406470775062560) (lf 16175128783) (lf 16175128783)) (lf 125353654517814)) (node (node (lf 88859811120685952352403462) (lf 8265006138411358617658) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985633099788) (lf 6124994649384040972300) (lf 43985633099788) (lf 43985633099788)) (node (lf 69826907979838) (lf 972874287944171562) (lf 69826907979838) (lf 69826907979838)) (lf 125354795368476)))) (node (node (node (node (lf 548883) (lf 12080300084) (lf 548883) (lf 548883)) (node (lf 58827831861283) (lf 9371900858127027437632) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966989007) (lf 7305631306099873546252) (lf 14966989007) (lf 14966989007)) (node (lf 3326217) (lf 972886382974910512) (lf 3326217) (lf 3326217))) (node (node (lf 95118293049477) (lf 15033172054) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959857203) (lf 9150593983432754987092) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 765693303332306964) (lf 122610245001371) (lf 122610245001371)) (lf 3293511)) (node (node (lf 954862087519248530) (lf 9371783753541599313964) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 140200686117023) (lf 7674476113383164837896) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772442819) (lf 7453205266386399789082) (lf 15772442819) (lf 15772442819)) (lf 837755301926486044)) (node (node (lf 12819095707) (lf 954868679756480566) (lf 12819095707) (lf 12819095707)) (node (lf 12027664488512300269574) (lf 7010528434717234380808) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129386946608) (lf 855780690384781348) (lf 62129386946608) (lf 62129386946608)) (lf 1117004867103031372))) (node (node (node (lf 1597603) (lf 15301640246) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8634103152771341254720) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078755344) (lf 7674611223571009454092) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3162391) (lf 118760813297738) (lf 3162391) (lf 3162391))) (node (node (lf 1302667) (lf 128657893703776) (lf 1302667) (lf 1302667)) (node (lf 101716973740181) (lf 1144037459110920278) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701915) (lf 999900282278887444) (lf 69825498701915) (lf 69825498701915)) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 9150566939844758159404) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691323553) (lf 6124994647185017716744) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007367) (lf 8191147086930162090010) (lf 15504007367) (lf 15504007367)) (lf 981879286095626284)) (node (node (lf 105563922088092) (lf 1053958868151468086) (lf 105563922088092) (lf 105563922088092)) (node (lf 14564335753) (lf 7305793433487435923464) (lf 14564335753) (lf 14564335753)) (node (lf 135255098540210) (lf 6494019617145101828134) (lf 135255098540210) (lf 135255098540210)) (lf 1117012563684425818))) (node (node (node (lf 13221601413) (lf 139650460008506) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 1008918473160179788) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7674755338759085572108) (lf 14295916691) (lf 14295916691)) (node (lf 3195173) (lf 972891881472655422) (lf 3195173) (lf 3195173))) (node (node (lf 5435957257) (lf 139654083887216) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261812) (lf 9371981937213971415130) (lf 136352328261812) (lf 136352328261812)) (node (lf 1144037465621381278) (lf 6272613643467817746454) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 12483387450)) (node (node (lf 15944730714125) (lf 8265006135112823734324) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 7453178234893030866952) (lf 15235326147) (lf 15235326147)) (node (lf 7181451338) (lf 7453232291282698944544) (lf 7181451338) (lf 7181451338)) (lf 1116991672963498036)) (node (node (lf 29140078338083) (lf 1026943867054456886) (lf 29140078338083) (lf 29140078338083)) (node (lf 129206375243971) (lf 6493920523659648335884) (lf 129206375243971) (lf 129206375243971)) (node (lf 2039929) (lf 7453367402570055188518) (lf 2039929) (lf 2039929)) (lf 1144046256076603504))) (node (node (node (lf 1122437) (lf 125358016593996) (lf 1122437) (lf 1122437)) (node (lf 11215908654132681342992) (lf 9371999943915899535436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272277) (lf 7305604288900155785236) (lf 15101272277) (lf 15101272277)) (lf 3244337)) (node (node (lf 14161240211) (lf 9371954881531346681884) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 9150666049822886068324) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622460577) (lf 8191210135125922136086) (lf 123709622460577) (lf 123709622460577)) (lf 15301927012)) (node (node (lf 1302559) (lf 8412697181293080428596) (lf 1302559) (lf 1302559)) (node (lf 11953940565911115702276) (lf 855758700152127496) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17114685671) (lf 8191264183819008819232) (lf 17114685671) (lf 17114685671)) (lf 136348770959414)) (node (node (lf 12416589991) (lf 9371900854828492554298) (lf 12416589991) (lf 12416589991)) (node (lf 14027432139) (lf 693631310845132812) (lf 14027432139) (lf 14027432139)) (node (lf 140204243140798) (lf 7453340383171314171946) (lf 140204243140798) (lf 140204243140798)) (lf 136349911810076)))) (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 1144019866924793920) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695947) (lf 8191075021639542636556) (lf 1695947) (lf 1695947)) (node (lf 3260685) (lf 999917876343980080) (lf 3260685) (lf 3260685))) (node (node (lf 918828891447050372) (lf 16107044950) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550840499) (lf 9150666041026793046100) (lf 12550840499) (lf 12550840499)) (node (lf 1794253) (lf 7453232284685629177876) (lf 1794253) (lf 1794253)) (lf 3244363)) (node (node (lf 1237015) (lf 8265060173910305767468) (lf 1237015) (lf 1237015)) (node (lf 1144019871287689390) (lf 5903624711100845686792) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 57731139018789) (lf 765696601867190298) (lf 57731139018789) (lf 57731139018789)) (lf 85771235803164)) (node (node (lf 14966841503) (lf 1035933474257109046) (lf 14966841503) (lf 14966841503)) (node (lf 13893165251) (lf 8191120055436793167880) (lf 13893165251) (lf 13893165251)) (node (lf 974931) (lf 122058139484196) (lf 974931) (lf 974931)) (lf 1035944471856726100))) (node (node (node (lf 1409359877) (lf 16643981366) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 9371981922920320254016) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 972874285930905612) (lf 16174948557) (lf 16174948557)) (node (lf 3326231) (lf 114361558171728) (lf 3326231) (lf 3326231))) (node (node (lf 1433735) (lf 126459138850916) (lf 1433735) (lf 1433735)) (node (lf 12349513876) (lf 1144040757645852758) (lf 12349513876) (lf 12349513876)) (node (lf 52232909938767) (lf 7674728321559367811092) (lf 52232909938767) (lf 52232909938767)) (lf 3342697)) (node (node (lf 102815008792731) (lf 9150611975841031946284) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115624206496) (lf 7305586267904576503816) (lf 106115624206496) (lf 106115624206496)) (node (lf 16577781927) (lf 7453340374375221149722) (lf 16577781927) (lf 16577781927)) (lf 1080958477897957420)) (node (node (lf 123158188531868) (lf 123151745466422) (lf 123158188531868) (lf 123158188531868)) (node (lf 118761216065672) (lf 8191246156226359771144) (lf 118761216065672) (lf 118761216065672)) (node (lf 8121147479) (lf 7010555472807673069606) (lf 8121147479) (lf 8121147479)) (lf 1117018059967332359))) (node (node (node (lf 319495) (lf 119859653066816) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 8486484170782192386124) (lf 11879702695) (lf 11879702695)) (node (lf 5704925252) (lf 118756651892748) (lf 5704925252) (lf 5704925252)) (node (lf 3211559) (lf 8191246189211708604484) (lf 3211559) (lf 3211559))) (node (node (lf 1204243) (lf 1026906483658768412) (lf 1204243) (lf 1204243)) (node (lf 34088820293674) (lf 9372026973210245202010) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510329936) (lf 828753600967917590) (lf 6510329936) (lf 6510329936)) (lf 14228185172)) (node (node (lf 15944663597068) (lf 8265060178308352278580) (lf 15944663597068) (lf 15944663597068)) (node (lf 14161633475) (lf 720650709586149384) (lf 14161633475) (lf 14161633475)) (node (lf 15772442795) (lf 8191120068630932701216) (lf 15772442795) (lf 15772442795)) (lf 112159514787894)) (node (node (lf 10773132750418740527108) (lf 1117018059967332406) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058123378647646346) (lf 7305577262904345001996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 991336) (lf 972888581327110182) (lf 991336) (lf 991336)) (lf 10469425180))) (node (node (node (lf 352267) (lf 136353133035596) (lf 352267) (lf 352267)) (node (lf 11216124835161333661712) (lf 1008922871206690900) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 136354476007636) (lf 720657306655916052) (lf 136354476007636) (lf 136354476007636)) (lf 3244351)) (node (node (lf 29139004465157) (lf 9150638988642703196188) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738356211743) (lf 9372063010803357253738) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181475939) (lf 7674755344256643710998) (lf 7181475939) (lf 7181475939)) (lf 15436177510)) (node (node (lf 6375612447) (lf 9150593965840568942644) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 999873890375467016) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114685615) (lf 999917875270238240) (lf 17114685615) (lf 17114685615)) (lf 981886982677020730)) (node (node (lf 101166882275464) (lf 9371972912422530613306) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912724033677) (lf 7010456379322219577356) (lf 114912724033677) (lf 114912724033677)) (node (lf 3219847) (lf 7674755355251759988778) (lf 3219847) (lf 3219847)) (lf 112161729380396))))) (node (node (node (node (node (lf 155653) (lf 131952938975276) (lf 155653) (lf 155653)) (node (lf 12349472904) (lf 8412634137495366893632) (lf 12349472904) (lf 12349472904)) (node (lf 5436465223) (lf 972862191302819852) (lf 5436465223) (lf 5436465223)) (node (lf 3318163) (lf 118758665158698) (lf 3318163) (lf 3318163))) (node (node (lf 1663115) (lf 125358553464916) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 8265123246295321624660) (lf 12953460909) (lf 12953460909)) (node (lf 51683154083914) (lf 7010483405318030360596) (lf 51683154083914) (lf 51683154083914)) (lf 3195205)) (node (node (lf 99516339626131) (lf 864785690750533676) (lf 99516339626131) (lf 99516339626131)) (node (lf 96111964126363120197550110) (lf 630578717038575624) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 720660605190799386) (lf 15504023779) (lf 15504023779)) (lf 16644137080)) (node (node (lf 6375596055) (lf 9371999930721760002100) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 7010510420318724866056) (lf 15369543813) (lf 15369543813)) (node (lf 1144046262452601006) (lf 909818389160312868) (lf 1144046262452601006) (lf 1144046262452601006)) (lf 1116994971498381370))) (node (node (node (lf 1335431) (lf 12482723894) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 9150566950839874437184) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434573) (lf 6272640659568023879692) (lf 62127843434573) (lf 62127843434573)) (node (lf 3244303) (lf 999903583229689918) (lf 3244303) (lf 3244303))) (node (node (lf 647185) (lf 126458467762266) (lf 647185) (lf 647185)) (node (lf 837768498751226002) (lf 1080983764853276758) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1745101) (lf 828759098391920660) (lf 1745101) (lf 1745101)) (lf 3211601)) (node (node (lf 86871553228934) (lf 9150539918246993887276) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 7453151213295266594824) (lf 1581121) (lf 1581121)) (node (lf 1876194) (lf 7453232287984164061210) (lf 1876194) (lf 1876194)) (lf 1035913685531148316)) (node (node (lf 10625612834976808796176) (lf 1035940071326974006) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277897) (lf 7674638242969750470664) (lf 13356277897) (lf 13356277897)) (node (lf 64877763379250) (lf 936857579513495588) (lf 64877763379250) (lf 64877763379250)) (lf 136348770959446))) (node (node (node (lf 4630618117) (lf 12482953274) (lf 4630618117) (lf 4630618117)) (node (lf 96768634470540) (lf 8043735291414593568844) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107603027) (lf 7453340366678639755276) (lf 6107603027) (lf 6107603027)) (node (lf 3293467) (lf 972885284402790462) (lf 3293467) (lf 3293467))) (node (node (lf 927837191354269830) (lf 131956831289446) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 65425170161687) (lf 8412724223781565628506) (lf 65425170161687) (lf 65425170161687)) (node (lf 140202833862815) (lf 8191264177221939052564) (lf 140202833862815) (lf 140202833862815)) (lf 10469212171)) (node (node (lf 120409073901723) (lf 918833285130797108) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 693629111821877256) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 7674755346455666966554) (lf 66527500755045) (lf 66527500755045)) (lf 98965375336500)) (node (node (lf 6644129827) (lf 136347495612470) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 936823496263729160) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 909828290939273254) (lf 7986798679) (lf 7986798679)) (lf 1117019159478976519))) (node (node (node (lf 1630343) (lf 131954281152576) (lf 1630343) (lf 1630343)) (node (lf 1433771) (lf 8486529206778466173004) (lf 1433771) (lf 1433771)) (node (lf 14295916693) (lf 693635708891643924) (lf 14295916693) (lf 14295916693)) (node (lf 3162411) (lf 972891882277961802) (lf 3162411) (lf 3162411))) (node (node (lf 10134659219) (lf 981870486714236956) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 9150639026026098540640) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321377) (lf 7453250300183650320406) (lf 15101321377) (lf 15101321377)) (lf 704523)) (node (node (lf 86322065875085) (lf 9150539922645040398388) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505150531) (lf 7305631303900850290696) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175161551) (lf 7453340377673756033056) (lf 16175161551) (lf 16175161551)) (lf 119855827861558)) (node (node (lf 10847144907794593103878) (lf 1144050653250650166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 666609717644263436) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089087) (lf 7010555475006696325162) (lf 2089087) (lf 2089087)) (lf 10469687324)))) (node (node (node (node (lf 286731) (lf 105565196386356) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 8043735284817523802176) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 828750301761896460) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 972881984928333872) (lf 3227913) (lf 3227913))) (node (node (lf 80999653353768227677749252) (lf 136353669906516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564880044) (lf 9150566961834990714964) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967070923) (lf 7674566191972782178324) (lf 14967070923) (lf 14967070923)) (lf 3211591)) (node (node (lf 117110136283269) (lf 1008900880973873196) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691405471) (lf 7010393326728413020168) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772475619) (lf 7010483408616565243930) (lf 15772475619) (lf 15772475619)) (lf 774704907143184412)) (node (node (lf 12819112095) (lf 1026922976333217846) (lf 12819112095) (lf 12819112095)) (node (lf 56630151012419) (lf 972868788104249352) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454063665) (lf 909820588183601188) (lf 62129454063665) (lf 62129454063665)) (lf 1035933476740448320))) (node (node (node (lf 1597579) (lf 704566) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810634) (lf 9150593972437638709312) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12396716465226540220432) (lf 7010528436916257636364) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3178773) (lf 936857586492899398) (lf 3178773) (lf 3178773))) (node (node (lf 647199) (lf 139652607492186) (lf 647199) (lf 647199)) (node (lf 3557179412) (lf 1035951066443415638) (lf 3557179412) (lf 3557179412)) (node (lf 1826911) (lf 909828289731313684) (lf 1826911) (lf 1826911)) (lf 3162463)) (node (node (lf 50031738724379) (lf 1144008871808516140) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362469408) (lf 5682272789415183171592) (lf 4362469408) (lf 4362469408)) (node (lf 1892455) (lf 7010555466210603302938) (lf 1892455) (lf 1892455)) (lf 94567328563244)) (node (node (lf 106113677910173) (lf 116554004594742) (lf 106113677910173) (lf 106113677910173)) (node (lf 14564335813) (lf 7305766411889671651336) (lf 14564335813) (lf 14564335813)) (node (lf 1859795) (lf 111057654333476) (lf 1859795) (lf 1859795)) (lf 1035947770391609434))) (node (node (node (lf 9463472261) (lf 126456320278586) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 9150539935839179931724) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 7453367388276404027404) (lf 6107586627) (lf 6107586627)) (node (lf 3244321) (lf 972888582937722942) (lf 3244321) (lf 3244321))) (node (node (lf 5435957261) (lf 136355146301546) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184565) (lf 9150593986731289870426) (lf 136902151184565) (lf 136902151184565)) (node (lf 1008928926708908190) (lf 7010456384819777716246) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 12080734260)) (node (node (lf 1286173) (lf 1008905279020384308) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 828747002958528520) (lf 13356277955) (lf 13356277955)) (node (lf 1621361844068098148) (lf 999917874867585050) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 1035926879670681652)) (node (node (lf 12013887651) (lf 1053962166686400566) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 666609713080860684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130791) (lf 101166210678822) (lf 16712130791) (lf 16712130791)) (lf 1117021359777448042))) (node (node (node (lf 1188959098322862084) (lf 13690912844) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1450033) (lf 9150621000632472748108) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 828747003763834900) (lf 14295802005) (lf 14295802005)) (node (lf 3309867) (lf 122060287049822) (lf 3309867) (lf 3309867))) (node (node (lf 10403111059) (lf 8265123215508996046876) (lf 10403111059) (lf 10403111059)) (node (lf 102816283967642) (lf 9150621013826612281444) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272273) (lf 118759605059606) (lf 15101272273) (lf 15101272273)) (lf 15033491552)) (node (node (lf 10805813389) (lf 1116991671688151092) (lf 10805813389) (lf 10805813389)) (node (lf 55530505150469) (lf 747672307484622856) (lf 55530505150469) (lf 55530505150469)) (node (lf 16175128751) (lf 7674737335355692335136) (lf 16175128751) (lf 16175128751)) (lf 126452897726518)) (node (node (lf 15503515811) (lf 8412580091001303466042) (lf 15503515811) (lf 15503515811)) (node (lf 42336164282380) (lf 6272568601973985820684) (lf 42336164282380) (lf 42336164282380)) (node (lf 8523595838) (lf 909828291207708714) (lf 8523595838) (lf 8523595838)) (lf 126454307012636)))) (node (node (node (node (lf 548899) (lf 119858847760436) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 981890277923536960) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 7453205258689818394636) (lf 1712335) (lf 1712335)) (node (lf 3178765) (lf 7674755358550294872112) (lf 3178765) (lf 3178765))) (node (node (lf 112711552835717) (lf 15301640278) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187619) (lf 9150611997831264501844) (lf 3557187619) (lf 3557187619)) (node (lf 999919527894007962) (lf 909808493555646484) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342663)) (node (node (lf 954862087049461892) (lf 8633941012189639344172) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200551866543) (lf 8190984947447971807240) (lf 140200551866543) (lf 140200551866543)) (node (lf 8634112179769926238370) (lf 7674566195271317061658) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 864776899690758172)) (node (node (lf 14966579355) (lf 105558888153142) (lf 14966579355) (lf 14966579355)) (node (lf 12027736546106338197510) (lf 7305676339897124077576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16174948529) (lf 909823886718533668) (lf 16174948529) (lf 16174948529)) (lf 981901276328181844))) (node (node (node (lf 7158066364012550996100) (lf 15435874358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 9150611986836148224064) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 972870987395973132) (lf 15101206735) (lf 15101206735)) (node (lf 3227927) (lf 999910180299456586) (lf 3227927) (lf 3227927))) (node (node (lf 1433739) (lf 131956428636256) (lf 1433739) (lf 1433739)) (node (lf 12349513906) (lf 1117018059967332438) (lf 12349513906) (lf 12349513906)) (node (lf 53332690034719) (lf 101165002719252) (lf 53332690034719) (lf 53332690034719)) (lf 3342687)) (node (node (lf 85232590831888008332066826) (lf 9371927868729675431980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 6272568599774962565128) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007335) (lf 855785094605422618) (lf 15504007335) (lf 15504007335)) (lf 1026915282369413164)) (node (node (lf 123156108132508) (lf 1117009263874179126) (lf 123156108132508) (lf 123156108132508)) (node (lf 118761216065732) (lf 7453367386077380771848) (lf 118761216065732) (lf 118761216065732)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543)) (lf 1144034161448697946))) (node (node (node (lf 13221666949) (lf 112163071557696) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 1117004865827684428) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 972888579582279692) (lf 14698569923) (lf 14698569923)) (node (lf 3227941) (lf 999917877283504190) (lf 3227941) (lf 3227941))) (node (node (lf 3288604689) (lf 139654620758136) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 8855491117547673960538) (lf 1531963) (lf 1531963)) (node (lf 1144036915530023070) (lf 6493974572352735019030) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 12885426187)) (node (node (lf 18143888187405) (lf 8633941016587685855284) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 7674539163777948139528) (lf 13624729795) (lf 13624729795)) (node (lf 7181451306) (lf 7674593220167616217120) (lf 7181451306) (lf 7181451306)) (lf 102263909990454)) (node (node (lf 55528894275619) (lf 1035951066443415606) (lf 55528894275619) (lf 55528894275619)) (node (lf 8043708269824413548682) (lf 828743704692031500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121139304) (lf 7453376409769309945894) (lf 8121139304) (lf 8121139304)) (lf 1144050654123114616))) (node (node (node (lf 1138699) (lf 126457528238156) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795126800) (lf 9150666036628746534988) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136904298930389) (lf 7453178241490100633620) (lf 136904298930389) (lf 136904298930389)) (lf 3309873)) (node (node (lf 7748434236364146507923) (lf 8634103132980131954716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244527) (lf 9372063007504822370404) (lf 35738356244527) (lf 35738356244527)) (node (lf 1013431976446263456) (lf 7453367393773962166294) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 15301959780)) (node (node (lf 2214846491) (lf 8486484157588052852788) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 891787497707962376) (lf 13758931139) (lf 13758931139)) (node (lf 15772475599) (lf 909815092638990368) (lf 15772475599) (lf 15772475599)) (lf 139647037456438)) (node (node (lf 11879637129) (lf 1144016568389910586) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082829) (lf 6272586616372495335436) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162371) (lf 8191210146121038413866) (lf 3162371) (lf 3162371)) (lf 139648446742556)))) (node (node (node (node (lf 1335429) (lf 128654940913716) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 8265123235300205346880) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 720652913172807692) (lf 14966972615) (lf 14966972615)) (node (lf 3293453) (lf 118759067811888) (lf 3293453) (lf 3293453))) (node (node (lf 918828892453707914) (lf 16643981398) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12148170915) (lf 1008926169741606998) (lf 12148170915) (lf 12148170915)) (node (lf 1794205) (lf 6494019607249497178132) (lf 1794205) (lf 1794205)) (lf 3260747)) (node (node (lf 10256632915856606773254) (lf 9150503889449974857772) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019871287689374) (lf 6124985639985762959368) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 57181383442500) (lf 792718200034066458) (lf 57181383442500) (lf 57181383442500)) (lf 981870486713761803)) (node (node (lf 1318945) (lf 1116998268757737526) (lf 1318945) (lf 1318945)) (node (lf 15503777987) (lf 765686710423339016) (lf 15503777987) (lf 15503777987)) (node (lf 974899) (lf 909831583300042788) (lf 974899) (lf 974899)) (lf 1080980468130512980))) (node (node (node (lf 2483101701) (lf 17046683702) (lf 2483101701) (lf 2483101701)) (node (lf 26391299260428) (lf 9150639008433912496192) (lf 26391299260428) (lf 26391299260428)) (node (lf 16175079633) (lf 882806691430170636) (lf 16175079633) (lf 16175079633)) (node (lf 3162395) (lf 122060287705182) (lf 3162395) (lf 3162395))) (node (node (lf 1695879) (lf 128658162139236) (lf 1695879) (lf 1695879)) (node (lf 34638307680295) (lf 1117021358502264918) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825364451415) (lf 882786897804951572) (lf 69825364451415) (lf 69825364451415)) (lf 3285391)) (node (node (lf 102814874558611) (lf 9371981911925203976236) (lf 102814874558611) (lf 102814874558611)) (node (lf 869299194036617376) (lf 7453160220494521352200) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15503777959) (lf 8191210137324945391642) (lf 15503777959) (lf 15503777959)) (lf 1116987274916986924)) (node (node (lf 1335331) (lf 125351037157430) (lf 1335331) (lf 1335331)) (node (lf 118761216049288) (lf 7674755336560062316552) (lf 118761216049288) (lf 118761216049288)) (node (lf 8121147447) (lf 7453277330577507614758) (lf 8121147447) (lf 8121147447)) (lf 1117018059967332363))) (node (node (node (lf 581639) (lf 123158187999296) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 8634058123372137234508) (lf 12819243183) (lf 12819243183)) (node (lf 5704925204) (lf 999876090070286348) (lf 5704925204) (lf 5704925204)) (node (lf 3227943) (lf 7674755370644922777670) (lf 3227943) (lf 3227943))) (node (node (lf 1543675923) (lf 1035913683047727132) (lf 1543675923) (lf 1543675923)) (node (lf 34088820293658) (lf 9372063002007264231514) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510329888) (lf 7453232285785140805654) (lf 6510329888) (lf 6510329888)) (lf 14227767307)) (node (node (lf 17594132365324) (lf 9150503893848021368884) (lf 17594132365324) (lf 17594132365324)) (node (lf 15235375299) (lf 6125039683181291503624) (lf 15235375299) (lf 15235375299)) (node (lf 15772246187) (lf 7305703374689027883040) (lf 15772246187) (lf 15772246187)) (lf 116557561364534)) (node (node (lf 10773348923200854310916) (lf 1144039658134208566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 7453151215494289850380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712122584) (lf 8191264187117543702566) (lf 16712122584) (lf 16712122584)) (lf 102265050841116))) (node (node (node (lf 614411) (lf 139651667968076) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 1026937269984608340) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 6125039689778361270292) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 46732801187861) (lf 9150666010240467468316) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956087) (lf 5460866824533992112136) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778806307) (lf 972888580253368342) (lf 6778806307) (lf 6778806307)) (lf 15704612970)) (node (node (lf 2080595991) (lf 9371954894725486215220) (lf 2080595991) (lf 2080595991)) (node (lf 14295867589) (lf 74773770305544) (lf 14295867589) (lf 14295867589)) (node (lf 17114652879) (lf 118757994070048) (lf 17114652879) (lf 17114652879)) (lf 1026922978950807610)) (node (node (lf 12349472934) (lf 9371981919621785370682) (lf 12349472934) (lf 12349472934)) (node (lf 14027432077) (lf 7231817308207136849932) (lf 14027432077) (lf 14027432077)) (node (lf 3227907) (lf 972888581595545642) (lf 3227907) (lf 3227907)) (lf 116559775957036))))) (node (node (node (node (node (lf 286725) (lf 136350985551916) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 8633995066380284166208) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 720652908609404940) (lf 6376005711) (lf 6376005711)) (node (lf 3326211) (lf 7231979457584931782704) (lf 3326211) (lf 3326211))) (node (node (lf 1155085) (lf 126458065109076) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 8412697198885266473044) (lf 16174686381) (lf 16174686381)) (node (lf 51683154083866) (lf 7231844334202947633172) (lf 51683154083866) (lf 51683154083866)) (lf 3227973)) (node (node (lf 117110136283283) (lf 918828887084285996) (lf 117110136283283) (lf 117110136283283)) (node (lf 96114251527134608856825886) (lf 6124949611188743929864) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15772459235) (lf 6272613645666841002010) (lf 15772459235) (lf 15772459235)) (lf 17046683655)) (node (node (lf 6375858207) (lf 954865381221548086) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 7305658325498614562824) (lf 125908377182341) (lf 125908377182341)) (node (lf 1144046262184165550) (lf 936839987327189028) (lf 1144046262184165550) (lf 1144046262184165550)) (lf 1144016569262653498))) (node (node (node (lf 1597575) (lf 12885426230) (lf 1597575) (lf 1597575)) (node (lf 129205167022243) (lf 9371927879724791709760) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192783) (lf 828753600296828940) (lf 62128917192783) (lf 62128917192783)) (node (lf 3260687) (lf 909834889216999492) (lf 3260687) (lf 3260687))) (node (node (lf 385035) (lf 128657491050586) (lf 385035) (lf 385035)) (node (lf 1482805) (lf 1117012562409111638) (lf 1482805) (lf 1482805)) (node (lf 1745053) (lf 7010555462912068419604) (lf 1745053) (lf 1745053)) (lf 3244369)) (node (node (lf 10134634630) (lf 981879282807259180) (lf 10134634630) (lf 10134634630)) (node (lf 35738356162593) (lf 7674512142180183867400) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369781444) (lf 6494019610548032061466) (lf 15369781444) (lf 15369781444)) (lf 1080949681804935196)) (node (node (lf 10625756950164884652048) (lf 1053954470104891446) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564335815) (lf 8191147077034557440008) (lf 14564335815) (lf 14564335815)) (node (lf 2023651) (lf 999907975236206628) (lf 2023651) (lf 2023651)) (lf 139647037456470))) (node (node (node (lf 2483200005) (lf 119859250413626) (lf 2483200005) (lf 2483200005)) (node (lf 11611226252) (lf 8265096220299510841420) (lf 11611226252) (lf 11611226252)) (node (lf 5704933443) (lf 972881982512414732) (lf 5704933443) (lf 5704933443)) (node (lf 3326235) (lf 7453376422963449479230) (lf 3326235) (lf 3326235))) (node (node (lf 1140957193) (lf 136354877866086) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 8486511200076538052698) (lf 65424633159703) (lf 65424633159703)) (node (lf 140202699612367) (lf 909808495569223700) (lf 140202699612367) (lf 140202699612367)) (lf 10470121500)) (node (node (lf 120409073868947) (lf 954862082686631988) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644342851) (lf 6125012661583527231496) (lf 6644342851) (lf 6644342851)) (node (lf 66528037642343) (lf 972888580521803802) (lf 66528037642343) (lf 66528037642343)) (lf 981883684142137396)) (node (node (lf 11476983971) (lf 139646433148982) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 5534689831825006821388) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 936849888703545382) (lf 7986798647) (lf 7986798647)) (lf 1117019160754192486))) (node (node (node (lf 1122313) (lf 136352327729216) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 8855464088253328293964) (lf 12819226791) (lf 12819226791)) (node (lf 14564368581) (lf 6125012668180596998164) (lf 14564368581) (lf 14564368581)) (node (lf 3195179) (lf 8191291228506517274698) (lf 3195179) (lf 3195179))) (node (node (lf 10403094675) (lf 1008892084881113116) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454634) (lf 9150666047623862812768) (lf 104466155454634) (lf 104466155454634)) (node (lf 123710025179345) (lf 7010555464011580047382) (lf 123710025179345) (lf 123710025179345)) (lf 1138774)) (node (node (lf 10537361557) (lf 9371900851529957670964) (lf 10537361557) (lf 10537361557)) (node (lf 55531042021443) (lf 7453205256490795139080) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175161519) (lf 972881983854592032) (lf 16175161519) (lf 16175161519)) (lf 119856096297014)) (node (node (lf 10847144912192639614982) (lf 7822284280641524072506) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 5682272791614206427148) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523792478) (lf 7305703380186586021930) (lf 8523792478) (lf 8523792478)) (lf 119857237147676)))) (node (node (node (node (lf 548875) (lf 112162266251316) (lf 548875) (lf 548875)) (node (lf 58827026554915) (lf 8634031095177303195712) (lf 58827026554915) (lf 58827026554915)) (node (lf 14027448523) (lf 7010483400919983849484) (lf 14027448523) (lf 14027448523)) (node (lf 3260681) (lf 7453367408067613327408) (lf 3260681) (lf 3260681))) (node (node (lf 81000833945388945089052676) (lf 139652204838996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 9371927890719907987540) (lf 1466419) (lf 1466419)) (node (lf 14698504347) (lf 972865490374623252) (lf 14698504347) (lf 14698504347)) (lf 3227975)) (node (node (lf 810733704834072708) (lf 1144008871808253996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 140200686117051) (lf 7305541231908302716936) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504007363) (lf 7231844337501482516506) (lf 15504007363) (lf 15504007363)) (lf 810733704162213916)) (node (node (lf 14966595743) (lf 1035930175722176566) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 8191102041038283653128) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584153680) (lf 936842186350477348) (lf 7584153680) (lf 7584153680)) (lf 1053947875249963072))) (node (node (node (lf 1335443) (lf 14630469686) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 9371954901322555981888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553901350691461298487312) (lf 7305676342096147333132) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195157) (lf 999907981276201030) (lf 3195157) (lf 3195157))) (node (node (lf 647215) (lf 125359358771296) (lf 647215) (lf 647215)) (node (lf 29140413874196) (lf 1080987063388209238) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332690034775) (lf 936849887495585812) (lf 53332690034775) (lf 53332690034775)) (lf 3244383)) (node (node (lf 50031738740763) (lf 8265123224305089069100) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 5903633718300100444168) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 7305703371390492999706) (lf 57731273252903) (lf 57731273252903)) (lf 837764098019508268)) (node (node (lf 123708011454623) (lf 981901273039798326) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027366537) (lf 7453340364479616499720) (lf 14027366537) (lf 14027366537)) (node (lf 1859763) (lf 114356189265956) (lf 1859763) (lf 1859763)) (lf 1080983766665396314))) (node (node (node (lf 10000343173) (lf 128655343566906) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 9371900864724097204300) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 7453376395475658784780) (lf 6107586579) (lf 6107586579)) (node (lf 3277089) (lf 8191264200311683235902) (lf 3277089) (lf 3277089))) (node (node (lf 2214731785) (lf 139653681234026) (lf 2214731785) (lf 2214731785)) (node (lf 16711622837) (lf 9150612001129799385178) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479582) (lf 7453178242589612261398) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 1105974)) (node (node (lf 18143888236565) (lf 1053941275965177908) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 7010456377123196321800) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 909815090625413152) (lf 1925227) (lf 1925227)) (lf 1053941278180196404)) (node (node (lf 15235113123) (lf 1117012562409111606) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 6124985642184786214924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114783975) (lf 7453340380972290916390) (lf 17114783975) (lf 17114783975)) (lf 1144042957541720170))) (node (node (node (lf 145136138895364) (lf 119860458373196) (lf 145136138895364) (lf 145136138895364)) (node (lf 62126769446957) (lf 9371981929517390020684) (lf 62126769446957) (lf 62126769446957)) (node (lf 972894631594852500) (lf 7010456383720266088468) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178801)) (node (node (lf 12013723795) (lf 9150566931048665137180) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 9371981942711529554020) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272225) (lf 7453340372176197894166) (lf 15101272225) (lf 15101272225)) (lf 15033171979)) (node (node (lf 10537312397) (lf 1144013269855027252) (lf 10537312397) (lf 10537312397)) (node (lf 11953940561512599404548) (lf 765686706262540296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114734799) (lf 8191246169420499304480) (lf 17114734799) (lf 17114734799)) (lf 126453166161974)) (node (node (lf 15503581351) (lf 8486367067296275890234) (lf 15503581351) (lf 15503581351)) (node (lf 43985633050636) (lf 7453160222693544607756) (lf 43985633050636) (lf 43985633050636)) (node (lf 17114783967) (lf 936849888971980842) (lf 17114783967) (lf 17114783967)) (lf 128653330300956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157382692916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1008911876090413120) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7674566187574735667212) (lf 13893198023) (lf 13893198023)) (node (lf 3195149) (lf 8191264192615101841456) (lf 3195149) (lf 3195149))) (node (node (lf 774704907278172292) (lf 15435874390) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3557187603) (lf 9150621005030519259220) (lf 3557187603) (lf 3557187603)) (node (lf 1843419) (lf 936830091722522644) (lf 1843419) (lf 1843419)) (lf 3162443)) (node (node (lf 7822230220957683957892) (lf 9371810775139363586092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 140200551866527) (lf 5534689829625983565832) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 972865490777276442) (lf 1876069) (lf 1876069)) (lf 954848892238331932)) (node (node (lf 12819095703) (lf 1008911876090232886) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504854511622) (lf 7453250292487068925960) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16174940336) (lf 118759067353124) (lf 16174940336) (lf 16174940336)) (lf 1008922871206674439))) (node (node (node (lf 1089541) (lf 15704342582) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 9371972915721065496640) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948559) (lf 7010555458514021908492) (lf 16174948559) (lf 16174948559)) (node (lf 3277079) (lf 111063023288394) (lf 3277079) (lf 3277079))) (node (node (lf 1695883) (lf 136354475212896) (lf 1695883) (lf 1695883)) (node (lf 101167217918100) (lf 1144039658134208598) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332690001999) (lf 7453340371076686266388) (lf 53332690001999) (lf 53332690001999)) (lf 3228009)) (node (node (lf 85232590957989897477251082) (lf 9150593961442522431532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115624272048) (lf 7010438362724686807048) (lf 106115624272048) (lf 106115624272048)) (node (lf 127008828350631) (lf 909828290133966874) (lf 127008828350631) (lf 127008828350631)) (lf 1035922481624170540)) (node (node (lf 1008911880453079196) (lf 1144030862041055286) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 114362498449544) (lf 7453376393276635529224) (lf 114362498449544) (lf 114362498449544)) (node (lf 8523817079) (lf 7453250308979743342630) (lf 8523817079) (lf 8523817079)) (lf 1117015862219309152))) (node (node (node (lf 73735) (lf 116561118134336) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 1144026463994560588) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 909804097522712588) (lf 14698569875) (lf 14698569875)) (node (lf 3309861) (lf 118760007335998) (lf 3309861) (lf 3309861))) (node (node (lf 5436088337) (lf 918820090991263772) (lf 5436088337) (lf 5436088337)) (node (lf 34638576050203) (lf 9150639022727563657306) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 7453205264187376533526) (lf 1843297) (lf 1843297)) (lf 12886040640)) (node (node (lf 17594132414484) (lf 918833285802065972) (lf 17594132414484) (lf 17594132414484)) (node (lf 14161600707) (lf 8191047997842755108872) (lf 14161600707) (lf 14161600707)) (node (lf 58830449360938) (lf 7305676353091263610912) (lf 58830449360938) (lf 58830449360938)) (lf 112155286749191)) (node (node (lf 29140078338053) (lf 1117015860944044086) (lf 29140078338053) (lf 29140078338053)) (node (lf 8634004080183119200394) (lf 7010429357724455305228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121139304) (lf 8191246172719034187814) (lf 8121139304) (lf 8121139304)) (lf 94568469331996))) (node (node (node (lf 106507) (lf 128656551526476) (lf 106507) (lf 106507)) (node (lf 91882494649641645491191824) (lf 9372062994310682837068) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711885013) (lf 7674539170375017906196) (lf 16711885013) (lf 16711885013)) (lf 3162431)) (node (node (lf 1220629) (lf 9150620974244193681436) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 9150639029324633423974) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 7453376400973216923670) (lf 1859683) (lf 1859683)) (lf 15436144742)) (node (node (lf 2214846487) (lf 9150566944242804670516) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 909801896485879816) (lf 14295802051) (lf 14295802051)) (node (lf 15772475567) (lf 8191291205416773091360) (lf 15772475567) (lf 15772475567)) (lf 864793392365174842)) (node (node (lf 12416508041) (lf 9150566947541339553850) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 6493947545257412608012) (lf 112713566560397) (lf 112713566560397)) (node (lf 3187075) (lf 7453367404769078444074) (lf 3187075) (lf 3187075)) (lf 11543167020)))) (node (node (node (node (lf 1597573) (lf 131953475846196) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 8412697187890150195264) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695943) (lf 855760899175383052) (lf 1695943) (lf 1695943)) (node (lf 3326221) (lf 891817192172601406) (lf 3326221) (lf 3326221))) (node (node (lf 139275) (lf 17046683734) (lf 139275) (lf 139275)) (node (lf 12148170899) (lf 1026940568519524438) (lf 12148170899) (lf 12148170899)) (node (lf 1843413) (lf 828755799856988180) (lf 1843413) (lf 1843413)) (lf 3293515)) (node (node (lf 10256777031044682629126) (lf 954857684774584364) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9371810785588751483038) (lf 6272559592575707807752) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57181383442468) (lf 891797393312612378) (lf 57181383442468) (lf 57181383442468)) (lf 981870490002604060)) (node (node (lf 53328528777233) (lf 954875276826345526) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035941177349128326) (lf 7010555456314998652936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811091) (lf 118760006991908) (lf 811091) (lf 811091)) (lf 1117009263874179083))) (node (node (node (lf 4630585349) (lf 105565599039546) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 9371999937318829768768) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670284) (lf 909828289194442764) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3195163) (lf 14497022056) (lf 3195163) (lf 3195163))) (node (node (lf 1433759) (lf 131956697071716) (lf 1433759) (lf 1433759)) (node (lf 34638307680279) (lf 1144042956669141078) (lf 34638307680279) (lf 34638307680279)) (node (lf 105785658228184424664121374) (lf 7453376399873705295892) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3252619)) (node (node (lf 120409073885339) (lf 9371999926323713490988) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115221553312) (lf 7674521149379438624776) (lf 106115221553312) (lf 106115221553312)) (node (lf 135805189808295) (lf 7453367395972985421850) (lf 135805189808295) (lf 135805189808295)) (lf 98965375074356)) (node (node (lf 2617548835) (lf 126450683002934) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 972888579313844232) (lf 1663051) (lf 1663051)) (node (lf 8523800679) (lf 855785095410728998) (lf 8523800679) (lf 8523800679)) (lf 1117018061242564708))) (node (node (node (lf 1122439) (lf 125357211287616) (lf 1122439) (lf 1122439)) (node (lf 1450159) (lf 9150566957436944203852) (lf 1450159) (lf 1450159)) (node (lf 46734747664404) (lf 7453160227091591118868) (lf 46734747664404) (lf 46734747664404)) (node (lf 3260711) (lf 972888583474593862) (lf 3260711) (lf 3260711))) (node (node (lf 1812111379) (lf 954848888681562140) (lf 1812111379) (lf 1812111379)) (node (lf 32438948806682) (lf 9150612004428334268512) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332622835744) (lf 972868789043773462) (lf 53332622835744) (lf 53332622835744)) (lf 14228217940)) (node (node (lf 88521223397525) (lf 954862082821095476) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 6272613635771236352008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129207784521898) (lf 7453277327278972731424) (lf 129207784521898) (lf 129207784521898)) (lf 9060401206)) (node (node (lf 10773348927598900822020) (lf 1144040757645852726) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679437) (lf 7674512144379207122956) (lf 1679437) (lf 1679437)) (node (lf 16712122552) (lf 909818391173873702) (lf 16712122552) (lf 16712122552)) (lf 105563585773596))) (node (node (node (lf 1155211) (lf 14227783764) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 1053958868151484500) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905947) (lf 6272613642368306118676) (lf 52232909905947) (lf 52232909905947)) (lf 3309887)) (node (node (lf 46732801122309) (lf 8264952087519248678956) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576148527) (lf 5534653800828964536328) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 8191264178321450680342) (lf 7181492323) (lf 7181492323)) (lf 16107266160)) (node (node (lf 4228112411) (lf 9150611980239078457396) (lf 4228112411) (lf 4228112411)) (node (lf 15369609413) (lf 6272640657369000624136) (lf 15369609413) (lf 15369609413)) (node (lf 1144046262452797646) (lf 999887085186564128) (lf 1144046262452797646) (lf 1144046262452797646)) (lf 1035930178205564986)) (node (node (lf 11812520072) (lf 9372062984415078187066) (lf 11812520072) (lf 11812520072)) (node (lf 936861435992506508) (lf 7305604284502109274124) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3252619) (lf 8191264189316566958122) (lf 3252619) (lf 3252619)) (lf 11543429164))))) (node (node (node (node (node (lf 548869) (lf 139649520484396) (lf 548869) (lf 548869)) (node (lf 32438747504683) (lf 9150503900445091135552) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 6272613637970259607564) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 7305766433879904206896) (lf 3178761) (lf 3178761))) (node (node (lf 24740957921293) (lf 128657088397396) (lf 24740957921293) (lf 24740957921293)) (node (lf 132504104607917) (lf 8486484175180238897236) (lf 132504104607917) (lf 132504104607917)) (node (lf 51683154018330) (lf 7305631310497920057364) (lf 51683154018330) (lf 51683154018330)) (lf 3342661)) (node (node (lf 99516339626117) (lf 954857684640120876) (lf 99516339626117) (lf 99516339626117)) (node (lf 96114251522628260181950494) (lf 6272523563778688778248) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 6493974574551758274586) (lf 15369789635) (lf 15369789635)) (lf 17046757502)) (node (node (lf 10805829787) (lf 102260353220662) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 7453232278088559411208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1144042963649282222) (lf 855777391849848868) (lf 1144042963649282222) (lf 1144042963649282222)) (lf 954868679756480523))) (node (node (node (lf 1204363) (lf 13690830902) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 8412724209487914467392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192781) (lf 7453232280287582666764) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293455) (lf 936856486981271620) (lf 3293455) (lf 3293455))) (node (node (lf 385031) (lf 131956025983066) (lf 385031) (lf 385031)) (node (lf 29140480991253) (lf 1144034160575987798) (lf 29140480991253) (lf 29140480991253)) (node (lf 1679517) (lf 7453277320681902964756) (lf 1679517) (lf 1679517)) (lf 3293521)) (node (node (lf 10604437638) (lf 1008900880974135340) (lf 10604437638) (lf 10604437638)) (node (lf 4362584112) (lf 8191020976244990836744) (lf 4362584112) (lf 4362584112)) (node (lf 15369781444) (lf 828755800259641370) (lf 15369781444) (lf 15369781444)) (lf 1116978478823964700)) (node (node (lf 87046201075363972919820304) (lf 1117004865827602486) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14027382921) (lf 909828288926007304) (lf 14027382921) (lf 14027382921)) (node (lf 2023635) (lf 936859778536783908) (lf 2023635) (lf 2023635)) (lf 1008926172627337306))) (node (node (node (lf 4630683653) (lf 123157785346106) (lf 4630683653) (lf 4630683653)) (node (lf 11812577420) (lf 8486457149184428113996) (lf 11812577420) (lf 11812577420)) (node (lf 6107619411) (lf 8191210129628363997196) (lf 6107619411) (lf 6107619411)) (node (lf 3178785) (lf 972886383914434622) (lf 3178785) (lf 3178785))) (node (node (lf 2214731789) (lf 139653412798566) (lf 2214731789) (lf 2214731789)) (node (lf 531458844581576726) (lf 8634085152666482901082) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 140202699612319) (lf 999880488116797460) (lf 140202699612319) (lf 140202699612319)) (lf 11543863340)) (node (node (lf 8043492070650799079562) (lf 98961818304564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 6272586614173472079880) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642341) (lf 8191264180520473935898) (lf 66528037642341) (lf 66528037642341)) (lf 1008905281906409524)) (node (node (lf 12013854883) (lf 1008926169741606966) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 5682263784414951669772) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986667575) (lf 118759605190694) (lf 7986667575) (lf 7986667575)) (lf 1144040758518464614))) (node (node (node (lf 1188959098322862084) (lf 139650862661696) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433767) (lf 9150611993433217990732) (lf 1433767) (lf 1433767)) (node (lf 14564368533) (lf 6272586620770541846548) (lf 14564368533) (lf 14564368533)) (node (lf 3244331) (lf 936859780147445834) (lf 3244331) (lf 3244331))) (node (node (lf 12013707411) (lf 1116978477548617756) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454618) (lf 9372026976508780085344) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025179297) (lf 7453277321781414592534) (lf 123710025179297) (lf 123710025179297)) (lf 14630469643)) (node (node (lf 88521223348365) (lf 981883680853770292) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 7674566185375712411656) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114734823) (lf 7453367399271520305184) (lf 17114734823) (lf 17114734823)) (lf 123154631229494)) (node (node (lf 10847144912193109417990) (lf 864793388808405050) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 43985633099844) (lf 5903633720499123699724) (lf 43985633099844) (lf 43985633099844)) (node (lf 8523792446) (lf 7453277332776530870314) (lf 8523792446) (lf 8523792446)) (lf 123155772080156)))) (node (node (node (node (lf 286739) (lf 116560312827956) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 9150539929242110165056) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448519) (lf 7231844329804901122060) (lf 14027448519) (lf 14027448519)) (node (lf 3293449) (lf 7453376415266868084784) (lf 3293449) (lf 3293449))) (node (node (lf 81000834017446539126980612) (lf 14630469718) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 8634085149367948017748) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 720657311219318804) (lf 122610245066907) (lf 122610245066907)) (lf 3260743)) (node (node (lf 954848892909928580) (lf 7084387488397454164012) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117039) (lf 7453115184498247565320) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007331) (lf 7305631313796454940698) (lf 15504007331) (lf 15504007331)) (lf 85771235541020)) (node (node (lf 10671579287) (lf 1116994970222805046) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 6494019600652427411464) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584153648) (lf 118758664650788) (lf 7584153648) (lf 7584153648)) (lf 1116998270033264704))) (node (node (node (lf 1597587) (lf 15033172022) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 8486529200181396406336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716473473078771728) (lf 7453250294686092181516) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3227925) (lf 936859785516154954) (lf 3227925) (lf 3227925))) (node (node (lf 81605370723245044590002182) (lf 126458870415456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557064724) (lf 1117015860944044118) (lf 3557064724) (lf 3557064724)) (node (lf 53332690034767) (lf 118759605043220) (lf 53332690034767) (lf 53332690034767)) (lf 3277151)) (node (node (lf 50031738707987) (lf 8634058105779951190060) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389089) (lf 675614713312362504) (lf 106115691389089) (lf 106115691389089)) (node (lf 531481937547378726) (lf 7453277323980437848090) (lf 531481937547378726) (lf 531481937547378726)) (lf 864785695783780396)) (node (node (lf 123708011454621) (lf 1008922871206674486) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564237449) (lf 8191210127429340741640) (lf 14564237449) (lf 14564237449)) (node (lf 1728691) (lf 122060286967844) (lf 1728691) (lf 1728691)) (lf 1117012562409111563))) (node (node (node (lf 10000375941) (lf 136351925076026) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 981896874993303628) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8191246158425383026700) (lf 14295916739) (lf 14295916739)) (node (lf 3178789) (lf 909831585313407038) (lf 3178789) (lf 3178789))) (node (node (lf 3288473609) (lf 136355548954736) (lf 3288473609) (lf 3288473609)) (node (lf 16711688377) (lf 9150621008329054142554) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 8191048005539336503318) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1138742)) (node (node (lf 18143888236557) (lf 7527136372163099492404) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 7305604282303086018568) (lf 14161584323) (lf 14161584323)) (node (lf 58830516477995) (lf 828753601639006240) (lf 58830516477995) (lf 58830516477995)) (lf 1080962875944468532)) (node (node (lf 1017911383730471075) (lf 1144034160575987766) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 113813212455107) (lf 6272559594774731063308) (lf 113813212455107) (lf 113813212455107)) (node (lf 139654621749478) (lf 972881984257245222) (lf 139654621749478) (lf 139654621749478)) (lf 1117024658312331376))) (node (node (node (lf 145136608681990) (lf 123158993305676) (lf 145136608681990) (lf 145136608681990)) (node (lf 62126769446929) (lf 9150639015030982262860) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 7231817312605183361044) (lf 52232641372183) (lf 52232641372183)) (lf 3211569)) (node (node (lf 12013756563) (lf 9371927859933582409756) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 9150639028225121796196) (lf 1564735) (lf 1564735)) (node (lf 15101206689) (lf 972881983183503382) (lf 15101206689) (lf 15101206689)) (lf 15033524320)) (node (node (lf 720662262378037388) (lf 8265123228703135580212) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565910645915652) (lf 792708304429416456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17114734767) (lf 7674755349754201849888) (lf 17114734767) (lf 17114734767)) (lf 128652189450294)) (node (node (lf 1035923583015338118) (lf 9150449853951027707962) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 5903651734897633214476) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114587327) (lf 7231979454286396899370) (lf 17114587327) (lf 17114587327)) (lf 131951865233436)))) (node (node (node (node (lf 1138821) (lf 125356405981236) (lf 1138821) (lf 1138821)) (node (lf 90068884532267570048622602) (lf 1053947873035206720) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 972865489837752332) (lf 14966972619) (lf 14966972619)) (node (lf 3244301) (lf 909823888732012592) (lf 3244301) (lf 3244301))) (node (node (lf 918820095354028164) (lf 15704342614) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3959873587) (lf 9150639019429028773972) (lf 3959873587) (lf 3959873587)) (node (lf 1794261) (lf 828753600833699860) (lf 1794261) (lf 1794261)) (lf 3195211)) (node (node (lf 954862087519248516) (lf 918828887755554860) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 864796144299262110) (lf 5682263782215928414216) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 55531981545509) (lf 720660609754202138) (lf 55531981545509) (lf 55531981545509)) (lf 85767678558219)) (node (node (lf 14966579351) (lf 1026926274868150326) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 7674611221371986198536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 111063023042596) (lf 974947) (lf 974947)) (lf 1008922871206674443))) (node (node (node (lf 872488965) (lf 16107044918) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 9150620994035402981440) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 7453277316283856453644) (lf 15101206733) (lf 15101206733)) (node (lf 3293463) (lf 999913478834339920) (lf 3293463) (lf 3293463))) (node (node (lf 1302663) (lf 139653010145376) (lf 1302663) (lf 1302663)) (node (lf 12148162708) (lf 1053968763756265558) (lf 12148162708) (lf 12148162708)) (node (lf 69825498701911) (lf 7453367392674450538516) (lf 69825498701911) (lf 69825498701911)) (lf 3309929)) (node (node (lf 85232590957989897410068490) (lf 9371954890327439704108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272032) (lf 7231799291609604079624) (lf 106115624272032) (lf 106115624272032)) (node (lf 16577781959) (lf 999900282681540634) (lf 16577781959) (lf 16577781959)) (lf 1053936880133685292)) (node (node (lf 123158188531870) (lf 119852807929910) (lf 123158188531870) (lf 123158188531870)) (node (lf 118760544960648) (lf 7674737322161552801800) (lf 118760544960648) (lf 118760544960648)) (node (lf 8121147495) (lf 828759099599880230) (lf 8121147495) (lf 8121147495)) (lf 1144037459983581280))) (node (node (node (lf 188423) (lf 12885606464) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 8265123241897275113548) (lf 11879702699) (lf 11879702699)) (node (lf 981901281160872082) (lf 999917873928060940) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162407) (lf 999903577860980798) (lf 3162407) (lf 3162407))) (node (node (lf 5436219409) (lf 954848888547098652) (lf 5436219409) (lf 5436219409)) (node (lf 32439015923739) (lf 9371999951612480929882) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 909809593067274262) (lf 53332689952801) (lf 53332689952801)) (lf 13691347020)) (node (node (lf 17594132414476) (lf 8043699249423435006004) (lf 17594132414476) (lf 17594132414476)) (node (lf 15235342531) (lf 693629116385280008) (lf 15235342531) (lf 15235342531)) (node (lf 15772442827) (lf 7453250305681208459296) (lf 15772442827) (lf 15772442827)) (lf 112155286749195)) (node (node (lf 55528894341157) (lf 1144037459110920246) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478226456714) (lf 7231790286609372577804) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 991350) (lf 7674755353052736733222) (lf 991350) (lf 991350)) (lf 98966515908636))) (node (node (node (lf 221195) (lf 131955086458956) (lf 221195) (lf 221195)) (node (lf 11216124835161333678096) (lf 981901273039814740) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711950553) (lf 972862191839690772) (lf 16711950553) (lf 16711950553)) (lf 3211583)) (node (node (lf 46732801122323) (lf 9371981903129110954012) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356211759) (lf 9371999958209550696550) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 7674737329858134196246) (lf 6913040483) (lf 6913040483)) (lf 15435874315)) (node (node (lf 4228128799) (lf 9371927873127721943092) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 936823494652755976) (lf 15369543875) (lf 15369543875)) (node (lf 17114685647) (lf 936836690403262496) (lf 17114685647) (lf 17114685647)) (lf 918836587893719098)) (node (node (lf 12416589961) (lf 9371954898024021098554) (lf 12416589961) (lf 12416589961)) (node (lf 13758980237) (lf 828747003226963980) (lf 13758980237) (lf 13758980237)) (node (lf 3195139) (lf 7453376411968333201450) (lf 3195139) (lf 3195139)) (lf 105564659515436)))) (node (node (node (node (lf 1138823) (lf 136351522422836) (lf 1138823) (lf 1138823)) (node (lf 102815948431523) (lf 8486484164185122619456) (lf 102815948431523) (lf 102815948431523)) (node (lf 1827023) (lf 909804095509135372) (lf 1827023) (lf 1827023)) (node (lf 3162383) (lf 909831590682116158) (lf 3162383) (lf 3162383))) (node (node (lf 253969) (lf 123159932829786) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 1035947767908483158) (lf 12550824099) (lf 12550824099)) (node (lf 1843405) (lf 7453250299084138692628) (lf 1843405) (lf 1843405)) (lf 3342667)) (node (node (lf 84023517546408279781031942) (lf 8043735273822407524396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019871287591070) (lf 7010429355525432049672) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 55531914428452) (lf 909811792090529818) (lf 55531914428452) (lf 55531914428452)) (lf 1008892084880637963)) (node (node (lf 53330676293661) (lf 112155958018102) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027382981) (lf 7305703361494888349704) (lf 14027382981) (lf 14027382981)) (node (lf 811059) (lf 891820483057057828) (lf 811059) (lf 811059)) (lf 1117009265149542484))) (node (node (node (lf 1409392645) (lf 112162668904506) (lf 1409392645) (lf 1409392645)) (node (lf 11812577450) (lf 9150666030031676768320) (lf 11812577450) (lf 11812577450)) (node (lf 1728595) (lf 936849886958714892) (lf 1728595) (lf 1728595)) (node (lf 3244315) (lf 122058139566174) (lf 3244315) (lf 3244315))) (node (node (lf 1695903) (lf 136354743648356) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 1144046255204073558) (lf 30239992635415) (lf 30239992635415)) (node (lf 105785658228184424395685918) (lf 891794097059708948) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3187075)) (node (node (lf 102815008776339) (lf 9150666019036560490540) (lf 102815008776339) (lf 102815008776339)) (node (lf 1597507) (lf 8191029983444245594120) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 7453376403172240179226) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 918833289358835764)) (node (node (lf 2885984291) (lf 128649974693942) (lf 2885984291) (lf 2885984291)) (node (lf 50033081294923) (lf 8191264170624869285896) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523800663) (lf 882806693175001126) (lf 8523800663) (lf 8523800663)) (lf 1144039659006836836))) (node (node (node (lf 1237127) (lf 126456722931776) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 9371927886321861476428) (lf 11745452199) (lf 11745452199)) (node (lf 5704810516) (lf 675621314945531924) (lf 5704810516) (lf 5704810516)) (node (lf 3309863) (lf 8191264204709729747014) (lf 3309863) (lf 3309863))) (node (node (lf 1812127763) (lf 8043735265026314502172) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 9371972933313251541088) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510215200) (lf 747680008495218710) (lf 6510215200) (lf 6510215200)) (lf 704519)) (node (node (lf 88521223397517) (lf 8043735278220454035508) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 6493974564656153624584) (lf 1613893) (lf 1613893)) (node (lf 16175161575) (lf 8191147090228696973344) (lf 16175161575) (lf 16175161575)) (lf 5771804683)) (node (node (lf 56628540203047) (lf 1117021358502264886) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 972858892767887372) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905708208312) (lf 936839988938145830) (lf 136905708208312) (lf 136905708208312)) (lf 112160655638556))) (node (node (node (lf 1269899) (lf 119860995244116) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 1117009263874195540) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 6493974571253223391252) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 10182836931262867980292) (lf 9150395803058917769260) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576148511) (lf 5682227753418909384712) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913024067) (lf 909809595080851478) (lf 6913024067) (lf 6913024067)) (lf 16643981319)) (node (node (lf 6375596059) (lf 9371981916323250487348) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 6494001586253917896712) (lf 15369674949) (lf 15369674949)) (node (lf 1144046262452797614) (lf 101166210138148) (lf 1144046262452797614) (lf 1144046262452797614)) (lf 1053944576715079738)) (node (node (lf 12349390984) (lf 7822338327135587500096) (lf 12349390984) (lf 12349390984)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (node (lf 3260675) (lf 909820590197129258) (lf 3260675) (lf 3260675)) (lf 119858310889516))))))
set_option maxRecDepth 524288 in
private def p26392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93403b81c1019e00dc11a8f65042919e67ed86791e8b348c6978bff1a52016412a8075046a3d1233ccfdb00ee05f47ec817d00ee095433c8de719ce0b540e080df026e3f867aa821a9fbf139c78bc18d09a119e612a817d1e2e037c33c8fdd972a033c76a467984aa01640be807705aa19e278bc25500b201dc6718bed05aa3b2411a8f17042d3f6e7ed8d23058233327edc07702fa3f5c7eccdbb1b6a336c613824f05aa037c11a8137042e3d567aa86409faf01dc02c82550582339c59d8ce317da033c16a81c1006e086c7b2c6670d7a182c033467d8d6219f233ccec9026e3d9432f430784aa05f416a8ec9060e196c35e86789fab370c7e9c2c119d11a7e33f869e9fa31afc31d4ea79d92082c7534fcf8d7a1b04329865b0cde076c0f18fcd8a8209ca7e5c02f070d3f260c481209f8f06240614e7f810239fa7e2c5c10b453f0e1318586890312042d14fc1847203247634fbf80b2078a7dec0d7080a02ba312c625015d3dc602c8f709f77103c0614fb9888e3a027dbc41101853ed60de81e09f670a040614fb1864a068a7d7c2c11d913eb634486069f573b8c3454fa9829606c27d3c23104e13e9600280669de73bcc0574fa384a23b2234bc6c10d2d3e86040825701850f5e04183d680d70154057861f0d7e181c03580051d953e7e19981b09deb02bc77a811c87b7020c1ed4f9b82fa01dc7cd4f9d85823b527cdc0df05823c927ccc21b001e04c27cbc5c70b453e2e7c583da9f2b00dc0474f93819e101c2fe4f91880201541a383929f1f033c205852d0bf93e36350842a9f17009406146298c5202ba7c4c0af0c3e1afc303806a9f0f135c25e4f8580aa04727c1c2f103453e0679486a48bfb01542fe491585860af42d1490f8c3e02ba481c90f122a0c044814ecb9d96078a7bdc0551ef53dfe79486709efb01540374f7b8076019a7bcc0cd049a3b527bbc05500d300f40344f75864a09da7b9c4d7085d3b5602a8f030d62197c0f0800f000a3b52781c0550c1e18dc7814ef39de6079a33dc6bb0cf53dc606f817b00f20b5416081311eb63dbe77b863e9dbf00540578edf0bed3db6358866a9ed709742c34f6980be065c09146858d7a1a127b3c0e31e6d1a4e33f86929ecb1ac43214f638c4202ba770c2d5015e3b840984e87815e10bc743861e9ec33cac0d14f5f80aa031404580691ebb3ca430b4f5b81be046a109c2d504253d6622384ad09093d5e03c8212834f02bc25781a69eab1aec334461d8d5219fc30e4f5381163d4633586b10c353d3e40d8f4d910e03ec3f64f4b9dee199a7a4c627015d3d1e14882aa9d4b198c75282709e8b070478ccf191d913d0e2df8f41896e17a279fc191064117562a185d49e7b0a5c18082da9e770a4416d4f398826030a18dc0b106353cde02f819502413cd619781b09e670a441544f31842a02bc76f86649e5f1afc3314f2d8d7a196a795c64b1e531af43054f2780b23c72792c057015e3bd408f4f2389e206da790c0bf06413c7e3328efd04e53c7601c80668c2b1b0430a4ec59d8a09ca78dc07900b207047868f19842a3c5e32c8f158d821992779cef30cb53bbe02c8f0c8d1b032411c82728c0701f402580948beb195c32f85f50c06181c3488eee8c47188c05745fd815e187c31185f50bfa181c3468eef9dde01aa789c0af0726188c788c6bd0d193c3e32f86b10d213c360e081e29e170654784c05f024d3c1e0b381b09e0b0d1c23783969e07019c001811a9e03022c1388eff8c2a3bf6360866e9df7020c77cc40d01853bc677880ae9def1af43194ef58c663bce35e86229de31894750811a8ce7180c3394eef800e0e4a776c07d02ce0c6a775c6bf0c6117e602b85f89d8702bc76186069dd31aec3204ea79d4e09c2768ced10cad3b9e0bd811a9dcb1afc32b4ee38d8218f2344c6bf0d113b8631e8edf8d82188276ec64703493b6e0d180af1d86191a2fcc0df015e187c31086230bea17e42fe86470c7a18cc0d28133095a047276cc0e302413b5e31a86bb0cb93b5608d80671da718c4768c6bf0c0d18b6360862c9d9f180c32f4ecd89f21542765c65f015e180c3134ec983820782763c2711d8b02bc3368ec38d7e187a18dc04f01290c662de85e6829301fc0a441c9863602f418c41c7838e07242d84ec18b923afe16785dc9d7b11d42ed4ebb84d60c9a75cc44108b53ade0cc831d0182134275ac5c10bd13ace0cf83289d6303c407785b09d5f0b9c174829f04513ab6016802f0a253aae0e6826304513aa612f822894d3110422c4a67861a0b9a266c3530999299616482b294c7298c53285410a8e29aa532ca730a8629a2531ca6714ca15145314ea78cae3a9635f866c8ceb1afc33a4ea3817e06ca750c6bb0c693a7e14c82b29d3b02d405d80329d37018c2ed85cb07393a660c481b09d2f165412e8e95883e030a749c0e908ad3a462088e8f831a132a746c18903651aae35f86aa9d17038c0874e8988ee1782743c6bf0d413a1612e8584899b020c20a83d287df020c1a683ee8993133405f84c89d0706342748411099d0fbe1f7840d07a53a061e184829cff098c1154e7d838a089a73dc3c3091139e629d8e70886710cc0614e7781e2051a228c5bb0bad113e2278451006539d62eb859b0551164613685909ce70a5c17882d89ce3071412f81ee9cdf12b4736c4470905) (q (ReplayFast.packedGroup 6 0x65c6fe8d8b0c823f02780cc2f193e00fc6ab8d29029e034c03b8f010472362a0f1cd57064a34a40be824f1aae034c694807700b2017c6c58dff037a078c0718121032e37f43208ecb0a5a37dc1d48dfa8c831014205864083c7012c6c581bd1bfe01f46ab80d31a5201dc64f80dd008a078c1188603094e02620f1c05904e23b1c33886bd0bf6194c32d801503b6078c1c585191bee0e8c6fa464980b2199c7e78664834f093c03c81c10c7a069c3248bff1a2208d47a9c2150cca1b04337866c9e33036407186271dfb3bf40a7814d17b53bf66098151191119260e0865d049e01e416a821b0cca1b0433786670d7a194c3368c1301923a340a88649009a3222746c07905aa086c33586b10c36189c001808a8cdb093c74646498296304c0a88c8901c604341528d4d008207620d3c1a7038201e41278d1f046619b410a41a7838201e4127817d05aa086c33586b10c863bf4313813501b2199436086490c42070403c8059049e017c33681210466065c6a68da901a60c940d34efd8382052c30182310cd93a466b0814d19553a36069832504e119b633286c10cde199c35e865b00b2093c0f1866d01ae034c6b78e839ae60e9c2968d688cdb093c1388273064a35cc296858b1ad20e9c6b7465f842a199433586c10d6219bc30d827101160c8c7d4465d846a08cc60f463d80be0624093462780f205f416a8fe1026101be1278db51a4605f416a806f1aa20c9406982d5049e189a31ac4d71bb518ce03c864d0c921aec36086690c7a3e62313c0791b0606fc1198ea50435187e77e866480df01e402f81890242009c00c80d901c632640378c27019208d401f8151057b3d4c10b406f80de3a3424f809680df01e415e406980d201bc6e68e091be234e403b824d0c3e366c72780d70466392478d83a70a5a391230fc1c1049a366c72782331e3614b410a8e450cca0e9c3608e490cde162c139406f80de34bc6dd8de719ce01dc16a82550382086c33384238d7a18cc216406f849e01bc30f86351a52338c617807702fa037c1608d8b019201640de82390082078432f86570d621afc31386010c3618dc33680af002a023c08f82730712108c320cdf7074e37e231ac24f00f2070431a8ccd17da0b5410d86670cca1af436086530cb619bc11a80c90382016466b80411e1a09cc0ed854119fd18d616081c100f20164127863517fe08d478c46358582070403c8059049e0b547ee461f849e36d46918cdb184e01e40be82d500ae037c0648235042e199433586c10d6218843378643015e04c40a5814f1aa209c419181b1031a376c7de840b1bae0e9c6e9406f80de187c6948ce3058210b431a86bb0cba093c02c8fb51b15187e127861f199a0b040e0807900b23b2432d86bd0cce18c610a82331a3d187e0e0807900b2093c16a821b0cce199433586bd0d821ac432d866f0c86187c06b8faf038201641278cf919fe0e9c0f1852d19e9187e16a817d00b2093c76482c11fb23f5c23ec23f0c0510b60be805905823d6a037cd2300de035c6eb83b11bb10b0e2748e9080df336c06f817d1b6a0b5403c824f00de0af60a581310c821aec3348f9480df012c03e824f0c06025c7d282310cca1b04337827104e60c8c1928d510372377421b858b1bad01a60348dcd1c1234e46f88bad019e070403b824d00b2070c10a86670d7a182c03742759f7a101426b861f0d7e191c35081a904da10b20e1c2331b3501a60348dbb1b6a2e1c6918cdb049e01e416a8055019e05f406f863105860af413a813708f63a0c6a883250386376c23e86650d82192433b81a9060a13542f184c888fb093c7d241c381be01e423e8f650436070c2d14e8388f6033c02a8079049e3e9433286c10c423f6c0578ddb07fe3a0c7474fdb8cca1b0431086670d7a18cc7f54fa580f23e5610d81bf1b053d9633386650d7a1b0431986211fb509d6067805505aa01e4127863f0c821af435d860b0cd209d2781c05500cd18c60be80cf00aa0b541278f5b0c621afc303805500f23c0c358866b04eb3e9410d406984ea016412a8f65058233346738b3b19c601dc0be80cf05aa070410d86670cca19ac35e86c10d62182c310866f0c8601a467e8f951fb3335419282710466335a7cac17d031a3e5419181b11faf01dc0a581670262037462e4f95819e095413882311dda3c9c62e4069819e02bc7de840b19f233d41cf806919e53d9612a8f6516a234bc66680cf03023b527b2c25500b201dc7f1817d04aa3f646f34f45831a139c0d946798b4a157213acf650cf211ec7a28fd71b7636d45c38d2319b6309c127807905aa0154067817d01be00dc11a82170cce199433586bd0d821ac431986210cde19dc30d80af1f2a022c0a5814f1aa23fac6ed8275064606e4741c4e71bb109d6127830504ea178c2118e831bad3fae0678055049e3f6e05784b902393f5e1608fd719993d167b28f451eca01dc0be8fdb1b7636d45c38cdb184e093c16a8055046a085c33386bd0c663d6a7f4c4e703713f6e0be807700b209547ed8ba11bce339c61b82d50382037c06280370436199c33286bd0d8217ec32d8621002a07a40578fe7867e0e2c29583ff1fcb383c1cec06307393f6e12a805900ee3f6c7f1c2d503823f7610d86670d7a196c7644fdb84aa05f47eccfdd19c53d966e68e091a7237c45d68c4300b2) (ReplayFast.packedGroup 6 0x146a7cacdab0b1614b46d383a71b41069e0e0824b0cce3cb40f085c50ca618bc7b6805900f2011430081d9020213fc15381a6997b33142c5852d19820e9c65e4f85838201e40e1830585de0ca2092c3051aa204947c28b869f273ca47be4f8f82e6053401c80669f0b3e141198d829f0b092c0698d831e4f06fc01d8f269ef312bc2414125860a3544069824b00d204946138235029e360c6eec041037e37460458f51042904966a880d302e637440928c988cdf01e411981bf0385049603e824b00f23d9c6c18ddd19b608cc0df8057042a3c543378f6304e604942c581991bae376c1d3840b1ba537460698dd09ee712e408e4dd18496360c6ee8233037e011410a86671e2a194c33781db04e614646e8430580d20c147b94dd18b1637427b9c2ef184e3dcc6c14f758c76185a7b9c0c9046a066c03c81bf1ecb0ca40e1435186a20d3c2d84f6182fe1aca7afcf031da63a32182cdc3060a2e1c067806903163cd47af862119313d7e197818b0362052c7af8f0919b53d7e01c80dd02f63c0c30386091dd618b408d80ff1ea70a3c1544f35819e092c01d8233037e3c9e10a86670c773ca4781430580d2062c31d830519313c763298666860b017403e818b0496360c6ee8233037e011418282150cce3c54329866f03b609cc28c80d71ba337441d68dd69e3705447874621809e1882787c0dd0c4d079e0f38f0d9e1e0e4a13ac0d704e93c160c18f649d4f016475345f982fe17e20e1c24b03853b2e02c8eca9de701647794f0180f63e4a773c24d1f1d17d602d85f48c4f094c313430780b20c1a109c07904253b2606884289d5710147b9490f84aa3e6a360c4091e091afe03a8f5e8d7b018c7dd46bb82ea3e1235cc1751ef11ade1288f1a80db0154036413180ee04c20f0c05903c1023e03a808e843301e410c421580f20852099c077026504de03b81368727016c1c9408b80ea022a1e5c07b07950e4602d8390872f016c1cb439580b60e5209ac0770269079602c81e483d301640f441e780b2079a08fc057023d047602b811c8237015c08d43c980f60f22046c07501190f9e21383e6843701e410d43cd80f60f3210bc079042d17ee35e85fa8d6b1af435a46538d7a194a317c6bd0c5d1ace35f890e8be71afc2f946958d7e1a5233fc67f0d711ac633f86b28d5319fc35446878cfe1a1a357c6b10d6d195635886548d071aec357464d8d7619322fbc6c10bed194636086828c0b1b0432840158c0a0052300c601002917fe2ff80148bf717ec00a45f78bee00522f9c5f30029019e066805500cd3aa616a817d04a60c0a752c0591f453a3606f80571dcd11f60b9847c9cfb062c79a4e798b963af273bc0811d5539c60408ea887a7020c1e9409980fa0262726c0611cf10f5604183d487b3020c1ec41ef80c207ba117c081045d089e040822684530204114422b810208aa335c0811cf908b6040822c812f01f404b409580fa025204dc07d0135048e02f81228ccb01fc73b414780fe051a331c5cb0bb5195e0308e708c77012c310c1671d190c162c58dd7057b09a479c412580ba02be1ff806f84d2030a034c06900de3734704863d1ac634e46f880af175a04943188cb483873a9410a412581a605cc0e08077049a016406e814d00723c9c30386bf0be618ec32b8015024a11f2057ce090c7a358c0698d3902e637c40e08077049a016478481971c9a02bc31086c10cca070c10a40af815e3ef42058e49074e39120d3c4450b4504960998f0d1d9213fc22582d7024317142d1406f80d201bc09081251a5e36ec6f38c3700ee05f412a82d50382086c33586b10c86069c0f18662824b093c31e81251a462ffc6948d1100ea08d40e08f52824b05f415e8125060a2e52033cf6100cd0496127805f03823c6409242bd80ee093c6da8b871aa2309c16a80cf029e00dc11a82bc9db32c8c0a88b0e8cef0624093c05f1db1048603481271a5e36ec6f3807702fa0b5412a81c1043619ac35886430242198e6ae847d0c62329a23ec07701ba0534098412180be0624090801901b211f2093c06f00d2049c6948db5172a05f431e83059aae0c94182865b993e18c6071860b80be0492182c0cf029a3d84793412780de01a4780805f1f2a049c5a883051f3231ca182c0cf038201e41278f270c0e1afc3318630824f017c1828f99024d0c16127807903820b5410d86670d7a182c02c80dd0c4e05345b280cf1e39049e127807903820b5410d86650d8219dc33786210cce1af432d817d00b2017c5918c89019e0c940578f0d1eea0c141ff852b0b12178c2c280bd024e04827cac24f00be2e1c6918d51019e05f416a83251f2a32647ccc0e302493e560a6863303453d6e0678f2688fb01f4313814b08f93c0631e80689d1b01f423ec097093e06ca093c0d900320b5403c824f00fa086c313866502961b0404a866f1f4d01be034806f1a5e36ec6f3807702fa0b5412a81c1043619ac3588643024e30dc0d381e31aba031c0a78e8d046e364a0f1c05f1f91069e03b80d901c604c40a88ca6824f379c12a807703820b5410d86650d82188433386bd0cb605f40d38d5d00b2017c7868e170a5a383c1d38e1301aa02bc2028e15032e049a0d3c05f031211f4090814b01b2189a037c069049e01bc0d38d2902fa18f46ab832503c630bc694807700b2017c78080e30242))) (q (ReplayFast.packedGroup 6 0x1940d38dbb1a5e379c5d086a11aba02bc70980cd02e609440e082ef197a3c0c3038ee51e5e3a94777821b052e1714163807701be329a65ec251038200d401e8e0d07f202641189000994f09440e080591e06181c77286b30be63f9c77740af819a05cc03e8cbd19ce06547b38ca7007205cc03b8f8f064602ba65ec0df00ee32f401e8e0d1f82094402c8ee50d663bbc1ff84030a5609bc7074cbd84a2070402c8f030c0e3b9435985f31dde0ffc201833f19791a866f38f5b194e00e419786a11c2d32f62958fe48d43062c128807d00da181c77290091dde02e465e40af81a2094402c8f030c0e402435980b9015d069e0328069034e36d45ca8059049a033c69f8c9f0d4237e47e7c04f0c811a867b38ce31a5205ec03b807d0d421acc7e0c6071ef93d6e0c586209a7f34a417780dd007234fc6ab814d1eb6181c3048fd10c5a3e3623e80ff1c2b0a4416c4d3f9a52033c03b824d00b201f40c5832f0d4e338c0bd8f5b0c0e1acc1ff826901860c7c03185ef1bee102c6fe46a783163c22350c6a70806018c6fb464182da0fec04b4365a012181a0d3c065034e2d4479a8d1e85b70a5c16d41a78c821a840d38365009e3cd47fa814d19250d961b290028c831a840e0824b00ca01a40e18b511a22062c19781b10c42052c6398f090072333406d8f351fee3d6a032c64100ca36ec6f3825100960eb41d38e0d1c2e364c7078519009214b41a086b71dde08c432c80990ca20f741b640658c8201941d88dfa80cb19043508065074e352468f8d3f046614b435b46a1824a348a320c0690c8236ec709807d00ba02bc69780771bce09440e080590096385c7c68d5d02e603547e0823101320f7476586b3197a1a840cc842909ae3852057c405015e066470a4fc184a2070402c82150d6e3c5465e8f630332101470a4f8d9bce09440e08d2f03160cbc73e816702963c246538ce701ba05ec7aa82d31f313d96237811e997b14b47f18e0e8c8301a465e8db50c8237e276ec6b31db91a9e2028f8c8c83035c6948077049a0164025805d00fa37fc6c5858b1eca08c404a809907ba1a9c6ab81731ede19047c6c0af033237f27b7c6b31f191a9e0a581bd0b16035c694824d03160cbc0db8eed09aa3c2464f843119c6037435286a30d4e05ec7968ee30ce604c40f08e7304ed3d960de824d04e619c43298f2d1f7e14b46fb83a31bea012428c81da997b01946918d430382035c6a48d1f0b1632f2032c065034d369e134858486cb08c41b241a780d204940e181a71fb607f2661c3ff080a100c5df8bb50332018c0374cbd84663c7a25ac4b5095e04747b781328cbf05cc3348f151dd219347b18133034a0ffc23d84af09aa2efc0cc84ca884b0ffc66084051986066403742759e162cea0d3c1c10496069c10a8233046209d45ba43659f7a025213ac04b1f81069e069817300b2092c03c86691e2a3ba43268f6304ea069c591814d01ba11f40d2813303460b4c2578364834f092c3338f2d1dde0e9c0d38dab0a5a36820d3c24b0cce3cb477780d3038208cc78f8cbd029a03740d3427584960164069807902e63c547b186690c9a3ba413a8b231776053423e840503460b4c1b2cbbf0646109213ac1c1049619a477480d302e6016403c804b1f9e0d9478f8231046602646498da707ba11f413a82d31b5210962f781c886cb092c3338f2d1dde0164069807902e63c547b186690c9a32f40a681a5084a0d92137c34b0739070e09281c100f201a417781c3019e09bc32f8f64a0173c0c01b8c3ca01307047979007843640161698316a007033c0e0824b200308547ffcf930ccd3e56295839d1899197e09281c1038601a40c5865f04de3e5232fc0cf049601e411a80370cbd3ff66b4852b07393d560988f5504353e9e169813084df09bc0e18f351a9909be0e180691f4e033c177826f1b2d3fee0db8ff9894206c27fac1c104963fd41198c9301ba3d6c01c8ff78c0e1824797862d04363ccc07f4ff5819e07041258f27042a324c3338f291eb50d966608da701ba0d927f9cc511bba369a786c52d1e1a3bba7f8c4031ad138a671a852d1c513f7626a81b684df0ca433741c380d2070c064826f1fba304a7f7c52d1fdb0d041c94fdd81923e5661e8e83865e3f7473e426f8386035c092826f16ca35bc6a682331d061ada137c06904de035c5dd8f95174d3e8e27781b49f2b062c1978f8589de06da401c40f073909be7d180690096062c0fd832f1f0a06dc137823f0132200c21b85949f0b0cbc11f87f6838704940348f8503853d9660982351ec9312e0e0865d1e3e092c10a86b71f2a377462a86490b16012462883ad18953fae21d85949fc709a47f0c41d01853f760c58fd7894206da0e1c2ef03820ca403c866f038608d460f4f85824a01a47c28fd716ca3f6e11f816d0c053f5e0e0807903163bb40b3823103860c8c0d84f85824a3e147eb8b649fb310e42ca4f1f84963c7c10a4fd79912037411f8603029635341b2c1c1049608cc35b836504293f3e02580790646070c7e4c2311f83180c7dec4a701313e160348f85174e3e9e1978fa69f6b17bc7d7c269063d3e9e0c5816b03610d960e0824b0cce194c3178f6d00b201e4022864906c93e167c28fa3846205ac3014f9b9d4a3b5c7464f9984d20c5a7c2c0691f0a04921b2c0450c02076c08084ff06ca) (q (ReplayFast.packedGroup 6 0x3d8c7bc81349a47094409281f71b2d19ee04282510382052c0a78efd16ca358c02682d50436199c77b8653085a335478c810d1a9a0a94020823703b110c60e0863508622eb478d8f71164619dc59d443184a204946cd825103820b54313821b01b2199c79681e3086118d604282510382052c0a884af175a3b6416a821b0cce19a477b867b085a18d474c8b3a895f354412881c105aa086c33386691e5a19ec2188e99066618d4655443183ee3f547524219842e09440e0807900b201942188219063a348c5d68b0f16ca0b547b8807d0c66086c59d81a50cd23c5402f8ee91ec604d41ff84af177e065c12e80c29a47085c0328d510382189c7b880d90c16309e0fb8ce8843310c410b82510382019410c8bad161e0b543138f710436037459d86691646062433d81670c6a06c210cc431042e070410c8c430c4e3dc406c81e317d90866218821700ca07dc10c8d23184d086603281f70862085c10c8d2382ce336e70f81c10c4e0374655443180ca085c12881c100f201640a5843119b60c746918bad161e2d9416a807d029a086c59186671e2a013c77b8f63012e10b41ff8b3b00be030c0cb8bbf080a0fec5dd4d239a4635760fb8c3c9a470c740a58251038201e402c86030462085478a8f631a4635460fb8e1e9a47017403e83ff01860704128814b0c0608c410a86671e5a012c04b8d2307f234fe12881f71b2e38d4712851900923132691cd23032e07dc71984051c5d348e75281f71fa5339e141860299b710c40a5821704a2070403c8059184e2eb458782d502fa01f410d86671e2a3bdc7b1842d07fe2cec64cc05f1f8d309e10b8251038201e402c806500ba309c62182d502fa086c3338f151dee3d8c21683ff17da062406182e90da1309e12881c10c0608c410a86671dee0a0c74c81f71c3e10b4674465d82fa05ec676443184ba019218ec17d02e6358a13ec14b0c0602545b2804f029a2c8a10cc065043202f40d8421984fa0ccc61e8603174d085e0328d231b6a19745c38219184e085c12d831d1932354466d843102e6031401b8f030c0e18243068fd10c2a193404581a50462081c1458131026a164c0708dd709ae120a66dc32d1b8532660328d230cba2e1c10c8c27042e0c7412d80c5006e0cc40c58431015a3c0c30486110c2a1aa40458231051616242c98dd71fba10ba218c0651b6a197410c8c27042e348c2188b868ceb13dc28f4431863a03140928d82863b052c0a78d3f1aa1085e32e8b870432309c0628db51a46373418e8d231b6a19745c38219184e031401b80651e06053c6a881511932052c6e6817d05aa094c062805500ee181c3088f2f0cea1acc35482170462022412e86350516162421885931bad10c620284311bb613540c681b48c6b0c8c1998ea90cee3f5210cc06500fa19745c38d231b6a339c6a880cd04320c746e6825b0c6a00ec6c14635819a05cc0338f030646181c3068eeb1fa219340d2863519b6037c35d8131026612b41698ddb03320c5a31ac05f032a0af40d386351bad1aae02a8f790d650c7618e86071e06000c0028626863b0b541298fd11e5e364c007821a843303340b9814b029a32646c1804f037e00ec04a80971e0608c43038f271e5e1aac12480ad04a608646e682d302560a0c18e81991bb607242f184bd09ae0fec6eb431d863a178c2f783fb1bb63e1c6eb4ce79b86357432e8b8700ca339c0b38c99007236ac6ddc60700d936ae69180dd066636d47e88d931b9a096c0c586a719b60c5c0bd8fa69b270b540be81309abb052c673c0651a4636d432e8ce71b9a34fe1988d2f831606c2673cb871b0600ec12982d51f4a32f63338ca79e5201b232ec65d1b85315618580c298a306640d34c4d837e085478e81da9897043c08b80e7056530de2c285831743142c2ae46a186820e422b1c563018519760fb80648c93102c76542bd832a017c15e403584a21adc77782311d9e0254307803500d90e3e01b814f00cd069e1348e94815f14142ae40698a1614fa032c1fb00d201940578de71d06069a0e1c0c70c1a193419381a2834f30dc6dd82511a5e35740a780c71b26049611b8ddc815f019403480af024a069c0698d29038209345ff8235042a347c02086491a91069e0e181a7185e00dc0a7817301a60bbc0338f030c0e18247e8862d071e327c7b38ce301be1ae47398130871f03747c641a7849a07041c78037034d0e3e79a8c1e84e7070402c8f030c0e3bac77286b30be61aec77783ff067e0e3c7ca41c381a6070c617814f04e601046c5461b87ca0232139c24d1bfe362c0de82390116185c30d86531e5a19cc0ed8fcd1f7d070e069819b0cba070c35082731ece2fb40a78c4a8d432c3c59d803f1ece2c8a32ec1c101a6093402c8ba10d42197462583a70d6e053c626852d18a909ce1268efd04e6307c01f8c929743037c03b80d3161e08d40a7865f04291a860e080d3049a197478f86a1029e37747f9858b1b551a866288c1f04663c7c2c58c5484e708cc6ee804517b5070e0e080d3049a069c60f81c1049a08cc10a864918a9069e069814f046a3742092c0af049a019403481251a522ffc6888235019239f468f814b1bb90496057806500d2070c6178d570192093473e8d8b029606f411c80410116185c30d86531e5a19cc0ed8fbf04e615046ff40af9a4604946da406580d2) (ReplayFast.packedGroup 6 0x10b47a5821a834f069c74881a7174e052c31a81251d32339c1c48c42824b07040928c3d0c0608c410a86671c3e108c67441a7834e07dc0e1cb23029a2d920d3c14b069207dc092cbad167604661608f9a816f085c03280b7023204946f5832d04b60bbc694826b04e6327c7b38ce302f6037c18d8c2f006e3c0c3038fd1034e04c416981c3062e062c6ab41a7865a052c0a781a68637327c7b38ce301be05ec196825b009e362c0de803b1ef63d7c30386090c1a0afc7758fd10c0a193408e81d9026204cc16983170332062c6fe8d57054f12b40d241d98296025411882ab03b109ce01c8f030c1218b43038fd11a5203746c5827301fe0a9c18d8ce30d4e0c746ab82d308f90c6e01c8f030c0e3f4406e82ef02f60b640984273865a052c0a681a79a5e355a092c0b7042e04640328d291be2069c61780371e061824316861502fa016403b82550c0e1acc7728f9d19c6362c0de8fbf024a196a0d3cdf1034e34a20eeced103c1069e03e825502fa3e74671805f00ee01646c58dff037a00ec7bd86070c123b9435986051f7e0ffc2968df704ba030c0c481971aae37f42028df90b260e7c6fa851903b608c4145832300ce3e3c0a5831b193d046605b8065172a03860fb8dea816f085c03280e1023202dc69a825b04a20cb468f8f7b034e181c0b89008834f096c128807900b23c9c7bd82310c0e0a2c3599009034e06646a340b783ba02dc6cb817302e2096c1288f7b0c0e40241988d6083bb02dc0b8825b04a20cb41b240b7816e09cc0ee82ef04d630f46b08327071d09ce05b81dd04b60944198818b2012181c80541dd838209447ff821b05a6096c196831d03ba07041288fff042a09cc03c805906e2181c30686b3201219340cc8d4d0716335c25a8da884e7094403c803b046e2fb460980df04e50dc67bd8f03006e307a0eec32d04b6062c18b40b786e209447be860703823cbc10a823104360b4c306864d016e35840ee84491955077612d804f012a052c0d183230cbe0c5a05bcf7d0c0e09440e08f2f042a08c410d82d30c121944302862d00b201e43598fd11dd601f412d832d063a0a2c18b81c9016e066432f8425007219a40a5814d03ba3532334c0dd0266112466a8f731ae107763348231012a026c02883dd0a520772334c4491ae5077606e81c103ba03fc0eb856111e507760a681dd1acd197e0b6831a896b069406f84b4884b164c212437184b60944198818b06cb0d947be42ff89d206da08cc0e10232085c17f8bff04a207047ff8215046e347a17fcd3906e20bfc303866885ff09440e08ee51e5e3a9417f821a86e334e432f8d1104a207041b886690c0e18347728f2f0c9a3a947c1821a8cd33dec68f437184a207040a58d1f1e4e3dec118860901360254302865107ba013c0288c731a7a35240eec03b0a32077407d83708cbf34e41288f9d0c7a333232ec03707ca3c0c27fcf5d01190e2e60f814f1a990b161628c3c869306247cf42c797da3c6c62e41259fa20d2208cc21701c204941c581191b3609440e08f7b0c0e3b947978ea51dde086c2e282d7058d112612881c100f2016406e8039029a3c0c303860d1fa217cc3268133034a112c355438b84a2070416a8fff04350d2606e81510be604cc046810109fe0e2c225836106910e260e08c3d0cee0b1678d8caa824b09440e0812519da0b5410d86671e523dec66b412584a2197476a82c101be366c1288ed50582070403c805900763dec3038eeb1dca1acc2f9811d1dde0ffc19f83890a560e7472240e1842e019407081250431069e20285931a8504960d38275174e09441628b0f08622d940a7812516e910c6196818b068b3ea469142c5865a037c0bd825b04a2070403c805908622d941628f5505a6197c10a823105160c5c0cc8bbf0bf210142c98bba858b0cb42188b6500fa037c0bd8251038201e402c814b04fa05341188b2316ea085402786671e2a025c77b8f631d1a047466182c5057e2eec1fc8bb3009217ec22483450b4510c60bd825b0316348c0a58c27031601f46618fa31775069e0d3843104a207dc35b866899fb141429046b7829e3582218c251066207dc2188e99029619a60928d968863062c19882511f5204946918cd6834f10c40d38668863b065412d832d062d069e2188d5d00ba065403e831d02e605fc0d38d70863b01740ca825b00fa030c1ff804b04a2070403c8059063a3d247b6821504623ef2334cd5d03ee01f46a8805d04b609440e0807900b21adc3348cd51b06066467e8dab1e9218947b6864d042a068c0d282310646135c14585931c5d36ae0cc8dab19f919a60fb807d1aa2017412d8251038201e402c8d611b0602fc0cc8e330bf219a420282151c5e08c42c9828b062230da6d5c40b080a33d41d38e2e9b07094403c805901860ffc61383231db51ade0fb827d04621adc71483a91c6119a63348ee901be3c140994d5182e605ec66a443188620cc412d80ed83160c5c0f180ed05d5309e12881c100f201647a48f6d200d10c6218814b184e348e0c5833104b609440e0817b01be18ce8028f548863062c12d8e7d19d209440e0805902f630f418ec05d00f201f430180c304620ffc79840e180ca038410ccb5103ee34d2070c21704a2070403c805900ca0864218831d0cf6348c5d68b6505aa189c319821b01c206943348f151dd2)))) (q (q (ReplayFast.packedGroup 6 0x121267fc2f1065133e601380b1024530060a9814d180131b6221845a97f331b40a98bf899e705340a78bd4982f054460b4cf189ea168a676cf771da6046a674c0510131336e10582d88397072c0e685b099af01ec20486b299ab03240698b00999f08f404c4ccd8316030a665c18d0185330e2218484997b13e428f4cb597da030c03f82ea993f0f841ef8bd6991309b4193431d863a0e4262ec03707c20232626c23501163d447ab4c438a7607ba613c17b01be04c2609cf8108552fb6040826101852ef606d80df178d2c8e02b8ef491e706fc11b8f568c3f092c138861f1ead03ae0c780eb02451ade0c882e104c20c5a355c55305de081417245978b2e1792353c41f1d090e3e177838e8cf713dc28e467785060cf208bc2cf0bc1044608b8019022119a61be85208ccf098418f46658bb6197e2d285228a4f16b4293465b85320baa329c22305d519261bf8520890f12c4243464180ee01ec1c546358b6a175a319c2890679189e22d86058b32175a25ac56f018512be08482b6891f03ec0ac44498a0a148a218c22305c90b7614882dc885b0b2474f44258b66175a211c2830669055e03b8075033e055a1c7c19b066d0e3627c85548717110c244438980b21a447888ecf0c46002c7df437180a2025a1b2c37102f60d921b8c3711996060c69d4371830205f40c28cce86cb05fc0be8cf086ab0d1c19f4349831a3eda1a2c0cf1e050c0e12783251e9219f4181433f87260c767d68f02858f0b1c5b280c518250b1e06680c7161d0b16025809684fb09742c984130b0109d607581e284e7123c332421b83020b0408d42198b0a01a60348582842f10442684215842a10142058e5a842b39942018e5e83870e740d3c5310a6e16c208cc17f0c91038612d828a816f0d5c1aa85b080cb01e41298ee0806b019410b80b7014200d40708b95019a03440628d571bf230bc7e78d291b16327c01c807d037a046412d818b0d7a37dc6ff81278a5a01b4092ced11f7d04660de8df101da338c6f5816b069103b6160842d1dae0782070c065006a038204ec3fb02d6025a01ac0b7013e028410b806501da033406880c5006a34446a18bff013a3f3c639409d8072027412d83310316046204ecd39013a333469a818906663e1204ec2c101b63a9476b811a806b02dc07680c5019a028410b8065006a304c04e81251886062c1988f67068a2fb2092c1c105aa086c3338ef7085a19dc5f6409d97b6037404e8c4303160cc412d8039023340246dd409d83820b54313821b0296199c77b842d058e0d241624035816e03b406880cd00ca00d404e81251f9e35ba04ec035009e02dc07680d1019a085c0508065013a19046b7409d83823bb40b38231042a199c77b8f2d1d4a19dc04e81191faa387a08cc33309de06e204ece49085a33e201ac0b701da085c0328119019a027404f80a1024e32246b0803901ba096c0e0832d006a052c7aa82d3063a335418b80bf1b76070402c8eeb1dca17cc08e8eef067e0e347fe403584b60cb403680350c0e33540ca9008806b070402c806d006a181c2958eeb0be6402408e833f017e0e341ce8d68824f027c050833103161a9c0938fa904b6062c06e8331038218ca093c18b06620d1462e4119816e03b406682170382028408c8d6319120b5401c81a6823302dc07680a1042e019408c8cab0072070c70f4119814203440938333023206247c2411981420344093811901ba00e40e18d9b0382027405080591c9e086400e80511c8201b43038ee50be63bbc1a0852b1006391210cc16b0142025404b823107f2313428c8e408387070416a81a7997a086a08cccb502323172093c1c11c92330416a80dd0436189c333814b1dee10b467c83491c5d03b603280ed0431049619881c281db02dc10b8065024a03b40d38127161e031c5b28ba71ece10c459d412783ee049c13941d9894a044a093c1f70662062c0d8814b1a46049c0508c3d1b2e33fc0658041046e38bc62683ad0a3233ca0d3c0ed034e2e9c02780f5065a3d9c59d81c316ca03545dd80df04b60cb45ba81c1013e02847cd82bf03b23d54169836483b3052c13e809704620fe410a8bb30cce012432981d88387062c78341a7834e07dc6b080d51f9e38ba0d3c167034d03b607681c31db22c3c0638b651a4609d20e1c1f7038609ce61e80c71ac1070e0fb83310316070c7eb8e988387062c1988fa91a4633a2076c0ed164609cc0e18ba70142027c1398b6501aa2eec06e81c11eaa0b4c12d832d1e162cec1b2c31703322efc1b28ef7023a11bc5de83a517690d960508667042a08c418dc593051509ce0c583310d4e0d1459d40ed81da07dc0508d6101aa38bc02581c104e6199c7e4821484e73cb477783a71c5103b60d3814b1a460cc412d81f701da33a20d3c18b0662012c0da849f012d049609281a7042e02dc0508065063618c4139431b83ee387c0e080a105aa189c10d80d90cce3cb4752860b1fa504960d380f5042e02dc0508065063619ec0928d5d161d04960328217016e02840d380f506360d945d380a101ea0c6c13e82310296013c04b80f5063619ec0a5812501c6043c1bd8d3e86cb013c0fb8b6501aa19045dd431b829612bc18d8ba6834f085c03280b70142069c66d82170382019405b80a1034e07dc5d68f0f16450c6e1a481f704e707045d68b3b05aa) (q (ReplayFast.packedGroup 6 0x1ae2047c239011d37461058e729b9b0bec18c4dbb8b72175a6dac1c11d9536c612888f29b5709447774da9862e2eaa6cdc59b0555365e28185229b2309547ce4d0f801a0e5a5fecbfd1a1e05446084bfd82a605345fe4d8b8b6a17926c1c1bd1a6d35ce1a383c89ae335a458c8afb029e2c5a6b4cd69160205445a04d6982a6053457f4d67802a1a4c1cb433f8026001419f4d51851e1e9a6a3cd511a8e1084031805d08ea0ed437086d906be29a26b1c03d1e0635761b686510c11355e27b851a9aa3351c210806300ba0ee26a6c5bd0bc9047e0f48ed7023d352617d8eb49a8f13643754d43894e06ca69fc30d0671149e29382b29a7b18343478391000e3c0a69bc24d1d9517d62fa8fbe9a4f16ac2d781ce9a4b044c252810c8c7718ec3524d23803a00940158031089e11b268dc6850d31346605f81b69a170fd4626c34d07a5190e16a82350c8604c4001800f1899190e3218ee91eda186410980050115338623f8136989b092c6264ca582f6037c08f4c9b86b616c2648c4910999310620c855706b60f524e0c5b90b762702441c8170fd203ec4414c2d8fea02243ec415b8112056a614c5c90bb530762db85d290070edc40183ba855b167c1564bf789f2146a5f7c18b17d92e8628185208f9b0a7408282b68f6f12c424147b389fa15423d0c377070600ca3b7c0191f951da617d83288e1f020c0408ba085b333cc15a4125824a3c0a15ac6d1056a0b6436384a10d8a03e425080b5016201fc387847b02561da42ef85c90cf2134c69b876f04161e8425d87cc8edf020403f8d268ed3009c00b8473021e13b4691470f892a1ba233cc083010219e216cc2b509422fbc07c873b0e4e127c03e807f0f22022424a82d90f610ad65f7870f01f20ad425184970f621cec3b484a50e4d1da63c8807d00fe022416cc12b17ed0ad65f7870f0e760ad414b879f05b21da43b787cb0416154c27a84f90cd21ef23d4c08300fa0df41fe47a78b8a13f42d1476f810602042ae84f50a16168c2e287c48ed3110c24c87b08ecb0a5c1808cda85b32fbc387873b056a1d9405a843d0ed21f2c14b820b01f2164c19a82ef05b11da63c8879f016602c4041807d0056005c04080af0ac21ef41c383210fa60d9c18085931bde310411a8e048ecb03e45f7870f0e761ed43b28bf50f9d1d963c8879f010600ac00b8081084e1d943e580af0f7a0e1c1b38e268ecb082c6f6470f8e1e1b92394c4f70b451c3e07c870f0e52126c3b387648e5303e415a87290ecf17242ee472981f202d405980b10642134439447598b961772394ce2306021c22387c2b501f202d405980b100fe1c3c26587590b920c843b28d371c460c04685812b0e511d963b287a7096e1eca3b2c4ad09761eda3b0c6e9095a1bba3acc0f90bb91c3e07c870f0bb91cf621384d88e1f02d4058808300fe169c2e484d109250ad65f780f9010601fc3b887690ece1d643b284970eb61d843b78eb9095603d4249849b0b5e1c3c15a80fb0e791dbe03e807f0882136c0cd845b01ea05bc387814d1a451d663d4870f094a1ea438787670ec212b43ad8443094e1d642ee8083010216942ae8e810edd1ea609587671eb21d823b4c7a9093a1284387812b0e56020c03e802b002e020403f875b093e1d640448bf304161dbc0578769070e3072611c3670a3530761b38bfa981b0f0c7374bf5851216525f7c4510bae16e43b040f981f233cc3634beb81ea189a1e0c07d01020a1c12143bf851e0aaa07cc6d119f201f4040807f059203e40ec8333065e0f0436783bf05920764199832f078202cc041807d010200a45f78c0d17ea307411c8beb0582308a60ecce1058236c25fac1ef03ea2fd2606c07d0102378c11c8c2a97eb14ac0be82fd17ea30bc6148b071e0214ec6164bf58a5608e40208b8f1bce03141aa853b1bc92fbe1648f330d950f0603e83c105aa175669e8c1c87832fd468d40f9859202c40138017021a03e4199832f03661b142ea83c11a8e2f9624e8d388783009c00b810d00fa04ac16a83c117aa08d465245d5866617523d4c4950ec917560138017021a01f4040807f077e04ac64d83c1179e08e464843c1878234e21dfcbf31a4a08e468c40f98d8a0b3c38182c901f1067663c814f179503e60138017021a301c1048207041633e405980b1010601f4040807f01f20b5469f812b181a02bc2ae83210bde16ac28584931a861eac2ea87a881f3009c00b810d180e020c03e807300fe351c69c849d094635245ff8be517de2ef402b81750dde1b5c365819d01f20efc1e0c4970dd10efe1df83c11dbd352611b81531a05351e03e807f178e08dc6314d438b7616dc3b64d3f88a21dba64dc07d010230a40a88c9a9a7b08dc1198c3497eb01f403f823704662fd260ecc1d046a364263ec4f90a39319e1058c078102319c603814f02a231f2603cc6700fa02045e7814d180d34ee1e185509a731b1436580fb0db9338e10583c31be2338c1608db49a6713e410583c30aa9076603e8027002e01fc0ec816e9a3701f4040807f17e2346411a8d1a9a5f01f404082429a5301f404082449a0b04ac6994c6780fa020403f8bf31a0a054c6334d0b8f660c043b24355880e0d52679c08100fa0a0c1214c8380fa01fc5fccbf9181b33cc641815118192fe65fc8d0a9a4701f403f8d0917ee054c6354d1f8962) (ReplayFast.packedGroup 6 0x129c22584a506c22b5454589cd1aa20a3c22c87a706be2e8456743618eae110c6f7845b01ee03f43ca85ff06c2246c1e18e6f12510d86221835f0f2e052c16989050f4e29ac73d83611d0201dc25981310c7e2e843e1906a920b110c8254797851e419c81589a68bff0d7c25285ff20c11e563ab84431bde0d7c4ef828f0a4a13d428185a30b8a2bd23abc4a515222a5c52583c314fd112e225875588a2175c2dc89b6889b1aac52c444b894e112c22184511bde0d7c22d80f701fa11342ff84431cf6175c5d08ab6889b0d7c28a8905089a17fe0949066889b1d543ab838b06860db434085f303a239d2225c4a5089611342ff83c31cde11444d545ff88a226c2280cf5914f911362529068889712940a5851505a61e5c3ca8921151e29141e189af051e16ec15582a903aa0744280859d089611342aa85f3046e1a041b783ea8a033a042d18e7b02fe140406e85fe929311444a4494388a2250a4a2c451128941ae2fd81d11ea529ae5d08a6a8c0b181422c506988a226722ffc1311dd217fa833d0630a4941865309061159639ec5715065888639ea73eca4515062a3c1e18e7c9a3f110c68f50638b5a142480d50619596110c5485039805a115c81c5011a0aa0b920e6d01b039a0baa4a6c5c9207e107c26580b12021251e4a68949181a251a82ed05d0bad417e27e8552a0bb16ec2dc894692d712b44b54977a0ba25dc256896ca0bb12dc25889669f0f0f0c7c3505b85ce0ba40409054a0b301fc04082e8a0af359472884d71ca5415614f82a10065411e1748081208d299e533903ea0a73d642448a010786285a828cf590912225c1e1886aa09f20ac7ac882ca09b006c04c504b939a270c4d389df095a3a02824c257045140460c99010a08f0c34822ceaf04c60ba2821c5b90b7626e2820c41f0995156617285590b6140fe18685f0a07b271c73d89a0a0770f0c3db5039853e14242d850379cde0f0c43d46ab89fa1aac18c5035896e38d2819c59905de154c2429003840a400a818c4b71b1540be14682a8a05b12ec71a502b825239ea808c0bd03323aba3dbc4b1090e1edc094859d0b3215542f4820520213e1e2238f86a05312dc26c4ffd8b7a3ff2813cf5313bd409625885e883f30a040fc4a9d89622a72802d0051261408e4e68a2305f62b6a810c4b11a91407e7ee89d48a1f143c2d8501d897612c4557501b85d60b9c13082289b37366c2eb50198a12148a80bc2fb064d2476223891ca02b0c7c1724a7f9cde29fa809c12920230bbc174500f888e29fa4aece6f12b92ade2db85b9156d4036250814705d5402e2218d5188822a924d4c9a91aa229b2804c5a3051e2682803c129040a0baa554c4bb155140160eb8f531399400e09482e8a00310641eb4fff88de2f827fec4b70bc93aee1778eba9fef0a2419a4f6b9ed616527a0c5c105f63d027fac2891fb13bde13585948ba7075c77b459b855e0aac2d0859b08ba14642e94ff3833e205233ac1d70ce93f9e2e48fe588ee176a7f1c5b70bad3f161478fc49fbb075c7a94fdb8b523afa64dc367071a0fac11b8c1686b30d6464d4fd58b6a179a7e9c1d7182d3f36135823e9f97007404b4fc98556168422e4fc7850a08fa7e0c41907a93ef63d085289f6b080c7d4c2c5048d3e9e1ad83d494cf16a45334fa588823e8e1b384589f3f12dc26d4e419c8217c27cdc28f088e168a7cac9ad05f62a327c7c2e50322051a7c6c19f11593e1e25d84829eab067c7aa4f858b7e12ec2f44f83817e0c7a3f6c19f0fd92a7625b8a9c9ef3170c2d14f73850a091a7b8c5c105f6179a7afc5bb0ba53d46017801d02250b7609582dc9cfb39f42aa435b86b63d420e6c1cd0a453cd61468f349ebb0bec4ef4f5b85de179a7abc37d17413d5625684da9ea30d342904f4b86fa14a279ac12905cd146e27b85410a353cc627b8121851e0482797c19f09b93c9e07d87f2955712ec5554f1f81f61f7278ec283048d3c6e07d8eb89e3303ec1df4f0f830e030a783c0fb05553c1607d87e69def03ec1574ef581f6117a777c19f02a93bb62208df09dc303ec0cf8c8c9db717242f84ed9833e28fa76bc2850b293b5622d85a105553aae13185829d3311043d34e95833e137a321c24f0c8501960be8064983b150c60e4d3d81a234f2076c25501d93a462d682e6811f01040474ddb80b2376a670c17f19c1186e065861a9d0f096c666465d81961972109c25304253a1606a8eaa8d83016c36046bf806e1afa707c4011c1d133e0c984ce9bd7064c6f54cd5819e335233dc5410cf5310e1338c429cef06647da466b85320b92139c19304e515662ac8e7684bf097c3354e8384c608a273ec59d091139c601883d49ccb107c727c263018539261af84f50a4939062d482e49c6b16fc2f24e338b963afa718c5a70bb538a62d6853e9c3f3b4c7814e1785320b9a68ac2330cd917d620c82630ab6160219fc33f0be9305e1b38cbc9807300c60b8d149c27143c0194e0f86860f7c1e44e0d85d60c82702c1c51ce115fe024851906d9133e20b8491099d15f62be80c10afd37fe111823e9bfb093c06b858b1d0d37de02880949beb01dc06f817b1dbd37c614785a282bf057c04b4def888611626f6c6591f7d37ae24881469807054c0a68c029bcf351c38046558caa076a6f2c1831bbb11bc08e4ddb80f207042fb46b98582))) (q (q (ReplayFast.packedGroup 6 0x3d644d542cb859611340b088ac85970b2c22688b08597126c22682df129a129c16589210b321f0c4938a510786326c2528a788f8713e42df844709763a0480489588b3313e44b78a9b138e16fc14784a50b32168a165c2cb05bd16662208a8289130f0c24442df889a1f0c16f849b09f2244c49088fd125a249c2cc890a91fb113424d87c3094e13e416f8913124224940eb88fd1ea626847c389b8924b25bc4a5859912d12486490893689131224803838c9243275c7ee897a922728b450d8a1512a226542df8f9a91fb25bc7ee89c68f870a6450945998976352216fc49b09f211342cc8129027223f416f84a7094a244c4a187c31242075c7a982a90b4240f2490c96f141a256248fc475185123f676d897109951f0e3e188fc8bd717ac4b049139506247c5224599894a172424d84f9089a072c14682990b3217ac15481d70f8724b44858927088625522f5c9211fba26ba2ccc96f129625a44b084431f2d12ce0418f8a889b0584226849b096623044d28a9d0bc91136226893d0b32126c25285eb0f86225c258891305de3d6450f812901023abc12b8339122f066c26d47c393963f7449745eb89f217ac25387c320761edc4a989171fba267a3e1c7c3124a29dc7e98a4e8f8716fc25b89488bd717ac3e189251546075c719867b153d1f0e25b87c28b3324f4259849b094e16644669037139224aa2ccc599126525561478f96927b11342598983127a126c4bb84a7103625546a68e3312e5255627c903b0f6e254c4aa4983896624f4410496d87860e324a4c2cf05120cd417785e8927b0b2c22649139e863ad44df47c38f8626c2226c1610966126c253844d122622844608a3d10e1244e5188a35140640ec50e444d82c2129c259849b089a28844898949147a25b449e8c0d125525b64b6898303ae3d4c4f0496d878639bc4b689c983ae27224a9c5bf1e863d644e784809227282450089532076244a4a9d03b12a6285c0eb8f431eb20bbc094902f05cd28062588a05140213e42df84470bd2414c2d189cf85de3cd22ccc1d71ea6273a226c4a7096616642268a20944b0f0c64d444d944a113451ec4b12076352441a444d896221ac2df844720a211342f44a2590f62334606889c94431664259849b11560f1c6a4882c8b33166425388531192129442a459989362162242c5990909287e7ac90131e8528265048a19144a303451e4a13859a0aca2cbc4b10b2e284a2f5c4b109f217ac81985e4942712c42f58d1f0aa60bbc80145df859a177a4d8ce35136d26a625884b7154526962df85c113750f1e25884b7111d0f161e283c71dbd0c1618284da933b13e42a94971883e3b6a259c4a7096525ae20b84ca92cf018c7f0495f8062115a4abc49b10250c1625583051db5247e1e1838d200e2832259c9570966250c0b08c2908ea126c4af891f150a3f744d649578966250c0b0849b114a255c43688a1182e075c3ff495792e2259c7d289568967250c0b0896b185211d44438869078612cc73787fb14f63f744d5496b929225ac6f78367117525ae4a484431bde3a041b384ad11252526438880d0ff23f744134943859a1d9a0e5d01b05d600b40188457039523261b38dee839b013c0894161893605820b2c299119105860b28161094a203c3ab881282cb0a640e68165056d23265f582b68d5702fc21e4501895a2262165c29905960aca243c40d07ad113609482ef1c2d0fae08382b682c3126c0b04361803600b40894161854a0d844648ec1089a1294152836111920fac2438949025205842808a8882c304a40b08f591a3e2af20b0cad702c22b4c55084272051121e22684a5054a0d8446483eb1292129c09486ab12860f0c24389b092872a3453b84b71d7e35342e58a868d5704a483289430d562a9a4a1d035115505860b082cf0c651aae75f85a90b961aac54f444d894a0a941b088c907d63b04253844d14e229244d28a5b0b820a3c22185a309ea148a226c4a7129204a46cb894312d6297c7ed844c92d7110c4ce89a8928729344ce8a429193126c1b0896b094e0fac4a188c910b221b445387ff084e09b426c832709560bbc76d48c9894e284c43a88971192282e256873c9287282c4b584a507d6250c0948a130ace413c147887f111e3a644514a13928604a42538f5910d628361e18e7b0b3a1542505c8a507d6250c0948f59112d25ae24d896a93933d4c4e2499d8f6e12c468f83c31a9a291a4b5cd97094e25ac1f584a5128604a44ce89b115a22a344e78aa709fa171477649b19eb229548328a80933b26744d889c9051e3dc450f8e99142527264e48ffd136d27fe2d485dc93632a1c5058f95063126763db8d1f09620f0c4ff8d49133925ae1f584a5128604a44b58ad71eb22af24b5c96b1a3e28844e58f41154125ae5448a0d204226c2333c2eb0cce0b9a4aec35f08b10fae25384a50936250c094895d12d6295c14782a90a520d7c1f58def113d0fae4908a831cfa0f0c11b83ea94af26bc81e8443138d25ae522875714ad25765478757158d25267ed81cc928f00c481c4943a0c6148a482c25705c91f0e2e085e48f2f0c34823436189360d823cac41707a90d861b08795129225d23cac4a506c21e544b184a712b625e4221898112d63a023cac4a706c2112c4a18451128d1d5e29485ff86be37ba259c3c312b9112e6dd896886c3) (ReplayFast.packedGroup 6 0x11641af852495373d7c417497b883e25ea549c2d103f525360c9894c952311c41c34a8f80aa015c02d8b3884ef033c2c58276951b0bac15882a1022528c65188f7a95130d0c1e58d1b06d92a1e0258098950b088c17482e50b5a03bc6f5855c950702041318f38950338742968dbc94ff0c644694a7d8a5a28520f3c52d04aa079a4f6ca3913da0c044cc4a7b8ab608a253cc03d06860f8c6ae8a7094ef08dc1f187f894e303147814a6b8afa160420f85f094c3098c1174485896212142f24a5f92f217c252dca5b02a205346074a5b97f6054c6864a5394a62f62528ca51179929660a78c6894af2f7c63b814f19192956637814f1909294e643814f18e12946632814f18f5293e0a981511a2d1cce3de873b03ae1d42390c7210e6608dc603408b806e022a526c0df0239292606f8132948f105c2488c4c948b11fc5d44a43977211fc5da4a4188f6105c626406782ea019a51ecc5f198e11bc65f4a319efe09c2515c52d067d28961a38407072528860cb8f088c3f06fc119861e943f0944504466f97a22f2c3378bce86a300c401782a306a109de1258276943b205440884b71041286e0268112942f10541a9839c942b0e241c9800d801a004c7654a1390ae067c3f14a0d90ce22dc0cf87f29413376c6f64a05880210aa501c2cd140327fc15949fd882e0f4a4f7c18b036527961418dfe93c70ba419c81871e71278671982cf13bf195c0fd49d581ae101476349cf850e0ce24e6c47f1a41272e0c3807f1df1272605680a7014a359a4e3c0551f1125c601c80dd029a033409989711e05270e1ef857e937f101c1a38390936303740b98132935f060c7b249ad8ab63aaa4d2c40d07e6025c00e83d2933f34b4664846f1a611e966af8d5b08de334a378c42709b91b2637087a50d9230a44cf46d99b8e0b0471046c98d9a267c2e386c9051e11d436c8441055211642d1835f09ea145c29286f0933f36ec38047a5933e36ec4cf86350f49261e4c38d4693431a3c750811c933f1c1c37086eb096e379a4cdc12b1eb1263e212898f0e0126467958f02931f1bac6a385c9130f1c1c25b86e08ee71d7425b877293072674102823e9303025c123497d86fe2e8249cc4031a791aee2558938811f032404745f980ae3bc2181c1770605083e1078ea6863b01dc2fc40039a7a3a8435d801100060c7225ac56d096925ee12e8cca92f30c4418780c292ef02f405f85828f7701fc03e80b10f7525ce28383790a4125c6771860892df02c426845398a7216c24b4c2f51045258e224816092c3157c2b5822e92b7014c089492f925e29024acc0330276416a4a9c233064d254603f808105d517562ea8de3185608e46c3494d83320b9a4a5c94b1bd230e411b8d949297252c11982391865252e61082351b1d25266d78c5704723862480c2fb05ea24024a2c257044d186e021861a829306440a44599954a166455d494181b6047249ec287048d24e62048214926f407455284b7159524ce1348586925724ac4a0492f93fa0bc44f1491d85ea0ca2183c2c1060d072e0e58d5115151f0e3e1891c925b0a4466d492b95f2082c4fe49298aba159411345098a4616b42838509056e249e0818032924b0a6c14e8032924724dc49984ad1255248613381ee923b27bc180899a8f9b1f3415b829b0065244e08482b892170bd417d898692130bc442843c7878e227c25d8890920f22ac47fc4ad1139173e2e785b091fb279418089908f870bec17a898e81cf039c07485b0891316d424447bb836e05ba184c30918a91ee620d83b88f6f12840b044b3883212ca2f5c43b077116661e18a528b2f0b2431944898b7e17044e1444b8b963f92216c4bb0bc90f1618a813905cd0be6221891c8397110c8074165959e15042254161839605840ea84a502c90b2e2868e1283a312ec49341cb894a0744165816103962bcc56e8a9315de126c2cb8acc83970b2c0e5893505f2407c4bc42f9885a0b2c17c81d115d228ac7b889d485f310b416588050596074417c849b078a278c4ef89cd09f21edc4a989c2878b232c24d85991c2e04a424485eb05f60f122f5cd1f1445166624d82ef0789122656d8a25094e29d21e2c8d30b8217a425888a885f30b2c44541d183a205940b081d588a236ec4dd41d182ca0b2c0b08add152607443cb8129027a2b347ac8ab283a30584165848912fa2b7449c8aef09362b34221859914661eec3dc87bd13b20a3c7a987a7055607540e88aeb01ee159c578826d19120cac17b82f90342411409483c50715166651982ef13b232241478af10f4e159c575448982c20b2c14c8ab3056e03d475c444d8c3a10a2225cc7d0b1e08cc4ce416582ca11342f58489089636ec4938fdd1371112e0b2844d0bd6112c244c2cb15c62abc4bc89d5088213e44aa444d8396113473a81d708a236ec484444d82ca41740e5c1cb02ca126c165844d200a12246f784f90a2e409a244d005088612247a9895503ae24a2244c4a72095113647f897513022894253895a8397059416581cb128a39d40eb8451120d072e491896303ae3d4c4d941658936059416581cb094e11345718acb126a2894530444da086175a0e5c49b02ca0a645478a791506111c25384891489059624d82cb094e072c0b282df9152232443c41cb89360b2c44581cb0252114416f41cb853210940e542df935a)) (q (ReplayFast.packedGroup 6 0x21c1e683c90a9a0f8c62a83ab166d021e129847f05aa1a7434d869f1eda3ba43148ce1026a021c00782128d83016c0658f128cb72e7c321c0b5016217de24a84d084231d6467c84230a5601f4040807f04222c4c5aa8b9905aa094c2fb868b1e2a23cc5bc45f7810628945df42118b9614ac041808100fe102c237821116a22e5416a8253072a020c0408b9500fa2c3c3458f1511e62dd2108c52b00fa01fc360868b1dc617dc1088aff05aa037c67045f78d821a3c3418ea108de102c0c0808100fe2d1c06f847f194a272418084c0842314ac3608f110816060402d80b5016601cc03f82530422188c06480cb16922d4c0f885930431108e295808300fe2eb45a68423166a08445d7442388960b1e05a896e842305ec06f846f13421b020f3d05917f5045682c84230569010629581a1010201fc2b88115058e079c3e582110082108c17482b4808301043de42118ae21f2c3de852b06f601063c790590f06016c041807d00e6020403f877119f20bc45858bad169a2cd45c88407068e037c10883930d1617dc021804119790dee040807f06f5079e040807f0ece079c1bdc2e901f1079e3b38c29010201fc17480b1004e048c152852b010601cc040807f06f607c436881e7168e2e545c8873916fa2db40be8407037a095476541e7810601f403f81e716162eb45a68b3517062dc41a380df04a207040208a0883cf020c03f82d5168a2d445958407068e0b040f3437b8a5601fc3cf837b0c862e745a482d50da1190e295879f06f602c4013812300fa005c03f844b1cf206dc089816f1a722c5458b8b1915f62c7c0bd814f0c850dee02d808300e6020403f8b47172a2e445c78407068e05f41278f12863b3c441c942c7858e1d9c16686ca858f01fc3e587511c2e0b64295878f00fe385c3c1805b010601f403980810ee233e41788b0b175a2d3459a8b91080e0d1c06f821107261a2c2fb804116e1045608a8083174e01fc5a587670bde159c18e8a450f610466040807f0cb504560d0811502320c3407c4119823214ac05980b1004e0dec163831705a6048c2f7800f00fe27240df8b4316f21f2459749c9810201fc5a38b3317321f263608fab19c10dee614837b03e21e7e058807d0f3e2c2466a80d71e462c423cfc0c90196031c5d18f2316bd0dee2e6837a8e7302c403e8081160e032c0638b971e462d72163c5ef01020464163807f168e01f45838347080e14ac02d80b1004e2e645b6804102462ccc06f846f139237d2163c5cd058e0dee29f85ad06f51bbe39c87c904161e021bdc0b30162020403f82eb062d0b1e03e808103e209041638b0916de08dc36342c780fa1b1c11a823316050466614808300fa02045878b95058e04645ba81f1046e090436341198102020c5ca807f16a214ac0398b8704a207042f78119177d0b1e041807d161e02c406582c717760cbc79141158ae206843de87cb09f215442b887cb0bde159c18e87b10a5601f4203834707261a2c34886151d9e04546d583c306f611fc5898b8d03e22de40478ba486f701f403f8b4515fe07c45a1808f16910456040807f168e159c3e785cd016a020c38787cb063a1ec408a849d09461ed421e8791084e0f0c5dd4115816201f4013801700fe0dec24f84a70f6a1c9c0958783207e25443c781b50532067c6b4811516310dee3cf87bd010600ac00b8791070e0d9c1e18bb2863b02d40158017092a125c24c843d070e0ed20d0c08300fe2ed45a781a1063a1ef43878a910f960dec2f78a430f62125c24c86ef0f3d2e7e05a80b109a52ce616a8baa952301fc5a780811726007c01580171756416c16a87828ddf1e446388c6e8cb312543d883c3093e1e421bdc081010602d40598c69152230da18ec5cb0bba02045c9807d1c660c740f88b9f04822dcc11986c6863b14ac0408b93170a36ac32c8f1516e602045c981c100fe2d3c03e8b0d016602c411b8db104260b4c6d441a1816600a437c837b18ca2ec416781ef170a02045c981c104a202c40138123167201fc5a7807d161a020c5da80ed0daa2a445d581b70dde39dc5b18bb90342053c204831c97631bcc2a086fc86f701f45868083176a1ef42a087cf152231a42b087cb06f62ec41da83e308721e421bdc35f18e20dec3cf84991bde1ec2638c02b002e1e441c383c3092e1ec2548c02b002e10ec24f83b915220ed2634c7d3016a02c43da84d118d131be1b38bb098d32ee425b87a298cb1d9c2ee80b50166317e33c858698ab02d40598c290cc6161a626c031005e0a8a287c5cd0a1d30e661c821f202130e6019814520b502be0408083015d30ce1118c2b812e0912301c23d0c05308620c8da6982f22d42138878981f202441480fb0fb12fee1e082b497d71244747459f8b3e0aa25d4c2851fb12be67d6806c95d70fe41b84ad783022502569c0d11eed2b1e015839c824f00e409348bd8a8a22f255ec81f03ae22fa483c541117d0f1e1e38907116d299e2e083010bcd15661648ff685c706340c38a6684e70b8c1398558957708fc75d866a956f0bc47398327153708147e649559b2e22b42b388b312aa2a6c45a4aa389f237c24aacaa3059a20544178d97115a15c445884f9112225542238441113e125c4404aa784d6260a551caa715452abe0738032954f365c456856711662a6e2a38a9a95471d9c45a4aa18882) (ReplayFast.packedGroup 6 0x2c40db807d00fe005c013811302de34e415587431d721d02039c07308f60464020801f0162020c03e8027002e01fc33183a508ea0e840db811307fa05bc254407380e603e405a80b30106020403f870f20b20bac2c185ef0b5e124c37440f986321b1a039c1190082007c058808300fa009c00b807f046214c433183a508ea0e840db811307fa05bc69c852100e5007e02080b50056007c225839c803f007c3128567093e1e442af87cb0fa61e8c24a8f870f61007e3128771003e15c43e985f70ee217047ad8134803f189402080b1004e1f2c3d18123003e128439384950f620afc17790590cb203e215fc4a10e4e1dc415f831d0f0604ac16d431d861a3e143e940f9810601fc3c180f9025634d215fc07f20b21e0c07c8d04803f1f2c3c787710b8e1f3c00f802b002e01fc24a87b1063a14ec15f82f120b61e0a15fc7cf0f1e02cc041808100fe34a439d828b04da33946f18d2b1c1236e415f854f09010c763c782ef063a1752312c041016a2b1a2fbcf710f1d0c661428d2e85b3046416c404180820c6438180b3016a0b343b38c5f0bb9010618c8041040f0b343ac404180820c6408c807d0102091467c87710f060154059808300fa020403f82b50e76084c3c782f10bee1f3c145826d1a56378c7038c351c1233941048207080e0d1c06280371be917de2af85670f961d943e943cd806e152c538867f0c210c7603e8081064e09ac12043198e060c640ec831d01623f5a18cc31d016206c418c431d816602c4040807f1d7e04d42d485c91c190c6600b8027021a0c6469c847506390c6600b8027021a0c6418ecc29016602c403e807f0d8a1c2408b86cf063e1b5417d8bf8863311d43728eb90db9086663f8c0902a2341a0cec19d18c5079e6028d0302a231e208ac19f065501060208d9703ce010405780b300fa020401481ef022a0c6410c831d042617dc31286430cc208dc395872d079a1cba330cb730a5a2daa321cb930a5a2df22fbc21301021df43b6878b0f821cd410582f11721130605780b506cb02cc2c3431d808202cc18c81e7043202bc3db8119022a00a40f780b1004e005c08681b10df201f4040807f0c4a0d942968b9316e60c74590436580fa020403f8b7d16d62c6c18ec2371ad21c2a10cc1e7026a086418e43198082079c05780b501660a142c0411580fa020403f81151e3a148c0fb85ad0b4a0bac1b2411583ee09ac08a85230b5a169418c83658bba02cc0588317005207bc3b8878f0f061f141788a80863302cc058808100fe0bb4177831f0ece0c9c3c74115810201fc08a8219056a0bbc17589ff0631079e02080b30162020403f81e705de13042fb864306ca0c3470685a91d7e0c663e983190f890d962fb811906ca02cc01481ef1525196e5fe8a528c871304059802903de07f2312cb0d0a5a2c122fbc07d048e084a2eacc890e7513066cb8040879b0f34178852d1705108e6cb8586863b02cc02080af016a161a0f3c04103ce0c721e6c08100fe2e4c59c8b4e863b02cc014831d03f9079e0f383658cca0ebc294431d9b2e07ba0f3c13503ce1dc209ac37b0229010609a804083cf1e3c0f382f120b21e0a0f3c07d0102079a09ac1350e05086618682830569084e05980b1056a0c5a0f3c2410baa1cea0d0c5a91c5104d605a80b3026a0b344a185dd0b96317a09ac135016a06843b385dd0bc2172c33c83b11ed5068609a802703ee0b3c0d081e7094a286a0f3c0b100fa01fc0b78feb036d068616781f5026a162405881b1034234e423a8ebd0cf231520d0c017004e0434362807d00fe301c5288a530a5a36ac2a4867f0cc104d6058808300fa009c040807f026a172461487671d7e07dc1668fe508ea0ec41d78241036e286c1fe816f1a7201ce0d080730dad068603e807f02de020c6498cb70a321c845ed407380fa327c041807d07fa02040394135826a172c33c857c826b177405a80b303ea0862039cc9519422f7453b8cb8808301040d08135042614b43e3876d016600a40f780b50162020c03e8073010201fc2c285870a9a021c01a85ad080e38340f382ed0f161df417d891d16162d345c88173018e09446da4213816600a40f780b50162020403f8b7d168a16142c380870b5a38345c181e705da0b543ba875305f61e1209ac1350a5a1be209ac027016202cc01481ef026a048c5984135816600a40f78083170e0d1c203807d160a01fc5a2808116fa178c02d80b5016201cc06f817b026a2e342f78b8304a60b545c58213099611ec09b86451dd21a7c31283cd0192032c2a68b7f04fa2e22109c4e509ce2e245ad80cb029e019209ac07f168a05ec0418b87068e101c237847f09821ab47888390810f020c040855c8083010404380b50166020c0408c36810f0c741098135010e01040d080b301623ebc19083c1023238cc39987a308de2de218ec087008202cc0588083010201fc1b2831d09250d960208642863b16bc7064135808202d405881350bee084e0208b9e8423053c0d2413599f2068459f808316760d1c03f8b2b081611fc03e8afd0a5608441e683c907ba0f8c09a8c71166d0846205831d0d3104d62e58083167601f457e802b002e0f741f18b371d7a0e1a043c0410a56068402d808300fa01cc040807f0e0633e4211865b06ca08445958afd16662cfc59d847f04a6102c1a386c1167a))))) (q (q (q (ReplayFast.packedGroup 6 0xa401187090cff19fc5ec470b8a761c2620e839c8d8331445f042d7801e07960fa8bd2801f003c08fc1e917b1003e5ef86c117c20ebc5eb8bcd17c6007c02e852d0682102c1c986911e223b3c3528dab179e098c0078bc50312326479c841917ba2f6c32c8bd101af035c2c582d6801f2f345f1852d17be0ebc5eb83410d822f8420583930d223b3c6d58bcf0d1e3a8400782c117a62f540fb818b1796047c5e8400f83ca003c4d746ad8686270a0f4c3a917bd047e131808100ba2a0c5ee86ad0185002e0c080570582002c3118f251e5a003c0f4400b8012002c08f46fd80f2070469b46f98a762f62379c53b17991bbe1968e768dd311bc2fb46d59efa2bea368c177049e1aca367c07904a6188a365c24d04a22f447d08bce8d8f104c2f784e509a11b167688f7c8d8301741d7818d17ae0ea41d88bd917ba0d042018be3003e107c061824904c6099c5e78f0d17991ab60de824d0806035c20f841917c22f6c03d86ad179205e434d8d368d5b01ec201805b0d5a3c44311818302fe2f1413a8bc68d5b0d1c34ec3930d3714b45f145d5830605fc2ea8bc48cf300ec33c467f98a23ffa199c33317a519e60688f028cc32f4432cc1f717a510be06b858b085d190e2968fbe8c770284215462780f236d2312cc510c3b007c5f141258002002c09245ff9f3a2f122fbc123178917560758bc68b4327b44fd82f113b9166e4ed8a3505e227e22cbc597132e0c044f5459785f60bd44c5454f93da0bec17a898c8903240c480890d05e2244222ec2911212219a148c29110750dee3e1892e8663265418089e8834703340d141d983b2223218ecc9f19710c6618c8cc107c62f7218cc3e507be2f6a175c0d10c760b5e1ef8a04854f05ec7508ee90c9a04741538132856b187421541438286385a008c01107210a96175819105c90a464b4882483b33c9c410415985ea0bec4c44135936a27c41788a10815f27cc4e282f1143101ce1448202803f04d415a82a5003e01cc02087ad0a8a365c3d54073856a34a40ac82d3015e0a94039831d003d056609a831902321de424d82d90e220dec3ba413580e6009c00b847b02b204d40ec810c82b3056415a82a5003e04643c085451b2e1df209ac07300fa01fc0b782b5015e0a94148813505ad05660ac82d3056a01cc694801f054a02bc18ec31d0a8a365c03e807f02de1c8c3e08c670e6905661528291003e03d40ac83310e9e1c9408486270f350cc60ac82b50522007c2a283311b2e14a42ff879886630cc44be874a866304244be872282b303d40138017029604ac0878d290946056436b80890d8d0ad615282b4863b01f403f816f0e4a1bbc60342a5854a01cc18e801f00fa01fc0b780f500820424198807d00fe05bc08486dd01ea31b2198c6270f250c7603981d9054b0a9418cc2910d950a9603982a50082046416c831906620c721bdc07302320b64198c6d1008202cc058831719060bc4367431d803e36ec38c431985b21c4c60381190eea0c640578d290f1a082c397431982321dd4694837b0632157c105878c8633165c39742a580e60a9418c8331063a046469486c70dae1bcc37486fb1a661b421bdc01f0f12150c3c5431d8232007c2b0855f063a16d42cb85e7003e0dec2a1877b05ea1e221bdc77d05ea1e2a198c319054a0a44039801f004e005c086874905ae150c2af874a86330a941488073004e005c0578319021a0b5a18cc0af054a34a437486c50d8e046418c86d104161bea18cc1190dae020c03e808100fe02246178bf3078604ac3bf42d78e8a1c3439f874d07860b5a152c07d0872127c2518017004e043c039801f0ba201fc18c82a50e390c66041807d07fa005c01384a3021e0d7c24f8073003e174403f8319054b11e415243199bde1c52152cc0314ad0a4614882a500e6009c00b8319092e0dec0a5810d05ae128c00f86e90dae0f0c37d80af06610b5e041807d00fe3bf416b8d1102a62ffa1bdc2a500e607643624319854a005c0138113063201cc03e807f02de34e400f86f305560a3c2cd875a86631bcc2af85430df10c7600f87c70a861efa18cc073054a005c013811300fa01fc0b78d3905561684147852906be11743ad42d7810601f403f8efd18e50a46039801f05220a9400b8027022601f403f816f1a72366a148c01f0dfa151415a8497015e1ba437d86f91eae127437286d70ec23ee2039c3190dfa01cc00f85470de602c43d484371a8504d600f874f0a8e15143a48f570e9501ce14880b11ff20a440d7831d00e60b5c5f24073802e009c16b8291035e043409a80af0106020403f807318d63274655837b06620ba465482d50ef21ddc1e1877e86f701f45e980831956020464e80af194634bc11a87370e620f0c3fc431d86320ad637e801f0a8e1bca148c0b1036e33cc18c801f016206cc0db82b520b2058418682ef015e3f5414842b581620ad40db431981620c640db81b307820ad4043c3c112a205842d6808686330c641e082b520b20cc42778594863302c47fc42d781620b647fd42bf9382175a148c01f0fa2151c3df41358162126c24a81b281f302cc0588321026901ce197837a8083125c01380170936043a00fc703008202d4015839d1c66081c73c8073003e1b5405881b7002e009c089807d00fe05bc69c80f90da20a443a3870d033e301c16b8c6081f3) (q (ReplayFast.packedGroup 6 0xe240068396814b009c1198bd1014a008400080cf015108ce0108027000209740ef80a98152030a0e1c6ef17a902a608f8bc502f601dc0358bd900ae002c1ff8419083e18a45ed8be10d260d1c2378390814b033c0528bcd023e2f140bd806b17b2002c06c802f00020304134826317aa2f3c16082d5046602a409b840b080e11ec5f08bdb07b615e426940ed84b207ba052c0a5005a2482054c06b17b2047c5e2807702f603640058f2517be11bc5f080571e9219f47b18ee31b260b54754814b06060c8c7f48bc8814b0084013800104ce02941ff80c2814b099c0ef852b023e2f140bd807700d62f640058bd303ea17f457d406b83861bcc0548afb038614ac052811f178a0b040358bd517a6027c0ba817b17922f1c19786b700df2f3c3628daa80d7009c08f8bc5014a0b045ea800b038614ac03780ed00022f4c0358bd1065a1af45ee811d0c4e2f3c35b8bc700ee049676581bd179501ae0548afb00de070c295800b019e049403540ed84b609845e88bcf019e189a054c0a5023e2f141a281e50002070c037811f178a0b5c5e4817501da02a45ee811d0a562f4c0fb8bd11796360c03b8bc70a6e14c475840ed8a56096c0f6826117a22f345e780cf0df901be0768afb014a047c5e2806f068b2f5416081e583ca2f32037c3ff0042009c000806e81db03b40518f7c81db0ffc3038ee501da2f340e1852b014a047c5e2802100020b046d58bd517da2f3a0e1c02f03860e7217bc60d1ef907860058657179e01e44e341c3881e2f7408e811f178a015c1ff841b17c2060c005841517b601ec359860717be0e841d48bd71eee2bea052c41d014a03b45e640a583d22bec0e18ea10c1a18dc767800b03c202945e841e1868a00140f041c3823e2f1401782f702f62f1c07780f103850bde08f8bc501b2046a052c25d014909c60f88bcc846718fc79681c10582078210dc3db09320f520efc021004e000408e80c308262f7208fc0011e11029e29a853d0b61002e013824900420004053802d001607bc2b980c281db00bc38540a98042009c7dd40a78016092401681ef014e10745ec841917b60d1c20f8be1001602b406c802f00320084013852b07261a2c77180a905a64154670800f01e22f1a054c0a70af609240168001045e2f3c129832117a9029e12480a58042009c00080c2804707bc007c5330a71002e1248021004e00040618bcd04aa2f54124800100160c8420c8bdb083a2f641a3841f17c209445e7825517aa02b406c82d305c22f1c670863f1e221a72005c41917b610745ec8347083e2f84010800b17ba09445e7825517aa02b405480a7014a092406c802d0bc615dc11782d305c22f2c5e381bd08fe338431f86450bf61ac401d84bd15f6135c119400b8002104c365400984ba3ce2000c0ed17ba0474000840517c2002417b8afa8013002c08f400197be000457d800b07522f62000c0ed17ba04740118bcd001e01dc0008009178e063c0c88bc517aa387c10d400f801e2f240768bdd023a077c0118bcd02e20bdc0358be104aa093426b8f7d0c1a193419381a8801f03b45ee811d03be008c5e68171001e061c0c58afb178e2f5403b825500d5047606880d5023908ce16b8bc883bf002c5ec81df03d22bea0efc23300462f3412a81df17aa12e438a42338a562f7c0058bd902e20e845eb803d138e01ec119400b80462f340058bc5032a2f5412a80ed17ba06245e480d504e22bec2018659067d09c60768bdd0806002c5e2818f178e01dc0b88023179a01640c48bc901aa06545ea82550c463c441388bde801703b45ee840300462f340b8835517920354005846f17c206640c98bd5178e2ef412a82c100ee17e2138c3af17c63fbc5eb400b81da2f741aa8bc901aa100c0118bcd00b205c40058bd503222f1c03b865904e2188c788839484e3008c5e6824d17a203b45ee83551792100c06a800304e11966011869b1799002e0768bdd06aa2f2420180d500462f3412a869b00150d560768bdd0806008c5e6800f030e06340c58afb178e2f845ea80d108de243a138c65915f503b60768afb07622f7a076cbe300462f3413880cd179206240c3818b178a2f1c5ea82c10cfe03b475080050c1a01b2138c35500462f340b8827117b214b450a825517aa1c7425cced31ef90d5605182f717c2102c1388bd885ef008c5e68171032e06645e28d9117a909c61d28bde8467285c5ed40238e1a008c067c0d3019e04765e482d715f5008e3878171017a2f4c0fa8afb1796015438c87130c1e2f84339802317aa093c66b8bdb023a2f140c48bc91a2a19b45e78231038a29ea08ecbd303ea008c5ea824f15f61c6430786730e262f84794805517961c3c7e88eeb06aa2f240c382f7177a09c46f2823317b239345e740238e1e3bac0b8819503221c745e28bbd17b204740118c4285ef05c40c48187031619fc5e28bc7177a2f5417b82f1023a01dc09b84b90c451c760b88195032206645e28bbd1bba2f82387c6070e1e1c6638680cf1ef919fe0c481870cfd1c560ca81910cff19fc5e24713833206341aa8bc88e2311bc1ca470f83ca2bea386c1f117a10d560f883548cff3a345e34355817a2f4457d8bd5064a093c0668bcb007628c41188233179e0714726865704522f64295855b06aa2f6a0f8c1f117a5008e01480230e1a14ec33f470d8062) (ReplayFast.packedGroup 6 0x4092047c08f1dfe1a321bec37d19f9076e2f9864f03b5158e0958f3c8aaf0a14294859515d6091a120c2c5048114f61688c6a8a7321fc07d88128a6f222c3f880fb103d14d60cf8cfe84a709541298db286ab0d54458453395ca3b6447d45318b2e166a268c5bb0b6a2712267c93715b512fe82c8eae818f05cc06344bd82e625c225cc1990d8d068e0ba81a28917101c6b9448380ba2fba22ec4030d41021e2508086886f0a1c11f442f806e29c220dc41913590f260a689b0872f125480642118aba107472741038922040a063c0c704210e5624b8110871305ec526408b846a022a1aac7ed10c109de2218def04ee120a137c3bb04de0ee2037c41300dd0d16141823e867f099432b82e48667022411d432f9b2e11247e18fc6865b1574131c2630b09089662680b6839f08940e7426584ca07ba0e0c1c1143d0c9627b8c2285d70bac2f8431b861a0bac81f4303880610aa001c40300050bfe0ba81a485d70cdc4bd833485af006c016810e85ab1fac44280fb10310a467cc85f084ef0f7c26c4271816206d2133cfc312660b920a3c0e5028d09860278096841f242c4c941f1926e2ba20f4c2230489079680c8fbc83c30a1c2ca41df8aca158a0e2c02f003a04320e1c93f126a109c48d41a98106105c6654125895a2afa091ca9f096e2b1208fcac913522b62081c19312d503c603a824b046a3b12067c5410b1902ae128862681530a7408182b6814b088c2ae407982160ada037c269199901ae148845d05f60c0441e4007880a032c1f0847f02661914774869f0c320f24003808c804b097418d40238afa161420c855c801b0a6415b400b89ce077a000c00b17b2000408f8bc503022f540bd8bc700fe018c0c186c0800301ac5e78081001a002c5ec8063004602a45e6824d01e22bec067805500020094311807b17b61054727406b801a008c0548bcd049a03c457d80cf00aa01e4311802581e22bec0528022801b00345f0802301522f3412680cf01e22bec08f806b17aa002c5ec80630c49003601180a9179a093406780f115f6047c0358bd500162f640318001080a10245ee8bdb04d23bea005c00b000200940558123001900960788afb0046033c0548bcd049a0492006c1a917ba008c0548bcd049a03c457d80cf178a0094295833f1e02102c5ed8be1001a06a45ee848b058500960d48bdd004602a45e6824d01e22bec067826b00022f8c29686f71e023b9c5ed8be100de2a0c2fa855b004a3f643ca41a9804602a45e6824d01e22bec0678403024b1a6c19f40a984ce02a208ec3dd079502a60548bdd00c22f8c000801f1e7102a6030802300022f8c00f80c3023a10745ec80a903dd04765f186f90a560ffc0788afb0046162c0678001083e10642b98be117b63e443488f110ce61a942178e8509aa2f240db832304ee09e45e782311c09017e01e82ea80472f445f182710046007c000852d17b209744b3402381e22bec08e805f00c2018c5e28023179a2f64092876b05822f545e98bcb037a00ec78186070d123b947df80ad0dde1c445f0412597a60474092806300c206845ec805f178a02e400580010dde0cb45f0831f08161c4437481830bc61a3c34184bf056e1354364412581e22bec0308bcd00be008c5ea825500d5047600f80f115f60004004825d17ba030c08e841d08322f645ed8f910d26184436a80f18cc22f8c00f805d01e22f740008125081e030c067826b05ae2f24005826704c609a45e68bcf17aa0c945e5866f0c3e083c16085f6824b03c45ee8be3003e0b5c5e4805d00022f6409284130186099c1318269179a2f3c5ea8dab1e5a19c468a8bca824b2f8c00f805d000214b45e682671e7103c60f2800b000217dc12680cf17c60b5c5e4817503d22f642018a7c81df100c7f640a988322f6c20f8be1068e01ec02d811d07fe002c00081c5179e092c2ea86231e221ba41c840a5819e3e4a035cbc5030217fa011cbc5003e04745ee800100461af45ec80cd179201ac17f81b717c211bc370843280d7033c5e880cd06662f22011c0cf004500860bc8cd6801b2f2457d800d00422f445e981c3014602ac0308d911799003630e8001001a09747db4021814602ac0008061179a1ae45ea8f7d1cee1834191864d03521354010400d97922bec5e8800d00023eda010c5ef07fe1342006c26704d22f3435c8bd4801700bc0358bd9014a2f1c07780f100160ffc205840708062f845ed8bdd09220f6c1e985570b6217b421b84ce801700345f0800b019e0084011c25d17a1002e08f8bc517be00345f0800b02ea06045e481e117a9002e0f88bd504d202a40118bcd00d62f6434d8023179a002c09241f180d62f6408f8bc500462f3416081f101521a6c00580231de62f320f8c1f100f2098c5e741f180462f3408f8bc500ae002c3118f2d04c63a945e7402384ce02945e380f101de00b401141e1883e17bc7ef41df882e2faa010c021004e000408e80c308222f72006c00d179a047c5e2818300d62f64237800b03e22f445e980cf03ea2bec5e5803b1e0618440f089c70d2614ac687400d801a2f4412e81df015302945e3802f005a01e403d8bcf01522f6a0efc00d17a209740ef811f178a060c0358bd908de002c06c8b228467156c530400d819e047c5e2818300d62f64237800b0d360032054c4190ab608bc0a283da801b))) (q (q (ReplayFast.packedGroup 6 0xdcc1d68ce914c611442cc816515323e94578416589660f0c4988165159912ce54b8af50ec22bba228cdd91bf635146298e5d19f6398c128817b019629f21e7c34d079e1142188c2c905660a6c13f82b90b5216b416c83cb0bf201c42d78c4b0ed6176417583110cde0e642bb849709660d72228ca1708a1176616482b307960ae42d485ad05360b642fc844f1d3e09fc1418583844e008a227c39b03410f2e16480730592080c16482b305b209fc1e584a50eca0c742d485dd073611e41db83b906e60f46209843c87970b2415985a90bba09fc16482b30b520b6418e844f059207fc13f831d079611e43a7853b076d0f2e164827f063a0acc14d85ad0b5e0b642ec876b07360ed41ae858308260f4421e4035879600d218ec2b303fe0a6c0f7431986320c7465b477f913622a425d88d28efb3a8c19e41a183e606823bdc2c904051de602980e68eef00bc00e810e8eeb312c15c475b9c0209446ef433584d21d6a092c33d13de0cd208fc125023d1dce7858a210be1047e5568ae70976047a092c9a9024a047a3b1c0c11e41149e293874f8e9e0ae23b0c5410649048622381208d931d841fe437986f21b222fbcf1f10a914262fb888887d70fac28440619e1203ac318818900c102a669480a903c91d767f987d68def34a44b990190a520e1437b470b8fd23e3442e413f804e04fa366c30d0e15022e062808a80070334001427385c209ca078d0590d99032606480f0854f037c15346d181a61b42003c17f000d1bce82c86f28e9f014c62542bf854a0afa399c35d0b4e14fa302c2a5202908be123824504f608ba2e6c053070d0b2e2e682cb0e65176639082b88b6f0c5418986b68a8b07542ec4451890e0eca15fcfaf05c9075622882bf0a8a20cc2db845103aa140c292835f0c0a36ec4d5474d85921734227c57b0cdd087e10f844e8d0f1d8c00045b78ce2075615f854703a90dbe00a868706dd0afe2db82be8e03230441882fb10b9087e10f87008b07104c2c146eb8a861152048c0911ee5195e1dc83bb07360e1a2d0c2851f8e195c3a6454f8036260209fc02f00321bac363821d027e030a22ac54f0b41050622a84c70282124a2dbc74f0bae16dc3ae4123824612c455547478b5a0a6c14e87468edb0a247f5476b87020dd4364476585660ae408386c886430a247fb833d031615ac1904763985a209a37ec29b0df91d8600e809480df0cd42ca806f06791d762dc85bb13791d6e4bb83208ea70444000474f8ace13423a6cfa903f91d2e12e82008e9315dc1e940e781ce043a3a3c6c50a491d16060843c8def1c8437b414f98ae352c0a78d788e871fac0cf88ae8e8312b4570473f9d5a039a39cc2851bfd114e22984928e6f17f4561473589360442399c44f0b611cc61c083bb009a11b2397c43501851c8608587208e5b3bdc193472b850a3faa392c43307751c8e20f825d01851c8608280328e3b039408747198a2e168a38ac5730aea030a268c4d10bad18661868561207e18647478193139e1e5a0adc19f02b51c4e26582908e23067c182470f94c2090a386c70d0e1e0f841ef8c3a8e1f38941f28c3c8e1b30fc71783e31c4d1c2e10986e88e0f12b426e470183d6349a37ec2d7056d1866820903e80bb017430c464f80ba193a337c05d0cdd114e02e84528637017418d45f580ba17d2108c05d042101be02e806e85d7017417546f980ba3eca37bc05d0f9906a602e81a88597017416541df80ba077a37ac05d1df5002602e80088de7017461c46ef80ba297a375c05d20211ba602e89788dc3017479c46d980ba272a25ac05d09691b5602e897a83cb01740f246cd80ba278a365c05d12b1142602e85088613017418446c980ba2492363c05d20b51b1602e87a08d8301745f746bd80ba3e8235cc05d17d91ade02e8cb48d630174743434980ba0d2234fc05d18a11a7602e8e9681870174061443380ba10ca019c05d0065113e02e844e822b09b408a45538416154a097caa70b1d04b6096812f1dbd1a6e042816e8d1b00b44af45eb80ba041c49343919d4224e205dc4a508f102e6201839080d311ec1e94061813205ba02ec06900ba1b24166869a80bb1a3402e84770e01017634680b900ba0184614870080c3018438087071b1611443b9875d0dd612ec24a8762817302e437a405d817201742b386f480bb01a405d870700ba1bac38090310dc102ee02e82cd0d9102e634e80b900ba17aa05cc69d185202e429580bb0b091a767f187008bd7263c2ed409f85e2254c7394063813e3c0a02ec06300ba17aa034c0690d371c04346c4510d991a0e0bc81a48cff1b64675467d894211e2034c7671d12261c3754061817602e403180610b9601a2338c37f0a5118a63148cee86370c3482c831a8cdf25e4175466d94423c2c76d45518aa216320f3c5a50c9106760f3819c8cc319840a8814f19151986000814d1829196647588e5097623c2327c07f1e1d079e0f38153029a2fc2322c089000113462dc84d08c6f0d9c1f646299ca611bc723445388aa114c01946278aea0cb2312c4190149187e23481108c3b3c0c2178039000118660408e648bff01dc7b045fd95522b7a2a8c3df0aa1016602b805919bd17e602e804d155d17de3f780fb103917d64bd85f08bab00e40668f028b6b1a8401e8af88b3703340628c10836302fc0d845978b7a) (ReplayFast.packedGroup 6 0xd3c0074139814e046402c82b102ca17ac1cd81070a16039c08480f9059a14fc2d381a1061e0eb41ff82450272106c54641a18736142c29f85a70ae6126c32b81f7150e0ffc09c894d151a0b9c24184f3084a07c44a481c31cd1039e25380a781ce119c05380e7094606841d383ad093a080a0d0c0590562029c0fa80e7059a128c12f81f701f207241628335074606842958e471ca2311472a8d9d1c16373c20180750196007c0de8d3702e21c5219ac4970766133419a425f823205940e7849d04be0e6c10140e780b2029c03882b10a160b3407c80e70e3a16cc1ba806b06ad0dd617382ef06af175c2f388d2866b0724268837b10f2390c72583e31889029e07c8059059a029c196c4d103e70dec0f940e188ce0eea053c05905620464053816501c2073e1ba872082cb142c1ab40e1814e0d7c02c80f50a160b343bc85b30bae117c44540a7839e029c19a83b6814f073c02c82b1065a0b3407c80e103fa029c24e84d101ea10fc0b241cf865a046402c82b10a160b3407c81cf01c207f40f58c43076e11e4230872109460f3a0e7c1190a160ed41dd839b08f2118439080a7039d0d9602c820f859a1514107428b934e281c17d8a7481c30384482828a86bb3d7451d435783d6073a196c2990232088c1528714861f00940fe42f59196267445f425f82321c8400641c18a5a070212cc01b01d908ce1d780ec824b0e141bc4059824a128402c420f89d620e446982fb10c907ce18788d2834313441bd40599d3e01620b2c45b111504be1348f8281932fdc57a40bb8a8204ba02cc125094e049402c80c901f207240b287650052020400b802719f2310c24d8d290342151405d82070f961ec43c8873b0f06338c3b841a1810202cc20e8c370abe1c220b2c12500b2032420e803106ae310c0b281a103e617842ee85cb0b0e0ea43a541f3806229847e380f90a8a07241bd849b04b10686494828503f5059602c8165073615f20b2c05906ae0e6c17a40c981060d4c3b2405980b2129c09240bb8eca3a741b2405994020162030c9f7145a0bc44eb405980b20acc14d8061050a3f1c4b089de80c3049405d805905660ae42d6852300c2032408fc16d048d03260d086a70936047a030c3d1077101660b280f9024a02ec0e4805904660eb41af8a8700e2129415c820f01ea07cc2a280610cfe0322119c165150e03e409280bb00b20ecc0128232848b14343994233856607ec2d785ad04be0d742a2876512961cea0b2c0f901760592107c0f9041e07ec12f894a841f07242408e4b1ca231141f087f884070f441d941658772009410140c988be26ca05dc0bb0249016602c812501061d9401882331f8e0ae420d816d0489016602c82b2815f05940574059824a020c3b28031065a007420c80f9039216a410780610bbe1d1c1cc8099004a10f42c4849b09920f5c2b281df0abe07bc0b88059089e388202cce6b00b2398462c8e1b1c06102c0644399824a020c3b2834d07650cb62ad822c841f16a409284a508a1059610783011216279a091c12302c90bd61a98399065904d609a88fd05ea0bec4c240ed840603b40ff425983e213246f981ad1255049674f84b31d12049407c825905721dd402785310866091a12cc4b304b214c6427883911a61fc42b184951151096607c84b304b210ec2ca843384d618d4298430f8912179a12cc0f9024a1d3c3ba8071002e1bf4259820303fe0c3c12c81ef086614ec1da453180d60c9c43345258926106410d411f9c7a047c71d45118b7e17042de89bc89d729fc46244cf8a82233a259c12505661d3c2d6852501f23a7c0e481b9096601ac6ce8e431aca395428c870a896716a4228c5dd08f1113e29886eb06f50ffe28887150b9d0f3e1ae840d08790f2e1428fb4824b127409242d98a8a0b6218ec8b51dde2192187c0bd05150bae3a1885e824b03e474f8497039201ac26483c71c4503e609284a101f10b6646588a9109e22fc43c8d3310090b26805845a81f30f2c07c82c905b21d3415c8a650b5216b414d82eb0bf20c3c18e43cb85920494017801d093a043c15c43739136222c45f8fa510f10526144806e823f052408f427f951634ec52540f981f20a247f5812481f30b2407c82b8835b12242f440f9824a29942d485ad093a128407380710ef60a0c53285ad024a0a6c1648e9f093a16a425080e700e200743bc827f128a0dcc07c8763092a127c1e98c3681f309fc07c8337035a1c921b9c2c9024a29942d6849d0b521284073807104fe1de418e82c9024a07fc29d83348677226c75c888a866b13ac1da4321896629ba188cacf18da2a52132cf43118105a61858e16829305a409185410291048e0918ad1095a2ae20b4c1650a821cda0b2c12315c1052654e88c0824b0b2474f82b305360494144855903f609942b38320824b0b2415c82b30b520b640a481250cde0cf40b4877c824b052416482b902ca04940b68f1c83e324dc0f884cf095a2b02092c2c902490596164814903f6059425282b30b52177423c829b12420b2474f81fb04be0ae415985a905b217741888977066a151419d862112962012188c71503560cf20b2c2c9024a052616482b9056616a42d6829b05b20f2c2fc85dd0e8e0a742d78e9f03e609fc1418227089e0c4425285d905d619bc7b3857708f238f424d81d507320ffc0a483cf06ba)) (q (ReplayFast.packedGroup 6 0x19ac10e857b0185032618980c881270c540a1400d81f215140068079092e125416b80f500e20a64049901b02520c74083409380b215c40074079801a03d42a2809300f103262bd86b68127016403881190532003c006810b020a0b2c231850e801b0034038c059040e01c4253854510f201c4252888b00b2126c80584591f460d7c5d088be80e303e42a28203093e016400784950a8a01c424e88bf0ae2232c27c82df04fd01c66cb80599406024c02c8ba900b203a424c84a3094e0a640648071001903260078561012703a414c8545012612bc006849b01ea01e2049c54501f22194049811500b2127c07c80e9001a03d414c854515760814084832905de0b9c09480e702aa417c47a40938126129c02c409381d20a6402c80c9022a07a4329800d01261c7208ac059093e03e42a288050fe221944678115116904263a1905f06a903a602c84a701d1041e4708eb911cd03a607c80590a8a127c10140c98946016203cc2c91115016603c80c900b103863dc826e819303842a280790192244c1b9807901d21d1c15940e98a8a1c0a064c0791d3e01e4064805881c301e43b340c99286068403c854501f203a4070810707960322083c54500f2149c08340c981ea0322070c49701c103a624a80e1821203a403c87670a8a0382084c49d00f2068416b81470ee903a6092807903420a6c14e815b092e01e43b381250b5a04240b1820501f215140748864821304240d0c0790571056e0878147809a03b2092c0790565042607c854502b501c616b807081673bf468840a994420a42053ca5b14aa000203cc2cd00f2029c084854506e60b342a280790e06029c15883ea814f0b342a28079056e16b4252852306e501e6166854501660494053807903da003c29186f70a5216ac28380530e3a1bcc61583150d721314620849280f3151405982cd00f202a41b98497014f0b342a28079014e038643c889b115222d460688ca814f01e409280f501661684166854501c212740534107919e21e4462888b0ec222fa053c8cf117e0c442a080a681c3151405985a1059a01e409282b101f2406429186f70a52169402981070e3a0b9c13082ef048e09ac193886480f3049405985a1059a151407c84490e06051c1b982b10b42003c03c8c2b044215dc0e78261087a091c0fb80e0828f0684224849d028e07aa0f6c49706e505960fb8fa8820f2984083892103fa09ec5358317017e1602092c2cd016600342a280f903e502ce00782cd016607b410782b103e2049437e8777067e17342b081652036039438e804d03fa41241cb84791005049607c820f01ea15141668124841f00340f8c545059a07b405980f9001e07c424a820283e3158416c41ed801e02cc16685450892148c29484f50a0e15bc0f6805308d6043c2b6802707aa030c0a08879119634ec45441ed8a4616b415b40b3859a151405981ed06e507ae0f58a3e83db02cc0f682d70c620ac41668545013603e422488cf100a20e44328879118a226c44588cb0fe207c413684fd08821e9c044833f064e245415d8be883db0b342a280b306e60b342a280f9089200340f840b381f20b342a280b302b703d4092c49d0193219440288790fe2056c45a40b3893a02cc07c82cd0a8a026c06488cf059a151448388c4819306e40f68a73127e23ec2998089183502ce2248529001a0adc2d481250166084c53540a7864213e406480a70aa2292a064c51b0191070e7b481c28407219445a87f1034e3aca0f9c84f027221920f8c84f100a20e44328dd1119507b64328805182e16420f5ca33146e281c3b08a0e83873cdc2f841ad832617c20d3c84f05e220e20d0cc33009e07a20b1cc2b0aba00743a4415989ee14ba0a3c84f02732adc41c400f81f20164166800f065901860308159066103a641c8e73109d039e51d88f91dde2b8a053cc6d08be0d9c52e400f801e03e41b24071a03605940a3400f80b20a6405382cd0a8a003c03882850942126c006824702c60b9c0f882ef035a234a038c00f02721eda007c0a71b2e03e409c8059059a0a6408c8071050a3f1c395800d048e0814027856901ce087c00781fd09460b12073c1b90a8a1ddc23c871d021e199c074894d0436124c0f888bf1af226741aa4071814e365c09c829900b20b3407c80e70ad615a4302820500e2128c24e85450342125c2a281f111a612242a288d30bd20d74145896d2045068656e89d915e628cc7a08ab280e3003414c81190dfa406c0b2871d0df201c20b2c0bd04520a9209cc55f014d02a67a580a90a5240641c18097045d029e02c82cd0a8a234c0b2854500b20b3405381390a8a23120b2c0f900b215141668864814f365c05341399b9a20e2053c0f900b2029c107411f81d6199c0ca82e6820f07dc12040a781f20164166854503e6016414c80f9014e0b3415f82050a8a0bd2038c07103f9039e0f68e050c09029e07c8059059a0cb40068059059a029c084867d014e04e402c80e703ee047a073c0a7020e039c08486570ae6128421e41398272016416680a7021219f209cc0e7014e0164158813902ca06841d383ad0942080a0d0c107021206841c3834d006215d42b98227186d06861d9839b0212069c24d8e9282cb041c084865702ca07ac62183b703420e1a0b2c0f9061d04e60538059056204640b285eb073604e40fa83b70343) (ReplayFast.packedGroup 6 0xeb45c0408b87ba0fd414d8428806f031421780370c1a37243268682809f36cc0458db6807b1284001c003007a0fc40274053885e031427f404f800600f4206843d009e3094029814b1b8e0ec45c086bf0b260a446db404f9f9e000a01ec0c71b7e0aec6e1811d01c6037c5c08dcb007a043c027815d184900f60638dbf0576047406f8b81007a370c0a58167184a10bc06283e309fd059e08e80e3057600340e6411d99b2370c08e8dc682bb35fc28c8a78823b031c6df800307620e945c08dc1080e16d400183a51b82101c1d88b811b96015c03d80c71b7e0aec2378dc9082204740a5813d1a9e0a7478b413d882200f400f8057019a05d40338f770c0e3f4435984b9049236f406182f30326309c690411d800610441d28dc1080e031c6df83b1170200f41a1807b0226181c3448695144a14ac25c8dbd1e8a353c3688db704fa164c2a6811d0879044e0368b80818f000c046c3ab1b8d000e0018dc6806f035401b842f0c12183430a864d011a317406383dd0531037e071804d0225010e7c98b808007371415d80431a9e000c5c083a91b8200340888a1b0296038c66c80df1b9211e43b3849b0991037e06a84d70022191c17f400380a6000c6df814b0cba05b461240039a9e014c0018cd9001a0ab2001c3a11b820ebc5c080d50576000c23784791b921d9c17b84c908f605d40a58ee90c9a29240d18d21064604f475b806b1b79014e15d82b08087371415d80431b7e014c1d783a11702370406f8f45021e3a2c6e480d919b211bc1c88de481bf372c00f8dc5170203446e0814b02ce05746128d21006e10bc30386091fa218540468c5d07ba370c1a6876504be0ab406c8cd902f600440998a411b91010e15d80df17020ea46e08dcb001a0d0420181110296059c612804307ca186c12b82cb0c2e03bc342822081bf0aec02a80d115a6181c7758fd105ae3d1408881b9036637240b88189030e062c2028cd91a4205a46de838901be3a342ff82fd108e12b409b42d78296059c32e8c24859b21c443c854310e50b2e1a0868b0ca20b262bf8d7e857f0afc45e88be857f150c26742bb88ce371a15cc16b1a9d0ade3588200856b18f466c42b384ba106464c42ad81c6097a12bc0cb056a02320f1c1e319b1076e20286d51b9101266e583dd013208c40fd8ccf009235fc6d9836706d206fc0ed4049999e35fc6d980490a3206fc1b740278c1600641d48dc100b60ec46e2840301aa372c0178027005a0ebc6df8d21192e03740a681731b92135c1568c2504ae3c2c6de425780ee0bbc6fe80651b6e36cc12b823d0c061b2c11342b1801a0442089c00d02250ab61f2844d0c350a9625e8d20853b1d9c23c429b8802370a14ccd21148e370a14bcf29085d0a4611c8d7e85173484075c0eb19b10a060bc81771b9212e46de427f9102067c3f041b7842206da0d0c1a11f9109ee1938a9b1c2909b60f08413061107ce21882230b5a008a0d8c0cd1db9051e00684a1093e151424a849d09e604440a381f31fd61cac140828907660eec04d864f099a07dc74485370a7a0c64655826d1961051e25084f3028e1db40d8426d88fe29720a3c4a1093a04442a28feb028e0ee40fb8e890a6e32ba0a3c4a10e56127c24e854506963a6c0b1409388ee11d444b88b1110e024c1d58439086a051c43a827b119a09fc7a18367106a22ec1808ba10a422134133c5ad04cd024e23a888704fe0d7c04982910bba16942e5852111760d9c43a8fd91ed6107420c828b076a09b41fe8ce710c10a46167828b10c1024e0498766828f11d4443889714d210e443a83ab08ea221c1b388bb174214842d285dd028e024e04982cf10c10a2e04988cd08ee22c444b8f4305f620d2049c09304f509fe23a888714d2225a13dc6fb0969024e2e4847708ea221c44b844101260c544268835052e171c13d83ab087221d47d188bb19e2148213dc2ef0e59024e45885f10956024c44b832308821654135832b06aa1164136c35f112e1104253852910ea3e8c45d426190f6234421388b681e716ac2d680f284bf11a44ad40cf902e033c40e424588f61322120c46f1a0108ee041835b04760f641e980bf03bd08ee246852306b616ac28287950a4908be3f387e3206a1fca115c05b00f6101c31142218a820db2054c5c9144202a476d421f82c208aa10ec7090769086e00682d0841709b411d4195900a082c42740a9832a02a2109c40107be3b22008ceeb0d1211bc20580111bc908460c5818d1db502de05b8708841f284c44842079c6211b2101c4130b0907ce20e83b283e32af440241ed9b82102c6e441eb982e233a0f4c6611a2619846008c74824b12c409241c5838a348a0e7ca590001058e0b1880483430d7c67e416390f2044429b809b0c8a1fc20adc4150421055625b85bf1f3e0e3c2f4412d83ae04b20a3c0bd017e161a0a1cf811ef904b6156851c82330a3408c4125896e238a08cc4311d7637fa08ac1e71d79042e03b812c82130034549410784462a147204105844630cc00c801d092e04142d68f8f0ca50416052862507a503e6626835881d314e43f240e787060ddc36540c98326030a049c42109b101e634681c680e322a41e1887880b315e42bb80c2801f003c46e844711bd003e221844111c500360078943001a126c03c400d801e01e402c800d00e2024c14c81190192)))) (q (q (ReplayFast.packedGroup 6 0x11c0058dc3009637041a3840709aa139423b8dc501aa0f7c21486a51e221a146e580ef06da14ac28a849f0599014e0058dc300963704203805b0006325c1d583af1b8a2e046e580d500723c0c00f80430c0e18fc775869f1b7a05dc3678db300ba064c0cb8d2119b203740a6847d00ce39cc08d40518016370c0258dc1080e016c03d8003192e36fc028841107622e046e580cd1eee007c30382810d6609240618193032e348466c814d027901460258dbf0016370c6e283df01aa37046e580511a42064c02983030d461a5c02cce0f00af11ec8204053803e162c3918db680a3007c0058dc31b8a0f7c06a8003192e011c1a3840700b601ec06e814d006e309402880d71b6e35fc12e869f0d5a14646de8681151201942f9854d1b6606ec11e822880a305340b980dd07be011c1a3805b00f61a943518f110c5e1a142fd8ee3137e03bc07f836d052613ec09984471ef1012e0058dc3074236fc1a183a51b8a03541ef83a91702372c024cd630a3235fa005c003192e371c0058d4f009230940a98037074a0124612800b1a9e000c64b8153006e01446df80471b8e034c1ee83b100a62e02024c3f70832012c0058d4f1b8e000c64b80491b821334648847b0752348425e8b808093012c6e384e100ae2e04162814b00923714201805b0096002c6a780d50006325c0818d2101ba126c26583d7033236f4032855b1b65015e0248dc500a236fc02584ab0016353c0018c97077a2b4c30386891fa2117402b84d50206348406e8173029a39b40994057809237140288dbf15a61834326840300b6012c0058d4f01aa020c0018c97023a030c12480571a421244269805907ad015e03b8173029a06c2025c00b1a9e01246e280d500a236fc0018c971b9205e426b804b034a052c0a682c51a422e045698607021e038c6e0404b80a236fc6e3864b1e522b4c5c0817f0c8e01446df864b1e522b4c5c08f111b92002c6a78dc7000611740ae8011004f009c66c40498016353c6e383a501a5002e6e3800b184a012420683f309e210f402580bd07e6103404181df02d63f2c1ea404b9b8e012420683a51b8201446df80830006325c0d486d9193237240f68d2119b211bc06e81311bc901260288dbf010637140248b8100aa034456986071fa2012c02b8dc1082a0d4c31e8cd901d6030c0d4864f02e2062c6e48d2119da36f420285ff04a60bf42ad813708f60f6a075c0831b8a012402b8dc1082a18f466c80511b7e2e045698f29017a37145c080d100aa0adc6de81810402076c35e86cf1b65015e15a84031b8e012c0288dbf00922e0456986071dd63ca406880551bca3724273810303523484124807702f6188a025c003192e036406d81e2809301446df8dc7075237046e5804902fa012c77581fb01060acc36a8cd91bca3722025c3410d020b22024cdc70016309402583a91b8201446df834100b6000c64b83dd02be348403b80dd0091002e0018dc700a2325c0058d2102a200dc1d88b811b7e011c04180530d7e0f7411880ea801701446df8dc70006325c13a8cd901b6002c6e48057022637040f6816882270e946e340579b8e09d466c800b1b92060c0018c9701b6015c03a80511b7e011c6e280cb02da10146e084150c9e0ea41248ec3022505b620181699bca11bc098c6390d261a82028cdc70006325c0288c25074237040468dc5006e032c0a981511a9e34841d78b810c3a181c13a8cd90022002c6e4405180a20fd404b84190936342a06fc003192e06240c782a51a9d013e1cf8dc0806f000c64b8175006e371a01fc6a50d6a152a01bcdc50196000c64b803f030e2e0401b8dc31eea317201bc187170205b46e280cb0006325c01f80850742370430e80530c0e18243088eeb1fa218b43548101006e353c098804f1b92379415a404f8006032c04283a11b82187430886a908060d3404184e701be040c027413187423704213816909b500de6e28003192e05b41af8131006e372426a81031bde0f246904187875e05b66e28dbf0c36185c317865d1702000c64b803f1b8e05f407f816d02ff0ea46e0416d8c36185c3428f110c260f9403a805b02da0d04077836d0be6074c33d417d8006325c0bac0db01ba0a2a027c47b009e34820b6c40307ca095a0b4ce8500220ad46a741318006325c0a984d7006d013e0018c9702a2037430386091fa21854027813281d7000c64b8d2102a22e0401c805501ba01dc6df865d1b8a371c20683a509e210f46e083410d7e10bc30386091fa217cc30a81bb009e04cc098847b05a608248008565044e36ca027c003192e05440bf817d1b9236f420b86c10d62013a069c0d307622e02069c16d1b82000c64b80cd02ea181c306864d01a6052c0a98c25134a12446e480e3802203aa069c40d030e10f42c9828102d236dc37a80d301c5061e26a84e5034a05e46e441758006175464b416d8006325c1d88b81007203344c88dc107622e040668003192e00e46908173029a0ef40d283ab1e0612f46df86071cde1a24775816d07121a8466c819703d905b60b986f502d309741348db701a636f20b3c47b07dd034e0698fb082bb11bc075411d8006325c0cb818d032633646a78d21029a0bfa087cdc7075207fa01ecad31f02084a001c003093a00f2071c1911b79037e20b89fd1a160f7461280cb085100f601e82b0818f) (q (ReplayFast.packedGroup 6 0x36e06d805d094e069c04388a90fe204ac0068f3b0021037e251853681b7129c06d84a31115036e3f8800d0022036c45f85d3100a046478340db801a004407d81a0810f125c4458495116a0c8c006801108f2126c3f881b902223b8203dcd97118901de0eb8f531071011e023889a80eb01dc2eb807480ef01d42dc85bb0ebd01d606f807b00ea01dc043871b0e3e39bc38b408781b61b4c03b81570dd901de24e800d01be021c36140758042036c03b807501c6038424b848f0f0d0386071815701c1038e06f86c281c3125437640db81b6038424a86410dcd038606d80e1022e11cc36d40e181b601dc03d8495093a1ebc1c5879c81bf128406dc0db0dda01dc3738f590dc5036e00680db09361b0a06dc497010f004436d807700ea123a037c06f01b63fdc18586330366021c0a440db8c6613bc5fa406f85122fec03740d787621652069c1ab0671031e32c84b7018d02de2e480b6819f3ccc02e400b8016098a065c6b10be9031e25688ee818b0afc46188b90a8e231205cc5c90e2502763ea87f7033e2002046c08d01a2032c580408d96ce031460a408b811610047f8408b9ad6101c6b7403d807a1e9411a8d551ab211bc66840838b3e147a02ec083108e019c02e88508107018c23b811700c6112c425806710a220f46e6882280cf019c4238fe700c5019e03387db00c6020c388883c81073b0403140679086019c041884d00c6022c48f884081173e9442485051541020e24d8845108612b42238e8100cd01c64ae852880cf129c41f40659fd610ec744844b08ee07dc070814680c7213c6dd884280bb40d4421405b8ac2058202cd019089229847e3405793a62b8417d8a2880ab078480c83c103ca0154224805280ab0f040f084130dd20cba029c01908260a1c4e7813f013a1c3a027c28313c20d12025c4a511d9010e021854508ea012c4658471113622d481a856111a5012e23a854508e2226c45a84a3008f125c2a688a9007239ba021c54508ea11c445a88cf1136125c45484ad0e7a128c43c4027907200341df801080430034008c0270042004440b4021a0ba207c08a905d103e010c0138767059e008440540439fce009e025882100a62034023881720ba207c0218026808f013c41085230b4a3f94023405380a62082025c8210096014e24f8046809720840258043008d014623b8116809f417440f404b806e011a024c49b0aad011e40a90351021009e40e8815084e14540678819008e38cc013880a808f20442df85e3143a17a2021c817101a204424e8fa5101d004682e881f1d82004482e881f0b92176c82e881f101611d401040118086004440c40439fce307440f4037892a00da01ecc19007a304201fc59b019a031460c803d88de2f9a01cc071119500de01b80390876051c23b84a1093a14542c4800d0eda044401e82d1196232b46598c811d0a075401f403d801a151429b403788923fac20f825d084612ac26185ed1fca00da01cc4ed09c613bc0a34037889212d424f85450f961e443d88fb90f4500ce29b8752804f0bec4044011901639e422580111021008640880211b76207a010c8110022204440a90351041004640a8305101e1d744ab88151bde12b473784d907be129c406400b883a104c1d940098162064c07980328007371c0048b810006002c6e183a5074237146e58dbf01a20f7c1a180488013371c1d480038012353c31e8dc10012353c66c8011000611bc6e48dc71e8a052c15c8c25076200da001ccd90016370c6e089bf0006325c06d868f1d4237941c48ad71b9234846de807f0d3d004666c8dc10016370c0018c97170200e40088027137d004601e8b81002233646e0846f1b92371c0048d4f09ce06340018c970072002c6e18dc1004237140688f030c0e1a5402b848a804337040048d4f0016370c161802108f60fe42458c25052e1a6201ec003192e2e0401c801119b2036c0058dc31b82101c0048d4f1b7e05a46e48dc709ce00f46e282c308f6122c6538698807b00246a7818d0016370c56986070d2a0162010c0091a9e139c0c68411042e10f46e5801f096900460018c9719b2036c0058dc31b82101c0048d4f07ba00446e280211b7e0f8c612807d009e05a46e4841109d20d240fc843c804f1a3c3498ea10c22018c4a04021802202346e2401187ba002c6e180091a9e0f841ef8c251b7e05ac1b84009809600246e284d70016370c0088dc1004236fc01e8b810752371a008c0111b7e00860108dc68023002c6e18347009600246e284d701aa10241ef803d08522e0435280111e2202e2010c00900a230940258dc509ae03540bc83af0086192c35280530349002602581790016370c0018c97004236fc02380091b8e0ec41d28b811b8203347818f2904550026004804f1701004602584ab0006057423780271b8d00260508003192e00846df804700963c0c30381131b82004466c805500b6372c6db801f0011016e0058dc3031e273406f4055849e092c6de8db301020af2027c3b11b8d008602d8d2100fe013c0c780c70016370c0258003192e015401c80cd1e06181c01082490dc1013e0258003192e33641d68b810072033478186070022013a02dc04b0016370c0018c9708fe12f4063404b8096371a029c14b01160dc2025c04b1b9101460018c9702a600da025c05300a2000c64b80531b7e) (ReplayFast.packedGroup 6 0x93404740c591023c140084091837a07747bd407b8b7a179c2c685e5030a05642c7825500f5018e0df806280f3003440d8f4d001a206c1df883480c7195403140158d520052030c4250b92009a02cc0791241015602482cf008101263b380418a8a009a01bc39d0769006620c800d01f20f6a004c00d006e012400486711d8203147a580408013015401b8009058e085c34e400980aa065c0589019006e04540f284c9003200bc24d81110012148a02ac0c71b2e1994144803700aa34640db805880ab01546cb80c70512012401b81151e9603240638289025e199402cc4490a520eac7b54055a032031c6cb8289009200dc2c48edb01a6148c0fb84490cca14a4283835f1e9611d41d58383013208ec7b584c11d3a018424d805500b200dc23a800d002201ac1178eb31dea2152030cedb098213d42e8851500c23a4406740619e963b6c2e885150252039406d80e7078e024409a80af00c240d466188aa81b73b6c06d83c71db6174404880df00020f3459340df801a07640748f4f181e0bec69d88551e3e253a06dc3c7045e331c6be815318b5034e32f85dc818f031c29440cf80d60f1c04840c980820312063c66507561652049c0c70cb204944744091988e2ebc1e68e5680b322045348890809301642248048810f22047828f46809301242914055828a114a024c5570b5a01244a8850720320244365404980920154097850304ce012602485230b5a16942b680870b6e17c2043c037010d00ce01981930d39021e4a684ca80df08fc2a78a6080b70b3c03740418ade1584006856d1f4e17440208d970a4613d4008887d0dba2214043812100b501062b08c2901260034008856f0ac200342b68fa70192021c03e801f00821eec36b8d3908be33141f1800081931584294852306be13d477a8def0ffe03243f240c58ce200dc29184f51e96158441a87f5018a03260b0855300b903160068c0f0222026c34340c383260bb2043c1e50282030a042c5a51d7d01d603a89c680f701d44ea406780ea3dba00ac0750029018e03a860080a7178c023404b8322064c76d4047808e229c4558561115615140298067159a018c56a800d09462974025897500f6075c4c1893080f722ac3d88595096a108424e807b13ea0034799897480f72b2c45584a511da01dc74a8a2280ef0b8c69f404b801a25d413582851262075c199804a80c7018c5458aa514d20d9c7fa8a5c80cf172475f85c91d7a019c44788a110da3e9443f40678b923f9442c889f060a067c25387e480a7014c02dc56100b616942e485210c92072c1af84591515016e031800d0022229475e8567111e228c43f84410b8613f46f8882c80a7016c2b0805280b7016c5fd856d0d9a019c25a828901a5019e0338115004d019e033800d1fea3afc0b14067801a16942e4864912ea23b45528f1b1515016e2b6803700b63d2c25481e70c31014e2b683c103c24064374805303c9011e2a288ab008e22a2031c0871445011e48f85c91d7e21640068047114221fc4478eb901d23e94253886c808f003400885c90ee600340238067105a0bc4644827b0ffd011e7f28ebf128e011c07a80e90a521eec362813b01e6148a023c87f077e3ae44db40399c7e14b4716403388220322013c085116a009c03188cb008e00340198537067500ce0198063094e126c01c40338066081403188cb071a417c03d40338066021c1a288648067021403188cb001a00444028033018a065411b8076818b018c465800d111603140f885550b3a13f4462895d174103160068011019e018c0068011010a01de0b08537055d00ce01984a700c600cc03b80c501b6126c1ec40db803a0262062c063010a03144658161032a036c24d848681b70214043886517ea07ac61840c582c2087c11680c11ce101de03188cb010a00cc0b08195001a01dc60f8c2f03e24064116407780c60214019807710f2232c0b08195018a10841f440c5810a021c4328df917ea07aa03bc161209a08b2019c00d0066058c0068537018a0fd403b852903e1031600681110a6e324c7a581f0810b127425087f1001a00444458f19107101de00682af0021018e0318449117d018e0438865001a004428a808511a601dc41c80c500c60c3408381f11ea5031641c80770fe2226c0068011018a3c6444540c5893a125c45a899b115101de04288d300ee233c252888b094e21e41b385710a362312042c839010a299c02e4085801a14540438865018a27940f84077801a00440428805089201da042c08710ca0a1c042800d00221c0c0f085651e66018c111826d01e10216224808710ca003400888bf03e20a1c6ff893d086e0174042820501b6222c25284970fe20b7445440db810e219406d887903c2108431b40db810e3fd443240c5801a3d4c008407b80f622fa043c02701b622fc06288cb010e00e47664027804e003425380de81b7036c7a5887881b70314465808711520f0c3d9807a818b036c070806301c603ac22488c510f2003446788bf018a19ec19281f11116129408240eb8ae2234c7b8883881c7157c071407780ee22fa071c8c501c2018c39c856101b6112403a8805001a004443c808706461bfc45f81f10cea0aa4157836306ce0dac14a82930be6222c315849d0202129404d877f099222d4044819f03723062070c00d00221124799813903e1))) (q (q (ReplayFast.packedGroup 6 0x86c00681050ac20584007861f002a0a840e1829f1d0611d41d080130bde416401284b48027003400c801f1a7228f4372400f802a0a840e180050b5a148c00d856d0ac20a7c74185670b5e043c146856f020a05841da800f158e0062007c3b50ac204142b385890bde11d41ce8a17002e00ac1fe84b50066131c03c800f00520272007c3b5142e0ff400685e3011a004c30e860f0d5e00c400781e9014e017c059403185aa039c6474029801a0bac385800f00520672007c027001e1e9c01a402983ae004200dc56f0ac20c343cb903f20b200ca00ac0050ac20054741856d0b2a254437c8019062a030a00ac029003204142b081610206005200cc1030be10056018801b05ca09cc3634005800a159c0308921053e005418a81ad05cd00562b38921005212d2002c00500320f142d48593008200542ed4019800a006418a803b1db6010201dc5ed1d7a010200cc105000a0c5400c80610be2164c26384a907f6091a01ac8d511b2232446b40198b26001418a80bd0ac2006402584be804b0c5405e84bf0326390200cc00500ee0422002c56f0e5e0414006807f010201f400f856101be34a40b08005036a006408080eb01d203cc078828f0556067c5278c1a803317241d885da800b020403f80df061d00062b380410b92000401e80590bb600142c98015876207f2009cb5b165a2d745a0830716c1001676b803f008217242ed85670012000401e85611cfe01640828055004e16240fe80a9036e15b400c80250172005c0b8804b00ea1c2410e8045151e03643b783dd00de052c01d80b1016e005400280d516b606f45ac4005800a004c033842b0d4a1a8c31786b50d2e00d41068b9b163a2db407781d301fd00ee2c4810500820024000802700aa00f42b0800d0ace17242ed805903fa009400b856d0172012c03a8709043a01143b783dd00de052c1af8171003206dc0548e7f00760344023403b81420244009800500da181c344803b014603341c98d770a5a354a01dc03b0d76021c04540a19ad6350472d80cd08fe021a03ac0410b920034112835107690116020810500aa00042e4803d0ace016400680090ac207f42b680b9009605c42ed8025002e00640db80a91cfe009c2c48709043a115c1af80450b620a8c00d81bb070e0f74037814b002a01d40238f7d0c1a02446b58d4119ee0a9c0434091802a01d47be86071dca00ec05684071cce190c6eb404787ba010402a85c901522a3c0828001007a159c02c800d0ac207f42b680b902e2009400c8e7f004e162402384030075011e1ee8589008e36046e986790802304a023c3dd0b12011c056840101223682023c067085609443528d891e5219e200aca8f0029011602080550b92176c05485670e122a3c01e810500020164004856103fa009410e856d0172012c0b88017003206dc73f80270b12011c289838703760f740508015816202dc00a8b6317262e1406a825100cd005600a8bc1172a2d945c3852d01aa02aa00ac347019e2d6c5a28b6b1636035406e8045002a10aa067c347019e14b45b48b9b16ae2ca402e80d504a2042c0228b7a819f28943488f111d9e1a9431d8fbe816f2e5c5c48bbb16a62c945bb8bc3176e0d1c06e8045038102c60588bbb080e2eda058c40308022ed2050c589020a01040048001004e015401e8561001a159c2e485db00b207f401280170ada02e40258709043a011c1c383dd00de052c28981bb06be05c400c81b7015239fc03a803b015a1aec0458087080610046d08dd3012333d410a8091058217bc72240879efa183432684d9034901d605080d1019a322c6bb8d6b024e354a01dc03b00ea050c21540759b5a36346c28da304a228aa01dc03b1ef601d430786110d5e1aa421580110eb603bc0eb82f908b21fea037c35f036e37dc037865b1ae206740f4840301a2304c7bd406f801a021c3ee83051bde09fa01fc0410b9217742ed81f701ad00f648f8040802f15842e480090ace003439f825f1ea20872000c49b0082172475e8561093203e4004800d072a00f400b802b00fa007c69c8387198a1b5c00083e3197500f625a80410b92041475e8561020e15b400680b1098e1bbc2f8849b05de01e40898421007a021c3ee84df013a1d74496805c807b01042e485db02260ec41d580b10b2610840828ebd04221584263856d0dde041c24c800d01f2012c24d8567092616bc05b8735013619b4037847b014e00f474a8086807b35c42e48009020a162442b803f0c3a183c339811504f200f438580cf10a5045610c899f097a073a089c0410b923af42b084c70ada02c4377849901f2012c2b384930b5e02dc21f85f105de1d9c2ca826b03ee0ed41af832708b22152043c011010e211a087c1c7124103e62e4800d01f23f02083c285047e01be24c85611cfe126c142806e820b3f9c0204103862a12d2080c5450ea103ce2a2877081e3151439340ef8a8a152a075c5450f6903a62a2878e81cf15142a440e3804e248c25881d081c3125c01340df861a0ba204fc09f1e65036e6cf82391891034e3f48d570fd5033e1b38ebd10a9032624d8026810712540134047803600742894027808e009c250889f206a223a029c1d70105009e0138859105a014c7b888aa818f018418d40278eaa009c08b847508ee011c2f184c9001a03a408882cf111e227c25b8cb0811f) (ReplayFast.packedGroup 6 0x3400880250086012401a888d118220ec44e84411e6100d60248017118d00ce016802480130024020400380061c02018c0030bed00be2258040805b11dc020402b8006215a014c00310a9009e00188528047000c42e402180061f7200fc00310b5007600188608037000c433401980062092009c6630081001e00387e0800b010423a8004800f21f40038013000621544408f411051004e0018041000e223442a87111101001e0208fe7000e26d40068965051e0764155400f80ca0102003c82900063dc442a400380820b3c00c80130006008400387e71e3220ba003c00700320074024800300420c8c00d8895113a1f8c36f80fb001e224c2a0812d00f5003e02080210032000c3f180fb1d7e1694006800f0222013c33487fd01361914435401b8032000c006800f009205540ec8eb88033003c009801d00922204442888d1ffa21f2003c027001e2224001800d001e142475c8898800701047608019000e000c0d784a70336009c13084de8033001c00181af116d001e00181af000e224400c84bb019100660208759001714442f240078006007c48b40038082129c3ac867700062a1c12c809880070104028876701920914001800b1b31000e0208337067a096c3ac802302de00640f7800300a21d9c33b84a70192091475f85a5004e052c010800d001e045c076852307520ec41d78a1b01b2001c71b8e2b1c7214b400d40078082000c3b38c2100821d9c122870d10e600e400384d70bfa075c48c4007981634240038d608047010419b802905c2031c3ac833d04b6009c0208085004500a619b833d04b601043b38f3e804f016c020401f8962032200ece3300810066006800f06c1005e3ac8040802b1404459400f808211d408b400b801623fc45b400b8976009a002c041094612742ed8c290b96001401480410bb6172c00e80410bb616942918015001e01042528117093a30a42ed80050b96225442b802b142616a4070832905de0b9c1728129001612141af8ab50a362afa007c0410bb6129400284a3022e30a424e80e1048a172c2d985a9001e005c00f82ef00ae0b94005902d115a0d7c28d8ae6802f010408b81b9095a35d42f28260802b01040028c290bb6172c2d384a3093a129407085a50bc21cc400b8117001a06e412281c900660054086846d0746006403586288033010408b81c9006100562be802d005e160c00c80148067182c784802d017a160a018c857112a02bc82b802b9372373455840278962224200fcf85141a0ca45164005808200142ca85e103ee009a007c42d1419001602085db0b96128c252802b0136002408b849d0372038461482450b520034018800506be11ac007801f023e034c0198a3d1af6054c50684bb18b500ce42b889d1056083c3b440058082003401580090bb6172c25281c51006001400887fd11263f74415403180820e7c20781c51d3500ae02084a50bb6169c00b85e0803f01046148117003d009e02085db0b9600761dc841d04dd005e00e80270082045c24e80e109460d7c2ed8c290b4a172c00b8aeb02ce003c01582850486104c7e180a5003f072400f402b808230a4014c7450405005e02085db0b4a148c2e58c29022e3b5c0b283b904de005c04b8029006200ac13582468063230428d88d0805700ac19390170e0220dc05d88348057215c7fe885a8053231c42f8f711065009e02084a50946003401281c50bb6172c0b28802804b1784020401d80820074331838108da0134401401f80d6395200dc89509761d0200cc41900d1005e05f80b502b5004e0288040801f010400785cb08ca176a007c041093a0d7c009800f0756005c00c8f71001a045c00d8439084212940088117096e214c3ee83ed09ba054c1df401b9ee2216a00cc00f0002127445b84a5001e005c1d58117000212742108a0d0e0e038200bc00f07560004009849d112a2274448811710ae0bec2cb80e0801f1274009800f073e128c1d5811718521aac3a2831f042e3c2400b886305f6234200bc6291131004e007883700260eb416780728027127441780010842129441d882b104a1f6425b8f2e801f12740098475002e15042518c29022e274c4cc89a313ba225425b800f094a236a00bc4751852004c24e837f13a2276c81a89ba8027162424e842106be128c1d5837f0d561d146148117063e005c2a0801914722b84536800d12fe004c00d845513f63d1c67f82db0a6a0fb407a819b02521a6c47b401395ee004c1f3401b9472162425281f311ee24ec0eb8089041500662a08f71022e28a481a8856802f30a408b8017144e28d45178ffd10ad005e61480171ee22bb200bcc291b9a230200ac0c10c4d004e1e180e0801f067c37840058b260ec41d6800d0012178408b8207092e07d41d3804d0c623494251849d094a026c21a802f01ca0f4c0dc80010992003c00980050246053a009c4c9004e3844730801301b600546d08da508fe347200ac1b9047214643858c10802706e4264809d01c635b2007c001099216240498e190fd6001472f8da51baa396462783e3011d0016002852d048239aa002cde108de3372000c001001e001476b400f80c200142ca800f03ee004a007c105000a15840b0856d0b2a006c00a8567002e003c6fb8095003a00da00bc0050ada159c137401584e2032a007c00f00271774020400f8036)) (q (ReplayFast.packedGroup 5 0x34008801d0026231a001c0090002000a00bc009003e0052002c00b0002001481a8016800f002400d802d0016003400880070002007445680039126000c132401d8016000400e801f118e227441d855f0882171c55188cc803f3dc4019401d8016000401688b71ee220ba00dc009002b003400a4019801a001a002c0051119005e002887c802b005400c8010802b129c0144007800a005c27b801500160004008801b003a22340038fc5088e032200ec00b0036110427b8fc5088200047ee8459100e0d9c5d4887a8037000444e8f710055005e00a800b000200244608f710045005600a80091061005600a800510510056295801506be0d9c00b8826802b002c00d8ed70876002c01c80148037004402987f4802f002c7ec801708722ea425383b5043a285c3644015800220ea007c00f00150026004800b801a0054010800b0036001444e888d0882004441d828f089223343d3802f118d006e005801b001a007400284a11ee2303a00ec00b001a00442508ed5000d002e0028015001a008400d800b003a08c4382888d0022145441d85291b2e1124147835f118e23347e4905f0f4e03f407b844500c63d4a00ec01110760014403888d013e3c6402e89630fe5002e00d80211ee2365c415882f096e002a00dc021002a006c224801d003e127c01580831f0e009a010c021094e0084250801500622304002888d10f60d9c534889c806300a47b88038805300140148023004e0d9c534802a8043001c00a803100421f647b887f28063003400880fb1da90056002800d002200540038ed501f61f8c22080310fbe00d40388882806b3e940034031800a0054003800d00223b5407d87e30882303c2e3828f0062220c55180790ae21ca43f54031800a0a3c00380fb06fa3d5c7a687a70fd500660028007005600c475c4015819200140068011002a00d400c84a700620efa01ac005001a004400a8105006a20bc1df84a7018900d600a80351056129c7aa87d8806b00d42538007800a001a01ac005001a00441478443077e03ec01a85c7094e3d2c4418def0e323d4a01ac4a70fc500560828035000a222400a88b304ee21da01ac035006e00140068105002222042218955115e20bc2e2828f0b4639246f74037800a00d401b875710f900de0028035088e282c0388868806b00340088005006a041401b803b10fa282c434403b888637bc7d1886b104e171c7a985171be100de002888108863e8c4374035820a22b44498a0b10e1005e0fb8016806740d44154025805a010c44040178066005c0129019046614a2019c033006a00dc01cc82b206a20ba01bcf71003f00ac81a801e806b) (ReplayFast.packedGroup 1 0x10006004c00380248007006400788af0003002c00480150006000400c8017000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26392 : (runProg 6 (evenMask 217) (s26392,get4 s26392 0) p26392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h72 h76 h82 h84 h91 h100 h107 h110 h116 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26392 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4777 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5599 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6927,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3325,(R Z7680 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4861 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1215 84),(R Z5760 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2313,(R Z7072 u28 28),Z2313,Z2313⟩,Z3632⟩,⟨⟨(R Z462 u12 12),(R Z5208 u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1566,Z6716,Z1566,Z1566⟩,⟨(R u57 Z2524 57),(R (R Z7288 u44 44) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z5413,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1753 100),(R Z6808 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u119 Z2874 119),(R Z7494 u82 82),(R u119 Z2874 119),(R u119 Z2874 119)⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4798 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1056,Z5628,Z1056,Z1056⟩,⟨Z2030,(R (R Z6955 u44 44) u82 82),Z2030,Z2030⟩,⟨Z3384,(R (R Z7737 u28 28) u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4877 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R Z5792 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7113,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3689⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5270,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1605 u91 91),Z6741,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7322 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z4100⟩,⟨⟨Z778,(R Z5457 u91 91),Z778,Z778⟩,⟨(R u100 Z1846 100),Z6833,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2947 57),(R Z7546 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4816 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1125 u82 82) u118 118),Z5652,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u57 Z2086 57),Z7001,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3446,Z7770,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4893 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5816 u107 107),Z1358,Z1358⟩,⟨Z2427,Z7158,Z2427,Z2427⟩,Z3868⟩,⟨⟨Z638,Z5312,Z638,Z638⟩,⟨(R u1 Z1663 1),Z6764,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z7378,Z2667,Z2667⟩,Z4276⟩,⟨⟨(R u1 Z823 1),(R (R Z5478 u91 91) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R Z6872 u116 116),Z1876,Z1876⟩,⟨(R u57 Z3031 57),(R Z7590 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4834 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z5736,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z7053,Z2166,Z2166⟩,⟨Z3506,(R (R Z7828 u44 44) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z405 1),Z5019,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1487,Z5846,Z1487,Z1487⟩,⟨(R u110 Z2481 110),Z7227,(R u110 Z2481 110),(R u110 Z2481 110)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨(R u110 Z682 110),Z5375,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1717,Z6784,Z1717,Z1717⟩,⟨(R u119 Z2853 119),(R Z7447 u28 28),(R u119 Z2853 119),(R u119 Z2853 119)⟩,(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R Z938 u20 20),(R Z5505 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,Z6898,Z1928,Z1928⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7627 u44 44),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1028,Z5607,Z1028,Z1028⟩,⟨(R u7 Z1992 7),Z6935,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,Z7699,Z3352,Z3352⟩⟩,⟨⟨Z267,(R (R Z4865 u12 12) u76 76),Z267,Z267⟩,⟨(R u84 Z1226 84),Z5764,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7076,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3642⟩,⟨⟨Z485,(R (R Z5213 u91 91) u107 107),Z485,Z485⟩,⟨Z1581,Z6720,Z1581,Z1581⟩,⟨(R u121 Z2542 121),(R Z7297 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4048 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z5424 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1776,Z6813,Z1776,Z1776⟩,⟨Z2878,(R Z7505 u82 82),Z2878,Z2878⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,Z5633,Z1072,Z1072⟩,⟨(R Z2052 u36 36),Z6971,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3390,(R Z7748 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4881 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5796 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2396 110),(R Z7128 u28 28),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3696⟩,⟨⟨Z599,(R Z5283 u107 107),Z599,Z599⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6746 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),Z7337,(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,Z4120⟩,⟨⟨(R Z783 u12 12),(R Z5463 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1853 100),(R Z6845 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2957 121),(R Z7554 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4628⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4820 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,Z5713,Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z7009,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3470,Z7782,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4898 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1431 84),Z5820,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2448 u107 107),Z7177,(R Z2448 u107 107),(R Z2448 u107 107)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z651,(R Z5319 u91 91),Z651,Z651⟩,⟨(R Z1680 u161 161),Z6768,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7386 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4292⟩,⟨⟨(R u65 Z853 65),(R Z5483 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z6886,Z1893,Z1893⟩,⟨(R u121 Z3045 121),(R Z7594 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4712⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4849 u12 12) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5744,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2177,Z7057,Z2177,Z2177⟩,⟨Z3522,(R Z7843 u44 44),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z422 65),(R Z5028 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5852,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2489,(R Z7251 u28 28),Z2489,Z2489⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u110 Z691 110),(R Z5383 u107 107),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1730,(R Z6791 u116 116),Z1730,Z1730⟩,⟨(R u119 Z2857 119),Z7468,(R u119 Z2857 119),(R u119 Z2857 119)⟩,(R Z4348 u91 91)⟩,⟨⟨Z943,Z5514,Z943,Z943⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6904,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7639 u44 44),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,Z5616,Z1041,Z1041⟩,⟨(R u71 Z2012 71),Z6939,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3359,(R Z7714 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z290,(R (R (R Z4869 u12 12) u76 76) u107 107),Z290,Z290⟩,⟨(R u57 Z1242 57),Z5772,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,(R Z7083 u82 82),Z2336,Z2336⟩,Z3649⟩,⟨⟨(R Z489 u76 76),Z5234,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1589,Z6726,Z1589,Z1589⟩,⟨(R u121 Z2550 121),Z7301,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4068⟩,⟨⟨(R u71 Z745 71),(R Z5433 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u36 36),Z6820,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7513 u82 82),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5639,Z1076,Z1076⟩,⟨(R Z2056 u36 36),Z6977,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3422,(R (R Z7755 u28 28) u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4885 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1317,(R Z5801 u107 107),Z1317,Z1317⟩,⟨Z2404,(R Z7134 u28 28),Z2404,Z2404⟩,Z3756⟩,⟨⟨Z620,Z5290,Z620,Z620⟩,⟨Z1640,Z6751,Z1640,Z1640⟩,⟨(R u119 Z2651 119),Z7350,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z4224⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z5469 u91 91),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R u100 Z1862 100),Z6856,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7567,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4825 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z5718 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z7022,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3489,(R Z7787 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4902 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5831,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2452 u107 107),Z7190,(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z657,Z5345,Z657,Z657⟩,⟨(R u65 Z1695 65),Z6773,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),Z7417,(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181)⟩,Z4308⟩,⟨⟨Z869,(R Z5488 u91 91),Z869,Z869⟩,⟨Z1903,Z6890,Z1903,Z1903⟩,⟨Z3071,Z7606,Z3071,Z3071⟩,Z4728⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4853 u12 12) u76 76),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1203 u20 20),Z5749,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2279 100),Z7061,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3547⟩,⟨⟨(R u65 Z431 65),Z5041,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,Z5860,Z1554,Z1554⟩,⟨Z2498,Z7262,Z2498,Z2498⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z705,Z5391,Z705,Z705⟩,⟨(R Z1738 u36 36),(R Z6797 u82 82),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u119 Z2862 119),Z7476,(R u119 Z2862 119),(R u119 Z2862 119)⟩,(R Z4364 u91 91)⟩,⟨⟨(R u84 Z1001 84),Z5550,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u110 Z1952 110),(R Z6918 u82 82),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7654,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4794 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,(R Z5624 u107 107),Z1048,Z1048⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6943,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3376,(R Z7727 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4873 u12 12) u76 76) u107 107),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 Z1268 121),Z5786,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7101,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3665⟩,⟨⟨Z493,Z5261,Z493,Z493⟩,⟨(R Z1601 u91 91),Z6733,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2576,(R Z7308 u82 82),Z2576,Z2576⟩,(R Z4088 u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z5438 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1792 100),Z6826,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2940 57),(R (R Z7528 u28 28) u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4572⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z5646,Z1088,Z1088⟩,⟨(R u100 Z2068 100),(R Z6988 u44 44),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3430,(R (R Z7761 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4889 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z5810 u107 107),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2412,Z7147,Z2412,Z2412⟩,Z3800⟩,⟨⟨Z628,Z5301,Z628,Z628⟩,⟨(R (R Z1656 u94 94) u128 128),Z6757,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u119 Z2657 119),Z7364,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z4244⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5474 u91 91) u107 107),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6866,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u57 Z3021 57),Z7579,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4685⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4830 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),Z5727,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R Z7032 u44 44) u116 116),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3500,Z7800,Z3500,Z3500⟩⟩,⟨⟨Z387,(R Z4960 u91 91),Z387,Z387⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5836,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7217 u28 28),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5366,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),(R Z6779 u82 82),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u119 Z2758 119),Z7431,(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R Z4328 u91 91)⟩,⟨⟨(R Z885 u20 20),(R Z5497 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1922,Z6894,Z1922,Z1922⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7619 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4857 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1208 u20 20),(R Z5754 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7068 u82 82),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3609⟩,⟨⟨Z457,Z5052,Z457,Z457⟩,⟨Z1559,Z5871,Z1559,Z1559⟩,⟨(R u57 Z2512 57),Z7278,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z5401,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R Z6803 u82 82),Z1746,Z1746⟩,⟨(R u119 Z2866 119),(R Z7483 u44 44),(R u119 Z2866 119),(R u119 Z2866 119)⟩,Z4392⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),Z5576,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1963,Z6923,Z1963,Z1963⟩,⟨Z3320,Z7673,Z3320,Z3320⟩,(R (R Z4773 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4781 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z5602,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z6928 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3326,(R (R Z7683 u44 44) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4862 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1219 84),Z5761,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7073,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨Z472,(R Z5209 u91 91),Z472,Z472⟩,⟨Z1574,(R Z6717 u82 82),Z1574,Z1574⟩,⟨(R u121 Z2535 121),(R Z7293 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),Z5414,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),Z6809,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u119 Z2875 119),(R Z7495 u82 82),(R u119 Z2875 119),(R u119 Z2875 119)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1058,Z5630,Z1058,Z1058⟩,⟨Z2033,Z6959,Z2033,Z2033⟩,⟨Z3385,(R Z7738 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4878 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1282 u91 91),(R Z5793 u107 107),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7118 u28 28),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3690⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5275,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,Z6742,Z1606,Z1606⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z7326,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,Z4104⟩,⟨⟨(R Z779 u12 12),(R Z5459 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1848 100),Z6834,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7547 u82 82),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5709,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z7003,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3447,(R Z7772 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4895 u12 12) u76 76),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1360,Z5817,Z1360,Z1360⟩,⟨Z2437,Z7160,Z2437,Z2437⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z641,(R Z5316 u91 91),Z641,Z641⟩,⟨(R u1 Z1666 1),(R Z6765 u82 82),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,Z7383,Z2668,Z2668⟩,(R Z4280 u107 107)⟩,⟨⟨(R u1 Z830 1),(R (R Z5479 u91 91) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,(R Z6876 u116 116),Z1879,Z1879⟩,⟨(R u57 Z3032 57),(R Z7591 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4701⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4835 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5738,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u110 Z2169 110),(R Z7054 u82 82),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3517,(R Z7833 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z415 65),(R Z5021 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,Z5848,Z1490,Z1490⟩,⟨(R u110 Z2484 110),Z7232,(R u110 Z2484 110),(R u110 Z2484 110)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨Z683,Z5380,Z683,Z683⟩,⟨Z1718,Z6786,Z1718,Z1718⟩,⟨(R u119 Z2854 119),Z7455,(R u119 Z2854 119),(R u119 Z2854 119)⟩,(R Z4338 u91 91)⟩,⟨⟨(R Z940 u20 20),(R Z5508 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R Z6899 u116 116),Z1931,Z1931⟩,⟨Z3211,Z7634,Z3211,Z3211⟩,(R (R (R Z4742 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4786 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,Z5609,Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z6936 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R Z7701 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z268,(R (R Z4866 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1232 u72 72),Z5766,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u110 Z2323 110),Z7077,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3644⟩,⟨⟨Z486,(R Z5215 u91 91),Z486,Z486⟩,⟨Z1582,Z6722,Z1582,Z1582⟩,⟨(R u121 Z2544 121),Z7298,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4056⟩,⟨⟨(R u71 Z739 71),(R Z5425 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1777,(R Z6814 u44 44),Z1777,Z1777⟩,⟨Z2897,(R Z7506 u82 82),Z2897,Z2897⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4804 u12 12) u76 76) u91 91) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1073,Z5636,Z1073,Z1073⟩,⟨(R Z2053 u36 36),Z6973,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3412,(R Z7749 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4882 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5797 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,(R Z7131 u28 28),Z2401,Z2401⟩,Z3750⟩,⟨⟨Z609,(R Z5284 u107 107),Z609,Z609⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6748,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z7344,Z2613,Z2613⟩,(R Z4196 u91 91)⟩,⟨⟨Z787,(R (R Z5464 u91 91) u107 107),Z787,Z787⟩,⟨(R u100 Z1855 100),Z6849,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2961 121),(R (R Z7555 u82 82) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4821 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z5715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),Z7010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3471,(R Z7783 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4899 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1433,Z5821,Z1433,Z1433⟩,⟨(R Z2449 u107 107),Z7179,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z652,(R Z5320 u91 91),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z6769 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7392 u44 44),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z4296⟩,⟨⟨(R u65 Z854 65),(R Z5484 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,(R Z6887 u82 82),Z1894,Z1894⟩,⟨(R u121 Z3046 121),(R (R Z7595 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4716⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4850 u12 12) u76 76) u107 107),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1182,Z5745,Z1182,Z1182⟩,⟨(R u110 Z2180 110),(R Z7058 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3524,(R (R Z7849 u44 44) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z424 65),Z5029,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5855,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u110 Z2491 110),(R (R Z7253 u28 28) u44 44),(R u110 Z2491 110),(R u110 Z2491 110)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u110 Z693 110),(R Z5388 u107 107),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1731,(R Z6793 u82 82),Z1731,Z1731⟩,⟨(R u119 Z2858 119),Z7469,(R u119 Z2858 119),(R u119 Z2858 119)⟩,(R Z4350 u91 91)⟩,⟨⟨(R u84 Z947 84),Z5515,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6905,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),(R Z7646 u28 28),(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4791 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R Z5617 u107 107),Z1044,Z1044⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6940,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3372,Z7718,Z3372,Z3372⟩⟩,⟨⟨Z292,(R (R (R Z4870 u12 12) u76 76) u107 107),Z292,Z292⟩,⟨(R u57 Z1244 57),Z5777,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2347 u125 125),(R Z7089 u82 82),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3651⟩,⟨⟨(R Z490 u76 76),Z5243,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1594,Z6728,Z1594,Z1594⟩,⟨Z2556,Z7302,Z2556,Z2556⟩,Z4072⟩,⟨⟨(R u71 Z746 71),(R (R Z5434 u91 91) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1788 u36 36),Z6822,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u119 Z2914 119),(R Z7516 u82 82),(R u119 Z2914 119),(R u119 Z2914 119)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,Z5641,Z1077,Z1077⟩,⟨(R u100 Z2061 100),(R Z6978 u44 44),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3425,(R Z7756 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4886 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z5805 u107 107),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2405,(R (R Z7135 u28 28) u116 116),Z2405,Z2405⟩,Z3757⟩,⟨⟨Z621,Z5291,Z621,Z621⟩,⟨Z1649,Z6752,Z1649,Z1649⟩,⟨(R u119 Z2652 119),(R Z7353 u28 28),(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z4232⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z5471 u91 91),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6857,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩,Z4648⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4827 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R Z5723 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z7023 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3491,(R Z7791 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4903 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1447,Z5832,Z1447,Z1447⟩,⟨(R Z2453 u107 107),Z7191,(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z663,Z5348,Z663,Z663⟩,⟨(R u65 Z1698 65),Z6774,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),Z7418,(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181)⟩,(R Z4316 u91 91)⟩,⟨⟨Z873,(R Z5489 u91 91),Z873,Z873⟩,⟨Z1919,(R Z6891 u28 28),Z1919,Z1919⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7612,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩,Z4732⟩⟩,⟨⟨⟨Z194,(R (R Z4854 u12 12) u76 76),Z194,Z194⟩,⟨(R Z1205 u20 20),Z5750,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2280,Z7062,Z2280,Z2280⟩,Z3550⟩,⟨⟨Z436,Z5043,Z436,Z436⟩,⟨Z1555,Z5862,Z1555,Z1555⟩,⟨(R Z2505 u128 128),Z7266,(R Z2505 u128 128),(R Z2505 u128 128)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),Z5392,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1739 100),(R Z6799 u82 82),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u119 Z2863 119),(R Z7477 u116 116),(R u119 Z2863 119),(R u119 Z2863 119)⟩,(R Z4366 u91 91)⟩,⟨⟨(R u84 Z1002 84),(R Z5558 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1954,Z6920,Z1954,Z1954⟩,⟨Z3317,Z7657,Z3317,Z3317⟩,(R (R Z4750 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4795 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,Z5625,Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R Z6944 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3378,(R (R Z7728 u44 44) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u121 Z1270 121),(R Z5789 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7107,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3666⟩,⟨⟨(R Z514 u12 12),Z5266,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1602 u91 91),Z6735,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7309 u82 82),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4091⟩,⟨⟨Z758,(R Z5441 u91 91),Z758,Z758⟩,⟨(R u100 Z1794 100),(R Z6827 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2941 57),(R Z7533 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4580⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5648,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u100 Z2073 100),(R Z6993 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3441,(R (R Z7763 u28 28) u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4890 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1352,(R Z5812 u107 107),Z1352,Z1352⟩,⟨Z2413,(R Z7150 u116 116),Z2413,Z2413⟩,Z3823⟩,⟨⟨Z631,Z5306,Z631,Z631⟩,⟨(R Z1657 u128 128),Z6758,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u119 Z2658 119),Z7367,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z4248⟩,⟨⟨Z811,(R (R Z5475 u91 91) u107 107),Z811,Z811⟩,⟨(R (R u100 Z1870 100) u116 116),Z6869,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u57 Z3022 57),Z7582,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4831 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),Z5728,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z7034 u116 116),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3501,Z7818,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z389 1),(R Z4961 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5837,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z7221,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5371,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1704 65),Z6780,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 Z2761 119),Z7437,(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R Z4332 u91 91)⟩,⟨⟨(R Z887 u20 20),(R Z5498 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1923,Z6895,Z1923,Z1923⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7620,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4858 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1209 84),(R Z5755 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,Z7069,Z2295,Z2295⟩,Z3610⟩,⟨⟨Z459,Z5054,Z459,Z459⟩,⟨Z1560,Z6713,Z1560,Z1560⟩,⟨(R u57 Z2516 57),(R Z7279 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z5402,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1749 100),(R (R Z6804 u82 82) u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u119 Z2868 119),(R (R Z7484 u44 44) u116 116),(R u119 Z2868 119),(R u119 Z2868 119)⟩,Z4400⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z5580,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨(R u110 Z1965 110),Z6924,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3321,(R Z7674 u44 44),Z3321,Z3321⟩,(R (R Z4774 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4782 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z5604,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z6932 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3327,Z7697,Z3327,Z3327⟩⟩,⟨⟨Z247,(R (R Z4863 u12 12) u76 76),Z247,Z247⟩,⟨(R u84 Z1221 84),Z5762,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7074,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3635⟩,⟨⟨Z476,(R Z5211 u91 91),Z476,Z476⟩,⟨Z1577,Z6718,Z1577,Z1577⟩,⟨(R u121 Z2538 121),Z7295,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4045 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5421 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z6811,Z1758,Z1758⟩,⟨(R u119 Z2876 119),(R Z7496 u82 82),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z4420⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1067,Z5631,Z1067,Z1067⟩,⟨Z2038,(R Z6961 u28 28),Z2038,Z2038⟩,⟨Z3386,(R Z7742 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4879 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1288,(R Z5794 u107 107),Z1288,Z1288⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7119,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3691⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5277 u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1614,Z6743,Z1614,Z1614⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z7332,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,Z4112⟩,⟨⟨(R Z780 u12 12),(R Z5460 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1849 100),Z6836,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2955 121),(R Z7549 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4818 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5710,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2091 57),(R Z7005 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3449,Z7776,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4896 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1361,Z5818,Z1361,Z1361⟩,⟨Z2441,(R Z7161 u116 116),Z2441,Z2441⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z644,(R Z5317 u91 91),Z644,Z644⟩,⟨(R u1 Z1669 1),Z6766,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2671,(R Z7384 u44 44),Z2671,Z2671⟩,Z4284⟩,⟨⟨(R u65 Z849 65),(R (R Z5480 u91 91) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z6884,Z1885,Z1885⟩,⟨(R u57 Z3033 57),(R Z7592 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4704⟩⟩,⟨⟨⟨Z141,(R (R Z4836 u12 12) u76 76),Z141,Z141⟩,⟨(R u71 Z1172 71),Z5740,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u110 Z2173 110),Z7055,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3519,Z7834,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z418 65),(R Z5022 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5850,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2485,Z7239,Z2485,Z2485⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨(R u110 Z685 110),Z5381,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1720,Z6787,Z1720,Z1720⟩,⟨(R u119 Z2855 119),(R Z7457 u44 44),(R u119 Z2855 119),(R u119 Z2855 119)⟩,(R Z4340 u91 91)⟩,⟨⟨(R Z941 u20 20),Z5511,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1937,Z6901,Z1937,Z1937⟩,⟨(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),Z7636,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4788 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1036,Z5613,Z1036,Z1036⟩,⟨(R u71 Z2007 71),Z6937,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3355,Z7706,Z3355,Z3355⟩⟩,⟨⟨Z269,(R (R Z4867 u12 12) u76 76),Z269,Z269⟩,⟨Z1235,Z5767,Z1235,Z1235⟩,⟨(R u110 Z2330 110),(R Z7078 u44 44),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3645⟩,⟨⟨(R Z487 u76 76),(R Z5221 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1583,Z6724,Z1583,Z1583⟩,⟨(R u121 Z2547 121),Z7299,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4060⟩,⟨⟨(R u71 Z740 71),(R Z5426 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,Z6815,Z1779,Z1779⟩,⟨(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),(R Z7507 u82 82),(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184)⟩,Z4456⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,Z5637,Z1074,Z1074⟩,⟨Z2054,Z6975,Z2054,Z2054⟩,⟨Z3413,(R Z7751 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4883 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5799 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2402,(R Z7132 u28 28),Z2402,Z2402⟩,Z3753⟩,⟨⟨Z615,Z5285,Z615,Z615⟩,⟨Z1637,Z6749,Z1637,Z1637⟩,⟨Z2623,Z7346,Z2623,Z2623⟩,Z4200⟩,⟨⟨Z794,(R Z5465 u91 91),Z794,Z794⟩,⟨(R u100 Z1857 100),Z6850,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2962 121),(R (R Z7559 u82 82) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4640⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4822 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),Z5716,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),Z7016,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3472,Z7784,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4900 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1435 84),Z5826,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2450 u107 107),Z7182,(R Z2450 u107 107),(R Z2450 u107 107)⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨Z653,(R Z5323 u91 91),Z653,Z653⟩,⟨(R u65 Z1692 65),Z6770,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,(R Z7405 u82 82),Z2719,Z2719⟩,Z4300⟩,⟨⟨(R u65 Z856 65),(R Z5486 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z6888,Z1897,Z1897⟩,⟨(R u121 Z3055 121),Z7599,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4720⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4851 u12 12) u76 76),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1197,Z5746,Z1197,Z1197⟩,⟨(R Z2186 u122 122),Z7059,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3545⟩,⟨⟨(R u65 Z427 65),Z5034,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1499 u125 125),Z5856,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u110 Z2493 110),Z7259,(R u110 Z2493 110),(R u110 Z2493 110)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u110 Z696 110),(R Z5389 u107 107),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R Z1735 u36 36),(R Z6794 u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u119 Z2859 119),Z7471,(R u119 Z2859 119),(R u119 Z2859 119)⟩,(R Z4352 u91 91)⟩,⟨⟨(R u84 Z950 84),Z5516,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6911,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u119 Z3254 119),(R Z7647 u28 28),(R u119 Z3254 119),(R u119 Z3254 119)⟩,(R (R Z4747 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4792 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5618 u107 107),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6941,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3373,Z7720,Z3373,Z3373⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 Z1245 57),Z5781,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7090 u82 82),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3661⟩,⟨⟨Z491,Z5246,Z491,Z491⟩,⟨Z1595,Z6731,Z1595,Z1595⟩,⟨Z2560,(R Z7303 u44 44),Z2560,Z2560⟩,Z4084⟩,⟨⟨(R u71 Z748 71),(R Z5436 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u36 36),Z6823,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z7518 u44 44) u82 82),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,Z4561⟩⟩,⟨⟨⟨Z35,(R (R (R Z4809 u12 12) u76 76) u91 91),Z35,Z35⟩,⟨Z1079,Z5642,Z1079,Z1079⟩,⟨(R u100 Z2062 100),Z6983,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3427,(R (R Z7757 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4887 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5806 u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2406,Z7139,Z2406,Z2406⟩,Z3795⟩,⟨⟨Z623,Z5296,Z623,Z623⟩,⟨(R (R Z1654 u94 94) u128 128),Z6755,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2655,(R Z7356 u28 28),Z2655,Z2655⟩,Z4236⟩,⟨⟨(R Z808 u72 72),(R Z5472 u91 91),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6863,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u57 Z3019 57),Z7572,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4668⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4828 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5724 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z7025 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3495,(R (R Z7792 u44 44) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z343 7),(R Z4955 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1461,Z5833,Z1461,Z1461⟩,⟨Z2454,Z7196,Z2454,Z2454⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5364 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),Z6776,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7427,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4325 u91 91)⟩,⟨⟨Z881,(R Z5492 u91 91),Z881,Z881⟩,⟨Z1920,Z6892,Z1920,Z1920⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7615,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4855 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1206,Z5752,Z1206,Z1206⟩,⟨(R u100 Z2282 100),Z7063,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3606⟩,⟨⟨Z440,Z5049,Z440,Z440⟩,⟨Z1557,Z5864,Z1557,Z1557⟩,⟨Z2507,Z7272,Z2507,Z2507⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z5395,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),(R Z6800 u82 82),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u119 Z2864 119),Z7480,(R u119 Z2864 119),(R u119 Z2864 119)⟩,Z4372⟩,⟨⟨(R u84 Z1004 84),Z5564,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,Z6921,Z1957,Z1957⟩,⟨Z3318,Z7661,Z3318,Z3318⟩,(R (R (R Z4769 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4796 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,Z5626,Z1051,Z1051⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z6950 u82 82),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3380,(R Z7734 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1271 121),(R Z5790 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7108 u28 28),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3668⟩,⟨⟨(R Z515 u12 12),(R Z5268 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1603,Z6736,Z1603,Z1603⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7313 u82 82),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4092⟩,⟨⟨Z773,(R Z5454 u91 91),Z773,Z773⟩,⟨(R Z1817 u107 107),Z6830,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2945 57),(R (R Z7535 u44 44) u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4583⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4813 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,Z5649,Z1105,Z1105⟩,⟨(R Z2080 u72 72),(R Z6995 u28 28),(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨Z3443,(R (R (R Z7764 u28 28) u44 44) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4891 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1353,(R Z5813 u107 107),Z1353,Z1353⟩,⟨Z2425,Z7152,Z2425,Z2425⟩,Z3854⟩,⟨⟨Z635,Z5309,Z635,Z635⟩,⟨(R (R Z1658 u94 94) u128 128),Z6759,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2659,Z7371,Z2659,Z2659⟩,(R Z4256 u91 91)⟩,⟨⟨(R u1 Z814 1),(R (R Z5476 u91 91) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z6870 u44 44),Z1871,Z1871⟩,⟨(R u57 Z3029 57),(R Z7588 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4832 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5730,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7047,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3503,(R Z7819 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z392 1),(R Z5012 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5841,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7223 u44 44),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z679,(R Z5373 u107 107),Z679,Z679⟩,⟨Z1706,Z6781,Z1706,Z1706⟩,⟨(R (R Z2770 u118 118) u125 125),Z7438,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R Z888 u20 20),(R Z5502 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1924,Z6896,Z1924,Z1924⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7621 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R Z5757 u107 107),Z1210,Z1210⟩,⟨Z2308,Z7070,Z2308,Z2308⟩,Z3611⟩,⟨⟨Z460,Z5201,Z460,Z460⟩,⟨Z1564,Z6714,Z1564,Z1564⟩,⟨(R u57 Z2518 57),Z7280,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z5406,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1750 100),Z6806,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u119 Z2872 119),(R Z7486 u116 116),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z4404⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z5586,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R Z1973 u118 118),Z6925,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3322,Z7675,Z3322,Z3322⟩,(R (R (R Z4775 u12 12) u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4783 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1025,Z5606,Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6934,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z7698,Z3351,Z3351⟩⟩,⟨⟨Z261,(R (R Z4864 u12 12) u76 76),Z261,Z261⟩,⟨Z1223,Z5763,Z1223,Z1223⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7075,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3641⟩,⟨⟨Z483,(R Z5212 u91 91),Z483,Z483⟩,⟨Z1579,Z6719,Z1579,Z1579⟩,⟨(R u121 Z2541 121),Z7296,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R (R Z5422 u91 91) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,Z6812,Z1763,Z1763⟩,⟨(R u119 Z2877 119),(R Z7503 u82 82),(R u119 Z2877 119),(R u119 Z2877 119)⟩,Z4431⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z5632,Z1070,Z1070⟩,⟨Z2044,Z6965,Z2044,Z2044⟩,⟨Z3388,(R Z7743 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4880 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1296,(R Z5795 u107 107),Z1296,Z1296⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7122,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3694⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5278 u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6745,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z7333 u28 28),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z4116⟩,⟨⟨Z782,(R Z5462 u91 91),Z782,Z782⟩,⟨(R u100 Z1851 100),(R Z6842 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2956 121),(R Z7552 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4624⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4819 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5712,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z7006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3469,(R Z7778 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4897 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5819,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2443,(R Z7170 u116 116),Z2443,Z2443⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z647,(R (R Z5318 u91 91) u107 107),Z647,Z647⟩,⟨(R u1 Z1672 1),Z6767,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2677,Z7385,Z2677,Z2677⟩,Z4288⟩,⟨⟨(R u65 Z851 65),(R Z5481 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,Z6885,Z1888,Z1888⟩,⟨(R u57 Z3034 57),(R (R Z7593 u28 28) u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4708⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4837 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5741,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u110 Z2175 110),Z7056,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3521,(R Z7835 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z421 65),(R Z5027 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5851,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2487,Z7242,Z2487,Z2487⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨Z689,(R Z5382 u107 107),Z689,Z689⟩,⟨Z1729,Z6788,Z1729,Z1729⟩,⟨(R u119 Z2856 119),Z7462,(R u119 Z2856 119),(R u119 Z2856 119)⟩,(R Z4344 u91 91)⟩,⟨⟨(R Z942 u20 20),(R Z5512 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6902,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),Z7637,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191)⟩,(R (R Z4744 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4789 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1038,Z5615,Z1038,Z1038⟩,⟨(R u71 Z2010 71),Z6938,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3357,Z7712,Z3357,Z3357⟩⟩,⟨⟨Z270,(R (R (R Z4868 u12 12) u76 76) u107 107),Z270,Z270⟩,⟨(R u57 Z1239 57),Z5770,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,(R Z7080 u116 116),Z2334,Z2334⟩,Z3647⟩,⟨⟨(R Z488 u76 76),Z5222,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1588,Z6725,Z1588,Z1588⟩,⟨(R u121 Z2548 121),Z7300,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4064 u91 91)⟩,⟨⟨(R u71 Z742 71),(R Z5429 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,Z6818,Z1782,Z1782⟩,⟨(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R (R Z7508 u44 44) u82 82),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,Z5638,Z1075,Z1075⟩,⟨(R Z2055 u36 36),Z6976,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3415,(R Z7754 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4884 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5800 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2403,(R (R Z7133 u28 28) u44 44),Z2403,Z2403⟩,Z3754⟩,⟨⟨Z618,Z5288,Z618,Z618⟩,⟨Z1638,(R Z6750 u82 82),Z1638,Z1638⟩,⟨(R (R Z2635 u55 55) u179 179),Z7347,(R (R Z2635 u55 55) u179 179),(R (R Z2635 u55 55) u179 179)⟩,Z4204⟩,⟨⟨Z800,(R Z5466 u91 91),Z800,Z800⟩,⟨(R u100 Z1859 100),Z6853,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2963 121),(R (R Z7561 u44 44) u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4643⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4824 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z5717 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z7019,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3488,(R Z7785 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4901 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1438 84),Z5830,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2451,Z7185,Z2451,Z2451⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨Z654,Z5341,Z654,Z654⟩,⟨(R u65 Z1694 65),Z6772,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2738,(R Z7413 u28 28),Z2738,Z2738⟩,Z4304⟩,⟨⟨(R Z859 u82 82),(R Z5487 u91 91),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1898,Z6889,Z1898,Z1898⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7601 u44 44),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,Z4724⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4852 u12 12) u76 76),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1202,Z5748,Z1202,Z1202⟩,⟨Z2207,Z7060,Z2207,Z2207⟩,Z3546⟩,⟨⟨(R u65 Z430 65),Z5035,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z5858,Z1553,Z1553⟩,⟨(R u110 Z2495 110),(R Z7261 u44 44),(R u110 Z2495 110),(R u110 Z2495 110)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R Z699 u94 94),Z5390,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1736 u36 36),(R Z6795 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u119 Z2860 119),Z7474,(R u119 Z2860 119),(R u119 Z2860 119)⟩,(R Z4356 u91 91)⟩,⟨⟨(R Z969 u91 91),Z5519,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1951,Z6917,Z1951,Z1951⟩,⟨(R u119 Z3257 119),Z7652,(R u119 Z3257 119),(R u119 Z3257 119)⟩,(R (R Z4748 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4793 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1047,(R Z5621 u107 107),Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z6942 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3375,(R Z7721 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4872 u12 12) u76 76) u107 107),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u57 Z1248 57),Z5784,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7097 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3663⟩,⟨⟨(R Z492 u76 76),(R Z5259 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1600 u91 91),Z6732,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2570,(R Z7305 u116 116),Z2570,Z2570⟩,(R Z4087 u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z5437 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z6824,Z1791,Z1791⟩,⟨(R u57 Z2939 57),(R (R Z7525 u28 28) u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4563⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z5645,Z1082,Z1082⟩,⟨(R u100 Z2067 100),Z6986,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3428,(R Z7760 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4888 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5807 u107 107),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2407,Z7146,Z2407,Z2407⟩,Z3799⟩,⟨⟨Z625,Z5297,Z625,Z625⟩,⟨(R (R Z1655 u94 94) u128 128),Z6756,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u119 Z2656 119),(R Z7359 u28 28),(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z4240⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R (R Z5473 u91 91) u107 107),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6864,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u57 Z3020 57),(R Z7578 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4672⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),Z5725,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u107 107),(R Z7031 u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3498,(R Z7794 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z344 7),(R Z4956 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1464,Z5834,Z1464,Z1464⟩,⟨Z2463,(R Z7209 u82 82),Z2463,Z2463⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5365,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1701 65),(R Z6777 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u119 Z2757 119),Z7428,(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4327 u91 91)⟩,⟨⟨Z882,(R Z5493 u91 91),Z882,Z882⟩,⟨Z1921,Z6893,Z1921,Z1921⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z7618,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4856 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u20 20),(R Z5753 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u100 Z2285 100),(R Z7064 u44 44),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3608⟩,⟨⟨Z450,Z5050,Z450,Z450⟩,⟨Z1558,Z5865,Z1558,Z1558⟩,⟨(R u57 Z2509 57),Z7273,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z5396,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),(R Z6801 u82 82),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u119 Z2865 119),(R Z7481 u116 116),(R u119 Z2865 119),(R u119 Z2865 119)⟩,Z4380⟩,⟨⟨(R u84 Z1013 84),Z5571,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u110 Z1959 110),(R Z6922 u28 28),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3319,Z7667,Z3319,Z3319⟩,(R (R Z4771 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4797 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1054,Z5627,Z1054,Z1054⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6953 u82 82),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z3382,(R Z7735 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4876 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R Z5791 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7112,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3670⟩,⟨⟨Z519,Z5269,Z519,Z519⟩,⟨(R Z1604 u91 91),Z6739,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7314 u82 82),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4095⟩,⟨⟨Z774,(R (R Z5455 u91 91) u107 107),Z774,Z774⟩,⟨(R u100 Z1845 100),Z6832,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2946 57),(R Z7539 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4815 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5650,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2083,(R Z6996 u28 28),Z2083,Z2083⟩,⟨Z3445,(R (R Z7766 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4892 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,(R Z5815 u107 107),Z1355,Z1355⟩,⟨Z2426,(R Z7156 u116 116),Z2426,Z2426⟩,Z3866⟩,⟨⟨Z637,Z5310,Z637,Z637⟩,⟨Z1659,Z6761,Z1659,Z1659⟩,⟨(R Z2663 u116 116),Z7377,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4272⟩,⟨⟨(R u1 Z817 1),(R (R Z5477 u91 91) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1873,Z6871,Z1873,Z1873⟩,⟨(R u57 Z3030 57),(R Z7589 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4833 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z5731,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z7051 u116 116),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3505,Z7820,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z398 1),Z5013,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,Z5842,Z1485,Z1485⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z7225 u116 116),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,(R (R (R Z4013 u12 12) u76 76) u107 107)⟩,⟨⟨Z680,Z5374,Z680,Z680⟩,⟨Z1712,Z6782,Z1712,Z1712⟩,⟨(R u119 Z2852 119),Z7441,(R u119 Z2852 119),(R u119 Z2852 119)⟩,(R (R Z4335 u91 91) u107 107)⟩,⟨⟨Z935,(R Z5504 u91 91),Z935,Z935⟩,⟨Z1925,(R Z6897 u44 44),Z1925,Z1925⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7625 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4860 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1213 84),(R Z5759 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2310,Z7071,Z2310,Z2310⟩,Z3613⟩,⟨⟨(R Z461 u12 12),Z5206,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1565,Z6715,Z1565,Z1565⟩,⟨(R u57 Z2521 57),(R Z7281 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R Z4041 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z5411,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1752 100),Z6807,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u119 Z2873 119),(R (R Z7491 u28 28) u82 82),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z4408⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z5598,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,⟨Z3323,(R Z7676 u116 116),Z3323,Z3323⟩,(R (R Z4776 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26392 ok26392)
