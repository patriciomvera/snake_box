import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s14814 : Store4 := (node (node (node (node (node (lf 1106053) (lf 101717107957911) (lf 16175194349) (lf 1130485978969063432)) (node (lf 10403111059) (lf 117111478853827) (lf 3473723) (lf 138002669437008)) (node (lf 86321998758028) (lf 62127843418185) (lf 125359359058016) (lf 8781650052977196253192)) (node (lf 11879620745) (lf 1585320401457250336) (lf 900825483422728250) (lf 7010555469509138186272))) (node (node (lf 11074117765) (lf 106115288703129) (lf 1728691) (lf 138001997987910)) (node (lf 117110136348821) (lf 13490512067) (lf 3457387) (lf 936825697434468360)) (node (lf 1297071879269613592) (lf 1728707) (lf 83571339903000) (lf 936853185493598270)) (node (lf 130303739125901) (lf 15906676963) (lf 1080980472224153672) (lf 855785095410728998))) (node (node (lf 112711552835717) (lf 105565935550638) (lf 1720444884026638398) (lf 16845717658)) (node (lf 18143619768341) (lf 120410282221763) (lf 3473791) (lf 828750301493461000)) (node (lf 8265006124671490523280) (lf 1108007568218308758) (lf 1116998271173656604) (lf 936849887495585812)) (node (lf 1450033) (lf 1892553) (lf 136354744336460) (lf 1071961177267748926))) (node (node (lf 1695919) (lf 1153027620231119024) (lf 3195157) (lf 1130517866417356832)) (node (lf 6789122479188201341064) (lf 130305886822541) (lf 1008906381149601846) (lf 111063023550472)) (node (lf 99517413499013) (lf 1126021967331868874) (lf 15302295658) (lf 891813891356016662)) (node (lf 12282405043) (lf 1080994217999302828) (lf 1080987064327864416) (lf 8781587032269226901566)))) (node (node (node (lf 1204359) (lf 9076653869361651925158) (lf 132507057660081) (lf 138001058430984)) (node (lf 151734483877909) (lf 117111478853765) (lf 3547567) (lf 130854635290686)) (node (lf 12819112095) (lf 132506252353741) (lf 15435907174) (lf 104463940550718)) (node (lf 1515697) (lf 15101321377) (lf 125359358738490) (lf 936849888300892192))) (node (node (lf 13221798021) (lf 12953526425) (lf 16577781943) (lf 108861583835156)) (node (lf 7822230218758660702340) (lf 8486430125394151096454) (lf 3457393) (lf 7305577260705321746440)) (node (lf 123708011454623) (lf 14295916693) (lf 954873082366459928) (lf 111063963107398)) (node (lf 792728653582860428) (lf 15369543845) (lf 125357748207688) (lf 104465954062398))) (node (node (lf 918828891648401540) (lf 105015575691422) (lf 17248821441) (lf 138001863884868)) (node (lf 88520954929301) (lf 119860593524939) (lf 13691314252) (lf 7674566185375712411656)) (node (lf 11476983971) (lf 1745049) (lf 136349911859228) (lf 8191237155624174780436)) (node (lf 167133284139057) (lf 2040049) (lf 131956697890928) (lf 111063963467846))) (node (node (lf 11879456909) (lf 13356277955) (lf 3277079) (lf 138000521838640)) (node (lf 981871590655615122) (lf 1062962225558880396) (lf 136352327852096) (lf 7305766411889671651336)) (node (lf 1368103) (lf 69825498701915) (lf 136355549446256) (lf 7674728322658879438870)) (node (lf 12282388627) (lf 69826438324327) (lf 136355549839472) (lf 8191291226307494019142)))) (node (node (node (lf 1597587) (lf 9076653868811560468630) (lf 2056439) (lf 138002266390536)) (node (lf 99516339626131) (lf 125908377182341) (lf 3473755) (lf 114362497499206)) (node (lf 14966579355) (lf 8855378520966094717072) (lf 1026906487148216344) (lf 114359545200720)) (node (lf 95669055742114) (lf 141302345375905) (lf 900825487046672448) (lf 7305793446681575456800))) (node (node (lf 1630343) (lf 2572347) (lf 2056411) (lf 138000119021590)) (node (lf 18656706583) (lf 44535120453641) (lf 3252619) (lf 7305586267904576503816)) (node (lf 123708011454621) (lf 1728711) (lf 136353670168600) (lf 7674521155976508391444)) (node (lf 1062946280693858444) (lf 16040911047) (lf 1035937872572366920) (lf 1071961176328224830))) (node (node (lf 1302673) (lf 175926223028256) (lf 3318163) (lf 138004682457198)) (node (lf 10268893321) (lf 114912724082885) (lf 1008889888475185176) (lf 8191102041038283653128)) (node (lf 12148056227) (lf 2040009) (lf 16644472890) (lf 8781587009179482718228)) (node (lf 12953460909) (lf 24294309995) (lf 136354744451162) (lf 114362766786640))) (node (node (lf 14026940553) (lf 13624729795) (lf 3195173) (lf 138001998233670)) (node (lf 1286173) (lf 14966989007) (lf 136352864723016) (lf 909834885995724808)) (node (lf 15503646887) (lf 15101321375) (lf 136351656132662) (lf 8191291199919214952470)) (node (lf 101716973625493) (lf 131957436039342) (lf 136354877915238) (lf 101716973625493)))) (node (node (node (lf 10000343173) (lf 136901614297269) (lf 2056403) (lf 137998776762390)) (node (lf 117108525703317) (lf 8412670170696942895236) (lf 3473761) (lf 84671791693832)) (node (lf 35736342732825) (lf 14698586323) (lf 819738698957897752) (lf 108864000327750)) (node (lf 11678343330) (lf 15369789603) (lf 125357211500608) (lf 8191246169420499304480))) (node (node (lf 7379382255801213173892) (lf 69823350956087) (lf 17181917420) (lf 1130512368188047382)) (node (lf 12282159251) (lf 13490495625) (lf 3416479) (lf 101165405634568)) (node (lf 8264866511433774596240) (lf 1826967) (lf 136354743910424) (lf 7674566191972782178324)) (node (lf 12819226795) (lf 16711999717) (lf 109959619362888) (lf 936849889374634032))) (node (node (lf 1433735) (lf 106115691323553) (lf 3211529) (lf 107762877497376)) (node (lf 10268876937) (lf 130305886871693) (lf 136349643497496) (lf 7305703361494888349704)) (node (lf 15369347237) (lf 1117015867118911640) (lf 119860995981402) (lf 7674566193072293806102)) (node (lf 12953460881) (lf 16175177901) (lf 125359358984288) (lf 8781532989073698357310))) (node (node (lf 10134659219) (lf 15235375299) (lf 3178801) (lf 1130534360165761072)) (node (lf 88521223348365) (lf 16040714439) (lf 15302557831) (lf 8191246156226359771144)) (node (lf 1368229) (lf 1843297) (lf 900819989488533558) (lf 891820488694218820)) (node (lf 101167217803412) (lf 62129856716849) (lf 16845438984) (lf 101167217803412))))) (node (node (node (node (lf 1204357) (lf 105015777091735) (lf 17248952559) (lf 137999045165064)) (node (lf 12013723795) (lf 117111747289283) (lf 3350935) (lf 15973417070)) (node (lf 87971467526284) (lf 62128917192781) (lf 1035951068658057312) (lf 891794099475628052)) (node (lf 1450149) (lf 193520556703776) (lf 125357210992698) (lf 855785095008075808))) (node (node (lf 13221601413) (lf 136902151184565) (lf 1126035161941164210) (lf 13959790672)) (node (lf 117110136283269) (lf 127007083520195) (lf 3285391) (lf 693635715602481160)) (node (lf 1297089471455658008) (lf 1728659) (lf 1026926278357811224) (lf 891820487754694724)) (node (lf 97318390243469) (lf 15369789637) (lf 1026940575230410824) (lf 882806693175001126))) (node (node (lf 112711552966797) (lf 105565935550622) (lf 17249018049) (lf 138000521707568)) (node (lf 13745439023113) (lf 120410416439491) (lf 3539327) (lf 7231844327605877866504)) (node (lf 11476967587) (lf 1843413) (lf 1026943870812553244) (lf 7674701299961603538964)) (node (lf 62126769446957) (lf 1974501) (lf 1117024662674341964) (lf 891820490707484740))) (node (node (lf 927837191354318982) (lf 1153027620231119008) (lf 3162391) (lf 138000119152678)) (node (lf 120407194837147) (lf 1062963875027697860) (lf 1035927978913873974) (lf 936849886690279432)) (node (lf 125906229502117) (lf 1126021967331868826) (lf 16644866228) (lf 936849887629803542)) (node (lf 12148170915) (lf 62129856929895) (lf 136354475262048) (lf 7674737355146901635140)))) (node (node (node (lf 1335431) (lf 9076653869361651925142) (lf 17248952529) (lf 1130507969201946632)) (node (lf 151734483877909) (lf 125908377247941) (lf 3293511) (lf 114362363281476)) (node (lf 14966595743) (lf 123709085556881) (lf 15436071014) (lf 107762475434052)) (node (lf 1450121) (lf 17248821457) (lf 16644866106) (lf 1071957877122252832))) (node (node (lf 1122439) (lf 16711688377) (lf 2023607) (lf 1130512368053829652)) (node (lf 7822230220957885309060) (lf 1646665) (lf 3482023) (lf 7674512142180183867400)) (node (lf 106113677893785) (lf 14295802005) (lf 8265060162915189489688) (lf 936857583540109382)) (node (lf 1062946280693907620) (lf 1062975421309026468) (lf 1080989268317175880) (lf 108864000573510))) (node (node (lf 918828892453732493) (lf 1581121) (lf 1157561459784024256) (lf 138001998102598)) (node (lf 10268893333) (lf 119860459299010) (lf 15033491552) (lf 828753600028393480)) (node (lf 12013887651) (lf 1843401) (lf 136351522848812) (lf 7674737328758622568468)) (node (lf 11879702701) (lf 1974473) (lf 16644866260) (lf 936857586492899398))) (node (node (lf 14026940557) (lf 13624713411) (lf 3293463) (lf 16845832362)) (node (lf 119857371906203) (lf 1062963875027648652) (lf 12885934144) (lf 7674701293364533772296)) (node (lf 19730448423) (lf 192420978090074) (lf 16644472958) (lf 8191237156723686408214)) (node (lf 819754100241744018) (lf 131957436235982) (lf 16644866174) (lf 819754100241744018)))) (node (node (node (lf 1597603) (lf 106115288719541) (lf 2023651) (lf 114358336749576)) (node (lf 117108525670547) (lf 8412670172896167502018) (lf 3318163) (lf 1130517868967493702)) (node (lf 12819095703) (lf 8855446076609906933904) (lf 1116978479695626264) (lf 891803995080278054)) (node (lf 95669055742114) (lf 1153045214564843680) (lf 1026943873228472384) (lf 7674728328156437577760))) (node (node (lf 17716936713) (lf 1564735) (lf 2105595) (lf 1130500273559961622)) (node (lf 10268893331) (lf 44535120437257) (lf 3449251) (lf 7674521149379438624776)) (node (lf 123708011454617) (lf 1728663) (lf 1026943870544117784) (lf 8191029990041315360788)) (node (lf 11879702699) (lf 15503777959) (lf 8855473093253559795784) (lf 891820489767960644))) (node (node (lf 1433745) (lf 175926222913568) (lf 3482023) (lf 138000119103520)) (node (lf 12416393367) (lf 130306155323595) (lf 125354527219736) (lf 882798994580340744)) (node (lf 15369281699) (lf 1646745) (lf 136352328220736) (lf 891797398681600022)) (node (lf 11879686289) (lf 24294309995) (lf 1035953273654001760) (lf 999913478834339920))) (node (node (lf 11879587985) (lf 14161600707) (lf 3162407) (lf 16845979818)) (node (lf 88521223397525) (lf 13893198023) (lf 1008918475777507404) (lf 8191237149027105013768)) (node (lf 8486322024707295297670) (lf 14967070927) (lf 7379562420672666271798) (lf 13557383322)) (node (lf 101167217918116) (lf 1080995317645164718) (lf 136355548889194) (lf 101167217918116)))) (node (node (node (lf 11074084997) (lf 12953526455) (lf 2056371) (lf 10738565152)) (node (lf 99516071190661) (lf 8412670172896167501956) (lf 3490145) (lf 101164466110472)) (node (lf 53328528777241) (lf 14295916739) (lf 7084369463003828371480) (lf 13557497996)) (node (lf 1417261) (lf 15504007363) (lf 136352327778368) (lf 8191291205416773091360))) (node (node (lf 95118293082253) (lf 69823216705591) (lf 69826438225983) (lf 138002266505238)) (node (lf 12282224791) (lf 1646729) (lf 3359103) (lf 882790198487318536)) (node (lf 8265006124671624773784) (lf 2023623) (lf 1080947481909264408) (lf 7674593213570546450452)) (node (lf 16040452267) (lf 1892581) (lf 1117024662405906504) (lf 882809992917844030))) (node (node (lf 1695879) (lf 141300197744801) (lf 3227913) (lf 108862389141536)) (node (lf 12416393365) (lf 130306155323589) (lf 83571944439832) (lf 855785093397463048)) (node (lf 12148056197) (lf 1794139) (lf 15302557876) (lf 7305649325995941199894)) (node (lf 16174817457) (lf 15906676941) (lf 8855473106447699329120) (lf 7674737351848366751806))) (node (node (lf 10403094675) (lf 8338874188302428700867) (lf 3244337) (lf 138001461477438)) (node (lf 720662262378037388) (lf 16040845519) (lf 126458065379430) (lf 999910177078231048)) (node (lf 1450151) (lf 53332689952801) (lf 1008922876978135094) (lf 111063963222086)) (node (lf 1499191) (lf 202317723713616) (lf 137998105640968) (lf 1499191))))) (node (node (node (node (lf 1335429) (lf 105015642742935) (lf 16175194321) (lf 138000118906888)) (node (lf 12013756563) (lf 125907840311491) (lf 3506497) (lf 138002266832958)) (node (lf 10805829787) (lf 62128917192777) (lf 1080987064931844192) (lf 882787999732498454)) (node (lf 1515685) (lf 15101321425) (lf 136352327270458) (lf 882806692772347936))) (node (node (lf 11074183301) (lf 12416622745) (lf 2040055) (lf 138004682342510)) (node (lf 6641530511650192507012) (lf 13893165251) (lf 3375473) (lf 828743704423596040)) (node (lf 106113677910173) (lf 14698569923) (lf 1116998270905221144) (lf 936856484028481604)) (node (lf 130304007577765) (lf 15369789605) (lf 1026943873765343304) (lf 891813892429758502))) (node (node (lf 774704907479523460) (lf 105565935485086) (lf 17248952545) (lf 16845832346)) (node (lf 18143619768329) (lf 981897982156300482) (lf 10201653272) (lf 7305631303900850290696)) (node (lf 12013838499) (lf 1745097) (lf 1117015863359963164) (lf 7305793440084505690132)) (node (lf 167130062790700) (lf 2040037) (lf 125359359688800) (lf 936856486981271620))) (node (node (lf 9731940489) (lf 1153027620231053472) (lf 3211543) (lf 1130512369261789222)) (node (lf 120407060603027) (lf 936861435992506508) (lf 1080963975187660854) (lf 1071957875511640072)) (node (lf 125905692565637) (lf 1126020317460381850) (lf 136354878357606) (lf 1071957876451164182)) (node (lf 12148170899) (lf 69826572574827) (lf 136354878750822) (lf 8191246189211708604484)))) (node (node (node (lf 1597575) (lf 9076626847213796245654) (lf 141303419117745) (lf 108860778528776)) (node (lf 18522243093) (lf 117111747289221) (lf 3342663) (lf 1130517868833275972)) (node (lf 10671579287) (lf 8855446076609906966728) (lf 136355549077616) (lf 108861987061830)) (node (lf 1515657) (lf 15101206689) (lf 15301853242) (lf 7674701306558673305632))) (node (node (lf 1237127) (lf 9150449853405433594008) (lf 2105593) (lf 138002266488852)) (node (lf 152835740336151) (lf 44535120453701) (lf 3506545) (lf 693636815114125320)) (node (lf 106113677893777) (lf 117112082825364) (lf 8855355973274968883224) (lf 828744804740546580)) (node (lf 1062946280693907596) (lf 61029808136231) (lf 136354744303688) (lf 130854233129070))) (node (node (lf 918828892453707908) (lf 35738356162593) (lf 3187075) (lf 16845979802)) (node (lf 88520954929289) (lf 119860593516738) (lf 2031751) (lf 7231871349203642138632)) (node (lf 15235113123) (lf 2040033) (lf 136354744074284) (lf 8191246162823429537812)) (node (lf 12953460911) (lf 2040009) (lf 15302557822) (lf 999907981276201030))) (node (node (lf 10805715081) (lf 14161584323) (lf 3326231) (lf 12752076862)) (node (lf 119857237680274) (lf 14027448523) (lf 116561655423048) (lf 8191210127429340741640)) (node (lf 19730841639) (lf 15101321435) (lf 900819985864540214) (lf 7674737329858134196246)) (node (lf 101716973740181) (lf 131957436235950) (lf 136354877751398) (lf 101716973740181)))) (node (node (node (lf 873787397950718084) (lf 12416639157) (lf 2023603) (lf 1130517864806744072)) (node (lf 117110136283283) (lf 7822338331541218279556) (lf 3342687) (lf 138002669584464)) (node (lf 14966841503) (lf 8855446076609772716176) (lf 125356406407192) (lf 12349423756)) (node (lf 11678351531) (lf 15504023779) (lf 1117015865775882304) (lf 8191237162221244547104))) (node (node (lf 17717329929) (lf 35738356244535) (lf 2056429) (lf 1130507970141470742)) (node (lf 10671562903) (lf 1477224663142154248) (lf 3187075) (lf 8191029983444245594120)) (node (lf 123708011454609) (lf 1827015) (lf 8855446045267516456984) (lf 828750302298767380)) (node (lf 12819243183) (lf 9076870067985174806694) (lf 1035937873914544200) (lf 882806693846089776))) (node (node (lf 1695889) (lf 106115691389105) (lf 3514795) (lf 104464342564896)) (node (lf 88520954912905) (lf 114912724082829) (lf 1035911486239457304) (lf 891806193835098120)) (node (lf 125906229436579) (lf 2039961) (lf 125357748813896) (lf 828750302432985110)) (node (lf 16174686381) (lf 16175177957) (lf 125359358820448) (lf 7305793463174249873470))) (node (node (lf 14027071633) (lf 15235342531) (lf 3260711) (lf 138004682588270)) (node (lf 88521223397517) (lf 14966972619) (lf 1080976069815566412) (lf 8781532959386884407304)) (node (lf 11879637157) (lf 14967070879) (lf 1026926280371077174) (lf 104465953931326)) (node (lf 101167217918100) (lf 131407076245678) (lf 16644030570) (lf 101167217918100)))) (node (node (node (lf 13221568645) (lf 12416639129) (lf 1859795) (lf 137999447851040)) (node (lf 99516339626117) (lf 1630279) (lf 3514795) (lf 882782501905924104)) (node (lf 53330676293661) (lf 14295916691) (lf 819738703521300504) (lf 114361558466640)) (node (lf 97318390292621) (lf 15504007331) (lf 1117004871196311624) (lf 891813892295540772))) (node (node (lf 112710479126669) (lf 106115691372719) (lf 210015244632158) (lf 1130517865746268182)) (node (lf 6715326495144419672198) (lf 113813212455107) (lf 3383707) (lf 891797397742075912)) (node (lf 8265006124671624773776) (lf 1630359) (lf 136349643423768) (lf 882806691967041556)) (node (lf 12819226791) (lf 1974503) (lf 1080973870188331080) (lf 891817192172601406))) (node (node (lf 1433759) (lf 141300197695649) (lf 3293449) (lf 1130512368859136032)) (node (lf 10805780617) (lf 114912724033677) (lf 16644472967) (lf 882806691161735176)) (node (lf 15369412773) (lf 23220437083) (lf 16644735156) (lf 855785094336987158)) (node (lf 132504104607889) (lf 15906676909) (lf 1035951068054077536) (lf 8781541996272953114686))) (node (node (lf 12013707411) (lf 1613893) (lf 3309873) (lf 16845979832)) (node (lf 87971467575444) (lf 1712209) (lf 131955623518320) (lf 1071967771116290056)) (node (lf 1515687) (lf 193520556818512) (lf 125356540411958) (lf 936857584479633478)) (node (lf 34638307581975) (lf 202317723713584) (lf 81372987424776) (lf 34638307581975))))) (node (node (node (node (lf 1597573) (lf 7010591510958326464662) (lf 16175177937) (lf 12349145096)) (node (lf 1220629) (lf 125908377182403) (lf 3522881) (lf 114361960628286)) (node (lf 10805829783) (lf 123709085573325) (lf 136354475335776) (lf 891795198987255830)) (node (lf 1351817) (lf 17248821471) (lf 109959619084346) (lf 891813892027105312))) (node (node (lf 13221666949) (lf 16711622837) (lf 2023655) (lf 1130491477332590612)) (node (lf 7822122132367603810436) (lf 15503777987) (lf 3441009) (lf 7231790284410349322248)) (node (lf 123705863954589) (lf 14295916741) (lf 864774699795087384) (lf 999906878811783236)) (node (lf 130303739076749) (lf 15906676933) (lf 1117015866312753224) (lf 7674737338654227218470))) (node (node (lf 918820095555379332) (lf 864796144030826654) (lf 17248952513) (lf 138001461231678)) (node (lf 18143619751945) (lf 113263389532354) (lf 12214919222) (lf 909815094786129928)) (node (lf 15235063971) (lf 2040021) (lf 136354743943196) (lf 7674728321559367811092)) (node (lf 167133284016172) (lf 1876169) (lf 126459139752038) (lf 1071964475802632260))) (node (node (lf 10805715085) (lf 1153027619828400288) (lf 3227927) (lf 138002266636326)) (node (lf 86871888846994) (lf 1062963875027697804) (lf 12885426234) (lf 7231979435594699227144)) (node (lf 125906229436549) (lf 1826911) (lf 16644472938) (lf 7305793441184017317910)) (node (lf 12282388643) (lf 69826572574823) (lf 16644866154) (lf 8191291225207982391364)))) (node (node (node (lf 1335443) (lf 9076653869361651826838) (lf 9445818464107209818288) (lf 1130512367248523272)) (node (lf 99516071190675) (lf 125907840311429) (lf 3424585) (lf 138002266898502)) (node (lf 12819095707) (lf 8265082710607389065360) (lf 16107159664) (lf 13557252236)) (node (lf 828759099600830600) (lf 17248821409) (lf 16644030522) (lf 8781505950983259668512))) (node (node (lf 1368199) (lf 21072691259) (lf 2039993) (lf 1130491477466808342)) (node (lf 18656460823) (lf 40136939708425) (lf 3539313) (lf 828744803935240200)) (node (lf 123705863938193) (lf 1827027) (lf 125358553890840) (lf 7305586274501646270484)) (node (lf 1062944631225090188) (lf 15504007367) (lf 125357748371528) (lf 936853187506864190))) (node (node (lf 1187975) (lf 175926223028272) (lf 3252619) (lf 138003608715358)) (node (lf 10805780631) (lf 1679437) (lf 116558434197528) (lf 909818393321062408)) (node (lf 2392101) (lf 1843353) (lf 136351657132086) (lf 8191291198819703324692)) (node (lf 132504104607919) (lf 1117024664420122824) (lf 136355549708400) (lf 1071965575314260038))) (node (node (lf 11879456905) (lf 15235326147) (lf 3244321) (lf 138001461362750)) (node (lf 119857371898002) (lf 14027448519) (lf 125357748445256) (lf 8781505937789120135176)) (node (lf 15503581351) (lf 15101321423) (lf 125356539854902) (lf 8191246163922941165590)) (node (lf 99517816152213) (lf 1080995317645164718) (lf 1117024664419172454) (lf 99517816152213)))) (node (node (node (lf 9463472261) (lf 101717107974297) (lf 2056419) (lf 1130525561388253192)) (node (lf 99516339658901) (lf 8412634141899923931268) (lf 3375457) (lf 666609719791747080)) (node (lf 1318945) (lf 1745107) (lf 136351522684952) (lf 104465953816638)) (node (lf 11544125602) (lf 15369789635) (lf 136354744238144) (lf 7674737335355692335136))) (node (node (lf 9731907717) (lf 69823350956091) (lf 2105581) (lf 1130511268676403222)) (node (lf 12282175639) (lf 1646789) (lf 3219847) (lf 720660611901685768)) (node (lf 7084274890716363292816) (lf 2023647) (lf 1117015863091527704) (lf 7305631310497920057364)) (node (lf 11745452199) (lf 16175128805) (lf 1080973869248757832) (lf 891813893100847152))) (node (node (lf 1302663) (lf 106115691389089) (lf 3178761) (lf 1130507970812559392)) (node (lf 10805780629) (lf 112713566560397) (lf 1080947482513244184) (lf 828759097586614280)) (node (lf 12148121765) (lf 15101239449) (lf 136352865091656) (lf 7305631311597431685142)) (node (lf 132504104607917) (lf 16175177933) (lf 136354744500320) (lf 7674728344649111994430))) (node (node (lf 14027202705) (lf 14161633475) (lf 3309863) (lf 1130507971886301232)) (node (lf 86322065875085) (lf 16040714443) (lf 123159530496096) (lf 7674737322161552801800)) (node (lf 11208532105) (lf 1008928926708908190) (lf 1116998272918487094) (lf 108864000442438)) (node (lf 99517749035156) (lf 1974385) (lf 136355549003888) (lf 99517749035156)))) (node (node (node (lf 10000375941) (lf 12953526453) (lf 1859763) (lf 138001863770180)) (node (lf 117108525670533) (lf 21878325319) (lf 3391851) (lf 891789701160681480)) (node (lf 53330676293657) (lf 1794259) (lf 864774695634288664) (lf 111063426236478)) (node (lf 95119232770189) (lf 1035953273856082082) (lf 125358554284104) (lf 936849888569327652))) (node (node (lf 95118293049477) (lf 106115691372703) (lf 210015244632126) (lf 137999850618918)) (node (lf 1253401) (lf 120410416455883) (lf 3408255) (lf 999883788799164424)) (node (lf 8265006124671624741008) (lf 2023575) (lf 1026926278626246684) (lf 891813891221798932)) (node (lf 16040583343) (lf 2040039) (lf 1117015866581188684) (lf 936853188446388286))) (node (node (lf 1695903) (lf 869299194036617376) (lf 3178773) (lf 138002266587168)) (node (lf 12416458905) (lf 130306155323533) (lf 105565330604086) (lf 891813890416492552)) (node (lf 15369281669) (lf 122610245001371) (lf 136354073051226) (lf 882806692101259286)) (node (lf 8855301943827497320592) (lf 15906480301) (lf 1117024664016519264) (lf 936859785918808126))) (node (node (lf 14161191059) (lf 112713432342723) (lf 3391803) (lf 13960151120)) (node (lf 87971467575436) (lf 53331750395977) (lf 16644735111) (lf 8191291192222633558024)) (node (lf 1368201) (lf 193520556818464) (lf 136351656689718) (lf 114362766540880)) (node (lf 105015777091763) (lf 202317723467824) (lf 1130484879457419272) (lf 105015777091763))))))
set_option maxRecDepth 524288 in
private def p14814 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd624984310ffa05a42088419006a113c21dc0ef00220b3417a8340806b06ec328863f105210ec239826b0c920abc01a816c837705a417b81bb08e6004412186408927124c0a48672891718e4245862a89271934227843102d203bc03d86670c7618b4245c1fd018613aa0e9c1d300c511de245849308ee05b20e2c631038a194a21dc2f50ca218fc1d6829d0822105c1da864f0876142a25ac0c3006511ee0b484310c8e11ec33744af82d210c4326867308f7209c0774253895e1224243825288e710c4166446383fa13aa226c3ad053d06ee0dd8199002610c417b82cc849b104420c834084230a141d541c5818a18020b4c05f00ba05a421886410332004c23941958c42118c25a881482fb00cc0e2847a82d305a402f805d086205f4331819900260b34333417d829205f20b4c44f00ba11340ca844f021e113431a81050c5e139c20d841102d2084421982650c66093426f444d89ce041422784eb097e0314313844d0c3914ee06284eb89d6124c23b816a89d7117401944e78c4a0414087844f086618bc31a861904ca14ec12684e7047613aa30cc44f00ba065631881950c311896082810f03fa195c062803308ae12d4231810f020a195c310c0c5015d14ee33b81fd0c65050e0a181ac891b120c2464195833a065225fc0c30a75048610e81208973090c03d810288ff12fc25c847e8c030484056846708dd14ee063862e836f01a40d1881c829305240db81988a1f033c1a04509889e1912258c143032d11e6087824888e70b34326445b85aa099a227c10d100d1136218807b01ee03b217ec1bf036a033216ac067102d0b160288804843b11bc0e2c4b108b5033633a80cd038a199c162821d0cc50b16334882d0372198a0e2c0cd0cea10c40e28669105a01840dc8811038a19f210ec4310372066400982cd00be091410d8248838b087428480cd0c4a190c218818d058a1ff431d861105aa0bf422781c7038a0f8c125816d08e6113422b8033018a197c0848822889f11e423d844d089e11cc22d816b006607ec062824104ae197a17ec4350866103c34a83f9038e11e4226847302da0fa428742d58336202433942c5831a18940668601043a19d4162861110561a3c0b68473006a113415884570d2a00cc062865f0212095c41142c58c4a0334300821d0a1210d421982c5075a0f8c1f4860f0a76103c17e82ed05a914ee29d80c50cba204c0dc8670858b087421a843102da11cc2268457058a183c01980c50186197431581091026095c0298061026e04fc16682c901f20e34302c26b05d50b16239844d08f20b14302880d0bf5181631286430c2a0fe40e3819b10121812162c473089a115c218803500660ac415780c5058a1984346881304d6187e03082cc858b10c440682c50c3d1806218863b0c0218e41d6816d006a0ac4157863d058a18da284c675019a1884284867303720914087864c8a131894218841708221ff41da866b0372198c33883ad0a1119ae21887fd0832104434982448c43033433a866b0c4120be02f82488cd7106c2088831041a19ac41748318862086c417806103722046166801110221902417c4310ffa106420882490d2704541a046218ce606e40cc800f1022193216ac4310ffa0b2431082d50d250876114821d0481035600c80d4905b106c208810910260834124482b8cce0eb43474829886218fc32683ad0ffa192a40ec0210089080e0988266819b19d40898807019a19040dc819510522072066c82b022600b4219882d037206540cc824504922074002820300ca00e40668266905b044c40386409057044c403882b103a2024320482b8cea044c40382bb10521902406c2ed101900d6239844d08ae00d2414c11303720654124819f0406063a335c1b90cd52036218880c8cd310cc20d8411041a099c12046438cd2043c32146698c8619a412181b9104f003c0cc482583720662411c075071a04fa23ec2ed00c5119e258846688a3114423e481781f2201233cc4b508c519d60de867502fb05f4335467582920662312c625102e208c33c819d0ce9208e4118817086a07040d581b90332003c40886509047189440b819f0ce9208625a8472903b10d40d681b10372207240fc1b1103b050c0cc481b886203aa40cc433048209240da8266902f202433a481588ae00ca409c10904ae0912408c10f0485203e03c80bc88c312dc230480d85aa0b22405c7fd0681127e25f84b9093d201e2188806901306e40ca4807810203ba402c01f0089200e0298248895313041fe845388a612a2400c15d0ff5090e21880ee8483090c02e8240890b00f4175445583c207d2128c1470029077624d8455090a094204cc09901f9073e0ee81cf00c510062008438873f003c008839e832306e40c8431587b60a2c171430d861a015418a40038006004414a47ff83de01f405247fd85e609c416647fb843e07ca3fcc05100aa0dda3fbc05500be04e2251c031084e0aa206ac02b00da035401c4469894611a23fac05b0029051e0a2814708450ae6036802b01ba0ae401c47f381ae0d620a0c079014d04ee0a0805102750bc6178831287230e4421c42d1889210e2162c26b05a20bb416247f186420c8c21081f30fdf059c0aa80148fdb06ec0ca44bd87be10e225dc4bd09750c7618d831d00291fae0a481b702e516fe18083050b7d) (q (ReplayFast.packedGroup 6 0x205c1158057009e0034000813f04ba0cb421c82970a1b0f5c286447189f60acc1db82ab006200b400680010d460d2423882990d6d11c623882b3006200b435bc76701be06543c84471875200c401686ad0eb6053e019845908e2053a356c8150cf202ba351c22b09b118ee18b863a8c1b036c26c435f86be0dda27dc031076e00ac30643b7860a0edc115850c89d3036c1958358890f016402b81fb048e121a1dbc2b11036111c20182ab0d7e1a8c27483b70d5913a6017802b0da20d7c36744e381be04fa1dbc31f09c60d7c1db44e380b2015c018802d00561c041a083ad0856109c123848709c50ede006800109d20d2414c83b70d6e0eb427d46b780561bf2274c22b00ae013c015813f0d8e136408f84e88d5b0ab4158802b0de11a8e15582b1055a206c223802b0d76015c027802d005620741958349027e1ab401586b70d46030440746bf80b6015c01583770d7e002402b80ee90370ab4158802b10361bc637886f28dc3016c00686e08de300ac15682b110461aec1af86f09047016c02b8376903b003400083c30531206e15588130872205e02d8057005610c41bb85f89027003400083d7074e0a5a408c057009e02fc09f84ec8dc30f5c16344c98056132434d82d70dc1203e1a484c490131bb436f44e589ca13823aac2b30ecd19ae01586dc89fb0acc061875e89ef00c427b82b105661d1227bc03100561aa415686a689db00b4015866a84570d1c27b83cd045613b418283c909f9139618284e48ddb0ac415987c28987003400083a705310ee61ee843884570ee41a8822b098519ae26d866b0d4a00b401586b381821aba335c02d09b600ac36044db89b60314063872c89b71cd4061875489af1acc06086aa8457016c02b8377045610bc218805b009e125c3ff422b80b6015c1bb8431068e02fc0278031001a000409f84430872134c11583c50532135c3e587c5055e13b226bc02b0dc51356061876289a7016c027866a898700ac2fc8351085e1f4c25dc04f00b6125e2058312890f00b401586b503fa1bb21dcc3b906aa134426d837d092e12ec21e83e70792135a1dcc35509aa0ee4269424f849e121c2614807818a031c3984787806200b401587610dbe03143c3480587ba058c320c64103e51ffe016802b0ec61b8c0628788880b016c02784048feb005c03280388fd71fd4154473d80aa014c1fa473380e609641c4813c8d2b0c8413c84228d2701f400281e301490afe15f837285cf010c1ef82e6824f049c1c9468f862e1a362158422842f085c22a4491863e0ae4322834086bb12441ae468581fe03f400f804886d3079404a81f686bb0da41ae467d87be010c0d646778f8e1b9415787ce8ceb055c0d4467382ae07e2338c30107f5101620283128cdf0efc0b9466b880e0c4a099c13304cd19a625d843e89030ef40b943d387aa10e2118c23107a61254240414d872a108a0a5c14b029a108a333c2210ccb026c0fc466380e6042c03146618e820acc39e401b803600e232fc06d01ba00e232ec39b0852108a32bc05500a60fc2322c2f30c89194e39983350e5d1246248849507ca0f42328c0690091193e02181028c9b06d4124464b812e07d2324c15703e5191e221843880f701ec073464584e20aa214dc43108710a4e14980070535190e03580488c83107c1d5463f86320cb231ec16303ed18ee145832c841710ac105463982ba07e231bc445087118d614583aa8c6704c41314631888e076c133462f888e10e2316c09f065918ae1cc83970029189e18c82b8825f0c7c1b14127825e049c0314479814207da0dcc1b908f1189603380628c43008c023460585921814166461d802e011a1b9c3730c330c7c15c4617821a0204073461587be0ba2308c08501cd02b60fe80ac8c1f0c7c1b682b88c1701ec08280f301cd182613a82730845022e078808a8c070bbc154460183c207ca206c02d0226018a0ddc02d037510262068409087102ae05380ab00fa07ca22fc26d0531087610e81228113117c04445ff85de0c3a205c40b080e10e222fc67908bd12de0488151002912ce08984ab80f202f2250c3a905311276134829884df01d409c426d84de09b421141a78042069c1708048891f06fc123448b80ea0c3a107c01f01f2122a103c207082a083a0b4c03102d11226259848e890f1224243449b893a126a24ac4ab0941120e241849488e312dc2384365804a1ffa0b9c02f02e50d8e218836286c310c41b242b988620d82154c031055102f601680bc807300ac01c401d803a0ae22fdc02f0fd517e601a86168a1700d430a4509806a1842275c0350c1d139e01a85fe89bf00d42fd44bf806a180a257c0350c15124e1ed84388243048401940c9820e00b4064880e8917019c0238045027211cc09b447b87be06aa239c4490979113e1c7843888770ddc18f836484ab19f40c680cc838b00d430441bb820e018a0b4c07705de018a066c5f9006b00d433a816904aa00d40dd80cc82d300d40b481bd095d05a601a864d05fa10c40b480ef001e206c078844f006a0914124882d0332092c0fd81c484ab00d40b4841b082206d4122824904aa1424106403582d210c401a864701de004434282cd00c211ea01ac493006a052421887fd02d2104420c847308761902239c44f0c8100d621884930ffa05a401a864b0cca113c077807b0915) (ReplayFast.packedGroup 6 0x1d1a243c34d09b111d6217860c82d70ac4157803504ae0aac0b5868a88e30ac415782570d1505ae02d804f02d5095e12b8469885e13321dbc25d08710cbe018802d083a104c1a042578556016c027800d00020cbc11583b70532095c01581c508bb0e2c21c43b7865e00ac0e282ab06560edc39a8457871a12ea1dbc02d0e5a00ac3528117018a0cde07084c4865f00c4015832f06561a9439f82b10e810cbe01581c5055600b419787410dc61d8c19b87ff032a1e22197c32f056200ac303432f8056071415580310e7e1f2c197833781ae0cdc1c7842d06b10cbe01580310dbe1e1c1db4295884209f620a83408457016c02782db10260c420b6c031005e1c4a0a7c0010c8603361ec8438816308ac155814f01620e141c580cc82d7102c18840cd805617e421c802b06ae1bea058c14f045605b4155802f005a00ac13e80cd0bf21bfc36886b5055a1bcc19784390892121c0b5847508d202c2066c16d0456053c13e82ab070e0a5415680cc866f0cbc21c40cd819a0cbc01586d300b200ac005819303421a72197c32b0985033601580cd08710a560a7802b02da08ac37183430056036c285838700120004054843903da0cdc1978423074213e213ec14f005600c436f842f04560d0c27f414f845605b40a78295068609f21abc05b009e101c169831084fb0abc159827d006200b41ab8385071a1f343b7879901b603142674357806200b4004800108ee1fa43b680db0712029c3cb80f1018a087214ac035045605b40a782ab00620a541c2838708ae036c1ab847109c50ede155803105620edc22e44e38dda1f1222bc16d0456053c14a838507120e1c27384570686002400084e289cf00d41558031001a000427984e18f220ac43c94295806a0aac018800d0002139c14a82b109c213a4279c32b09e513a63f3838d0f2913861c7838b09c10a56018800d00021f943cc832b05320a541c7849289cf115c0188009000213a43f284e70f9913a622b82ab056213a41c58343006a016c02784f5081610e418882df0e4d13d601a847089e70a64249829489d3002400087e70fa6139e19580db09c7029c078821d843a00ca22bc035055600c4016800d0002115c1958299052a0f6c21c838f07160e1c27080c50ede0ac43b844e18f360ac43cc4457806200b422b82b10fca1d9c1c4850c88af115c3f38769071203143c94457870a0e343b580c50f2908ae0a7822b0a0d095e1e1831282db053c1558031001a00040b682570e9613dc22b84e309e60a5c18084e089c7115c0b6803100561aa412b874b0e7e13dc016872f09ce053c02b804f09c613440628737027e097421c82e10e05138e0b680bf006200ac354802d0d5a1cba270c3c30a09115e0b680310056095c3a584f70e9a139c155838708ae0d5c2384457805600c4354802d0e5e1d341c48737018a1cfc21784d884af00c40b6874d070a053c155805b009e0c4c1e1850084530c5c196416d88ae053c15584e302da00ac27384ba82db0ac402b804f005e00b439887410e7605b426880c50e7204fc12b821b0e8607f4270416d845205b2271c2ab08ae0abc158802b09ce0d0c271874f0e920e2c23844e3868600ac27383850e8e130c1c3843888e3130c21c4457805617f20a7c3790556016c027814f08ae138c1894457815a10ee0158612829f02b4155822b005a053c22b84e901b610ec15784f508e21da406284c489eb08ac274881709bb13d420580db00ae013c26e44f581b6016c02b804f062613763c9813901f21c9221dc0db00b6015c027803109ba10ec1898797027203e4395443b81b6205c02d8057009e00c427187e90f2e04e424780f30dc210ea271c8170815137640b84dd081600c434844dd8456016c0278031005a0c4c3b680c509b112d6317813e891f18bc25a445788ae00c43144457829e02b41558817097608ac0b6821f09b905b6017873b005a1cc402b84b50e72201c29d803308c607ec22b87431042123c0b683ad0ea112d602b804f09c5053e05682ab102e016c027814f092e1d020a7c0ad029e035c1558817045600c41ac832b094312ec23b414f855608ac016814f017e1e1c157835906561d7c0628784829f08ac0a784d888ef1f2c193c2af0f89053e05682ab06920c9c15784770f8a0edc0a7879e88ef0aac238c81709750ede006800109410a7e23b829e864f205c01884bb0f9502b6155822b006200ac0068001076e0c9c36f86ed015a1cfc1958359053202fc1d4845d829e1e72056c32700620edc01586df0f9a00b43b0802f0f4a0c1402b8087018611c422b845908ba19e42308451015a1ef438c84b509ea038439980f50eed13d61db802b00620c9c36f802d0ec2030c35144b5805a00c43b0802b0dbe030c02780010f6e071c0cd808b008911c601580310dbe00b425a8760864f13ec15983b705fe0c14155822b006200b423880bf064e13d427487670a1b03143c844f5902e08ac02b804f006200340008139027e03cc12e84f50872143414b877889eb10e41ed83d509e90c9e23880bf09f60acc1db83050556205c1158057009e00c401686530d7604fc12e86bf01861d9c1ac83270d6d1afe1db84fb08e200b432986bb00ae02fc027813f04ba0c141558817045600c427b874d065e0d6435bc6b7074e10e2329c0c7018a194a35dc031005a1d5c06187368d6f))) (q (q (ReplayFast.packedGroup 6 0x21c00584ed017e00ac0e28009055600b400086af0562013c26a4001806a002c0618001005600d4043800b09da071400482ab0cd60ab422b86e2800300ac0058035010e13b40e282ab005e00cc0008811071e10e402c818e800300ac005803501860aac0e280bf010e13b402786e3001a00040458089052e0e9c02d408b8056002c01a80c3038a02fc04384ed0262048c34d4089801600d406182cf0991016e01581c50111013e02d8057009e11c41c684b5062500ce0058035018600ac019869a811318bc017802b001600d406186cb010e13b40e2802d0872096c0444033805e00ac005803501861b2c04384ed017e07141558057009e00b401981a708721b8c1c7813f04b6111c044c2070db607f4272400b811a1194230800b0056002404486e3055a1b7401a84c90d360b3c0454089805600b40058035010e0224046846d091a0cdc004802b005e1b2c1558031071a10142268676811b00ac005802d015e1aba044c02b00160aac0e2869b006708ac02d804f05ba0c3c31b8310801700cc01a845908c20232004c2ab00b6013c018802b09d602c400480ad00161bb43e5838d092d002e05680310556002404480c1071e00ac275800b0f6e096402c8438801700c4017802b0016070406f4089815a00c4017802b0016030404480df8f561c640c7819f0321022605680b1006a00b40188761018600240608057009e096409e80f1015e02c40568031006a00b43b080c30111030601680310ec200bc3d282070f7a07f4263408b809e00040458046815b02b401a80b1001200c401680c101861c1c018802b09d6037c074812380ae013c00081370272011c17082d081d300b401880f50ea50306004842f01be1362056c0b1006a0024056842f01be030406184d8818300c401687550ed902b6018802b09d60aac02d804f08e20e34247831280b30164027800d0002204c0ef83df07ba0a5a004c0090062196a004c0c1001202c401a80c7006200b405681950ed902b60588035018e08741bc80ac8013030402b8031001203c407480e70ef903a600480f100ae02c415980e701e200c402780010e1a1de402382d70ef50306060805b009e0aac0b540c18062030415580e906ae1ca2074c031005613ac22e40c1806200ac27582ab029d02c6018802b006a02c4362816d06f200ac018802d0d620304057846708de11b424184eb00ae013c0048001024603c434f86bd008e011407483df06b610e41c3836b0df105b60158031005a1ac401a80b10d8a0304057846708de0aac0cd86f7015a048c078816d0d3d02b61bd80ac82db00ac018802d0d620304057846b08a21b540b683050995066e02d804f02d705ac189416d809e0004022819b006200ac0ce81c70db105ae015803109d6102a058c031005602c435e802b006203d434f40b1806200ac02b800901ce1af2054c41d065900d605880a9006a0aac0b584ba81b708a41ac4035806a095c018802b01b61b7c36e82ad0dc5036e12b8035015202c4018802b085e06840fd80db0dee0dec28340db84ae00d40b680db085e0aac0588367006200b4054835906520d04213824d034207ec017802b08760ab41bd86cd0dea0eb4281424d80b601641fa420f880610e20fdc03100561b0c36482ad0d89068601a802b04ae05b406d80570152013c09c80f903421a84156869c834300c4015869e815300d412b80b100ae00c401580a9034207ec27586c50d52037c107869e83f7015c015816b03f61a9c36180db041e1a720fdc1fb071a0e2c0b582ab087200ac1ab86c683f70ab40b58057005605b436480db041e1a820d0c0a9006a095c018802b0dbe1b7436082ad071a1b8a054c03504ae0aac018802b0152071436f86dd055a1b8c34d814f8716053c21c40a9868602a20a7c43700b6013c16f814f062102a60588367022e00d40548437072600ac0fd81a105be1a5a0fdc0db0162002400080a706ce045c05484370726015c0d082df05a603fc30780ee83430aac02d804f06220f5427c40a981620d9c1978257006a05ac21c838b02da002406d8001068602a40f883ab09f105b601584f70d5505ae1b38031005a093201ac2ab00b6013c018802f006a05ac0d082b303f61e9c25d838b0872102c18882df02d907ee01a847503f611740fd82ab006a12ea0fdc47503420acc0b5803504ae02c41b382ab00b2015c018802d0f961d2c3b680db085e06140fd835906520cbc1a083ab084e10ac1e7862f091e091c3cb87db03fa14ea0fdc02d00621db401a805900ae113c3cb8393018a14ec224846303f6091c3ed447588d20684159816b04ae0aac018847706ae1f22238c38d09a506860b5803504ae02c401887c30e8a11c423a84870f220e3c21c80310f661c8c0d082d4890f00c43e1874501b600b43b380c5090d11d601887e301b600b43b3847509c20dec06284d088eb00c402b804f027203cc3bc4471806a0aac25d825702d600c40168767071a1e4406287c308ea1d120b5c47109420e2c0b582af006a095c26182af04ae12841c684c5018a1962261c02d08720b7c38244a1898a0ac4157803504ae0aac01684a10986137406284bb0ed1128601a82ab00621282262c2b1055e095c1558031005e00ac26284770f4613342028677053f0eb414f44cd869e121a262c2ab04ae0abc15884c501b60d3c261c0350976) (ReplayFast.packedGroup 6 0x1844042805709ca115a2b7c18703f10fee05e81070f1101de03b831287c70fec1f14455842a11522b6c15907dd159e23485868ac3052c0d444ed82f605240d441d38396074a0ffc1ff048104be19c8617025d08de11b84ec8a77105420d842109e5021604280ec89cb0b04272451d888e1472273c22509cd0b5e13482730659094601282508047008c13582d7052d14ce40487ca83f707ec31345278ac20f142b342fb85f60fc2275c3950969071e1ee81d1038d0fee1fd85ef07d217ca1fdc3e507ce17b21f1c5f10bee0f8c2fa432389d61b6a062c78b0eca031437242058226081425540e386ea038a14cc32307f504fe013829880e701cc09f44a989d21822220c18f037b06f40b94219843218021fec42d08710dfe1f3844086d707841b5433787fa0cdc1bf446783b2099a220c4a908810486062812084c7110c13140318062119a291c005001e029a290c02708bd147e11a823b0b21064603f81908a3b0f6414d451b8c56058c1f74519803e011a129c30104a5143600981968a0f1b5c3dc82b30f691416112843c8a0709e4165450187ae18da27dc45703ed0a36146832c89f31304012821289ef055c269448787be06c2239c43704c110ee3b1874101861b8a201c4490c65100603b82f085fb0bf412243ef87ba0eaa0b0c161014607da1d8c2d7055508e6243843b047208ec28f433f88061002188c31108e60c4a199c1b904bd08061d883ee81a7034c05e8333067e080227ac363059913ce0a58198837701cc0dd44f187120d02075c0eb0b2d13b62be8599046a163211bc2370aea08ec2c14237847208dc2b7433186760cc4211443b890e10ec2934487890e1472237c42f08dd121e243851a894301c42504469847211a20fec31703f902c61ee80b089d71e0c062875c85330cac14c44e9802600440f544e782ae10f2054c28b015212d2272c011064a039e1b080e70571138e0d78069008d13860ab81aa80db01b400d44dd876a0f3a26dc173031d087610f821c89b301f400a448f803e013200bc017091d13561358254845f08ec11744d3842a1802268c2c104f507c60f88266899f06fc1f840a5801e0292044c089097d1336028805f0621039e08880e684db004c00881eb04d90b3e167810701f9132e21b81aa89931fd40c744c788ae005404781f4898b028422a42c7883a0d8c1b08279058d130e0ae84c08427084c22a44c184261802014c02908c512ee08280e6875b1b2c1d686de89730f7405483aa849b0b241eb824d0c0912de021861480b7112402d40c187be030225ac3db0c69129606580808007009c00180a68943006401c449f83ca07d224bc05d00be0fc2127c237049d0b8e322860305c5125605c820c891f0194024448d8cbe040a243c2370a311136148844c8247014c0914483820a03ba237c46f0b3511fe190827a88a3059c228436d86da04ba23bc4db0d821acc3524475850e0c6c196414f884e053a238c097027d0c3e21c84b901fd06ce0d9819284630fa4118410d80a20c3a040c10d010202f2236c10f01dd118e135801486d711b4231836a88df163c11a857e88db0784346446b858e0d82071c0e306c511463f7845708d510be217845088d702440fa4469846e15b2233c26908ad119602980510489118e215814e88c3024400a445783c6079400a444d850e11320f3c1e708ad08061008422816702cc07080b501dd116619f8333084502ce05980e088af07a400a444d81421132085c10b059d11462c2823b0aed113e17f8382889b0da40fb81e3002910fe05081f8887b025c0fc443b846a1482217c239046e15c203ec07d00fe108a202c05500be04fa085c10b01f90fd60c181f285a70b4c21c43ed843e18c21f5c38b03e50c2e0bc820c84c7088c131430786160c1c031419b86ae066a1e8c427084600361cd800c87270a0c196421d888e08721c5c15102b600521c3c3d705d50df6190865c864719a4252416582ca0c8c2f0437b8cde063a129c25307fd0de61f08438861f017c187436b86421fba1afc33706f90886110864a86af0bd41644337893612b2179c2f3065f008c080432387c61772184c43704cd0b1e17a82c685e703f4080806700910bb61e1844a85bb0e640a983aa83371ff4164819b06810b3e07e810100ce04fa127c24f087d0aae13582ca851f02f41a042598792096212dc01f00d2011212cc3c30ac507f6213842281bf0fa406f81fc84af07f424f8256849b0bb4126425787d210f2126c309059108ae0338044843b076c130421788520832103c02100990536213814c83fb0fa41e841fb84e20bcc16341c782b206aa0d3c11d023214ca0d0c3470ac502be057853e833f0a34316419d800213c20cdc05f0179065600780110c3e06620c8c321002901d603a80fe82db01d418940b183a202c20b5c3e507d216ca0b2c3e507d2176a0a7c323084504f622381d7030a0982091c05d027d03ae11b858a81d307440d84035806a16da06fc495098210fa060c28f02ca0eaa058c159036102be08d8522815b11fc21f408d82b612da005c1110015022e10f8638811310c4076801101d6017c1668254810f025c10b405b82620e4a02cc2fb022a0dda027c0350b6a0f8c2dc403587ce0f942d8403380ca1872017c31906c500b6088807a801b0e7400a400b85ea0d7a004c3eb00c20fb2000c469006a)) (q (ReplayFast.packedGroup 6 0x1ec1da821f0146115c18683bb054e16b41958326876b02540518801026e0f3a03dc3c900f50b1e22687f704c501ee0ed807a81af1fcc0fa8421082a143a067c427001a0ed205bc4d1006101ee10f82c700f613040f080b7081101ee223821f04ce0b1c1a482610212092422681bf0916103c1ea8293043e0b1c223826704c211342458109049206fc20783d50b5a01ec1fb824b01ae033c0be42c7888e087c1308267021213843fb858f06b2127c10981e10d1e182c16385030e1d127e223821f0992099a0bec6b90cfe141c33084fd02f91026215830a870b032424f80bc859710c43fe841108320e144068341010203fa0e7c409039e016a0fdc33503f5066e0cd80110595000e1958002839f0dc41b781ce8a5714d429582af05661f6a29ac7d70dce0ac43ea43918e1a1a64157870a829f053c2b9801480b310542c682a700b20c7a036c06d072114ce2608248824f0454093428381420a0a01ec2e9007a0c4a181c5bb0b3a0c0c2d3452b8dd20ab4375440789a209ac23d4301880e14d4180852a8a5b0c9c2d6445b836e116a027c4e104bd00d6027803488f7115c23d440785fe0c14296414988860efc0a442238446110c133439181aa07e2137c407072209ba28dc1f303c605220e4c2b10eed05f60be81c8808f0f7402344fb89f6097a288c0ab03f1138602984e089f7113408988030625138602e813888bb0f6c14286408883117418383e082d70bbc03b404783f2026c060857d0356011c02984f2809f013c0b541498882098203fc149008a029c0f2807f073e137c21144c98a3e0982234c30506bd119e224846685330f9414c43278a6611a419386e2851b0cac141c283051912e620f827a873b107c1cd839d08f716040fa44758a7a178c08d854882d705ac2de446b85fe170a0b6c07702da099a234c6ed055a1b72226c061105d0d7e1af83fe828307cc0fa802502810f662bb8312827f0ea42f081f2804f009c09f8011014d0d863fb816c82c32014195816082c720140b1831988f607e20a4c1d108d2055c0a480aa806b00d42dc41e78b32079c347428185160a02108c31907b209ac1b040c18182058c40281f301361132060c16307be07dc060841f042103060b181f709f6107c060445187ca19c20b0c16302c218f423a829108ad11361428456851b0a340fa43d9863211ac0174395872a07f21c9c4ef050e11420d3c3bb02b20f741e381a683ab07541ec81a6863717ec0c742dd87ba05641f784b905ba0e5c04f857882ab05740aa41a7835606c42fd84c8815312d42db80a882c30da428d83ef083e0582057c4e1034e02bc2c9428d88420a320aac44d02a90be618d839284030be4100445188a217b2270c53f0a22047c2a1447b804e02aa033c1d1043e19cc0ab83c1029202ac10f86730146074423d80668293007c00c84ed031d019e0e88469043e055c21f80a30a7613b40a4804700ce0c24270458d884e107c2c6845680830f7c0ab86730c92078c2c180ab008217be0d881cb035d160e2c1819d0397072c0cc447b82ae11ec0a4853a864b10840f683248a7719240ab818f0fea00e433a80530a75163615383b488530784214821502e2083405c837d071513460ad802703f10c961c9828c854716041c581f8851b078c2c0828d08ad003e1128457001d0a3e24b82fb051d059e1cd82a304fe0c94268400f898e003c1f541558142121c196816702a910761cd847e8347068c328428982b6199a140c41d0b1a1662087c21f050101ee26c810f00f607d2140c0a109de07d4144828108ad11862f6815b02a211822f6c1f303f2027422b446188c2115c0fa457583c615d20aac155063914160ae85048bc30a1c0f185808b630c5c15c83610b620dd430845dd80fa029a2edc15d09a517460af8153002915f61ee857c8b6f0e5c1cc85808b1b024c196436b8b1a0e5c1b545b58c060b922d9c14b03550c7e18b834081c70c7c07145b188620c6421145818146025400a457981260052000c093000115ce19083d088cf04d42334567807e0a5a28fc109100604e2234c21f0ce504ce2248132846b08d42b982350a3e160211ac567046a11a42bc459b8296065a09bc31707a1015602a805f026d15fe0c281a8899b15fc080446d88da0992136c26d052d0b7e0378038859f0204167412780ba017c0878109099a049c16f80fe8aeb148c0fb4001800215d2128c00104a1074e00081d289f7000427d451b8002146a0c8c0010321049e0008126801b000400643d180020f4223ec00108f900a600080288b33000431544c78002131a231c00108c51146000845086d700041b544578002115a226c00108990c1e000830683cf00040f3438b80020e2a2c8c0010cc5163e0008624811b000404641cf8002073a2c6c0010fdd161e00087f080c7000403140158002005218ec00106391336000805f099a049a2c2c3df0c8d160e1ef8043035d0fae00083ea83bb07741c1457f8906040a230c001013a11822bec1630361080e2248202890f0284243847889ff0f5c317448788420cb20cec043090d00060ce800109fd06761a28001033913be050832d084207d2000c3c5079a0004277432f804e0cba26ec17909b915de03082488aeb0c7419645718bae17ac2f485e706ba174226cc10f0c21044e028805f062500ae015801909b1021608980bc80af) (ReplayFast.packedGroup 6 0x137a010c1830445003e007800309ce003c001821f08c2055c0e88013087e0162007c00f078a003c0458003043e003c1c9809706b1003e00783c9001e0ef42f585e70bca08c42c5400f8006087c01081f5013a028404881f3001e00b422184250446098422f8125025a03e41ec8647011a1a5417283e0805b0f3c2b984608043003c001821f005a04ac04b843d01c2097c08180b50672008407e824908ae02cc029861905820122016c02d03c6003c001821f00b207bc1ac844304460984092812d070a0f642cf85c50b920c1421d852e80b305241ac402d83c6079420a800f0006087c05084ef080e0a0c05b82f301020c7c1b3811101de0dcc10f800309de02dc1a385ad087e107c20a84dd00060d1c10f84ef0506133c12f81170bae00b424c84530bd217042f584510bcd00b622783810b7e170a007c18303b6087c00181f3087e10f42f6835903c606cc0e083bf039a003c14e816b054a0cf41f9859f01e2092c01685d502ca1eb2016c5c9060a0ffc25384ad0912126c15a838302421d8a007c21f000607cc20a843f087a07e41ac83bf08420704007811701920d041b3802d006a169419b85a0805b1724234857b0b12174c2ec823b06fd003e13184b3068204540164003843e000c20d81f302ae003a014c0c909e1003e10f800f0892000c20d81f303ea116c26f400380061304215821f03c2003c014830b026607841a181408053000c007821f06860d3c21581e1098205040ba820c8007087c007807b026611241338129070a00a4280806702ba05440ad80d703ea064402c826f001e087c099844904c20d3422685ad0006003c10f81330892099c09a8343014e01fc00884a3064d035e10f800f00f6019c0ad815d0892099c014813302520e1413083f7069a092c210841503de136422b84f10b5a09a4137817c805300a40078449043e01ec099826702520e1406b81f5084210540f284f1069a05741c582a7079d035e007807b0052009410f81330892099c0948385069a05740a88191079e0166213805880f7060c014c00f043e019c0e8802880cf07cc20a842103f21124133851b0192016606b84f080970d342e54029843e07e412d81f303c606cc38a400f843e071410f800f06aa10941a380290982078409f4029801e0f2410f800f084a110c1aa802900b2012c15f812f09220dd401684e10b221322016c02d0445012e10f800f08860d1c1aa80290b0a019c025831880cf087c0078029084a110c1aa82c702da01ec270851f04c207640c18591037604e40fc81f3058a019a03dc4250446098c0e681d90306193420681f903e60b1408a80678842202c1724059877e003e01484ff00b2003c2ed83ce80b30164007c00f09fe00a2007c06700f606f4007821f054e036c0fc81f503ca0e2a06dc00f00f6087c06bc085004a07bc0a883af029d02161d9818e80f7003c014821f02d601ec0fc81f5036e079405b82e504e20e2a03dc02900ce003c03d8645039a074412d808502ba056c24e82e5022605a2042c645043e07cc04280b70b6901ee10f83f5001e0a9c033845705120d62007c02900ce003c22383d70536087c1f6821d02120d6406b844d06ed003e033807b00520d64144800f076a021610f845d079d01ee1de80670052087c03d815102b602140fa845709ca0eec2b8408583de021203dc427043e07e40f9842103ca1fcc1ac809b019601ec0c7825f02de080203dc1cd02f60bec067406780ce00a427f83170692087c146833b01b602540e4807b04a207bc30441c9854e0fc2033c02909fe019c1da807b81520f3a033c3490052087c14680db012a028c27f831707a207bc033807b02f605bc21381c906c213ea0e4c1c9040a0c7c100c1150491072612f847305aa0baa03dc427062e0d240c780cf039a0a3a014c21f005213040f0842b00f60d541a3813f82820c2a03dc02900f6176c1e7805988521302016c64d04c500a6016821f0052110c1aa804b83061324111402d843e00a403d834706aa15d41e2814903a20f84323402980b200b4322802903a20764025821f0e3500b609f8059005207640e681c100f6087c0c183cf03f207cc2c3841503ca078c1ac809b01960d9c1008463005a0c0c2dd835f0b4d00b610f81f3082a0d640fc80cb05f600b418683e30fa20724372420183f2161c0f984150196078c04d84c7083e080423f40cb81960d02100c2f506ae0dd4031413f80b200a403d821f062e0d240ec81cd03060f3c0fc81f3027e028c20a841f08ae11fc0cd82c3025e018c1ba831e80b300a403d821f00b20a9c1f881cd030605ec10081f903e6163404d835887e30e740fe81e503c60a8a02cc07b00b20c3410f83bb052614b202cc0290306087c03d830d03f20cac1dd852c805301ec0148059037b06f404583ce837b06f41dac15d079d06f610f81f3031e078c0de87f304bd0166014807b061a087c02c81f903ea022c0ad82930b5a115c114c2a7064d016602c802503de0544042c19107a2023c1ac4059884e087c0f9818f084205bc1d987f304be0d640658341022a14ca014c07b043e0d241da808b00b200a41e740598fee113412f402983f2056c0a8817903ea079420f841503f20d242c68229005216c402c825f09c20fc202cc45703ca021402c43b5869201ec10f83b503c607bc0c78409009f06f402781728813)))) (q (q (ReplayFast.packedGroup 6 0x1fe40308090805301740288090804f14dc08e852480370d1400cc019003600dc01a81870a21006601a8019004e058c0254027801e0064020802703f207d40ae815b069a011411583890842079425d8363071e106c21c8415071a01542d684f1006200a2022c107070900a6120802908de015a014c20707c2093438d4027809e003c0208055006a0064013815d0b0e07cc0558415000e0eec1548028804f0064020860b006a0db416a838d001e09042d6804508de009c02bc2e50ffa14aa022c0190082182c1b6800f00aa0b54164871a808300641a6804103ea07940fc815b083e105420d815d006a00642d68057067a02f402282930a02125c26e405788ee14e2022c081067a02f4028804507210106020804f869a0062026c46f07c61f02020c00f006a09040208523001e0904255805d032611bc3d4404188de0c8c29840358686006600c8157009a192420d8421082a00ac0708041061a058c18c800f048204ec1ac83bf006a167c033823906021a1a01ac33d00120c3412083270069013600c86730c92078c2c0841b02ae108420a802b01c2058419583470c92106c00785ad08960f3c25e82a700f50066027801903f207d40c3815b03ca01241ac83c5001e090409d804d00ae01dc02281b700a2195c03580bd08ee08e402c4077809204ec03f8477017a044c03b407f848208e43844077809202f424b80b500ed00d601a82350f8101de120813b046e0166057808b0b9101361ac83c50092003c1208293009a016406b859e80b3003c1208081067a0e4411a87088033013c02c8019030e02aa02cc04f00b2056c1ac83c5014e109404485dd077e0e7a02cc00f00920d641e280590b3e148c21281f3063202ac2108007003e01dc03f808d0682180c0b58084811b1004178818f00a619ba03fc3bf01e101de024824102760c3407680b700cf090411b832280b3148c0078141095607bc02e80510119013e027805902ba019c1e48539001e05740c3813b013a11da033c04f00ce1284044840a80cf01640a8815b08f6061c19581ef02ba01dc193827104ea09541984059801e090402781f903e6028c0f184570792016400d87f500a6019c1de873d02e601fc138871e80ff1e843de829f0f8101660f98415079207e419583c303c6107c20d83290146003c205805904b601140c7805309010166120813b070e019c08483230a71013e0278187009e05440ad847b00220c740ae800f0276027402c82f908ee0134059863f08c6039a02cc04f02ba0164213807e80b3013c0f7815d02a2056c18e807f073a0162027c1f30836108420a859b03f2028c0078241009e006c3fa8657018a0eec1e283e30f62019e09d842f00cd031632b807f02fe1632027c1f9065607cc210841503c60da4151841f001e090402784b507760f14186800907c60424062823506061efa062c2410276031411c83010fc10426097833d033609ea027c04f00ef0d1c2d6404f83f207cc195804f00fe07cc20f841b0842003c04283bf04f60c9c22582d30619013e210832b083e013c084807e809f0c340b5804f00ed0426195822881e30b94322832681db090411a83230a5103860ab83bd03a900ae00d87f500de014c01540db864e167a06bc30d027611dc05bc23906021c8205ac05d00a2077a059c239048203b4384409d8102090411b87748123077c26d408d83be0dea045c7810f1e0fe43c6407f868e0f3a03dc30d064d01b62728014801f003c1a98002801f003c1a5800280c70d142e5400f801e0574001806300d30f342e5406788ea186a031c345000501660e28422809f0af413d400f80060aec00183cb0006087c0f983cd09820f1c0f1800f031e0f04027810f0b95003e10f84c1039a000c0f9800f0bda076420a83cd078e107c21082a1056e09ec02c805b857a0b0c0cd405980c6038c2b8400f80060f3410f8003078e07e400780a30b95003e0fc8003068a02aa001c003001d006e00d8039003207e2001c41b0866000c10f87fb03ea060406a81f0801f087c007402d87aa0eaa015c4f30351003e001800f030e1302007c02b001e000c0168187087900b62308007000601b401c805300a20764124825e80570fb400180d50add003e0078003100205740458415083e078c01580d901aa00642ee8039050e076418483aa801f000c0c3800e804316fc23585d6801f000c0fc81f30032105420f800f06aa0d1c2ee400f83e6000c0fc801901aa05fc0c583cf0b1a097c0df824900a2036401c4003843e000c00784c109f2008409884490406100c11f823d005a10d418780690346018c183836f00b500b6201823d047e080c109809109820b441b581cf034a119c031836f0882016a010c00f0006087c262808704261304016802106b101261e48358805b00b41e48003001e021c10f84c506b100b600784f7001e130c00784f903c210ac001821f0426024426084610d2a12c40168183044603cc3b9400f8006087c007813108060d3c024881906e2016c16585088093000c007821f0806080c22482d1039e049c001821f001e080c20181b5069e1184233804900220c840318801017a0dbc152827c8093000c10f800f0406100c0da834f0686118423380110642018c05e836f054a016c1a0830708fa104c149847e801f087c001800f083608840fa80a106b207cc010c02101f2) (q (ReplayFast.packedGroup 6 0x6200dc46f003501ce005822c80db002c036407180161552037c7f501aa03fa036c515078a145a035c00b0aad01a629383e90ad5019e1cb83aa80c706e40d6405d875a1b9202dc35b0599015e1ee84190822105c20d843102b2015c12a83b10362062c0c481c480b3002c2b24057875610d4211404b8016149a002c005014900ce005804a80570eec0e380b103a20564015803280ab08bc11d80ac80a7002c2b1404d82060134080404f8e721b240618758809b0414039404988560122025c34d06861572024c1e90929011e04f832f0659011602285df08d616ea01fc03f007101060c280e8807f01c424240138bde007c009403b882e0eaa01bc291050e079a01ac25d04aa0ee2015c1c703a2069c0958333013100a603781b080430f740d8401b8f7a1efc15886da8027013c28c80530331003e01d80748017002c00981e1001e109c10a81710412085c05d82fd06fa02e41f5401380360f14113842500260d1c007834d08c2002c0f0845504320d440108007010e00a41e48179041a082405d833d08ca0914030831301b5008626a85208027006c1aa80210056006c2128227002500a60bb80290071004e0bc801303c20504106402b868e006e00d8013001e176c01580eb0bd500c640384d680531194104402189a6002a00dc2150017002c1e180130042004c113800f08de006c0098227001e08942eb85970b8214e408f81dd0b960bfc1a285ac8037002c1e5801b00260614014832508f1009e01a8027023e1512014c013044e00a2015c5e70bca037c2f54029844a0d62013c525006a1502005c00f0026089c2378241001600241f1868880170eec0058013044e018a005c0130016008611380288017004c113800b079d006601385128017004c0c68013044e003c112818500160d6419281f7062e09040f68095014611bc25783d08017004c113822506b20c340098185044e003c11283690032006c050848708f210540ff85ad08de002c01881fb007e1332005c2cf063e042c00580210fbd006e0098227001e089400d4019802606140078227044a006423c841b08960de200cc0190b59006e120846f003500662e085470bd215342cb85390232070c129401380260d3400c815d0051006600c8013005611140f9841b07a610fc1e485ca8057004c1a6802b0012003c120804c8057004c1a683bb00530d0c2e540138032004c2304017802e1232009c01300320f241e1802900560a0c2e5402b802600641e183c9008d00a600c8013001e00a41e5802b07860f242d683bd0482011c13582690526095421f840b030e00dc2f585e507d2179a01bc7dd0fc20ac4377402b801e0f242374013803201040158013006e143400782410cd90106007846f078a08da01bc1570b0500ae02082a1003200a40208269054e003c120827300920f140258237006e095427381570c92105401583c509de0c3419a82b900aa16bc2d285a90b560d742d1405580aa171c2e683e70b91012e00c8041006e0a9c02483c507c209541fe4041801e00a41208041079a0f040264041809609540148019008201241e2805705260284216867306f1015e02580590c92015a02cc4210971015e00c80290082015c024c3cf02aa14141ac4041877e0e6c02083bb052601240bc843e8097012c1e6801904d613bc13b800f00b219240ab867309ce106c20a802b061a09dc135819b00b6038c25581d3031e13b407c832701d901660258057878a004c0cb800f048208dc336404b84d609e400c802900960f1c023404b801e11bc120830d00820f8c3ee87e10fb20ab41814049800e0044067404789de172a020c4ef0776109c26e843d06b100a600c8461003200a413484ef00820f24025404180520a9c004403784e21182014c0370082095401483d7041d00a6014800f0482010412a8019006e112c25e843909261fb4004846f008e0a0c17082db0b9e0124325809703ca133423081670b5a175c18287ae8093006401b828308c209fc1ac4047803210742304041806e01041e48019006e0104023864b08360cfa023c019006e118413584ef00820f2c1ac40418032003c23082c10022002432b8497008e0efc007824108de112c0208438808f03bc16c80ff08e21332020c41b095e061c0f94037806e0f240148037806e010412a833e8083011c1a98019008e10f4282804106920a4a023c03700321184023864902ae108420f843f04f60adc1ac4047806e095419f80090782003c225803704aa00641ac815506f100de01b83c9005100de0078019006e192c20a809709ce1414230826b04ee001c17b824106a616b411b80470a56190c2458102808f005c06e80d101f6002c1a04041861a16b40c38326806f00dc1e583c1001100de00c846104d613bc1ac804900530efc0044019803200a4020803702ae03041ee804f0c92078c20a841b0842072c02340558dde1f6415987e0808300641aa8040809f138c0d5403380660c6a014c019069e00a201bc15b0cc900a60148355003100a6014815d008100a600c8353006e00a4025c3c30b9500a601b801903f203640f981e3082a108404d808f001e090423780410b9e012c03683bb08ba00a43f580ca80970c343df80458b7e0c0a020c5cb006f0d2400c401b8276006a01ac11b0232165200dc0af0ca9006600c801b078e01a2014c02906ee) (ReplayFast.packedGroup 5 0x10c18b832d008e00dc1dd802304aa09b2007c007001a04040218345062e0cb407e834704220aac007801104ba00d412a80cd079d00460078007001a040402180370056003418b8345000e003c1a48047065a00741a381c500ed003e18b800d065a001c0808043068a0d24023801d06860d1c01b8073059e042c0e2808700ae0b5c14a81f50ac500361a18345002202841a38037001e08cc1208075001a0f7c02285690a4e0a642b5400f86560d140038317008e00440508093068e003c03a800d086e074413280f9004200dc18b8427004e04da006c011000e0c5c02380a10126006c00681d10029006e1a2801100ea0cac1a38020802b00dc18b842703fa07ac0a285b2801f0cac1a183450692001c18b8047002a00440508347006e01cc23787bb0db6155c15982af0f7e1ef400785ff05de0cec19a84a909ea12da00ac0d50072019407f4011800e0d241a2806f097d001e1a38007014203dc049809f06920d1401b8317002a0044213800d00360b7c0e281fd03d605140a58029035d006e01b800701ee03cc00a801100360904020846f0cf50106003809f0126003421380a101ee00dc18b81fd004f07ac0a285608037097c1848062802300441a2801b00430b741e7401b8656001a00ac349006e01cc00380f703a215fc1a4803700e6001c07b81d101e606e413284370081004600380a104b1001e00d80150022001c28e844703ae01ea00ec01d007201940814007862e0cb400a8269050e0be40038011068a006c0018347006e0f3c1a48081084e0c7c088824304d900561a2801b062e0cb41a38343069200dc00a81d1009a0a5c1e18159061a0f740408021004e03d4022806d006300c4027404d80360d140018317065a0d1c1488562802b006c0e8801b0c9e0c5c0cf804307be00dc33e819d00fe06e400a80e5027a01340ca8254809b0d1402183df00fe19f40968199032a018418882e6803700dc1a2801b006e0d1c1a4807306860904237867b010e02141ef80430c9e0134091881f0cf9021e1a3834305da0ee2042c03704820d1c1a48073062e0d1402b871680370d1c1a4807306860c5c1968081000e0be41438269010a040c20281230916041432f8247003616b2042c0f50fea11dc036407f828606c203dc48308d901de1e78075888e033202bc567065900de01b8049868e014a01bc057068600dc1a383b904360bb201bc05707ba0d1c18b8159006e0a441a183c307720cb400f80e9089500de01b80570d1e0e5c0f380b9041601241dc817b02b20e6441284ca806f107c01b856d00e900de0f4841b006e01d60f081a080530f742b140278fea00a401c4019804e))) (q (q (ReplayFast.packedGroup 4 0x441a28347000602a41ed828b09d612d400e805908260b8c025831f06ce00a2001c343068e000c007801f068a0c34022834900e604ec00c8788800700840198345017e0d1c022830d0006007c0028623091e0f74009401f81420d1c00783bb005e0162008c32b001e032403c8345068e0d0c1a484a5067212ac008805100be007c20f84b5005a0fbc3428023004e1a4c0f681ea803f00ac22c83a1001e01e401584590b32007c1a484ab094a0ce4008805f072e016c1a2834305d204341e18347068a01143bf4035801e0c5c213839500fa051c0f781ea805f153c2b5855100d20152007c049078a003a015c435007500a612b856a801b1f14371800d0f95003e02483c3006e002c0074027861a01143e840158f8e00343e7400f8a960054007400d855e0032011c35b0591003e2b5855100aa153c2a8800f0776014a007c0150ad615a40048683001e086c2a94021869201b200ac56b002a15a200ec3db050a019a00dc34305160f6c32282a5007a0c52008c02f002100561f285268023002c2af834700161562007c1c3049d003603883c500d5000625a828b02be054c00085d0800f0d1401b83170692001c0238347001a0d0c1968101003a010c0078427002201cc167810b038a0d04043826900ad00461a28003001e109c003800d0202) (ReplayFast.packedGroup 3 0xf0c186804507460634285806d0062020422c808301a60144310871080130d1c000834900da0c5c19683a3068a0d0c31d83c3008a0c34007800580061fd438e40038e821a0421d86e308b2031c04183fa80030f0c1a4800300020d94002828b068e0d1418b83a5030e06140e28331029a016400483e302f20032000c00505160f6c1a38349000600941a28281007e06140e2803500b200040bc801b00120f8c006c01500b900161a3834500220d0c022830d000a024c0508003001e004c34083a5030e174400684e90661004e0c2800280230ea40014005800600141038347068a0d0c18680450c4500160ac80038786)) (q (ReplayFast.packedGroup 2 0xf0c022830d001e0c5c1968349074601b400180730009000e1a38001069201b418b832d074e0e8c1488345068618ec1e18045061a003c004800705e6005c040850b00060edc018400980020c5c19683a7068e0d141a1863b078601141868009031a142c1db834500020d241a3800f00120c5c19683430c76) (ReplayFast.packedGroup 0 0xc000800b078a156a001c00b0aba00061a38053068e0d1400083430c76)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14814 : (runProg 6 (evenMask 217) (s14814,get4 s14814 0) p14814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h3 h5 h23 h28 h30 h46 h54 h58 h61 h64 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u5 Z302 5) 7)
  have u15 := (R u7 (R u5 Z308 5) 7)
  have u39 := (R u7 (R u5 Z310 5) 7)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s14814 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1370,(R u116 Z2905 116),Z5964⟩,⟨(R u65 Z424 65),Z1740,Z3594,(R Z6552 u28 28)⟩,⟨(R (R Z703 u94 94) u110 110),Z2042,(R Z4650 u50 50),Z6882⟩,⟨(R u84 Z1008 84),(R (R Z2479 u44 44) u64 64),(R Z5509 u93 93),Z7435⟩⟩,⟨⟨(R u65 Z67 65),Z1432,(R u121 Z2963 121),(R Z6076 u6 6)⟩,⟨Z485,(R u107 Z1793 107),Z3806,(R Z6726 u6 6)⟩,⟨(R (R Z779 u8 8) u15 15),(R u121 (R u107 Z2123 107) 121),(R (R Z4825 u93 93) u127 127),(R Z7004 u6 6)⟩,⟨Z1112,(R u116 Z2587 116),(R Z5669 u42 42),(R Z7588 u28 28)⟩⟩,⟨⟨Z292,(R (R Z1601 u93 93) u127 127),(R (R Z3235 u61 61) u64 64),(R (R Z6248 u13 13) u21 21)⟩,⟨Z547,Z1902,Z3884,(R Z6783 u28 28)⟩,⟨Z810,(R u107 Z2241 107),(R Z4989 u60 60),(R Z7132 u28 28)⟩,⟨Z1182,(R u116 (R u84 Z2702 84) 116),(R (R Z5741 u50 50) u60 60),(R Z7740 u28 28)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1654 u94 94),Z3413,Z6332⟩,⟨Z593,Z1969,Z4342,(R (R Z6842 u28 28) u37 37)⟩,⟨Z907,(R Z2342 u110 110),(R (R (R Z5404 u26 26) u50 50) u117 117),(R Z7250 u28 28)⟩,⟨(R u121 Z1265 121),(R Z2821 u117 117),(R Z5851 u127 127),Z7790⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1389,Z2920,(R Z5992 u28 28)⟩,⟨(R (R (R Z461 u2 2) u9 9) u26 26),Z1753,Z3620,(R u58 Z6597 58)⟩,⟨(R u71 Z739 71),Z2070,(R (R u5 Z4695 5) u117 117),(R (R Z6923 u6 6) u13 13)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u108 Z2487 108),(R (R Z5566 u50 50) u93 93),(R Z7448 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1437 84),(R u121 Z3059 121),(R u58 Z6141 58)⟩,⟨Z490,Z1814,Z3829,Z6741⟩,⟨Z794,(R u108 Z2166 108),(R Z4839 u42 42),(R (R Z7016 u6 6) u37 37)⟩,⟨(R Z1123 u94 94),(R u116 Z2602 116),(R (R Z5694 u50 50) u117 117),(R (R Z7643 u21 21) u28 28)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1605 u93 93) u127 127),(R u126 Z3306 126),(R Z6264 u13 13)⟩,⟨Z573,(R (R Z1921 u69 69) u117 117),(R u5 Z3931 5),Z6788⟩,⟨(R u65 Z849 65),(R u108 (R u107 Z2272 107) 108),(R (R Z5056 u60 60) u127 127),Z7149⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R u116 (R u84 Z2710 84) 116),(R (R Z5776 u42 42) u50 50),(R (R Z7748 u28 28) u37 37)⟩⟩,⟨⟨(R u71 Z363 71),(R u65 Z1689 65),Z3427,(R Z6452 u21 21)⟩,⟨(R Z647 u69 69),(R Z1975 u110 110),(R Z4462 u60 60),Z6849⟩,⟨Z917,Z2404,(R (R Z5415 u26 26) u60 60),Z7267⟩,⟨(R u121 Z1277 121),Z2836,(R (R Z5860 u50 50) u60 60),Z7824⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1393,(R u121 Z2954 121),(R Z6008 u37 37)⟩,⟨Z472,Z1758,Z3738,(R u58 Z6633 58)⟩,⟨(R u71 Z746 71),Z2079,(R Z4745 u50 50),(R (R Z6927 u6 6) u13 13)⟩,⟨(R (R Z1070 u69 69) u93 93),Z2500,(R Z5597 u127 127),Z7461⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R (R Z1472 u13 13) u21 21) u25 25) u30 30) u61 61),(R u126 (R u121 Z3156 121) 126),(R Z6188 u21 21)⟩,⟨(R (R (R (R Z519 u3 3) u9 9) u15 15) u43 43),Z1825,Z3854,Z6757⟩,⟨Z800,(R u108 (R u107 Z2217 107) 108),(R (R Z4866 u42 42) u60 60),Z7048⟩,⟨(R Z1128 u94 94),(R u116 Z2645 116),(R Z5698 u117 117),(R Z7659 u21 21)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3326,(R Z6292 u13 13)⟩,⟨(R u108 Z581 108),Z1951,Z4022,Z6815⟩,⟨(R u84 Z892 84),(R u108 (R u107 Z2276 107) 108),(R (R (R Z5338 u26 26) u60 60) u93 93),Z7166⟩,⟨(R u84 Z1219 84),(R (R (R (R Z2740 u37 37) u49 49) u54 54) u61 61),(R (R Z5826 u50 50) u60 60),(R (R Z7754 u28 28) u37 37)⟩⟩,⟨⟨(R u71 Z367 71),(R u65 Z1698 65),Z3489,(R Z6468 u21 21)⟩,⟨Z652,(R u71 Z2012 71),(R Z4506 u60 60),(R Z6857 u37 37)⟩,⟨(R u84 Z952 84),(R u107 Z2434 107),(R (R Z5429 u60 60) u93 93),Z7284⟩,⟨Z1328,(R (R Z2875 u117 117) u127 127),(R (R Z5868 u60 60) u127 127),Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1424,(R u121 Z2959 121),(R Z6036 u6 6)⟩,⟨Z479,Z1762,Z3761,(R (R Z6715 u6 6) u13 13)⟩,⟨Z770,(R u121 Z2115 121),(R Z4799 u93 93),(R (R Z6994 u6 6) u28 28)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u121 Z2542 121),(R (R Z5642 u50 50) u127 127),Z7471⟩⟩,⟨⟨Z189,Z1560,(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),Z6208⟩,⟨(R u107 Z535 107),(R u108 Z1859 108),Z3875,(R (R Z6769 u13 13) u28 28)⟩,⟨Z806,(R u108 (R u107 Z2222 107) 108),(R (R Z4892 u50 50) u60 60),Z7077⟩,⟨(R u71 Z1169 71),(R u116 Z2694 116),(R (R Z5704 u117 117) u127 127),(R Z7692 u28 28)⟩⟩,⟨⟨(R u71 Z328 71),Z1640,Z3352,(R u58 Z6317 58)⟩,⟨(R u108 Z587 108),Z1960,(R Z4042 u60 60),Z6832⟩,⟨(R u84 Z903 84),(R u108 Z2294 108),(R (R Z5374 u26 26) u42 42),Z7197⟩,⟨(R u84 Z1225 84),(R u126 Z2813 126),(R (R Z5842 u50 50) u127 127),Z7775⟩⟩,⟨⟨(R u65 Z415 65),(R u65 Z1704 65),Z3545,Z6532⟩,⟨Z689,(R u71 Z2022 71),(R (R Z4566 u42 42) u50 50),Z6866⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2454,(R Z5453 u127 127),(R Z7370 u13 13)⟩,⟨(R (R Z1340 u94 94) u122 122),Z2888,(R u58 Z5874 58),(R (R Z1340 u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1373,(R u116 Z2909 116),(R Z5968 u13 13)⟩,⟨(R u65 Z427 65),Z1743,Z3613,(R u58 (R Z6565 u28 28) 58)⟩,⟨(R (R Z704 u94 94) u110 110),Z2044,Z4654,(R Z6894 u6 6)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5515 u50 50) u93 93),(R Z7444 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),Z1433,(R (R u121 Z2964 121) u122 122),(R u58 (R Z6081 u6 6) 58)⟩,⟨Z486,Z1794,Z3823,(R Z6732 u13 13)⟩,⟨(R (R Z780 u8 8) u15 15),(R u121 (R u107 Z2125 107) 121),(R Z4832 u50 50),(R Z7009 u6 6)⟩,⟨Z1114,(R u116 Z2589 116),(R Z5681 u50 50),(R Z7589 u28 28)⟩⟩,⟨⟨Z293,(R (R Z1602 u93 93) u127 127),(R u126 Z3303 126),(R Z6252 u13 13)⟩,⟨Z548,Z1908,Z3886,Z6785⟩,⟨(R u65 Z843 65),(R u108 (R u107 Z2269 107) 108),(R Z5036 u50 50),Z7140⟩,⟨Z1197,(R u116 (R u84 Z2705 84) 116),(R Z5750 u60 60),(R Z7741 u28 28)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1655 u94 94),Z3422,(R Z6404 u21 21)⟩,⟨Z629,(R Z1971 u110 110),Z4350,(R Z6843 u28 28)⟩,⟨Z908,(R Z2344 u110 110),(R (R (R Z5406 u26 26) u50 50) u60 60),(R Z7252 u28 28)⟩,⟨(R u121 Z1270 121),Z2826,(R (R Z5852 u60 60) u127 127),Z7798⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1390,(R u116 Z2921 116),Z5996⟩,⟨(R (R (R Z462 u2 2) u9 9) u42 42),Z1755,Z3649,(R u58 Z6609 58)⟩,⟨(R u71 Z740 71),Z2071,(R (R u5 Z4707 5) u127 127),(R (R Z6924 u6 6) u13 13)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u108 Z2497 108),(R (R (R Z5575 u50 50) u60 60) u93 93),(R Z7452 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u84 Z1438 84),(R u121 (R u107 Z3060 107) 121),Z6144⟩,⟨Z492,Z1818,Z3830,Z6743⟩,⟨Z796,(R u108 Z2177 108),Z4852,(R Z7017 u6 6)⟩,⟨(R Z1124 u94 94),(R Z2611 u122 122),(R Z5695 u50 50),(R (R Z7645 u21 21) u28 28)⟩⟩,⟨⟨(R Z297 u69 69),Z1606,(R Z3315 u127 127),(R Z6268 u13 13)⟩,⟨(R u108 Z576 108),(R (R Z1922 u69 69) u117 117),(R u5 Z3947 5),(R Z6808 u28 28)⟩,⟨(R u65 Z854 65),(R u108 (R u107 Z2273 107) 108),(R (R Z5206 u26 26) u60 60),Z7153⟩,⟨(R u84 Z1209 84),(R u116 (R u84 Z2711 84) 116),(R (R (R Z5777 u42 42) u50 50) u60 60),(R Z7749 u28 28)⟩⟩,⟨⟨(R u71 Z364 71),(R u65 Z1692 65),Z3428,(R (R Z6456 u21 21) u28 28)⟩,⟨(R (R Z649 u69 69) u93 93),(R Z1976 u110 110),(R (R u5 Z4467 5) u127 127),Z6851⟩,⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z5417 u26 26) u60 60) u127 127),Z7269⟩,⟨(R Z1282 u93 93),(R (R Z2872 u117 117) u127 127),(R (R (R Z5862 u50 50) u60 60) u127 127),(R Z1282 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1421,(R u121 Z2955 121),(R u58 Z6009 58)⟩,⟨Z473,Z1759,Z3756,Z6636⟩,⟨(R u71 Z748 71),Z2081,(R Z4749 u60 60),(R Z6964 u6 6)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2504 u110 110),(R Z5632 u50 50),Z7463⟩⟩,⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z1553,(R u126 Z3195 126),Z6192⟩,⟨(R u107 Z523 107),Z1831,Z3861,Z6759⟩,⟨Z803,(R u108 (R u107 Z2219 107) 108),(R Z4883 u50 50),Z7050⟩,⟨(R u71 Z1158 71),(R u116 Z2649 116),Z5699,(R Z7660 u21 21)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3335,(R Z6304 u21 21)⟩,⟨(R u108 Z582 108),Z1953,(R Z4026 u50 50),(R Z6821 u21 21)⟩,⟨(R u84 Z894 84),(R u108 (R u107 Z2277 107) 108),(R (R Z5350 u26 26) u60 60),(R Z7181 u13 13)⟩,⟨(R u84 Z1220 84),(R (R (R (R Z2741 u21 21) u49 49) u54 54) u61 61),(R Z5838 u50 50),(R Z7760 u28 28)⟩⟩,⟨⟨(R u71 Z368 71),(R u65 Z1700 65),Z3498,(R (R Z6472 u21 21) u37 37)⟩,⟨Z679,(R u71 Z2016 71),Z4526,Z6860⟩,⟨Z969,(R u107 Z2438 107),Z5431,(R (R (R Z7337 u13 13) u21 21) u37 37)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z2876 u127 127),(R (R Z5869 u60 60) u117 117),(R (R Z1336 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u84 Z1425 84),(R u121 Z2960 121),(R u58 (R Z6041 u6 6) 58)⟩,⟨Z480,Z1764,Z3762,(R (R Z6721 u6 6) u28 28)⟩,⟨Z771,(R u121 Z2117 121),Z4800,(R (R (R Z6995 u6 6) u28 28) u37 37)⟩,⟨Z1076,(R u121 Z2547 121),(R (R Z5652 u60 60) u127 127),Z7480⟩⟩,⟨⟨Z287,Z1566,Z3231,(R Z6212 u37 37)⟩,⟨(R u107 Z538 107),(R u116 (R u108 Z1864 108) 116),Z3880,(R Z6771 u13 13)⟩,⟨Z807,(R u108 (R u107 Z2223 107) 108),(R Z4902 u127 127),Z7102⟩,⟨(R u71 Z1171 71),(R u116 (R u84 Z2696 84) 116),(R Z5705 u60 60),(R Z7733 u28 28)⟩⟩,⟨⟨(R u71 Z329 71),Z1642,Z3353,(R u58 Z6321 58)⟩,⟨(R u108 Z588 108),Z1962,(R Z4046 u127 127),(R Z6839 u28 28)⟩,⟨(R u84 Z904 84),Z2295,(R (R (R Z5376 u26 26) u42 42) u50 50),Z7208⟩,⟨(R u84 Z1226 84),(R u126 Z2815 126),Z5844,Z7777⟩⟩,⟨⟨(R u65 Z418 65),Z1706,Z3547,(R Z6536 u28 28)⟩,⟨(R Z699 u94 94),(R u71 Z2023 71),(R Z4570 u42 42),(R Z6871 u37 37)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2463,(R Z5466 u42 42),(R (R Z7377 u13 13) u37 37)⟩,⟨Z1341,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5956 u6 6),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1384,(R u116 Z2910 116),(R Z5984 u21 21)⟩,⟨(R u65 Z430 65),Z1744,Z3618,(R Z6580 u37 37)⟩,⟨(R u71 Z733 71),Z2047,Z4662,(R Z6909 u6 6)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u108 Z2485 108),(R (R Z5519 u60 60) u93 93),(R Z7445 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1434 84),(R u121 (R u107 Z3047 107) 121),(R Z6100 u6 6)⟩,⟨Z487,(R u107 Z1802 107),Z3826,(R Z6738 u28 28)⟩,⟨Z787,(R u121 Z2126 121),(R Z4836 u60 60),(R Z7011 u6 6)⟩,⟨Z1115,(R u116 Z2590 116),(R Z5687 u50 50),(R Z7590 u28 28)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z1603 u93 93) u127 127),(R u126 Z3304 126),(R (R Z6256 u13 13) u28 28)⟩,⟨Z551,(R Z1919 u69 69),(R u5 Z3895 5),Z6786⟩,⟨(R u65 Z845 65),(R u108 (R u107 Z2270 107) 108),(R Z5040 u60 60),Z7145⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R u116 (R u84 Z2707 84) 116),(R (R Z5768 u42 42) u50 50),(R Z7743 u28 28)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1656 u94 94),Z3424,Z6424⟩,⟨Z632,(R Z1972 u110 110),Z4358,(R Z6847 u28 28)⟩,⟨Z909,(R Z2346 u110 110),(R (R Z5410 u26 26) u60 60),(R Z7256 u28 28)⟩,⟨(R u121 Z1271 121),Z2827,(R (R Z5855 u50 50) u60 60),Z7800⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1391,Z2924,(R u58 Z6001 58)⟩,⟨(R (R (R (R Z464 u2 2) u9 9) u26 26) u42 42),Z1756,Z3651,Z6612⟩,⟨(R u71 Z742 71),Z2077,(R Z4722 u60 60),(R (R Z6925 u6 6) u13 13)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u108 Z2498 108),(R (R (R Z5576 u50 50) u93 93) u127 127),Z7456⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1443,(R u116 (R u108 Z3114 108) 116),(R Z6148 u37 37)⟩,⟨(R (R (R Z514 u3 3) u9 9) u15 15),Z1819,Z3831,(R Z6748 u13 13)⟩,⟨Z798,(R (R Z2187 u110 110) u122 122),Z4856,(R Z7043 u28 28)⟩,⟨(R Z1126 u94 94),Z2632,(R (R Z5696 u50 50) u60 60),(R (R Z7651 u21 21) u28 28)⟩⟩,⟨⟨(R Z298 u69 69),Z1614,Z3318,(R (R Z6272 u13 13) u37 37)⟩,⟨Z577,(R (R Z1923 u69 69) u117 117),(R (R u5 Z3967 5) u60 60),Z6810⟩,⟨(R u65 Z856 65),(R u108 (R u107 Z2274 107) 108),(R (R Z5301 u50 50) u60 60),Z7155⟩,⟨(R u84 Z1213 84),(R u116 (R u84 Z2712 84) 116),(R (R (R Z5778 u42 42) u50 50) u127 127),(R Z7751 u28 28)⟩⟩,⟨⟨(R u71 Z365 71),(R u65 Z1694 65),Z3430,(R u58 (R Z6457 u21 21) 58)⟩,⟨(R (R Z650 u69 69) u93 93),(R u71 Z2007 71),(R Z4474 u42 42),Z6853⟩,⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R u107 Z2428 107),(R Z5419 u93 93),Z7273⟩,⟨Z1317,(R (R Z2873 u117 117) u127 127),(R (R Z5864 u60 60) u117 117),Z1317⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z1422 84),(R u121 Z2957 121),Z6012⟩,⟨Z476,Z1760,Z3757,(R Z6656 u37 37)⟩,⟨(R u71 Z751 71),Z2082,(R (R Z4793 u26 26) u50 50),(R (R (R Z6972 u6 6) u21 21) u28 28)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u121 Z2535 121),(R Z5636 u60 60),Z7465⟩⟩,⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z1554,(R u126 Z3197 126),Z6200⟩,⟨(R u107 Z526 107),(R (R Z1843 u44 44) u52 52),Z3866,Z6761⟩,⟨Z804,(R u108 (R u107 Z2220 107) 108),Z4886,(R Z7072 u28 28)⟩,⟨(R u71 Z1163 71),Z2665,(R Z5701 u127 127),(R Z7689 u28 28)⟩⟩,⟨⟨(R u71 Z322 71),Z1637,Z3337,(R u58 Z6313 58)⟩,⟨Z583,Z1954,Z4030,(R Z6822 u21 21)⟩,⟨Z899,(R u108 (R u107 Z2278 107) 108),(R (R Z5357 u26 26) u50 50),(R Z7192 u28 28)⟩,⟨(R u84 Z1221 84),(R u126 Z2809 126),(R (R Z5839 u50 50) u117 117),Z7769⟩⟩,⟨⟨(R u71 Z369 71),(R u65 Z1701 65),Z3503,(R Z6492 u21 21)⟩,⟨Z680,(R u71 Z2018 71),Z4542,Z6862⟩,⟨(R u84 Z997 84),(R u107 Z2440 107),(R Z5437 u50 50),(R (R Z7353 u13 13) u28 28)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z2877 u117 117) u127 127),(R (R (R Z5871 u60 60) u117 117) u127 127),(R (R Z1337 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u84 Z1428 84),(R u121 Z2961 121),(R Z6044 u6 6)⟩,⟨Z483,Z1765,Z3763,(R Z6723 u6 6)⟩,⟨Z774,(R u121 Z2119 121),(R Z4812 u127 127),(R (R Z6996 u6 6) u28 28)⟩,⟨Z1105,(R u121 Z2548 121),(R Z5661 u60 60),(R Z7524 u28 28)⟩⟩,⟨⟨Z288,Z1584,(R (R (R Z3232 u59 59) u61 61) u64 64),Z6216⟩,⟨Z540,Z1898,Z3881,(R Z6772 u13 13)⟩,⟨Z808,(R u108 (R u107 Z2224 107) 108),(R (R Z4903 u60 60) u127 127),(R Z7129 u28 28)⟩,⟨(R u71 Z1172 71),(R u116 (R u84 Z2699 84) 116),(R Z5706 u127 127),(R Z7734 u28 28)⟩⟩,⟨⟨(R u71 Z330 71),Z1651,Z3357,Z6324⟩,⟨(R u108 Z590 108),Z1963,(R (R Z4306 u26 26) u60 60),(R Z6840 u28 28)⟩,⟨(R u84 Z905 84),(R (R (R (R Z2316 u37 37) u41 41) u46 46) u61 61),(R (R (R Z5380 u26 26) u42 42) u60 60),(R Z7248 u28 28)⟩,⟨Z1228,(R u126 Z2816 126),(R Z5846 u127 127),Z7781⟩⟩,⟨⟨(R u65 Z421 65),Z1712,Z3550,(R (R Z6548 u28 28) u37 37)⟩,⟨(R (R Z701 u94 94) u110 110),Z2030,(R Z4578 u42 42),(R Z6873 u37 37)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5498 u50 50) u127 127),(R Z7378 u13 13)⟩,⟨Z1358,(R (R (R Z2900 u52 52) u54 54) u64 64),(R u58 Z5957 58),Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1388,(R u116 Z2916 116),(R u58 (R Z5989 u28 28) 58)⟩,⟨Z440,Z1746,Z3619,(R u58 Z6581 58)⟩,⟨(R u71 Z736 71),Z2058,(R Z4666 u60 60),(R Z6910 u6 6)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u108 Z2486 108),(R (R Z5531 u93 93) u127 127),(R Z7446 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1435 84),(R u121 (R u107 Z3058 107) 121),Z6112⟩,⟨Z488,(R u107 Z1805 107),Z3828,Z6740⟩,⟨Z788,(R u108 Z2164 108),(R Z4837 u127 127),(R Z7013 u6 6)⟩,⟨Z1121,(R u116 Z2598 116),(R Z5691 u60 60),Z7613⟩⟩,⟨⟨(R Z295 u69 69),(R Z1604 u127 127),(R u126 Z3305 126),(R Z6260 u13 13)⟩,⟨Z557,(R (R Z1920 u69 69) u117 117),(R u5 Z3915 5),(R Z6787 u37 37)⟩,⟨(R u65 Z847 65),(R u108 (R u107 Z2271 107) 108),(R (R Z5045 u50 50) u60 60),Z7147⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R u116 (R u84 Z2708 84) 116),(R (R Z5774 u42 42) u50 50),(R Z7747 u28 28)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1658 u94 94),Z3425,(R Z6428 u37 37)⟩,⟨(R (R Z646 u69 69) u93 93),(R Z1974 u110 110),(R (R u5 Z4371 5) u93 93),Z6848⟩,⟨Z910,Z2401,(R (R (R Z5413 u26 26) u60 60) u117 117),Z7265⟩,⟨(R u121 Z1276 121),Z2830,(R (R (R Z5858 u50 50) u60 60) u117 117),Z7809⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1392,Z2928,Z6004⟩,⟨Z469,Z1757,Z3654,(R Z6632 u37 37)⟩,⟨(R u71 Z745 71),Z2078,(R (R u5 Z4727 5) u127 127),(R (R (R Z6926 u6 6) u13 13) u37 37)⟩,⟨(R u84 Z1017 84),(R u108 Z2499 108),(R (R (R Z5586 u60 60) u93 93) u127 127),Z7460⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z1469 u21 21) u25 25) u30 30) u61 61),(R u116 (R u108 Z3117 108) 116),Z6176⟩,⟨(R (R (R (R Z515 u3 3) u9 9) u15 15) u43 43),Z1822,Z3832,(R Z6754 u28 28)⟩,⟨Z799,(R u108 (R u107 Z2216 107) 108),(R (R Z4862 u42 42) u50 50),Z7046⟩,⟨(R Z1127 u94 94),(R u116 Z2642 116),(R (R Z5697 u50 50) u127 127),(R Z7655 u21 21)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3322,(R Z6284 u13 13)⟩,⟨(R u108 Z579 108),Z1924,(R Z4010 u42 42),(R Z6812 u37 37)⟩,⟨(R (R (R (R (R Z888 u2 2) u17 17) u20 20) u26 26) u50 50),(R u108 (R u107 Z2275 107) 108),(R (R Z5325 u26 26) u60 60),Z7164⟩,⟨Z1217,(R u116 Z2713 116),(R (R Z5786 u42 42) u60 60),(R Z7753 u28 28)⟩⟩,⟨⟨(R u71 Z366 71),(R u65 Z1695 65),Z3471,(R Z6460 u21 21)⟩,⟨(R (R Z651 u69 69) u93 93),(R u71 Z2010 71),(R Z4490 u50 50),Z6855⟩,⟨(R u84 Z950 84),(R u107 Z2432 107),(R (R Z5425 u50 50) u93 93),Z7275⟩,⟨Z1322,(R Z2874 u117 117),(R Z5866 u60 60),Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1423,(R u121 Z2958 121),Z6020⟩,⟨Z478,Z1761,Z3758,(R Z6713 u6 6)⟩,⟨Z758,(R u121 (R u107 Z2112 107) 121),(R (R Z4797 u26 26) u60 60),(R (R Z6992 u6 6) u28 28)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u121 Z2541 121),(R (R Z5641 u50 50) u60 60),Z7469⟩⟩,⟨⟨(R u84 Z179 84),Z1557,(R u126 Z3201 126),Z6204⟩,⟨(R u107 Z529 107),(R u116 (R u108 Z1858 108) 116),Z3868,(R Z6764 u13 13)⟩,⟨Z805,(R u108 (R u107 Z2221 107) 108),(R Z4887 u60 60),Z7075⟩,⟨(R u71 Z1167 71),(R u116 Z2693 116),(R Z5702 u117 117),(R Z7690 u28 28)⟩⟩,⟨⟨(R u71 Z327 71),Z1638,Z3351,Z6316⟩,⟨(R u108 Z585 108),Z1957,Z4038,(R Z6829 u28 28)⟩,⟨(R u84 Z901 84),(R u108 Z2281 108),(R (R Z5361 u26 26) u60 60),Z7195⟩,⟨Z1223,(R u126 Z2812 126),(R (R Z5841 u50 50) u60 60),Z7771⟩⟩,⟨⟨(R u71 Z370 71),(R u65 Z1703 65),Z3505,Z6500⟩,⟨Z683,(R u71 Z2019 71),(R Z4562 u42 42),Z6864⟩,⟨(R u84 Z999 84),(R Z2451 u127 127),(R Z5441 u60 60),(R (R Z7355 u13 13) u28 28)⟩,⟨(R (R Z1339 u94 94) u122 122),Z2878,(R (R Z5872 u60 60) u127 127),(R (R Z1339 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u84 Z1431 84),(R u121 Z2962 121),(R Z6072 u6 6)⟩,⟨Z484,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3803,(R Z6724 u6 6)⟩,⟨Z777,(R u121 (R u107 Z2121 107) 121),(R Z4813 u93 93),(R (R Z7003 u6 6) u37 37)⟩,⟨Z1108,(R Z2556 u117 117),(R (R Z5666 u42 42) u50 50),(R Z7526 u28 28)⟩⟩,⟨⟨Z290,Z1585,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z6244 u13 13)⟩,⟨Z546,Z1899,Z3882,(R Z6776 u13 13)⟩,⟨Z809,(R u108 (R u107 Z2225 107) 108),(R Z4985 u50 50),(R Z7130 u28 28)⟩,⟨(R u71 Z1175 71),(R u116 (R u84 Z2701 84) 116),(R Z5736 u60 60),(R Z7736 u28 28)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1653 u94 94),Z3412,(R Z6328 u37 37)⟩,⟨(R u108 Z591 108),Z1966,(R u5 Z4319 5),(R Z6841 u28 28)⟩,⟨(R u84 Z906 84),Z2336,(R (R Z5395 u26 26) u60 60),(R Z7249 u28 28)⟩,⟨Z1232,(R u126 Z2818 126),(R Z5850 u60 60),(R Z7782 u37 37)⟩⟩,⟨⟨(R u65 Z422 65),Z1739,Z3591,(R u58 (R Z6549 u28 28) 58)⟩,⟨(R (R Z702 u94 94) u110 110),Z2041,(R (R Z4582 u42 42) u60 60),Z6875⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5508 u60 60) u127 127),(R (R Z7383 u13 13) u37 37)⟩,⟨Z1368,(R (R (R Z2904 u52 52) u54 54) u64 64),Z5960,Z1368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14814 ok14814)
