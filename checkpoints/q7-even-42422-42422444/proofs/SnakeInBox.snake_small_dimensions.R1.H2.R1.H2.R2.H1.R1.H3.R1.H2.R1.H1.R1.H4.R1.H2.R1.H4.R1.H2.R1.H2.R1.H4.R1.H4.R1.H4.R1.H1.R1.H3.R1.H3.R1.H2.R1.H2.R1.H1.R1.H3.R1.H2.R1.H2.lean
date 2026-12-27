import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s28985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644137080) (lf 57349) (lf 57349)) (node (lf 10920724715757726105608) (lf 8855491097756464660534) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12396716473472877395984) (lf 1130507972423172152) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 3195139)) (node (node (lf 42334217805837) (lf 1116987273641295912) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 15704342600) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 7010429357724455305228) (lf 136904298930389) (lf 136904298930389)) (lf 3391797)) (node (node (lf 14295408773) (lf 98967589650476) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 1117021358502264922) (lf 34638576050203) (lf 34638576050203)) (node (lf 195719848296484) (lf 747682203089240090) (lf 195719848296484) (lf 195719848296484)) (lf 3539301)) (node (node (lf 120956816359564) (lf 8412634130898297126964) (lf 120956816359564) (lf 120956816359564)) (node (lf 15436792014) (lf 1130514567077117972) (lf 15436792014) (lf 15436792014)) (node (lf 1076488969238724782) (lf 7453340383171314171946) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1026919677798285323))) (node (node (node (lf 1204363) (lf 9150395794262824747036) (lf 1204363) (lf 1204363)) (node (lf 129205167022243) (lf 7896161328929044070458) (lf 129205167022243) (lf 129205167022243)) (node (lf 1531272257522516036) (lf 1130534362850115672) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195149)) (node (node (lf 1187979) (lf 102259413696552) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869908) (lf 9150639015030982262860) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1008927826794610844) (lf 972854491231813644) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211583)) (node (node (lf 118209782145171) (lf 1116987273641525292) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325111) (lf 131956697071716) (lf 12819325111) (lf 12819325111)) (node (lf 16040911015) (lf 7231952423892539605018) (lf 16040911015) (lf 16040911015)) (lf 3506547)) (node (node (lf 2886000675) (lf 8412724202890844700724) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 1130493676758532122) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2007219) (lf 963872580610506763))) (node (node (node (lf 9463472261) (lf 1008892084880998428) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 9150639005135377612858) (lf 11611185293) (lf 11611185293)) (node (lf 52232775720983) (lf 693629111553441800) (lf 52232775720983) (lf 52232775720983)) (lf 3227927)) (node (node (lf 139273) (lf 1008918473160097832) (lf 139273) (lf 139273)) (node (lf 93696104730989123407855638) (lf 8855446078252865290324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338137) (lf 6051225691885624573972) (lf 6510338137) (lf 6510338137)) (lf 3211601)) (node (node (lf 118759605059720) (lf 9150548925446248644652) (lf 118759605059720) (lf 118759605059720)) (node (lf 1728707) (lf 1130496974085505032) (lf 1728707) (lf 1728707)) (node (lf 131407411765419) (lf 972881979022753824) (lf 131407411765419) (lf 131407411765419)) (lf 837755301926486044)) (node (node (lf 55528894341157) (lf 1008906378532159542) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495237412451287052) (lf 138003608223776) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8121147495) (lf 1053954470104891403))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548650524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 1008923970718318664) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 7010528434717234380808) (lf 66526426882133) (lf 66526426882133)) (lf 3227943)) (node (node (lf 12013756563) (lf 737320) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 8634085150467459645526) (lf 66524279136297) (lf 66524279136297)) (node (lf 6778806339) (lf 7231952420594004721684) (lf 6778806339) (lf 6778806339)) (lf 3227993)) (node (node (lf 837755303000948874) (lf 7896026217641687826484) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125908377247941) (lf 1130494775330652172) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 8781623046772594769956) (lf 1957999) (lf 1957999)) (lf 136348770959400)) (node (node (lf 30239724216359) (lf 8412679167994082541622) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989323) (lf 1130534359360454692) (lf 6375989323) (lf 6375989323)) (lf 16712130777) (lf 1053965467436007520)))) (node (node (node (node (lf 155655) (lf 963856087935942684) (lf 155655) (lf 155655)) (node (lf 58827831877675) (lf 131953610063926) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1130534360702631992) (lf 6107619411) (lf 6107619411)) (lf 3260675)) (node (node (lf 112710479126669) (lf 963869282075574312) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170915) (lf 8265096220299510841420) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454570708) (lf 7453160222693544607756) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3522869)) (node (node (lf 7822230220957683957892) (lf 100067101294636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276715) (lf 8855464099248444571744) (lf 105015911276715) (lf 105015911276715)) (node (lf 15906676901) (lf 972862187813208090) (lf 15906676901) (lf 15906676901)) (lf 3391851)) (node (node (lf 12819095703) (lf 8265096207105371308084) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 137998775877654) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974509) (lf 7453367412465659838520) (lf 1974509) (lf 1974509)) (lf 12080734260))) (node (node (node (lf 1597587) (lf 8486322014807327686684) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 116560715481146) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311307530437) (lf 630578716770140168) (lf 119311307530437) (lf 119311307530437)) (lf 3326221)) (node (node (lf 1302667) (lf 1053944574500093992) (lf 1302667) (lf 1302667)) (node (lf 99517816152213) (lf 136353133035596) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913153249393756520526) (lf 7231862344203410636812) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3350935)) (node (node (lf 14563860629) (lf 8412634126500250615852) (lf 14563860629) (lf 14563860629)) (node (lf 12819292319) (lf 136354877866086) (lf 12819292319) (lf 12819292319)) (node (lf 16712081637) (lf 765702099425329184) (lf 16712081637) (lf 16712081637)) (lf 3408249)) (node (node (lf 15235063971) (lf 9150611980239078457396) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 1130507970409906202) (lf 129206375243971) (lf 129206375243971)) (lf 2023603) (lf 1053944576715079738))) (node (node (node (lf 10000375941) (lf 8265060165114212745244) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 112156226453576) (lf 1433647) (lf 1433647)) (node (lf 14967054551) (lf 738665108095631368) (lf 14967054551) (lf 14967054551)) (lf 3162395)) (node (node (lf 1187977) (lf 13690830888) (lf 1187977) (lf 1187977)) (node (lf 105015642841239) (lf 9150611997831264501844) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338081) (lf 7010456383720266088468) (lf 6510338081) (lf 6510338081)) (lf 3375445)) (node (node (lf 50031738724379) (lf 11543461932) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 1130511267736879112) (lf 1613893) (lf 1613893)) (node (lf 9224435015574619766954) (lf 8191102056431446442020) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1008892087766876188)) (node (node (lf 99517413499013) (lf 8855355989767643299894) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793800333) (lf 1103475378200330276) (lf 121509793800333) (lf 121509793800333)) (lf 7986798647) (lf 963886874261880843))) (node (node (node (lf 106507) (lf 9150593952646429409308) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 14362001480) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332425) (lf 7453313342881852227592) (lf 53332287332425) (lf 53332287332425)) (lf 3457321)) (node (node (lf 46732801187861) (lf 15033172008) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 125358687682646) (lf 12416639157) (lf 12416639157)) (node (lf 15369789635) (lf 6272586621870053474326) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 18143888236557) (lf 8633895980591412068404) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276964839618) (lf 1103489670241091596) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076833871) (lf 7969759143044550311974) (lf 61030076833871) (lf 61030076833871)) (lf 918828887084204043)) (node (node (lf 88859811120682653817520134) (lf 117659958689846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966972619) (lf 1130507971215212582) (lf 14966972619) (lf 14966972619)) (lf 2056379) (lf 1053967666459263076)))) (node (node (node (node (lf 286739) (lf 1116978477548240924) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 963872580610621498) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 1130525565012131902) (lf 14295916739) (lf 14295916739)) (lf 3449251)) (node (node (lf 112711552966797) (lf 1116991671687872552) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 117661435084876) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 6789095450437302304780) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178809)) (node (node (lf 10256777044238822162438) (lf 8412553061706957799468) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126004372998078618) (lf 126458870415456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1612353544697692198) (lf 8191093043734633545754) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3211631)) (node (node (lf 158331889221648) (lf 116560312827956) (lf 158331889221648) (lf 158331889221648)) (node (lf 50033081294923) (lf 1130496975025029142) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 8781560007372927746104) (lf 811091) (lf 811091)) (lf 954863185889493046))) (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (node (lf 164929764409380) (lf 1008908577555562554) (lf 164929764409380) (lf 164929764409380)) (node (lf 119311307415701) (lf 7231754255613330292744) (lf 119311307415701) (lf 119311307415701)) (lf 3260687)) (node (node (lf 1695903) (lf 116553870278696) (lf 1695903) (lf 1695903)) (node (lf 1098977826827436180) (lf 8855401042256591503444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025162911) (lf 7969741114352389636108) (lf 123710025162911) (lf 123710025162911)) (lf 3260741)) (node (node (lf 12416360585) (lf 7896161321232462676012) (lf 12416360585) (lf 12416360585)) (node (lf 1556664) (lf 136355548954736) (lf 1556664) (lf 1556664)) (node (lf 16644964580) (lf 765703198936973344) (lf 16644964580) (lf 16644964580)) (lf 3187075)) (node (node (lf 12013887651) (lf 128654940913716) (lf 12013887651) (lf 12013887651)) (node (lf 1053955576194228362) (lf 1130534358689366042) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1859795) (lf 116553870278667))) (node (node (node (lf 13221666949) (lf 7896161312436369653788) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 13690830920) (lf 4228243495) (lf 4228243495)) (node (lf 14430134423) (lf 1071931485487104008) (lf 14430134423) (lf 14430134423)) (lf 3490077)) (node (node (lf 1812127763) (lf 1080980466318344232) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 9150639019429028773972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709958095064) (lf 765693303332274196) (lf 123709958095064) (lf 123709958095064)) (lf 3490133)) (node (node (lf 10404369013426366930954) (lf 9150611975841031946284) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 55531042086981) (lf 1130534357481406472) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726093) (lf 7453313358275015016484) (lf 15906726093) (lf 15906726093)) (lf 94560953106443)) (node (node (lf 810742502000967812) (lf 8265096208204882935862) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062962225558880396) (lf 1103486373316771876) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16712130743) (lf 123154631229530))) (node (node (node (lf 1155211) (lf 126454307012636) (lf 1155211) (lf 1155211)) (node (lf 1417361) (lf 1080987063388209224) (lf 1417361) (lf 1417361)) (node (lf 12691792317210438565960) (lf 7969849198544423469064) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260715)) (node (node (lf 12147925139) (lf 15435874344) (lf 12147925139) (lf 12147925139)) (node (lf 16711622839) (lf 131955757547606) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 6272640665065582018582) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 86322065875085) (lf 8855274923874838855732) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172895966150788) (lf 1130534357749841932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192090831) (lf 7453313359374526644262) (lf 132507192090831) (lf 132507192090831)) (lf 1053936877918584843)) (node (node (lf 126455515504802) (lf 12214550582) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040845519) (lf 1130534359494672422) (lf 16040845519) (lf 16040845519)) (lf 2007261) (lf 1117021359777448042)))) (node (node (node (node (lf 1138821) (lf 9150359765465805717532) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 12482838586) (lf 102815948431523) (lf 102815948431523)) (node (lf 963886882651390098) (lf 1130522267282505802) (lf 963886882651390098) (lf 963886882651390098)) (lf 3260681)) (node (node (lf 7527046286980976582794) (lf 1008906378532012072) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638579221) (lf 8855464088253328293964) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101304989) (lf 747674506507845644) (lf 15101304989) (lf 15101304989)) (lf 3440955)) (node (node (lf 14429642899) (lf 918828887084433452) (lf 14429642899) (lf 14429642899)) (node (lf 34638576148527) (lf 131956428636256) (lf 34638576148527) (lf 34638576148527)) (node (lf 1958119) (lf 7453232287984164061210) (lf 1958119) (lf 1958119)) (lf 3359091)) (node (node (lf 158336117121040) (lf 9150548929844295155764) (lf 158336117121040) (lf 158336117121040)) (node (lf 58829979639883) (lf 1130525562327777302) (lf 58829979639883) (lf 58829979639883)) (lf 2023669) (lf 1116992772475125814))) (node (node (node (lf 1409392645) (lf 9150422815860589019164) (lf 1409392645) (lf 1409392645)) (node (lf 11611234469) (lf 123157785346106) (lf 11611234469) (lf 11611234469)) (node (lf 9002984002601856041108) (lf 6124994647185017716744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227925)) (node (node (lf 1140957193) (lf 136347495497768) (lf 1140957193) (lf 1140957193)) (node (lf 34638441930775) (lf 14227816532) (lf 34638441930775) (lf 34638441930775)) (node (lf 123160269275294) (lf 7453313345080875483148) (lf 123160269275294) (lf 123160269275294)) (lf 3195211)) (node (node (lf 101165137297544) (lf 9150539918246993887276) (lf 101165137297544) (lf 101165137297544)) (node (lf 13624713411) (lf 137997836353544) (lf 13624713411) (lf 13624713411)) (node (lf 58830516477995) (lf 1071947978161569824) (lf 58830516477995) (lf 58830516477995)) (lf 85771235426332)) (node (node (lf 29140078370853) (lf 837769592289312822) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167996997) (lf 138000118136864) (lf 5167996997) (lf 5167996997)) (lf 2040053) (lf 963882476215304203))) (node (node (node (lf 319495) (lf 963856088204754972) (lf 319495) (lf 319495)) (node (lf 1433767) (lf 1053958868151468104) (lf 1433767) (lf 1433767)) (node (lf 9076798002144061571222) (lf 6789149491433807593480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244321)) (node (node (lf 14161191059) (lf 1117010363385823272) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 136353669906516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101296856) (lf 6789140490831622602772) (lf 15101296856) (lf 15101296856)) (lf 3424599)) (node (node (lf 102814874558611) (lf 131952938975276) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681115943860034904068) (lf 1130488178260787212) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16175177901) (lf 7453367401470543560740) (lf 16175177901) (lf 16175177901)) (lf 9328869416)) (node (node (lf 8412526040113556504708) (lf 9150539923744552026166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 1130514568150859812) (lf 1695823) (lf 1695823)) (lf 1117028512710705334) (lf 737291))) (node (node (node (lf 1155085) (lf 136349911810076) (lf 1155085) (lf 1155085)) (node (lf 131953073684624) (lf 15301640264) (lf 131953073684624) (lf 131953073684624)) (node (lf 14564384981) (lf 6051198665889813790732) (lf 14564384981) (lf 14564384981)) (lf 3457325)) (node (node (lf 10537312389) (lf 6862999537914772619308) (lf 10537312389) (lf 10537312389)) (node (lf 16711622837) (lf 15033172058) (lf 16711622837) (lf 16711622837)) (node (lf 195719848542276) (lf 7453250300183650320406) (lf 195719848542276) (lf 195719848542276)) (lf 3391845)) (node (node (lf 86321998758028) (lf 1008905279020531764) (lf 86321998758028) (lf 86321998758028)) (node (lf 15503909071) (lf 137998641659924) (lf 15503909071) (lf 15503909071)) (node (lf 1080995317913796814) (lf 7969849215037097885734) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 954862082686615563)) (node (node (lf 22542605918217) (lf 123157516910646) (lf 22542605918217) (lf 22542605918217)) (node (lf 7584096329) (lf 1130514568553513002) (lf 7584096329) (lf 7584096329)) (lf 991329) (lf 16107044875))))) (node (node (node (node (node (lf 155653) (lf 774704900767809564) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 9150639002936354357302) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1130514569493037112) (lf 1728595) (lf 1728595)) (lf 3219847)) (node (node (lf 80999653353768227677749252) (lf 11543085096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691405347) (lf 1117024657037197384) (lf 3691405347) (lf 3691405347)) (node (lf 15101272277) (lf 7969660049559096819724) (lf 15101272277) (lf 15101272277)) (lf 3424565)) (node (node (lf 14295670933) (lf 7822239236948668891180) (lf 14295670933) (lf 14295670933)) (node (lf 1414164371814629418) (lf 15704342618) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789637) (lf 765696601867157530) (lf 15369789637) (lf 15369789637)) (lf 3408231)) (node (node (lf 10671579287) (lf 9150503893848021368884) (lf 10671579287) (lf 10671579287)) (node (lf 126458200178882) (lf 1130525562193559572) (lf 126458200178882) (lf 126458200178882)) (node (lf 1974385) (lf 7453367404769078444074) (lf 1974385) (lf 1974385)) (lf 1026919680415924276))) (node (node (node (lf 1335435) (lf 98966515908636) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 8265096210403906191418) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531272257522515988) (lf 1130534363252768862) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244301)) (node (node (lf 1302673) (lf 954865381221548072) (lf 1302673) (lf 1302673)) (node (lf 11363446580124630417428) (lf 128656551526476) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1826911) (lf 6125057699778824273932) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 963870386419851410) (lf 11543314476) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325103) (lf 136354743648356) (lf 12819325103) (lf 12819325103)) (node (lf 16175128805) (lf 7969849208440028119066) (lf 16175128805) (lf 16175128805)) (lf 3539315)) (node (node (lf 11208532131) (lf 9150593965840568942644) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1130494776270176282) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056439) (lf 102263910252602))) (node (node (node (lf 10000343173) (lf 1116978477548503068) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (node (lf 12618104422856315822162) (lf 6125012661583527231496) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3277079)) (node (node (lf 270353) (lf 1026932871938015272) (lf 270353) (lf 270353)) (node (lf 105015777091751) (lf 9150593983432754987092) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018337) (lf 6125012668180596998164) (lf 53332690018337) (lf 53332690018337)) (lf 3244369)) (node (node (lf 118759605043336) (lf 117659287601196) (lf 118759605043336) (lf 118759605043336)) (node (lf 1859779) (lf 1103483072902791176) (lf 1859779) (lf 1859779)) (node (lf 9224444023324234498250) (lf 6272640672762163413028) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 85766739034123)) (node (node (lf 99517413499043) (lf 1035927976699035702) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713566560397) (lf 138004682096672) (lf 112713566560397) (lf 112713566560397)) (lf 8121147479) (lf 1053954472319729740))) (node (node (node (lf 79791760605864921497911300) (lf 10469720092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452267) (lf 1026938369496236104) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 7969759126551875895304) (lf 53332287348809) (lf 53332287348809)) (lf 3260711)) (node (node (lf 14161240211) (lf 1026943867054456872) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119913) (lf 9150593984532266614870) (lf 66524279119913) (lf 66524279119913)) (node (lf 7181492323) (lf 7969849205141493235732) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 837756402512576650) (lf 8264961099116549947444) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289221) (lf 1130496974353940492) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929895) (lf 6789167522324991524902) (lf 62129856929895) (lf 62129856929895)) (lf 327691)) (node (node (lf 56628540153895) (lf 8486466144289054965814) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 1130496976098770982) (lf 7449731147) (lf 7449731147)) (lf 16711884985) (lf 15033171975)))) (node (node (node (node (lf 548871) (lf 85767947091996) (lf 548871) (lf 548871)) (node (lf 58827831894059) (lf 136351656640566) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586627) (lf 1130511271360757822) (lf 6107586627) (lf 6107586627)) (lf 3285391)) (node (node (lf 95118293049477) (lf 98962086723624) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 9150539935839179931724) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 6051225687487578062860) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 1237015) (lf 7822257251347178405932) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 9150612004428334268512) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369543845) (lf 6272631660065350516762) (lf 15369543845) (lf 15369543845)) (lf 3441003)) (node (node (lf 14966579351) (lf 8412670159695316156468) (lf 14966579351) (lf 14966579351)) (node (lf 5973286921) (lf 1103472078725873686) (lf 5973286921) (lf 5973286921)) (node (lf 974947) (lf 7969876246530466807864) (lf 974947) (lf 974947)) (lf 837769590141796359))) (node (node (node (lf 1597603) (lf 8633895967397272535068) (lf 1597603) (lf 1597603)) (node (lf 8633913991695749628042) (lf 8855401027962940342330) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785989) (lf 6124949611188743929864) (lf 121510330785989) (lf 121510330785989)) (lf 3162383)) (node (node (lf 1433739) (lf 1116994970222805032) (lf 1433739) (lf 1433739)) (node (lf 101716973625493) (lf 8265105231896812109908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1576312652513886286) (lf 6272640659568023879692) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3547567)) (node (node (lf 12416376969) (lf 8633995055385167888428) (lf 12416376969) (lf 12416376969)) (node (lf 105015911309487) (lf 9150666053121420951658) (lf 105015911309487) (lf 105015911309487)) (node (lf 16108011748) (lf 828752495148040224) (lf 16108011748) (lf 16108011748)) (lf 3449251)) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (node (lf 129206509461699) (lf 1130514567479771162) (lf 129206509461699) (lf 129206509461699)) (lf 2056419) (lf 12482723851))) (node (node (node (lf 11074117765) (lf 8633995046589074866204) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 1008918473160097864) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 747672307484590088) (lf 122610110881943) (lf 122610110881943)) (lf 3195163)) (node (node (lf 1204243) (lf 963886874261880872) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 125358553464916) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288929) (lf 7969687075554907602964) (lf 6510288929) (lf 6510288929)) (lf 3391829)) (node (node (lf 50031738707987) (lf 8412724198492798189612) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 1130514566271811592) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444022773874507946) (lf 7010528450110397169700) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1026906483658555403)) (node (node (lf 125906229502117) (lf 9150503894947532996662) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886822541) (lf 1130496975964553252) (lf 130305886822541) (lf 130305886822541)) (lf 7986667575) (lf 1008922874092453972))) (node (node (node (lf 221195) (lf 123155772080156) (lf 221195) (lf 221195)) (node (lf 1433773) (lf 123151745499208) (lf 1433773) (lf 1433773)) (node (lf 66526963769429) (lf 7969822176946659196936) (lf 66526963769429) (lf 66526963769429)) (lf 3162411)) (node (node (lf 10182836931262867980292) (lf 1080989262411497512) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416639157) (lf 126458199326806) (lf 12416639157) (lf 12416639157)) (node (lf 15369789603) (lf 6272631657866327261206) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 15944730714125) (lf 8855256909476329340980) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 1130514566540247052) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503521126143398363182) (lf 8781415882289246978086) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 94564040146951)) (node (node (lf 88859811120685952352403462) (lf 1053942375477100598) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 1130514568285077542) (lf 16040714443) (lf 16040714443)) (lf 2056429) (lf 1117018061242564708)))) (node (node (node (node (lf 548883) (lf 10469310492) (lf 548883) (lf 548883)) (node (lf 90068884532267570048622602) (lf 1008908577555415098) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 1130534361105285182) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 6346382602072256233604) (lf 12080021544) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 13690945612) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 7010456379322219577356) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277113)) (node (node (lf 1252047979033059334) (lf 8633913990591875072044) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1126004372998013082) (lf 9150639026026098540640) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1612353545167495206) (lf 6272640667264605274138) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3285391)) (node (node (lf 1297089471455658000) (lf 8412679166894570913844) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 50032947060803) (lf 1130504671606538262) (lf 50032947060803) (lf 50032947060803)) (node (lf 811059) (lf 8781623057767711047736) (lf 811059) (lf 811059)) (lf 100064886997046))) (node (node (node (lf 1409359877) (lf 837755297430192156) (lf 1409359877) (lf 1409359877)) (node (lf 164929764409356) (lf 1053944574500356154) (lf 164929764409356) (lf 164929764409356)) (node (lf 121510330671253) (lf 7453115184498247565320) (lf 121510330671253) (lf 121510330671253)) (lf 3293455)) (node (node (lf 1695919) (lf 117653516124200) (lf 1695919) (lf 1695919)) (node (lf 1098979476296204436) (lf 9150548947436481200212) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123160269340878) (lf 7231889365801174908940) (lf 123160269340878) (lf 123160269340878)) (lf 3342661)) (node (node (lf 14563844233) (lf 8265096202707324796972) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 1130480481410842632) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 828753594659684384) (lf 1925227) (lf 1925227)) (lf 3219847)) (node (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (node (lf 1053954476615417994) (lf 134701180551200) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1859763) (lf 123151745351691))) (node (node (node (lf 13221798021) (lf 8265096193911231774748) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 963886874261880904) (lf 7449468967) (lf 7449468967)) (node (lf 14967038103) (lf 6789140484234552836104) (lf 14967038103) (lf 14967038103)) (lf 3522845)) (node (node (lf 10134659219) (lf 1117009263874179112) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 128657088397396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095064) (lf 828743699054985236) (lf 123709958095064) (lf 123709958095064)) (lf 3539285)) (node (node (lf 10404369013426299748362) (lf 125355869110316) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 46734412128261) (lf 1130484879725854732) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726061) (lf 7969822192339821985828) (lf 15906726061) (lf 15906726061)) (lf 98965375057960)) (node (node (lf 1026919682631049378) (lf 8412670160794827784246) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1062970472097464460) (lf 1130507971080994852) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577781975) (lf 128649974726667))) (node (node (node (lf 1269899) (lf 9150638988642703196188) (lf 1269899) (lf 1269899)) (node (lf 1974445) (lf 1117015860944044104) (lf 1974445) (lf 1974445)) (node (lf 12691900407449987481672) (lf 7453367386077380771848) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3375405)) (node (node (lf 14295408787) (lf 15704342568) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 136353804124246) (lf 16711622839) (lf 16711622839)) (node (lf 15772442819) (lf 6789149499130388987926) (lf 15772442819) (lf 15772442819)) (lf 3342687)) (node (node (lf 121506572230805) (lf 102266661453876) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276964839556) (lf 1130485979774369812) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132507192090799) (lf 7969822193439333613606) (lf 132507192090799) (lf 132507192090799)) (lf 11543085067)) (node (node (lf 126456052375714) (lf 8412724203990356328502) (lf 126456052375714) (lf 126456052375714)) (node (lf 6510190665) (lf 1130504672948715562) (lf 6510190665) (lf 6510190665)) (lf 1941725) (lf 15704342535)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 7822338323837052616762) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 1130525565817438282) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 7527046286980775231620) (lf 1026920777309929512) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 9150611993433217990732) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832804045) (lf 765688905285763084) (lf 14832804045) (lf 14832804045)) (lf 3473723)) (node (node (lf 12282224791) (lf 954857684640268332) (lf 12282224791) (lf 12282224791)) (node (lf 1432179320012849198) (lf 136354475212896) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 16040911015) (lf 7010528444612839030810) (lf 16040911015) (lf 16040911015)) (lf 3391859)) (node (node (lf 1335331) (lf 117659824472116) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 1130534358420930582) (lf 58829979607107) (lf 58829979607107)) (lf 2056437) (lf 102259413696523))) (node (node (node (lf 2483134469) (lf 102265050841116) (lf 2483134469) (lf 2483134469)) (node (lf 11611234445) (lf 8855464078357723643962) (lf 11611234445) (lf 11611234445)) (node (lf 9003002017000365523092) (lf 6272568599774962565128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277077)) (node (node (lf 2214731789) (lf 589864) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 8412724220483030745172) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008928926440472734) (lf 8781559983183671934988) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457357)) (node (node (lf 118757323341960) (lf 116559775957036) (lf 118757323341960) (lf 118757323341960)) (node (lf 14161584323) (lf 1103472077786349576) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 972870983906312224) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 774704907143184412)) (node (node (lf 24741763391493) (lf 8633913996089433210934) (lf 24741763391493) (lf 24741763391493)) (node (lf 5167996941) (lf 138001057775648) (lf 5167996941) (lf 5167996941)) (lf 2007269) (lf 112156226453515))) (node (node (node (lf 1122313) (lf 8265105201110486532124) (lf 1122313) (lf 1122313)) (node (lf 1564847) (lf 1080980466318344264) (lf 1564847) (lf 1564847)) (node (lf 1777753) (lf 7453232278088559411208) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 10403111059) (lf 14362001448) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1080981565830021206) (lf 1515577) (lf 1515577)) (node (lf 1859683) (lf 7969732111551181389844) (lf 1859683) (lf 1859683)) (lf 3473751)) (node (node (lf 6862900449933387776138) (lf 136350985551916) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289283) (lf 137998104789004) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676941) (lf 7969876235535350530084) (lf 15906676941) (lf 15906676941)) (lf 123154631229480)) (node (node (lf 1026919682631049348) (lf 116560447045686) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 647243) (lf 1103500666968145956) (lf 647243) (lf 647243)) (lf 2039929) (lf 1138778))) (node (node (node (lf 24740152582149) (lf 837764092583575592) (lf 24740152582149) (lf 24740152582149)) (node (lf 1466419) (lf 15435874376) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 6124985642184786214924) (lf 136904298930391) (lf 136904298930391)) (lf 3506477)) (node (node (lf 12147990677) (lf 7896017206044386557996) (lf 12147990677) (lf 12147990677)) (node (lf 2039993) (lf 1117018059967332442) (lf 2039993) (lf 2039993)) (node (lf 195719848542244) (lf 7231952421693516349462) (lf 195719848542244) (lf 195719848542244)) (lf 3424613)) (node (node (lf 120956816408724) (lf 1116991671688036404) (lf 120956816408724) (lf 120956816408724)) (node (lf 14362984642) (lf 1130494775867523092) (lf 14362984642) (lf 14362984642)) (node (lf 1080995317913796782) (lf 7453367402570055188518) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 963869282075574283)) (node (node (lf 31338833174537) (lf 8855464076158700388406) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396644405983100600336) (lf 1130522265135022122) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 925793) (lf 16107266160))))) (node (node (node (node (node (lf 286725) (lf 810733698323644444) (lf 286725) (lf 286725)) (node (lf 32438747504683) (lf 128655075131446) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839167571) (lf 1130522266074546232) (lf 5839167571) (lf 5839167571)) (lf 3227907)) (node (node (lf 81000833945388945089052676) (lf 98960878764072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 16107044936) (lf 12282405043) (lf 12282405043)) (node (lf 16711885013) (lf 5682272791614206427148) (lf 16711885013) (lf 16711885013)) (lf 3473717)) (node (node (lf 117108525670533) (lf 8412535047308448284716) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414164371814629402) (lf 16107044954) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789605) (lf 828746997589868570) (lf 15369789605) (lf 15369789605)) (lf 3457383)) (node (node (lf 12819095707) (lf 112162266251316) (lf 12819095707) (lf 12819095707)) (node (lf 5973286981) (lf 1130534358286712852) (lf 5973286981) (lf 5973286981)) (node (lf 925807) (lf 8191327239711350259754) (lf 925807) (lf 925807)) (lf 1116991672963498036))) (node (node (node (lf 1597579) (lf 7527091322972686172188) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 8855392020763685584954) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531270608053633044) (lf 5534653800828964536328) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260685)) (node (node (lf 1433745) (lf 963872580610506792) (lf 1433745) (lf 1433745)) (node (lf 1387137825643986964) (lf 9150666036628746534988) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 6272631652368769122316) (lf 53332690034775) (lf 53332690034775)) (lf 3277119)) (node (node (lf 10134659209) (lf 7822338316140471222316) (lf 10134659209) (lf 10134659209)) (node (lf 12819325087) (lf 128658296356966) (lf 12819325087) (lf 12819325087)) (node (lf 16711999717) (lf 8781650062872800903194) (lf 16711999717) (lf 16711999717)) (lf 3252619)) (node (node (lf 11476967587) (lf 123157382692916) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 1130496975293464602) (lf 113813212455107) (lf 113813212455107)) (lf 2023651) (lf 1026922976333217803))) (node (node (node (lf 11074084997) (lf 10469572636) (lf 11074084997) (lf 11074084997)) (node (lf 15906218125) (lf 131953878499386) (lf 15906218125) (lf 15906218125)) (node (lf 12618104419557713788950) (lf 6272586614173472079880) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3293463)) (node (node (lf 9731940489) (lf 1080976068271767592) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (node (lf 794719) (lf 6272586620770541846548) (lf 794719) (lf 794719)) (lf 3260753)) (node (node (lf 1269787) (lf 1053936877918961708) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1130504670667014152) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234498218) (lf 6789149506826970382372) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 963856087935844363)) (node (node (lf 125905692565667) (lf 1116992771199664182) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849485) (lf 1103473179177041956) (lf 121509793849485) (lf 121509793849485)) (lf 8121147447) (lf 1117004867103031372))) (node (node (node (lf 9664798852) (lf 8412724189696705167388) (lf 9664798852) (lf 9664798852)) (node (lf 12819226791) (lf 1053959967663112264) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 8781415865796572561416) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 1080987063388209192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445291048) (lf 123159664394326) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15504023779) (lf 8191327227616722354196) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 1286173) (lf 8412535051706494795828) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 1130504670935449612) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929871) (lf 7010528451209908797478) (lf 62129856929871) (lf 62129856929871)) (lf 1138728)) (node (node (lf 88858040197222780681601030) (lf 8855401025763917086774) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 1103483074916057126) (lf 7449862223) (lf 7449862223)) (lf 1121531563521802424) (lf 15033171979)))) (node (node (node (node (lf 155659) (lf 1008892084880736284) (lf 155659) (lf 155659)) (node (lf 58827831861283) (lf 918836583665827898) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107586579) (lf 1130514569895690302) (lf 6107586579) (lf 6107586579)) (lf 3318163)) (node (node (lf 112710479093893) (lf 1008905279020367912) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856883) (lf 116561923440716) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 6125012663782550487052) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408183)) (node (node (lf 1252030384766599174) (lf 7896044227642150830124) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015911211163) (lf 125359358771296) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074083391570215076) (lf 6789140494130157486106) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457387)) (node (node (lf 14966841503) (lf 8486457135990288580660) (lf 14966841503) (lf 14966841503)) (node (lf 1477229061188648968) (lf 1130493676490096662) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 974931) (lf 8191237175415384080440) (lf 974931) (lf 974931)) (lf 837769595577647158))) (node (node (node (lf 873787397950750852) (lf 8855256896282189807644) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1417261) (lf 9150548933142830039098) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 6272523563778688778248) (lf 121510599237829) (lf 121510599237829)) (lf 3211535)) (node (node (lf 1695883) (lf 12482723880) (lf 1695883) (lf 1695883)) (node (lf 1098979476296319140) (lf 8412679184486756958292) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1576312102422495310) (lf 6789149493632830849036) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3195205)) (node (node (lf 14563860617) (lf 9150503889449974857772) (lf 14563860617) (lf 14563860617)) (node (lf 860289795624386718) (lf 131957099724906) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16644882660) (lf 882795691481792544) (lf 16644882660) (lf 16644882660)) (lf 3473785)) (node (node (lf 12013854883) (lf 8855473082258443518004) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 1130522264061280282) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056403) (lf 12483387450))) (node (node (node (lf 13221601413) (lf 9150503880653881835548) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 1053954470104891464) (lf 4228243499) (lf 4228243499)) (node (lf 16577667287) (lf 765686706262507528) (lf 16577667287) (lf 16577667287)) (lf 3244315)) (node (node (lf 1543675923) (lf 1008922871206674472) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 8855473099850629562452) (lf 135802505322647) (lf 135802505322647)) (node (lf 794657) (lf 738671705165398036) (lf 794657) (lf 794657)) (lf 3424597)) (node (node (lf 10404224881745549475850) (lf 9150593961442522431532) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 55530505183301) (lf 1130522262853320712) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177963) (lf 7969759141945038684196) (lf 16175177963) (lf 16175177963)) (lf 1053928084040663068)) (node (node (lf 125905692565637) (lf 112162400469046) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464516) (lf 1103483074781839396) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16712130791) (lf 1117009265149542484))) (node (node (node (lf 352267) (lf 125354795368476) (lf 352267) (lf 352267)) (node (lf 16174669997) (lf 737352) (lf 16174669997) (lf 16174669997)) (node (lf 66526426865737) (lf 8191183105831576469512) (lf 66526426865737) (lf 66526426865737)) (lf 3195179)) (node (node (lf 10182981046450943836164) (lf 1117018059967332392) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136901614297269) (lf 9150639020528540401750) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772475619) (lf 6789140491931134230550) (lf 15772475619) (lf 15772475619)) (lf 3539291)) (node (node (lf 18143888187405) (lf 9150404814656219037748) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 1103500665357533196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13503516619794991923246) (lf 7010591501604692099110) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94567328858156)) (node (node (lf 127005875298467) (lf 1080963973643976758) (lf 127005875298467) (lf 127005875298467)) (node (lf 1827023) (lf 1130522264866586662) (lf 1827023) (lf 1827023)) (lf 2056413) (lf 15301640203)))) (node (node (node (node (lf 548899) (lf 6641602571436743295004) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 1080966172667084858) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 1103500669115629636) (lf 14430134467) (lf 14430134467)) (lf 3211529)) (node (node (lf 7526974222789667537028) (lf 963870381587218472) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824083) (lf 9150593979034708475980) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 7969687071156861091852) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 10256777044238822162438) (lf 9150422824656682041388) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126002723126591642) (lf 128657893703776) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892579) (lf 6789149501329412243482) (lf 1892579) (lf 1892579)) (lf 3309935)) (node (node (lf 158336117121052) (lf 8486466143189543338036) (lf 158336117121052) (lf 158336117121052)) (node (lf 58829040083011) (lf 1130507970141470742) (lf 58829040083011) (lf 58829040083011)) (lf 679987) (lf 1008906381418037302))) (node (node (node (lf 2483101701) (lf 7527109337371195686940) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 12482986042) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9003002018649834406084) (lf 5682263782215928414216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326223)) (node (node (lf 927837191354318986) (lf 125351037042728) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1499191) (lf 117661971955796) (lf 1499191) (lf 1499191)) (node (lf 1008928926440472734) (lf 7453250294686092181516) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457353)) (node (node (lf 14564139157) (lf 8412670155297269645356) (lf 14564139157) (lf 14564139157)) (node (lf 5033730115) (lf 1130485978969063432) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801099) (lf 882796790993436704) (lf 61030076801099) (lf 61030076801099)) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053955576127045770) (lf 137999715434528) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1728691) (lf 125351037042699))) (node (node (node (lf 73735) (lf 9150539909450900865052) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 1008922871206674504) (lf 7449600047) (lf 7449600047)) (node (lf 135804653068439) (lf 8191093033839028895752) (lf 135804653068439) (lf 135804653068439)) (lf 3178785)) (node (node (lf 10403094675) (lf 14227767336) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 9150666041026793046100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101313244) (lf 855765297221861396) (lf 15101313244) (lf 15101313244)) (lf 3359063)) (node (node (lf 87421711769747) (lf 126455380754476) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926090784102505085681668) (lf 1130485979237498892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177957) (lf 8191183121224739258404) (lf 16175177957) (lf 16175177957)) (lf 112155286634507)) (node (node (lf 1026915284114751620) (lf 8486457137089800208438) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 1103489671851704356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781943) (lf 128652189450330))) (node (node (node (lf 1400971) (lf 128653330300956) (lf 1400971) (lf 1400971)) (node (lf 16174653585) (lf 15033172040) (lf 16174653585) (lf 16174653585)) (node (lf 123709622509781) (lf 8191327221019652587528) (lf 123709622509781) (lf 123709622509781)) (lf 3391789)) (node (node (lf 117108525670547) (lf 16107044904) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515701) (lf 1053965465221333082) (lf 1515701) (lf 1515701)) (node (lf 15772442787) (lf 7453232285785140805654) (lf 15772442787) (lf 15772442787)) (lf 3514795)) (node (node (lf 121506572230797) (lf 918833285130944564) (lf 121506572230797) (lf 121506572230797)) (node (lf 15503843523) (lf 1103466581033435156) (lf 15503843523) (lf 15503843523)) (node (lf 131407411994831) (lf 8191183122324250886182) (lf 131407411994831) (lf 131407411994831)) (lf 11543863340)) (node (node (lf 126456052433063) (lf 8486511180285328752694) (lf 126456052433063) (lf 126456052433063)) (node (lf 7583932489) (lf 1130507971483648042) (lf 7583932489) (lf 7583932489)) (lf 137455329968348) (lf 15704342539)))) (node (node (node (node (lf 1335429) (lf 7527082315773431414812) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 8855355991966666555450) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972369477) (lf 1130534361910591562) (lf 48933972369477) (lf 48933972369477)) (lf 3326217)) (node (node (lf 385035) (lf 1116992771199516712) (lf 385035) (lf 385035)) (node (lf 31339638464533) (lf 125358016593996) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803997) (lf 828739301008474124) (lf 14832803997) (lf 14832803997)) (lf 3506491)) (node (node (lf 14429708439) (lf 963864884029227052) (lf 14429708439) (lf 14429708439)) (node (lf 174826577149998) (lf 9150639028225121796196) (lf 174826577149998) (lf 174826577149998)) (node (lf 2023655) (lf 7453250302382673575962) (lf 2023655) (lf 2023655)) (lf 3424627)) (node (node (lf 2617548835) (lf 1116991671688183860) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 134700509429786) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007267) (lf 918836587893719098))) (node (node (node (lf 4630618117) (lf 918820090991411228) (lf 4630618117) (lf 4630618117)) (node (lf 15906218155) (lf 9150611983537613340730) (lf 15906218155) (lf 15906218155)) (node (lf 9003002018649834291348) (lf 7453160220494521352200) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162391)) (node (node (lf 139277) (lf 954875276826345512) (lf 139277) (lf 139277)) (node (lf 34638307581975) (lf 8486511196778003169364) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609909481630) (lf 5682272796012252938260) (lf 122609909481630) (lf 122609909481630)) (lf 3490125)) (node (node (lf 118759605059732) (lf 8412679162496524402732) (lf 118759605059732) (lf 118759605059732)) (node (lf 15235326147) (lf 1130493675550572552) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545428901930) (lf 882806686598234144) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 810733704162213916)) (node (node (lf 55528357437477) (lf 9150422830154240180278) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 138001460477984) (lf 42336231399437) (lf 42336231399437)) (lf 2007253) (lf 112159514902604))) (node (node (node (lf 40134926016521) (lf 9150548916650155622428) (lf 40134926016521) (lf 40134926016521)) (node (lf 1958063) (lf 1117009263874179144) (lf 1958063) (lf 1958063)) (node (lf 53332287348821) (lf 8191102041038283653128) (lf 53332287348821) (lf 53332287348821)) (lf 3326241)) (node (node (lf 12013723795) (lf 123151745499176) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 14362034262) (lf 31339772813353) (lf 31339772813353)) (node (lf 6913040483) (lf 6789149498030877360148) (lf 6913040483) (lf 6913040483)) (lf 3490135)) (node (node (lf 711654513434574986) (lf 819754093060210740) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 1103472078054785036) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676909) (lf 7969903257133114802212) (lf 15906676909) (lf 15906676909)) (lf 125353654517800)) (node (node (lf 1368103) (lf 963870381855916086) (lf 1368103) (lf 1368103)) (node (lf 778319) (lf 1130525563267301412) (lf 778319) (lf 778319)) (lf 8121147481) (lf 1026943867054456843))) (node (node (node (lf 42333143965709) (lf 94562832187432) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 1080992560946430024) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 6272559594774731063308) (lf 15101272279) (lf 15101272279)) (lf 3522861)) (node (node (lf 14295474325) (lf 8264952087519248678956) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 15301640282) (lf 1531963) (lf 1531963)) (node (lf 1603336999258325028) (lf 7453367393773962166294) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457381)) (node (node (lf 120956816408716) (lf 12080185396) (lf 120956816408716) (lf 120956816408716)) (node (lf 15436726466) (lf 1130496974890811412) (lf 15436726466) (lf 15436726466)) (node (lf 1080995317913600174) (lf 8191327237512327004198) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 98965375369268)) (node (node (lf 31338833158153) (lf 125356540198966) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396716463577138528272) (lf 1130525563669954602) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3162371) (lf 16643981319))))) (node (node (node (node (node (lf 548869) (lf 918820090991149084) (lf 548869) (lf 548869)) (node (lf 58827026571307) (lf 9150666024534118629430) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107603027) (lf 1130525564609478712) (lf 6107603027) (lf 6107603027)) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 918833285130780712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 16643981384) (lf 12550840499) (lf 12550840499)) (node (lf 16711950553) (lf 7231799293808627335180) (lf 16711950553) (lf 16711950553)) (lf 3506485)) (node (node (lf 117110136348821) (lf 9150404810258172526636) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414162721943142426) (lf 16643981402) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15906676933) (lf 855768595756744730) (lf 15906676933) (lf 15906676933)) (lf 3359083)) (node (node (lf 14966579355) (lf 7896161325630509187124) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 1130488178931875862) (lf 4899512329) (lf 4899512329)) (node (lf 1974511) (lf 8781650071668893925418) (lf 1974511) (lf 1974511)) (lf 12080021515))) (node (node (node (lf 1335443) (lf 8264961085922410414108) (lf 1335443) (lf 1335443)) (node (lf 8633913991695816810634) (lf 9150539925943575281722) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1531272257522401300) (lf 5682227753418909384712) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293453)) (node (node (lf 1695889) (lf 102260621656104) (lf 1695889) (lf 1695889)) (node (lf 1387139475112755220) (lf 131955086458956) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232909938767) (lf 6789140486433576091660) (lf 52232909938767) (lf 52232909938767)) (lf 3309887)) (node (node (lf 12416376981) (lf 7896125292435443646508) (lf 12416376981) (lf 12416376981)) (node (lf 12819292335) (lf 131956831289446) (lf 12819292335) (lf 12819292335)) (node (lf 16712081639) (lf 747687700647411744) (lf 16712081639) (lf 16712081639)) (lf 3375481)) (node (node (lf 12013838499) (lf 8486529193584326639668) (lf 12013838499) (lf 12013838499)) (node (lf 129206509478091) (lf 1130504671874973722) (lf 129206509478091) (lf 129206509478091)) (lf 2023635) (lf 1053944574500093959))) (node (node (node (lf 13221568645) (lf 918820091930968092) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 136351925076026) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564384979) (lf 6789095448238279049224) (lf 14564384979) (lf 14564384979)) (lf 3326231)) (node (node (lf 1187981) (lf 1117004865827602472) (lf 1187981) (lf 1187981)) (node (lf 105015642841255) (lf 8855464092651374805076) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338081) (lf 6789095454835348815892) (lf 6510338081) (lf 6510338081)) (lf 3342673)) (node (node (lf 50029725442067) (lf 1116987273641672748) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 1130507969201946632) (lf 15235375299) (lf 15235375299)) (node (lf 9224444023324234301610) (lf 7969741127546529169444) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 85771235835932)) (node (node (lf 125906229436579) (lf 12214403126) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871693) (lf 1130494776941264932) (lf 130305886871693) (lf 130305886871693)) (lf 7986798679) (lf 13690830859))) (node (node (node (lf 1138699) (lf 8855446047466539712540) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 1117010363385823304) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 7231952413996934955016) (lf 66526426882121) (lf 66526426882121)) (lf 3408169)) (node (node (lf 1220629) (lf 1117015860944044072) (lf 1220629) (lf 1220629)) (node (lf 1405189058262908980) (lf 8855464093750886432854) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15772459235) (lf 693636808134836246) (lf 15772459235) (lf 15772459235)) (lf 3440987)) (node (node (lf 18143888236565) (lf 8486322028001467220020) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 1130507969470382092) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929839) (lf 7453250308979743342630) (lf 62129856929839) (lf 62129856929839)) (lf 837764098019508268)) (node (node (lf 88859811084653856798556166) (lf 9150548930943806783542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695947) (lf 1130504672680280102) (lf 1695947) (lf 1695947)) (lf 2056427) (lf 15033524320)))) (node (node (node (node (lf 286731) (lf 1026906483658653724) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 954865381221662778) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 1130522266477199422) (lf 14430150867) (lf 14430150867)) (lf 3350935)) (node (node (lf 112711552835717) (lf 1026919677798285352) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 9150548943038434689100) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 6272586616372495335436) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424567)) (node (node (lf 1252047976952643590) (lf 837764094731173932) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1126004372998078634) (lf 9150621011627589025888) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 7969732114849716273178) (lf 1892455) (lf 1892455)) (lf 3539307)) (node (node (lf 999903581552459926) (lf 9150539922645040398388) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 1130494776001740822) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 8781532985775163473976) (lf 974899) (lf 974899)) (lf 918834388870463542))) (node (node (node (lf 1089541) (lf 9150404801462079504412) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 117660227125306) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237781) (lf 6789032397843495747592) (lf 121510599237781) (lf 121510599237781)) (lf 3244303)) (node (node (lf 1433759) (lf 112155286896680) (lf 1433759) (lf 1433759)) (node (lf 1098979476296319124) (lf 8634040113371674230868) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025162959) (lf 7231871351402665394188) (lf 123710025162959) (lf 123710025162959)) (lf 3227973)) (node (node (lf 14564139159) (lf 112161729380396) (lf 14564139159) (lf 14564139159)) (node (lf 1564857) (lf 136355146301546) (lf 1564857) (lf 1564857)) (node (lf 16644964582) (lf 999889283538255904) (lf 16644964582) (lf 16644964582)) (lf 3539321)) (node (node (lf 15235080355) (lf 126455917625396) (lf 15235080355) (lf 15235080355)) (node (lf 8634004080183119200394) (lf 1130525562596212762) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056371) (lf 112155286896651))) (node (node (node (lf 11074183301) (lf 112160655638556) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 1117004865827602504) (lf 7449468971) (lf 7449468971)) (node (lf 14564384919) (lf 828737101985218568) (lf 14564384919) (lf 14564384919)) (lf 3277083)) (node (node (lf 1812111379) (lf 1026937269984591912) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 126458065109076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025212121) (lf 747678904554356756) (lf 123710025212121) (lf 123710025212121)) (lf 3473749)) (node (node (lf 10404368996933625331722) (lf 123156845821996) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 55531042054213) (lf 1130525561388253192) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726117) (lf 7231952429390097743908) (lf 15906726117) (lf 15906726117)) (lf 10470121500)) (node (node (lf 125906229436549) (lf 7896161326730020814902) (lf 125906229436549) (lf 125906229436549)) (node (lf 990904631520952460) (lf 1130504672546062372) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712130775) (lf 14227767307))) (node (node (node (lf 614411) (lf 8855473069064303984668) (lf 614411) (lf 614411)) (node (lf 1974447) (lf 1053965465221333064) (lf 1974447) (lf 1974447)) (node (lf 66526963769417) (lf 8781478916191355863048) (lf 66526963769417) (lf 66526963769417)) (lf 3244331)) (node (node (lf 10537312403) (lf 15301640232) (lf 10537312403) (lf 10537312403)) (node (lf 1515703) (lf 128657222615126) (lf 1515703) (lf 1515703)) (node (lf 15504007363) (lf 8191093041535610290198) (lf 15504007363) (lf 15504007363)) (lf 3277151)) (node (node (lf 1279038238836817932) (lf 100067638165556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276495052932) (lf 1130525561656688652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192090855) (lf 7231952430489609371686) (lf 132507192090855) (lf 132507192090855)) (lf 1008900880973791243)) (node (node (lf 100067236438178) (lf 1116992771199811638) (lf 100067236438178) (lf 100067236438178)) (node (lf 1958095) (lf 1130525563401519142) (lf 1958095) (lf 1958095)) (lf 2007277) (lf 15435874315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412490002516081475612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 1116994970222919738) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430134419) (lf 1130534361507938372) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 7527046280383705464964) (lf 100061598367784) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 738667307118886924) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 12282159251) (lf 102266124582956) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 9150666047623862812768) (lf 1564735) (lf 1564735)) (node (lf 15504007335) (lf 7231871359099246788634) (lf 15504007335) (lf 15504007335)) (lf 3482023)) (node (node (lf 1297089471455658000) (lf 8855401024664405458996) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 58829979623499) (lf 1130514567211335702) (lf 58829979623499) (lf 58829979623499)) (lf 1666396739890462770) (lf 1053942377691824182))) (node (node (node (lf 4630585349) (lf 8855274910680699322396) (lf 4630585349) (lf 4630585349)) (node (lf 164929764360204) (lf 9150593969139103825978) (lf 164929764360204) (lf 164929764360204)) (node (lf 9003002018649834406036) (lf 675614713043927048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195157)) (node (node (lf 1187857) (lf 128649974579240) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 1080980466318393428) (lf 34638441930791) (lf 34638441930791)) (node (lf 123160269340830) (lf 7231952416195958210572) (lf 123160269340830) (lf 123160269340830)) (lf 3162443)) (node (node (lf 14564139145) (lf 8855392013067104190508) (lf 14564139145) (lf 14564139145)) (node (lf 1614019) (lf 1130488177992351752) (lf 1614019) (lf 1614019)) (node (lf 61030076604459) (lf 909818389160312864) (lf 61030076604459) (lf 61030076604459)) (lf 3383707)) (node (node (lf 1351717) (lf 7527109351664846848054) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 137999849668640) (lf 1679437) (lf 1679437)) (lf 9224480056518695862450) (lf 136347495497739))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (node (lf 1433771) (lf 1026937269984591944) (lf 1433771) (lf 1433771)) (node (lf 16577650839) (lf 6272640657369000624136) (lf 16577650839) (lf 16577650839)) (lf 3211553)) (node (node (lf 12013707411) (lf 1080981565829988392) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 131955623329876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101313240) (lf 972858889278324756) (lf 15101313240) (lf 15101313240)) (lf 3408215)) (node (node (lf 102815008792731) (lf 128654404042796) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681079912863791333380) (lf 1103466580496564236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177933) (lf 7969849213937586257956) (lf 16175177933) (lf 16175177933)) (lf 112159514787880)) (node (node (lf 1026919682161262724) (lf 8855392018564662329398) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062970472097415308) (lf 1130511269615927332) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577650871) (lf 136348770959450))) (node (node (node (lf 1663115) (lf 131951865233436) (lf 1663115) (lf 1663115)) (node (lf 1974417) (lf 1117018059967332424) (lf 1974417) (lf 1974417)) (node (lf 136903762043093) (lf 5682263784414951669772) (lf 136903762043093) (lf 136903762043093)) (lf 3440941)) (node (node (lf 117110136283283) (lf 16643981352) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 1117015860944044122) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 8781397859094644441110) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 121506572181645) (lf 954862082686779444) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909059) (lf 1130488178797658132) (lf 15503909059) (lf 15503909059)) (node (lf 131407411994799) (lf 8781478932684030279718) (lf 131407411994799) (lf 131407411994799)) (lf 98960878764043)) (node (node (lf 31338833174565) (lf 9150593966940080570422) (lf 31338833174565) (lf 31338833174565)) (node (lf 7584096333) (lf 1103489672254357546) (lf 7584096333) (lf 7584096333)) (lf 991345) (lf 15704612970)))) (node (node (node (node (lf 1597573) (lf 8412526031313100505116) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 112162668904506) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972254741) (lf 1130525566756962392) (lf 48933972254741) (lf 48933972254741)) (lf 3178765)) (node (node (lf 9961593105863934033926) (lf 12214255656) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1387139475112869924) (lf 126457528238156) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832738461) (lf 855760899175350284) (lf 14832738461) (lf 14832738461)) (lf 3522875)) (node (node (lf 14429905047) (lf 1008900880974020652) (lf 14429905047) (lf 14429905047)) (node (lf 174826577117230) (lf 128658162139236) (lf 174826577117230) (lf 174826577117230)) (node (lf 1892519) (lf 7969759136447480545306) (lf 1892519) (lf 1892519)) (lf 3473779)) (node (node (lf 2885984291) (lf 12080332852) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 137999044313114) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007251) (lf 954865381221548043))) (node (node (node (lf 4630683653) (lf 954848888547246108) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 125356808634426) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 8191029983444245594120) (lf 1761367) (lf 1761367)) (lf 3211543)) (node (node (lf 2214731785) (lf 963882476215304232) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407855654) (lf 8634085149367948017748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 693635708623208468) (lf 1843297) (lf 1843297)) (lf 3539277)) (node (node (lf 972878684649324680) (lf 8855401020266358947884) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1663171) (lf 1130494775062216712) (lf 1663171) (lf 1663171)) (node (lf 1630361895557480490) (lf 909828284765110304) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819740903416971292)) (node (node (lf 55528894308389) (lf 102266795671606) (lf 55528894308389) (lf 55528894308389)) (node (lf 5167947789) (lf 138002265882656) (lf 5167947789) (lf 5167947789)) (lf 2007221) (lf 1026932871938015243))) (node (node (node (lf 9740061023700435124228) (lf 117658213859356) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 14227767368) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 8781397851398063046664) (lf 48934106603593) (lf 48934106603593)) (lf 3162407)) (node (node (lf 14161207443) (lf 136347495645224) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 8412724221582542372950) (lf 66524279136309) (lf 66524279136309)) (node (lf 7181475939) (lf 7969759133148945661972) (lf 7181475939) (lf 7181475939)) (lf 3211609)) (node (node (lf 837756402579759242) (lf 7822239241346715402292) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125908377182403) (lf 1130493675819008012) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906480301) (lf 8191327236412815376420) (lf 15906480301) (lf 15906480301)) (lf 128652189450280)) (node (node (lf 30239321546787) (lf 8265105215404137693238) (lf 30239321546787) (lf 30239321546787)) (node (lf 909391) (lf 1103512761596231716) (lf 909391) (lf 909391)) (lf 1693419988264353848) (lf 1053965465221333003))) (node (node (node (lf 42333143932933) (lf 1008900880973791272) (lf 42333143932933) (lf 42333143932933)) (node (lf 3959857203) (lf 1117021358502264904) (lf 3959857203) (lf 3959857203)) (node (lf 16711885015) (lf 6789068428839538032652) (lf 16711885015) (lf 16711885015)) (lf 3375413)) (node (node (lf 12147925125) (lf 9150395803058917769260) (lf 12147925125) (lf 12147925125)) (node (lf 34638576115755) (lf 15435874394) (lf 34638576115755) (lf 34638576115755)) (node (lf 1603336999258325028) (lf 738675003700281370) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506533)) (node (node (lf 990878240020267148) (lf 7822338320538517733428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15436792002) (lf 1130507970007253012) (lf 15436792002) (lf 15436792002)) (node (lf 1080995317645164718) (lf 7453313361573549899818) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008905281906409524)) (node (node (lf 1333096278779019300) (lf 126456051843126) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 12396716473472877428752) (lf 1130534359763107882) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 3187075) (lf 16643981323))))))
set_option maxRecDepth 524288 in
private def p28985 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x634729c3ed097138ae0b281909813032c0688e4117612e165c2832f18122f840008e5303fa38aa102cb8517c200047298bf1040a07e4715cb510c0f01040324205970a2f845f8819d00b200040388e53040a17a412d823b17fe01b41258e630c0e0cb415a81e50cc21c9431780b507b2027a303c205000208ec5ff824b00da01640c6818918462e6c711809f0c5e181c3308e35057638aa731c0c31785182e305864302192e1600082410409197e0f782b50219180e13282d48003180c05480008c072dc45e180bb04b601a42f68e6317fe197c000818d031206146118b9b176205f40b480d100ae388c2f38e1b013e092c5f881ef056a043431f86030c9605341058874800308145e1825b16e208b42f4832d056a00040b281691ca22ec2000c0bb00d2064432a86570bfe180c31e8621010600040018039006204345c28b51024a2e6a32fc5eb040a398c1238bff16e22f0c05d825b00d2394c01381a31c822fc45d88059049605a472e8b71040a2f0c0138e41176205a47318bff0bd6091c0d18bf10496016401580bb00d2179c058818d03120ed46118b9b183a388c068848b0cbd3996399864a9cc7081412d85e90bce08e411580271c822f84102822d16e200ec5e180bb00d22ec40b480831cc3188472fc6031cab195c0c84e5384e2081232fc14f013e192c2f1c7330c5908162f18e3d17fe2f0c32f80a3031a06240c28c2317362ec47118e2f0186015c03685e90bce386c04f8205040e290a722c6550325386e06880571c89197e5e18e530cbd183630686328cbf38f45ff832f1c9a386c1658bf10496068402c82b51786302472a80b70322032432a8b510bfe07ec32f81e49cab38f45ff85e30e82393470d82cb17e2092c02c8bc300da395412d8e5c8e8317b42f485e700e201cc0be874d04121d0272ec0b507b2396e0c88e59813e395e4a286549cab386c5e185ed017602fc5b88b5100e201047198093024a05ea70dce4d056a2f0c5cd80571c36043431e85ff0caa394c06181909ca705947288bb11c5e05a40638b709ca317a4727c07302bd38be717816900e22dc2726c5e91c97096c1964e498bfe184c02f4e4781a2027c722c62b0c5a18bc2ff86030c0e195432586410326053c252810e9c83061470b490f8c861c4c331476d821a017c31e87310c251dae32b86378e6618da2f1c76b1106178c4a985e90b5e168c2cd825b065a1db41748c09055a0abc02781d503462fc416a81fb024a2d423b6c1d3120206fc5f0476b9c821db43b58e3d17fe179c051818d031206146118b9b176203444878e089c871cdc38c4e418bce06340c28c23176238fe2458e089c7b17a42f38e3980ea38e270dc0cb01a2386a6e0c0771b8118360f2860d0cc91c2639a87089c77199404f860d0c6538ce2f48e329c73098411341d383a600740ed4e3780e638ca71ac1a103c938ce06d8162928b1cc4315490f97622f0c7178e2300d617a42f3848b128a243c105814f0c96180c3168e318186027a717c16502ce05a45c28b711c5b01240494e238bce0f84704cdd31839178e2f18e291c122d444418e231c570cbc6044e099c120192714c5e91c4f028c052832c9c4707f40fd8be117e238861328c21834607ba2f1c5e31c462d422f1ce211842178c2928c09110607ec0fe8bf117c20994712c1a303e13886710895a9c4738246d74e218bee25642918327110638845a882ef181207ec17181fd17e224045f081c703e13886704827700c938262f585ab0b360114023850c984330842d1859b1c11387e00f8e1d80560742610cc2112b5386e70b8bb09c33032413c4e178bd237f603981629843248c4a485e9122e1dd461085ed0b5a166c233846d128624ec21b8dff01e6058440d8149176106be6fe8694835b06b40d785b69c2b047c16a4e138e52384639a86809c1b16fc7064e0f8b8e110a706c285055d382e2e885b91c130bc42f24e079b8a00b2702c0fb1c051a2e39b868a9c0716e414382f9055d380607e817a9bff16f42078479093a03f421b4dfd8e6e19fa6fdc5bd050e040c1574df9880e108a38ec71d0b2d1b3639586cc8dd7126424384d88d3b1bac37a869c9bef1b24371c7370dc5184622183970db2123430886e69beb165c373872b0e3937ce2218df18d921b5639b86d49bdf17a4188831305260892341c72b0d0537b617d83309bd709dc13780b49bd310242474de7893e02240be4de58b5616746d14de384be08926f0c49b0ab60d841e64ddf88be377620284209bb7006c014836a9bb3069c0d283149baf0c4418a8dd580ea069413082249b570cfc6d54dd380ee0f9c19f83b4862b17a418a44b587da062c22984b49ba31c4c3214dcf87ce37361be8dcb8a2a14742db4dc9850e0ab26e3c0ad005937160d381a90b6d370e1f3837a9b830fa41da4dbf87e202d26dec0d9083136ee24b83d29b7316942d884589b6f0f6c1ff4db5892e0f5a6d9c5e9148d36c62f385e9148536be06480649b5b03c40e1802c9b5701dc1f383ac9b5317b426c44b79696122c5a744b3896e02c4259459f882a105c2da859f055a369e0e781c7005936962d6859f1b47127c2fa46f98e6a1be26d0c5ad0b3e157c6cfc4970be936762da85a7030606141694d9b872e124a071c0e302b9366620884130059365e2528409091927062328467138136561fa83f91529) (q (ReplayFast.packedGroup 6 0x17a403a823904513b9e74d81909813068c6044ee5809e068c0e84ee380aa02e404180611dc33a643114edd81a2043276dc5f914e93b4e20484a5091d3b362528b0c8d031cd43404ec39c2e03540c04e8780e617b42f4801b009e012c76d4e5984ae08aa0afc5e70bd2057a6d8c155053a016c1778bad9c6616bc2d181391d560b4a34bc7350d2d2e1602a80bf032204345bbce6f0cb11a563898670853b0a745bb8695164b010c6d743198bda0c6234ac1551d9a2cdc34a832f064e2e9c0fe81fb17422e8c502c1a30fe7147c0f84711887e12cc5d7469582aa16bc2d1869505de0b4a34ac29d1dae2dda307c6c70d5218a218cc4d909650a760aa82ef0bda039c18c8ba702f60a745d085e7072215b65a98874872301c406382411d0d0c6607385af0b360abc2f389b083b7183c363415f8356097c11541558bda2eb40aa817b0bce1a5443a8b0316ee0c5c198859b0b5a0bd44d880e915a610dc2418479162a12cc76e84a5175d055676686951b622eb41c88a051c6601cc2cd85af0bce0c643fa871102be02bc0588187173205545c781f5170a3b540f7850f17220ac45c6802b033626c40dc83b512ae08445cb82730cda0f842be87330ada2e6a0aace330e22057c05180af00e617b42f385e903c62c940aa81610302076c5c687f303f2010459a41db862e0cc4025824104f20bd40ed4155814638cc5b980730bce006c0aa87f310ea05b45aa82410125057e719871100e60c5c19885ed0bd2057c70b8181004e006c0638ae1171e1fcc17a8ed28fe72e340fc806516691c4618b8331057a1c4470b80270fe62b8612c81ee8fe7179c17a82fb13623b4c5978bc70372255c1398ec08e230af403985ed0bce17a40578711030221d40b0802703de2dec0b68b608e23061c05180af057a38cc039859b0b5e16ac2f585e70bd21c4443a8161004e006c0f78093012a2dec12082b1178e26c40df80e9163e2b4c1b0850c8e230af42f387f30fea0c5c19881650e222dec5708bef019a04dc59f80bf0322396432c8e6f021d1c4615e8281062e0cc416d859b0b5e179c76a82b113621c4476181b91dc11c4613980910e213b8614f81ff0d0a19a638b86688e23179c5518b2d07ea2a021c8cbad0d2a36c476685ed0b3616bc2f385e9140a0c6458187f70fea2e7c7198b89057a2edc12c81f5170a3b540f7850f17720ac45da80270056066c4d881b902c2058c4ab8211030202c413980910cda0ed42be8aa30e662efc5e183910adb1c442b64edf9d6e2cba76dc18102c12eb634a85e9175a01cc71980d502c2385c0c38eda9dbb179c5774e598bce0c6458184a5094e065e72c81969db70c5c19885ed0b46179c2d680fd05f604d422c84d316062b4c5978aef162a11842528c1e95c317b426985a30b5a11642f38b8f176e2fbc5f6844109862b825d6c695062e3b6459b8ecd175a07ec0fe8eda975b2e9c09a8bac9db72e8476a8ba2975b2eb45cf85ed0bce13642658b149db304c41984ed7824e0cc276ac25918411a5634a8db0940b179c50246958bce1a545024ed380e617a40b1815f0bda009c00d80d503a209040c046e58e6a1b9234ac2811d9a179c7698b2f0b8a0b8476a89b1060a1a5434c87370e5619fc347829f057e06fc0f18b1f164a17dc2918b2c9dab0bd42cd85af1da93b4e2f387f716063b342cd85af0b4617a476982db05ba17944d8847f090e0abc57784b3162a03c407d84a502c22eba76acc01174e3aac1574ed38bd20bec6008ba71da306147254ecf975238cc5ca4ecd8bce23ca765cb931c662e9a365c7350d953b2613f82a09d8f09fc1824ec584562fd2761c5e712ad3b062fb8b2c9d7f09fc14f4ebd981a0f8c6094eb980e6179c2f48eb89d7706141964eb98452089c01380af1c2d3ade2fc8b149c67060c7194eb380e617a47594eb580e617a4018803316ce2dfc759c0d502e20582758cba50a6e2eaa757c4b7166d3a561f08e949d5b031431a4eab81aa39020edc52303b53aa628d85809c5b028c0548e2c96a73aa47558b5302ce2d62755c16d02d22dda754cb79173e05ac5ad42ab85560742753c2f503a13a961088ea3813e178c336466b8e6219aa750c5e71ba62fe274fc7250cc13a760868b909d37196474cc7250c2d3a5e2f38dd3169539f62f485e700ce01ac0368ba317c6061473e4e8f9d1e015c2f3810f087e066425f84b317de12945818dd30a6e2faa74acdd317d53a4e02b809f1cda0452747c0cb01a23a3a748c7370d293a3e7208ba29d1b02c419646818d020a7a745c7330c413a262f38dd31755390e2cb8e430ded3a1e02580929cf30fb473c4e8582d2027c0428e838c561cc430f463580e20104049460f813e183c31a4e818c5e027a2ffc5ff0c56027a73fc19b045539f670b82611cf7009c1154e7988a612f2719c0731c6539de06580d11c822e9273ac05f00060432305c0d10c1539ce02b810c9ce339b404f460b8c16027a737c7250c8139b632087250c5d182e30586309cd714dc5cb4e6980d601b45d24e678e6218f2723c0571c8d398e02b8035017e017c4a2c09f128a184a604c265058607ba5c2c5e90bce06ac1154001840a099400080710bd2179c5c28c09065a02c40c6818503de308c5d8802b076a307424588e0981308145e182cb17360ad402b8c09021a18f42ff86550186066425f84c71846) (ReplayFast.packedGroup 6 0xae60858003031e02fc05780550c0a2e8c5f4806b01a20ae45f38ec516c23bc40b2816716f638b41168eff17c609341808391178e04d401a819f17da083c337866d0e4a1ccc30b86410cae0184087846303313bc67628b6100062e8c05f80af00aa3aa41808eff17c53b160018ba300d602fc05780a900aa179c2f4816903223aa432d83010e262f8c3128227045a00c40414ea981a201ac754814c8c0b042c001818f017e02c402a85ed057a2ea4762806b01a23bc40b2817b02fa064402486590cb61c9438986050c821b14087843f096612fc78280171e170ccc1bd4f05814602bc0548035006e2f4c6058241012e09e41db83c30b0636dc6064ef1857a3b147778ef1006200d45b3839117a53bc60018ba901a201ac05f80b100aa018430987310bfa18f400b810f066610fc1bd4ec5815e02a42f385e9033606847624eef8216000c0c7838b1dde11246074eef81620e1c6058eb5866e0dea754c64d0c961c9439986410cae043c72ac193087e12fc2594621826a136230dc0310c4107a605f8003016202bc02a85e703f206743b6861b04a61bc45d8866503d22de628785808c4305a4041452197fe3ba45f041df817e02c405780550bce1db402f824b04a600140f48eff0a1e16045ff4003816202bc05485e70bd2077c7888e5500062edc7928be31d7208ac1168027005605841da816517d601bc7918ef103222e1432d8eef0e262dec3128eb301062d82001ceed1e5214841ee80028a4301b40378ea080073bb40c2805500062fd45dc80bf0c42148404f46219dda02c405785e704aa3aa45ff45219e223bb45dc80bf1caa3caa001c0c11caa3c440c280550a42000c75a810d049a39c2290c0c11caa3c440c280af015201542f4862102c2009c065810d0c861c4c318809f049a093c0f88521182518860c280b1015e01542f3862101822de404f824d049e3aa46094b799caa3c4402a862b0c5e1cc439286550c8204340668f0b16b63acc5bc462182ca05146d8818500aa17b403c80b9030218841168207045e027c31587310caa3c1419881a31d0e0aaa310c0b91caa3c440c280b100aa020c31186210e4a1ccc320862d0226027c21f824d049e304c29083809e533bb472a8f11030e061402a8c1117822ff405f806d049a3ca404f8f2b8c5618bc39887250caa19047854f29830e179c78dcf1b1e4f374c60d4f1b816202bc2f383e31d52308a72ac1df016202bc05485e70bd23c6c7788bb71e463c945f18eb9045608b4013802b02c20ed40b28beb00de3954399862101063bfc5b04f2583be05146d880b1015e179c7838beb0a6e3bf45f84f23806200cc5b08eb316f53a562f38e949e4309545ff4f1f8182027a78ec5e71ba62f62610c0af18413c6e15a80af1e27147c0fa4f1183be05146d88e33171e3bb45c88f07172e14dc2b48b9a9e0f179c6e94e7f898e10022b4c0b1015e0e562f38ea883bf05146d88187030a38cc05780a900aa16bc2d185e903ba0b640ef856917122e545cc80bf04a23c447898f07013e2d54315862d0c5e00c439887330e4a187c30086611cfe07e45c68ee9172206841ca816102ca020c10489be9cff02bc05485e70bd238d40f28e7f17213c66128876c9ceb02bc05485e70bd238d40f28e7f17711db602a861b0de219940f28011000a1db230dc0550c36191473a4f0d87ca388a2b4c56903be38cc0c285af0b46077416c889e8d4f374c5df456983f203040ef8e33030a16bc2d181dd05b2061c05880af015201542f385e91e1a09442b48f151e322f2c5ee8eff04562d7c0cd80690d4e0c7a78cc1870bda3ba45fe84d5098e27e278acbb91dd22ed22b4c25103be05146d88187016202bc02a85690e261a9418f4f0b815201542f48f0a9e1b077c0a28db1030e061405880af015201542f48bbd17a602fc7748bf50ad21c4c321865b1e1704340c880cb1e19077e0a28db1030e061405880af00aa179c0ef82bd1e162ef460881f903c202fc5e98ee917ea01b478a857d18263c5e29b8dd318193c562c38c1307ca395e2638e2b813e395c0cc41df9c663c1c5aa8031030e2e647888185172a09445c480bf00aa02bc789809f0c5a1ccc300862b0e621954309861f028a36c405485e900be077c1ca8e2b02c10e567198b89016202a42f38029019603541da801716e62e5c1ca816d01093c1e719818717323c440c28b9504a22e2405f8055015e3c4c04f862b0e6219543098eb316e600cc02f81f9171a3c1c1c84f1380da01a45c88eff16a93c462f383e11e1f374c5cb4f0b830a02bc05480550bce17a415e8eb5177a02fc02f86130c2a1cc4399862b0c423c2c04e824b17ea3ae477f822b045a2d9c01380831e1b05940b04f0b830a2ef405f8187182201542f38dd3181a01bc1f0809e9e130f7404f4f0782ca38cc0c88b889e0b06445da45698496068403685e70c62198c04f81eb0a1e15a42c08e2318453b462f48ed09e0703440368301057a053476e8e6f0c99178e00b809f0bc61802780c5870af51a9e2f386a30d4e1c9437886610c6607ac04f850f07ca388c12e85809dd3069477446af8e4a1aba77fc0710bce17a411d82269dfb161c2be4efb9c263afa77cce83013d3bde025823f1deb06940e84ef38c5a027a778c0bf176d3bbe06780cd174638cc5c74eed80ea057a775c16502d20e445b24ee98bce))) (q (q (ReplayFast.packedGroup 6 0x10fc25984bf03311db65b98b5507221db25c0c00303be3bb47348055013e18bc3928641015e2e4476e82b51e25064600181df1dda39a402a8e631d1e3a240c785690002093c04f862b0e6219545c08b8303222f025c1cb8103be3bb473180031d12063c2b48001049e3a3c73485e70916374c5df8e47172d2e0600181df1dda39a474780551cc63a240c785690002093c04f862d0e6619b42f3816502922e0c0a481650006077c7768e691d1e01547318e89031e15a4000824f013e18b4399866d0bce122c6e98bbf02ce05a45c08b6b072238b41168be09d13077c7478eed1d113a3e05880af0bce0e547868f1a9d13398c0c48e7d049a000c7348055013e18c438986a51d112e0e5e08dd302ce05a460d8b8316de14dc716822d04253a2673e824d063938262f38e089cfb179c6088dd309163032731cea109162ff272acbf5049e304a351c6a31caa38fa5c9c1fd1cc52e3602a8b9316aa0e445c6803503fa017a5f0c00303be3bb4734820f0426067c5f085371e3939d60c88bb896fb2ee40b38b7c9c9319540cc476d97222d545c68e2d033e1db271fc055021d38ee0ef8eed0006388e6d88e1b9d622ec21d1c53707452fb61268f20978f3a643614b7b8a6e290a4f6c24d0602004c00a815307360852351cc1103162e522b4c56903bf185c0ef42b99c9218aa0efc1df03120ae430dc61b04a609545f4461b97e2094460942b98182077c0c482b9000602bc05480550bce17a430d8bf117622f0c6098c231c4601ac04f862b0e62184c3518bff0456069418d8be08d47000c5d8806b00aa388c04f862d0e6619b432580a30bce0c040d0820f045a38bc71f81508c3703040ef81890572000c2f3861b17de30445d786a317fa0c044f683e31e4d27b63518bfd0342000c5d7806b00aa179c04f862d0e6619b410a85371e4d1a8e0018baf00d602c405780a900aa179c2f4822b0056066c0d283b517ba306c0fc83e30d45186e1f280c10006179c30d8db1174627b400180b1015e02a402a85e70bd208ac77f8ee90056066c5ac8ba100d228ce0fc86a383ce189e287837c8c370f94060805500d6027c31587310c26189c30d8bb706363c5230dc3e501820154035809f0c4e1a8c31887130dde18ac398861f015e02a42f385e911ba122c5fc82271dfe08b430d8b6a91bb131c25546a3816202bc05485e70bd20e3c1da802b04563a82313c0c10bce077c0c483e500aa01ac04f86310e261a946e986268ccb131c51c46278bce0c743138c0c8c8b14dc51941df83be000c5c382b9173202a405885e70bd202bc3228b91045600ac1da8b9709162e3c0d28b8d03f217b45c484d5098e23720f3ce3b03cd19160ef86450c2e2e6a322c1df05722e640018b870bce3c1c5cb86278916160629b8b028573077c0c58b8f0572185c0018b87031a2e540fc8b8d1dd22e44180864500d609445c480bf00aa16045cd85e7042a19b43998dd30c5a2e5c1f1809e8b03179c5cd85371e1d0ae60ef818b171e19140018b8700d606345ca8251171202fc05880af00aa179c31381e70a1e16045cd8dd3172e0f8c04f862b0c5a1cc4399861f0cda0ae45c883010a6e0852322c0af0152179c2f4819b034208ac5c846278316077c0018b87171e06345ca82510cca1bc433087250d46189c15c8b91063b0c0418e42b98006062c5c3806b171202fc05780a90bce17a41138eff045a186c5aa41df815e01542d785a30216077c15c8645062e094415e82d916f62f1c5f680b91cea2d6c3308eff0e4a2ee4351860497db0af45bd8f188d4f179c1f186a6978f000c5cf4b7b80062e7c0fc82bd0bd23c545b2c301137d2d7e5f98ee9179d19160ef8bbd015e077c15c80b10bce2d94322824b04a62ee45e18e3d04e615f2322c003173e191415d8b5e96cb07ec5afc32f1775202e0c68bbc8e371cd438d85968c8b015473a86650de2191476e476d845a083a31ec7250c823b7215ccbb703bf000c05880af015201542f685e70bd202fc15c818d03be2e8c5f78e95065e2f9c30b8bf10c7a2f8c1158eff1dd200ac5b0817d178e0ed40b481fd17d6122c405463d9cfa093c04f862b0c5e1cc439286550c823a3a30bc0b1015e07a62f38efc83bf077c15d818d017e0cbc60381e9179e0c6c30b87250cb21596263819883d3000c5d3806b017e01547748eeb17e6386c1258f0883bf02fc00181df03d22e847748ba504961db40fd832f174d077e05f805501a23b745c2863d0c8605940b487310e26184c331831b065e077a18dc05503f200d402f41df817e077c5af8b651dd207ec5b1824b0ed9077e1c881df03f62f3a15cc0bf0006015415c831b1752034476e8b850c7a05940b487311dde2d9c3098061072200d45e9431b85722dec05f80af015201542f385e904a21db40fc8565044e2fb40688edd170a19040b281690e4a1a8c18d830116c60e445e54bed8006179c05780a90bd2089c0518db1174a09e42c38bb10a6e3a222b2cb7b057202fc128876d03f2042c2d785a305b2000c05880af0bce15946d88ba11dd209cc2be8bb113db374c7584565817e09443b681f9016202bc02a85e700d6034476e8b850c86190438987250c621a8c139809f063615f418081490a4227ac2b289ec96f70ae40858003031e02bc02a8ba317d23b74762864116c21c943518eff17c60934302c3010635) (ReplayFast.packedGroup 6 0x1ae432583d9014e02b40a3806b1c12057c1ce8301076e0ee41dd8151182e2dc40b2804d0129077e0ef8c1b07462ff25c0c62b0e62184c5c04b7d8b5e168c5be8123025e0b425bec0b3015a01ac2f385e9004e032c069822b02a6053c1808b7c889712e425e85ed0b5e168c2f4825b065a1364197844b05a939d604f8e6d021d39ae165832c9cbf11f426c4e558bce391e03b83b49c7f0af429b89ba9c77096405a4e2d870e0fea609c2bd137d300e74d819897b309640f4460180d618025c0c05517012e4e7708086828f051c0018b8d8bda0fb4290c4bd0c1a12e20afc62b0e62184c5ff807502be2fc418d852096ff0fc45bdc5e704ba3bf2306c44909b1180606882bd1d25051e2f38dd3028d15a676e8b98828f03040a342b984ae3bfa0a3cb6b0572308c60d83e300d6000c02a85e9028e304418e8bfd049e15a45f78265065a0ad4165860b042515a65b582b918460c745fe824f072701ac00180550bd2096c19682b5065e1834603431d80d6000c02a85e70bd201d40af826117de08ac19682530336069415a8bdd03f215a20a3cb6b0572308c0a38eed0d4e2ff20a3cb6b0572308c1f1806b00aa095404f862d0e6619b45f7814717fa14dc18081a10429051e15c8b6b18460f8c035805504aa027c03a862d0e66180431587310c3e0ae403580550bce17a412b8eff044e08ac5b7822d033600c418e80830726051c00b42b98bce374c15c4a338002304a18ec031010d0ae65b5848b1e1a01ac02a80c10572092404f86310e261a9412b8bf916fe096c60642b9891603045b58c1d1e1a01ac00180550bd20ae45198bf9049e027c31786310e4a1c4c32086610d4a0c745c18c0d065a0ad45bd4b83860219962f685e909aa19945df431d849e000c2f48beb063a303419682b5170528ce02a85e70bd201d40af822b17d600ac0cd81a504a628cc5ec42b9891603045b58c1d1e1a01ac00180550bd20ae45fc824f013e18bc31887250e26190433086a516fe39f419682b517062dec5f54b8380aa38d40fd832f18052dfe2458c1d063b093c18e42b9815a2dac2458c1d1e1a01ac02a85e70bd2057c1158beb034a094c5ec809f03f200d415c4b6b84ba2daa13ac5e900ea089c13a80b496f70b2c76e821283bf01542f385e902be08ac5f781a504a2077c5ee4b738672031c1eb4b6b8bce0fbc77e4b5b8a1e3c02306c1a103f615a6306809e872b031c05a41df813e07e401a862f1d32018a001c0c103be02c405785e70006374c1ca8e3a8297160460640038296000c0ef8eed1cd202c405780550bce17a45b5818d03161a8c2b48b7b1ba62d6c5b9864b0e6618b45c1809e96e7053c0a880d106022e525adc0af0162077c0c686a300063bb4734805516b62dcc04f4b7b8ad22dac0c6814b0bce17a45bd8b7f1ba62e0e5f08ebc96ff2dec2b480af0162077c5b5818d0d46062c0a580031dda39a405180550bce027c315862d0e621ccc309864b0cda1ae45c18dd316fe03440a98301181a3bbc1d18b81800e01825bfcb95172e27b41d14b7b8ad202bc05881df16d60634351818b1dda2d6c5c04b6b8296000c0ef8eed1cd202c4057856916d61a8c0c48001049e2ee45c88e7716f6053c72f864a96f7077c7768b6b0ad202bc05886a30002093c5dc832f17e63a84747814b000639a405180a900aa05945be816916c60e440248e2d1796025401a81fd076e017c30987310d6e0e842b3827316092dae2b481df1d1e052c0018eed1cd201542f3809f0c5a1ccc32586b916f60cbc0c4800116d6053c00980d11722374c5c64b6b8006077c7768e6900aa027c31687330d72052c2f38b7f1ba62dac00980d1171b0e8c5cb4b6b8bce374c5bf800303be3bb47348055013e18bc39286410c5a1ccc35c814b16d62e245df83a3021e10fc7234b6b8bce374c0b2800303be3bb47348055013e18bc39286410c5a1ccc35c862b0e62184c0a58169171a38fc21f8e470746300c5b5839117262f62723c0b11e152dfe0b2800303be3bb47348bb917222fcc0b48b6307222e4c5e54b7b8c5a1ccc35c866d0c9639a42f3818f16f605440a7801311ba0c046098dd30746303246ec6310e261bbc5dc88dd17f92dee05180a90bce05945bd8b831c5e2ef46e9816702d230345bf8b670a6e01241d083b7012938be2f48be1860228d25c1cbc3182638bc180822d02a600441074b7b9dae2df2353c3010bce17a45bd42139732122c5cb41919846122c704414b83be02c405785e7032206340c582130d46052c5c18dd3072a3af41808e4717c21a9a723cb9b07c62e5a5f0c0551d512e0e776839516b51a8e351824d049e0e5460946a39dda2fd41ca8bec8297084c0c8818b0006077c7768e69016202bc02a85e7013e18b4399864b0cda374c1ca8b730296053400880d1042a39ac5cd414b8322084c5b9862f0e4a190431587310caa0634251814b06021a8c5de4b738c561cc432a81df1dda39d2109c2130ad22dca353c6a717852dce1ef83db1c112d6e75083e317fd084e0c8818d03be3bb42b482130edb2fb472a42138322062c2b4814902ca000c0ef8eed1cd2028c05480550bce027c315862d0c5e1cc439987250caa192c33686b90c822e046e9876d1786202c5df89ed0a6e0e7c10983b7010208b404c8b5a8edb051c0a481650316000c0ef8eed1cd2059c0b4876d1c7e)) (q (ReplayFast.packedGroup 6 0x1545cf83db013e18ac31787310e4a19543208199022612fc2638710800b03040024035813a3b42002c111000616bc2d185e9000a092419680351c66027619782d4806b044404e800717562e8c1258ba51dd20ae471e8ba116b208b401a831b07762e4a002c111000e000c02a85af0b4617a412d832d065e0ad416a810b1c663b2c5d58ba300de00140af809e83cf015431787250c82197a0cec56b173504460038db10bce2dac0888a331e2e044413a825717e904465b580030bda17ac2f3831d02223bb412c84ab0b0201dc1d883b516e638ea088c5e71ba62dac30d831d000e36c400180550b5e168c2f4819d00e638cc0b184ab05b200a4065825703ce12f421f862d0c6614dc5f58b9703420af431381108c6718cc5fc462d80aa2e6c5ff8bf1057a068431686278c861c4c331862703d5079e12b85e900e6000c0b180cb1c66001c6d8805503ce18cc7508beb172e068415e89bf021a082432189090e2609b43318a090ac607aa319c5e900e6000c0b180cb1c66001c6d8805500de0f8c29b8be317220af408686430e2618c404f80bf1771079e2f480730006058c0658e3300aa2ffc611862d00da3c3432187130c623c7a0cec0071b62000c02a8bb117462eac2c0806f07c63ba415c825702a22e845ac819d03f202e40f3856311e912ae2f685e9095516060038e228ad32e445c28bb8863b02cc0568b6b000617a418e8eed17da16040b180270fe50c765b5861b018202cc05680030bce17a42c08e3302c6009c065822b1ba60f640038db100aa0c74036809f0c5e1c94320862d0a6e2fac2b48b968c5b01545cd856917e10c761ec80b3015a015418e8be3172201bc15e809f1cda3a722c0c0c107b202cc05680071b6201542f385e91762374c7588bab1dd20ae4113806f17422d64116809f006a0eec74180868ad714dc5c84569857a04322b2c5ed0bd601cc038807716b20f4c1c98baa895b09445f144ab80e639440b180d5016a031c0c04275800e000c2f385e917522fd40398274863b001c00185e70bd22eac5fc82759cf6058a003c0c1000d07a62f38f26828f0c0415e89b8800f001c0a383d907be0f6c5ec8e08828f0c7400382591dda000c2f685e9028e0cb415a82cb03d22f64000852100d601545fe84ad049e39c20f4c147000e000c12c85e9065a0b2c15a8317063a3bb413a8bd91465052e26387d0828f0c74003800302962f640a38b8d1821051e776814700062e342f385e917fa308c6e983010c8a306a0a5c06b00aa0c7400382590d46027c77681470bce07a40a586310e261bbc0038eed028e17a451a84ab0602131c5dc439387761ef20f4c00704b207a418ec00704b23bb4035800300aa17a41c9832d056a0b2c1f7800104ea0c74127809f0c5e1c9432083ed095b01542b4427580d6015413a824f013e18ac31787310e4a19543208edd095909d602a8275172218f432c44c596ee0662256c5651711112e2f48a348727001c77683ef028e179c1c9814b97ea28cc6e9814a8727001c77683ef0eda01ac02a809f0c621c4c37781470bd213145f0831d87da2ff20f2c5ed098e19b2003c003000e07940afc3d90896057a0f2c1e5000e000c0a385ed0896135418e84ad176d0c7612d83170bce0c7477e8a32800b18ac31787310e4a184c33080550009079600383ef0002168c2d785e904b6000c197832d05aa051c2f681e5176e39e42b541e580062e3418e400583f6017c00281e4863b094c0358055013e18bc39286610c5a16041c9831d17f918b6001825b0bd20cb415a832f00aa2eec0fd81e51c6a067478a458180d601541298e568ad71354256cbef0747131c57c42b7849638d213ac5651771077e2f38b5a802b1ccc35c4007800e000c2f680150a41018e03b83b0802b0fb4003c14700d601542f3800702be00545f48dd3181a2dec30d8a33013e18ac316862f0e621ccc39286130c961ae432081df0666004c031838b06f6303c21f844f021e2e520afc5e707ba0f6c7934015800e051c035805516f6186c04f86310e261bbc5c085e71ba601ac02a809f028e17a413a838b002a2f8431887130dde18b439986b9028e01ac0af401580d6015404f86310e261bbc31787250cc218b4399864b028e0ccc009801506fa0dec0a9850f087e0c040f581e70c020adc0fc84ad16be307c0978b9884eb051c53641518bce09d2003c14700d601542f380ad01660f640a88dd307de303430d8a33013e18ac31687310e66187c35c81df000e0e8c2c08bf48747179c2f482b9044e2d9c11683bb010d077e1d1839d17ea0eec15c8b6680c7179c6e98c0d028e01ac02a85ed0bd60ccc0038013066a018c0a78c0b03f205945e9850b00a60e441e9836c82a30f640a3806b00aa179c2f483ef0c36027c31686310e661c4c35c86ef1ba6077c0a88be102bf17b42f5815f09560fcc1ce8a931d420ae41e9415f98362ff41ce82b907762dba0a8c055028e0fbc1ec806b0c36027c0a880030c5a1ccc32586310e261bbc60b81df071618cc37887150bda0ccc0af843f06fe143c2b583f90cdb135457c415f87b218042568b99183e113c5be41518c5a1ccc336864b00d638240af89ed02a1305e1ec8b81898a2fba0efc5e71ba618c438986ef0c5a1ccc35c83d9028e2e040a881df098b131425541df87b202cc056814700d6077a0a8c62d0e66) (ReplayFast.packedGroup 6 0x52c1ed806f0186396a0c8c0071dda000c5a58b41031e14dc5a8414b977214dc5e14115822a2ff2086c02906e1027e2f385e91cb1001e0178191181a000c5a380730bda179c2f481df00de2ef40a28ecf17d238cc0cd85af0b460b640aa800717ea14dc519825d02960f6c04f862b0c5e1cc439286550c8219841c98c01057604321c9c003168e04dc607831d899606620efc2b904ae077a13ac0451b5d077e115802702c23b640c04191805e38cc2d785a305b20cc40c881e503bd081e2c3827883cb032430341df8bda064409880c900e617a40c08161003601920cdc05700b22e3a086c10d00b2179c06580111c2e07ac0588b78832305140aa8e3300e6000c59f8b4b16722cd402c825100de0af40898b5107c614dc5a08eb91dd20ae41168b3d166602ec01d807b072e27c2089c06f00b2000c2f385e904ba04441ed809f0c5e1c94330811303d6066c0d0822b1681044e12e81de805f044c0178eed03ce063e12c85e70a363c020afc1a303a9044e0898c0d005e3bb45fa81e5146614dc0018b47019206445de41138226081c0c78003169600bc0f28c1d1dda2fe43b68e6902be0f7c13a809e831f015c0c78b96840f00bc08981e5040e03241f680650a3e007c1be42758c621c4c35280c90c0a0ad4032801d15c1081e776800316a21a9c5a041e5822600bc12c85e707e23bf2089c113181a30442458c1103ca2ef2089c02f1dda044c60d8b8317f1044e01782071dda39a4198831d02262f0406183db0bda13545f685e70bd209d40898c2317fa0c0429b819f0f4e3a8c10a41138bda1354245811307462ee2103c02f1dda081c2c3839284eb17a45e58bdd176a0c04245827487270cc418e80c904b23bb42f582790c0e091a18ec2ef1da9081e0018b4106020c720c7c18b1cf1045629b8c22810f18c404f402f8bce17a401780a9015e021c5d48bab174601bc02c82510c2e079c5d88ee90572089c1f18ba116b208b401d83bb00f602ec5cf4087805e02bc05480030bce17a40438b47022a081c5fa4115805e021c6068393146614dc08a818f1016000c5a380a30323181c60685ed0bd6179c5b383d302fa0eec0a8c169109504560c58114810f00bc05780a9000616bc2d185e70bd2021c5a58beb02a20b645cb82bd03222fe4103c207045506462f48b64810f17a401780af0bce02a40c8822b044e08b415c8ee9072601ac1038086832300bc2d785a302a20b641c98190841f016478141918322028c303820e82a300bc0c581510bda13540018eaf169e0e8c59c43938c2e00ba107c5ed0bd617a41e9817d07320c04107839b057a2edc1c98b60873717a45c4839316a90e665dc8be316c62e441dd8169057a20921c9c169077620d218ec5ed09aa000c2f48eaf169e2ce413ac4c71461083e2f385e9137626e41cb89b68323000c5a0830104e9051e1dd80bd1d0900be00185e70bd200bc03a82570456051c1038b36828f17a401785e700ea095c1158003028e081c5a3414780d6051c2f4802f0bce01d412b822b044e08b415c8ee90322081e064809c8323000c5a5808780062d441f18b3f00b2021a0b1c5f7160905460958330828f00bc1f785e704ae05442be409d803a0192043c003167e2cf4599825100760eec05e807b9df2021a017ce690bda02740a381e7032200bc6068a330a6e01ec29081159cfa081a03dc3ed02c500be2d785a305b217a4180802f17d6304c5cb402f8b5e168c16c8007060209d4064802f063a0af43538b9a805f0c042f385e90f161e344dc89bb0732122c0ce8537073603445f88c2307da068425e843f0c02045432186410e261c9430486710c9a005c107814d005e01ec116816501262dc218ec6a717e109d600185e70bd22cfc59a8e3f16a106460a381e70b5e168c04e82d917ea2f8c5c882bd171a398c4f841478b5e168c04e82d9000617b42f5825d028e0a745d48bab166e2e8c5c380c9057a0fbc05a8071032215920a3c09d04ea0fbc5c681468637183425e414784ba16bc2d182d90bda17ac0a380c9016a01c41e9831b181a39f41c98b668637179c2f483010f1a1e8c3d4879d04260e5c15e8bea828f16bc2d182d9000617a459f8b35168e3abc0a3427584ba16bc2d182d9000617b42f585e716822fd45fc8be31722032415e83ef016a01c43cb879303230f4c1cb878e813b02745b581e71cf206446068e7d146614dc103cc11177a07a62f685e709aa131c57a41919cf2079c18081910d4e19940f441919cf2064471741e79c360a720b1c163181a2e0c60d41638bda13540b18c110d4e308a0b1c5e7091638bc5de8a33098e14dc57a415f81862efa0a5c0c31779044e2458e2e8223000c0618b38813b2fe404e8bff07c62f8c02c8ba5000e39a45dc8e311cf22ffc1f18bfd0916237204ec25d00062d040648ba517f217b45dc83ef16fe02d426a8bfd0916052a003c007049a092c5f44007895a2fd2002c7130c75000e78380c10222001400185e904ca0cb41618eed013a17a4003800302220cb402d8bac800f17a400180071b62179c2c08ba50416081c1f7857d1bd609cc3b3409d800a02742f480730006058c06580271ca205940888265065a0b2c15a8eed00aa12ac2b480a707b201b472e809f03ce2e2204ec111000a000c2f48265065a0b2c7768007175639a45c38003022217a419682b5000e)))) (q (q (q (ReplayFast.packedGroup 6 0x64a331c3ed06f50ade33182b6860709fc18146b3877e0212356c49b086d1aae018805e8d5300ac0eb46a7821e243c0f546a5866e11241bd46a3866e0daa34fc02b06d91a562dc85f48d27107c076468f9bb20742345c49b0be91a261f7867d866e0df233cc5490cfd198e331858105c918b631685648ceb3b9c03046718a1619be19b836e8337059c019819a8cdb132c0c94665867a0cec2db43cb879617d2330c68b0cfd0b5e3378e6f0a8d0b3e16785a905ad01ee034807a8cbf0cfc6e7465b81fe36b201ac24d0069194e0608e2c8ca30f7473f464f80d23b8a326c5e91bad000e0018eae8557013c15544b7800612da02fc05500bd018602a8060842301b4108415380d6054a041c06901050e7e037839e83d701640f5410f80ae043a1cec06f07390e8603783a0810b01a4042464b8e561c72324c72b0db11916395868e8c871cac37d46418e6a19d231ec7250dc118e63928638802f1cc400b463b8e621ada31ac6ab0d3d18ce35586888c631aac33e462f8d56194a316c6f50db918ae37a86d08c4f1bd435e461b8dea194230bc7170e19183638b87048c131c5c35d46078e2e1ad2302c7170df9152639b85488c031cdc38345fd8d521bca2f2c6a90d8d165e35486b28b031c4c349456d8e26196a2b5c7330d5915a639185968acb1c842cb454b8e3e165a2a4c7190b2d005e2fe8016833702fc02a819a856f016415b454781a239ca2a2c0751bc50eb603b83ac813701c404d409780e2025a158c5bf05610ebe03b83ae876701dc1d945438bce1512115c0750455088e03a8222844b01d4112422780ea089a114c07504510c462f48310886f16f421b45218bce152204ac0710129024e0388092813301c404c450d8b76143221ec5bd087910e62de8438886b16f421a443b8b7a10ea28dc5e70a8d130e2f3854a895b179c2a142af8b7e0aba159c5bf05650ab62df82ac895716e42f243138bd20c4a187c5e9061d038e03980e282bb01cc0ae415b80e6056a0b0c07302c100be1c7802e813f01d404f444b80063a5a1dac5bf1b910ec619f8dc28747000c5a8439b80062d3a1ccc00316990e4e0018b4a8633000c5a4430180062d1215cc003168108560018b3e8427000c59e420580062ce20f4c0031669079e0018b3283bf000c59b419d80062d1a0cdcee700bd0646279802c829f15442fa414d8d0a04de38b8678822b156c2fa403580da0c0401a814c8227157c1e64035842a1a54327402f800e16bc2d1802f1c6600d2017c007005e38a412d85e9065a044c71e80a9013e00740378189031a3ba415c822d00ca000c09b8b34822700bc0898115029e001c197825b0bd20cb40c485e713d606440208e2900c906460018b35168a0aec59f414f82260a74003825b0bd200bc19681890336063419780030bda166c2d185e71d5e084c2458bef180e2ff412582bb1dba26ec32181490e2620ac331817b01f638d409989690bca0b8c501411582260a74003825b005e0cbc2f685e702fa2c0c00385e9065a06340c485e70426122c5f78c0703be0aec4154113800e096c2f4802f065a06340898191040a079a089c007005e0cbc12d85e9065a02a40c48113029e06342f685a30b5a07a40bd813308b20814000819d022a14dc5f18bf317f60aec22089dc840b001c12d85e90c2e0cb20f4c32f04b617a419680a90312044c0588e290bce0e4431a82730afa00040ce853717c62fcc5e582bb03ee225a0c8c48b0c2e04520a7c00704b617a4017832d029e185c0f3414f805e17b4003817d029e096c2f4832d0162179c0f48537040a15f4139819083d307a45dc41df978205a45b74191889608244a4414f800e096c2f4832d031a062419785ed0bd60e5c109848b17822fbc6038b6f057605a41e988248227000c59a8b45167e0aec089402f8bda166c2d785a30bce052c16a8191029e3ba415c817d024a00bc5a9812d023e179418c88750b5e166c1568863072e077c40e884d100e0b8c5d341df89160e5c5f78c0717ba07dc403414f8322168c2d7814b05aa07940a785ed02fa179c092856c829f001c2d185af02960b540c48e790bda05f40c885a30b5e052c16a85eb029e2e7c5d78b5907a6135426383bb072621220a7c5ed000e05f40c8825b0b4616bc0a582d503be053c1cc8bc0829f17b40be814f0733122c3a38393824a2d4a0a7c0ad0bce2ff408a814f16dd077e00381910192168c2d7814b05aa062412d80b503be0e4c5dc41df800e06442d185af02960b540c481df000e168c2d7814b05aa062412d8191019202d42f6817d03d20e4e29b83ef040907a62f685eb16c605a41e983bb108d077e12d80c900de122c5f78bfd16de01641258169017639720c8c14b000617b459b8b4516722cfc0c88ee905722cf40be8b3303ee05a44094191800e096c2d185af02960b540c482b503222e340018eaf00062d3c0f48b388323000c5a08b37167217b42f381130a6e01c40568b5102fa2ccc0a7c57d02d209cc3a0873a82970cbc003413780062cdc59c8eaf167a2ccc068803b02d202ec041814f0c3e1cc4324411380062cfc5a0824b0a6e044c5a8402f8bda17ac1e94007866200bc00382ef15c2009c70b81870b4638cc2d6814502aa064409b84590bd201cc0b085ed09aa052c5df8b971832306c261844115c9052e0b28eed1c66063c3b6819d00ae) (ReplayFast.packedGroup 6 0xbec4008b970156008c0f7822d014201dc03a8209065e04ac103851a82571e5c3a6879102561fec24a8644825701c403983530255198608582fb10022e5c1168b9f00461d3c3e1866105561df43b046618ebe1f0c055802303de08b40508075065e09e433085550ea61d1e5ca87470e7d1d4e17a87528f8708b405580a10fd21f0c13c47e9841219123e1c54d0cc11e3e7088ebe8ebf1e3c104822d015602840388019004601cc13c86610aae15342aa87c30e9a1d7c0ea8b990fd11e3e055802303de08b4050807700e201d40398c8f19d2344c68e832f04f2198468d8557057a0eec3c747538ea606e40e0875c8ea71d4c0de87828fef01dc03883d28fab06f43e5c4df09f51d3e17d8801172e2e6c3e5874f0efa08243fb47cb973e0bec4008b970cc208b405580a10a9a09e23bec0750f961df40b4816b19a11df63e5807100ea31f40b38c9a8e8f01c403a8ca502d234a2330c077003201d401185f50b7e167433087470a422e745ab877d0faa2dd43ac4b9d8032008c3a385bf00ea1cf439c874d16eb06e41048bc896af01c4039814916ae2dd40b68b9c973f02ac0548077065a001a5cdc7fb015a02a426c84d508ea12f25ccc081037a322a3c8c7910e992e5e3c285f90fcd2e566a58ceb057a350a5c9c39709192e466f884228ff7008400c82f502111fc610483971b0233e415e8d668fc3108c150877f8c661b4a1a9c353057a32f4673816d19090d4e03880731a02330c0b68c8c8217042c01080a902460d4c23f880086a702a401081230216200417d85ce82171f143cc87c50f5a0d4c085877f0e9e0c5c2f9807700ea3b5c3f087750f9608243fb85870a351f860a487da8faf06f45a347cb80e201d40398c8f1a0605b466247c584e617dc3fd477f86a61d3c05480ab065a1dfa3ccc0ab014209e23c8c1490fa91dfe76b812a8eb70bd419846458bf21f82085c0a9021604bc05582c1865a0cc2085c10b0fb504ae038812b172233540b58c9e825701c4039812a82171364085412b9726341a085c0a90042048c3cc89b706a61eb4085873f0f220524322410b8152008409189b7021601c403982c102560bd43b081490c8a17e43e5877f08da03a463b8c35197e00c405c874998060182322c07100e61f1466542c185820c5c19842c18b8a0a042fc874902920c1434c864505820b843ad47cd8b7e17d23e2cd0902da32523ccc0a901560cb476b47958c56108a3b0c5f90e91198601080190b7e16f408443538ec20cc41a987ad021601c403983170f0a05e407380fb0cc217e43ca46618cc217e43bf46618b8a0a0416f82a10cc20b023c8c79108d61e523c2c07100e612640be476180e201cc093817886a71eb401080a9172a048c6ff816500e201cc0bc817d01ce03ec0938125093e173c3e287d70f321f343c2835305ba1d821a9c40700ee01c403a8ec90d0e18ac212834b06a20d4c3f586b90fe20e5c65c8c691afe082432745cf8b9e12aa5cac07100e604a40bc4b93999205b46494b9182ce05a46404b8f82d632825c6c5cf08fe12aa5c4c25f035607c25c3c2591c492e1602680969707233c45e834d11612e060d881b30b6d2d8e0688b6296ff34641de8d1696fb01245bdc0c70476025a5bcc3871b152dde1f7838096e7095c11282790a9a12b25b8c25704722dbe0d2822296d717dc5424b6789be13fa3c9c0310776021238bc3db0e2d002e1f18537049e02f41dd80850c3e18ec1cf800b0f251a4e01f869296cb15442a14b6380ae39d25b0c05300592d7e27785d50b6d2d6e286855b0aba026a04ec0b3014e02740f84b598306036c0914b5588922d461f6838086e70f9c1b94b4f8ba20bb42554b4d818e025a5a5c321051a0c3a5a4c49f0122060217cc2f9055d2d1e26e84fa968b101422e8422968303ec1574b3f82062cf617a82ae967312542fa4b37892a10d259ac0d502b52cce2a685f495eb0bec2554373867e0df21b4c369003e0dca518c04d07860ce41b54a038c660a7a4f6c5b30a1927ae143831493bb1b2c37c84f90b2210824dfc2f5056526ee2eb82d29373103c21c453f8c2e14fa4dbc40f086d25a61b0850c921f06bc76448dd8bae047c1694897843a0c52425c4e7095921262eb811f08f21162423c6e70d9a108a082c105087520ae27584e900591a6e09b869a903b03a40b7480b843a150a403c13502f51fce10e830e8fa309fc18347bd834a08923d4c06f00da1e9e26f853e8f47101c249479d84c20c3475d479380de0f8c2ff478d803607423c5c49f1bce02d4038817c8edb013404a476780c6391c19c8db48e8f16fc2dd81d68e8313b4256473b8932060239bc49702ba006c04a473580820252399c18301b6056a398c0e1050e056a395c0c90e4b011c032472383a6075414482ae8e430cdc22986628d73153c35c419189ea064238fc49d0be90d0e1a183410b6d1c7624b83cc8e330a14156470787be1c1c6c8471787be32ea38ac3dd0bfd1c4e0c480b48e2300c41c383bf00c21c3677080848e0f14641be47058aa2148237ece671c891bee00c80648deb010c032420784ba081a379c3250169020e73080828d77063435d46f18afe15f4377c4ed0a411b862b880b48dbb155c2fa46d981a6048a368c193010a3a2c32b46c78cca0dba35ec2cd059216da35dc2691b7d1ae627385208d6f18e431146b59d36)) (q (ReplayFast.packedGroup 6 0x6fc43f4cc98b7226da1a3c02b003e0d1a663c081078133162fc89a4997f17e44354cbd8c660a925f7c28d06420c421a3c34706722fba65dc36b0a1932ae37f87010c6618ac1528595084932965628ca18bf22b625f1ce1117c5327e0df8b4699370d446ee4c9588c2216a082c49b06c60412649cdfd02f91a7634e830695ab2b542fd85f715852b5656085f915a9323e56b85f715b1321e56b8c858bf62b12640cc7f163217dc58d4c7f8bf617e45984c7d962a31e62fd8b2c8ff71fec4d24c77803e075a635c0271bf90a8607382a098c310540164c4d892e135261dc62b0dfd30d61f58263045600ac7234a7188d611b45384c2d85a6308e0c180db02b9307e3948e110d960a842ca8422963f137c30048f391e606fc58f4a5388ca11bc5294c1d882e16da60dc4070f4637dc2104b7996f231aa374c5990be914fe29f86e8981b30340a041af8fa206bc75f4c198b8e390a60bc1a50a19304e0748b4497fb0d3c6ef4be385be051a5ecc365177307342864b9f9d822cba5cbc5f713652e464d9884b8bee26d212fc36507ad06ae0d5825f04551fee2fd89b28feb035408447df88d211ac22e8a668fbb17144b747d38b862e423e3c0bb17b11f062de87fa8d6702f4359473789321cda388c0bd0e21194606186508c9f00c4327439d87b60e723ddc18702b91ede01c8be28f6b127c5dc47b385f61d4a3d8c189172d1ea62f481610052179c72780b11c8e06140034773850e0c3a3b8c54f10951dbe28b8bfc8ed303ec3d6475585f62e323a8c5e9173d1c2e035806d0fa1096612c85890ff11afe1f886a584c602d233dc257044914f629287ee89030fb435242598f0e096429e87f484b3153c2a9878704b21afc318875084b31e1c12c854f00d201bc1e083f509021c2c3d8448184b214f41fb867b0be6120426c470b86a21c2a3a8c06900da1dcc3f6870f838208d2385c3f50f69120612c848107ea17dc3db467b84b201bc034806d0fbe154c2a7876f0fba070411a867b0c4e0f041a687b28a7b14f438587a90ee615743f6470b8a7a1c2c32187730aba1fb426f86010ec514f6037806900da161429e870f0c6208ca12cc2590ab61f1a12cc2590fd919ce14682d08c0306fc27d425984b218042a985510ed1180612c86010abe1f043d484df0e16190c27d81bf0ea918063b887a909be1c2c32184fb037e1d4212cc06b00de01a403681c1046a19dc33986430dc6180427d87a90b22124c3dd85510fa507d612c81f49823009c00d81d6981f068c0f94c0d8db2050a605c18d09712fae0278108972310145f584611721301e1a88b6697d711842028444971f2fac5c78d089807125421b4c01862a08e432648af86a20d3c4574735818a1cd25ffc1a503a92ef60c38b3480f702f41ef807a903f13c4016439d866a0ee41ce4817862a0cb240ac519173115160d58544900b154427983a90959200e4018805102a06fc40b4805837206f440f48039006203c0e088048af712645de45798af202cc2bd4bfd8b4a16742d585b1035a2fee12c81f097f301340494bf5893e06025f9c49b08752fc6203842097b300e45ec4bef83a21432041c0bb01052fb620c85b697d705b40b38c9497d30edc1b543cb87920f2a5f1c16d017602125f0c55f01252f762ab8d9e97b305b436846b7807202ec35b4bd38b6210ea5e5c72d0bbd2f262f984d483b7076c1ff41a1817e03440d04bc383822f061538bbf837614025dec5590be907860178392834305a40f04035834200d25ddc5bf1b45187e298852f09ca14322ffce11054d07860348031010a188c30f8e991cde17fc02f81e11ce51ade0b686b69773157c04883d6976f042409c4bb58382140235bc0850d6e03b25d3c34f080a2e9c7074bb1880a383a5d7c55d0be919e633c829e97571d645a34ba98ad60d525d3cdf108412e9613981d0974715740e589ed055918b62e3862d1c1d2e862eb8342973b007c012802b1b3210e25cdcdc706f92e661f7837c972f09947354b9587862dd619c83ac83df06b40f74b5786ce013c2864a038c661cbc2ef49b78bd217d23fdc40f0bae16da3f4c34f0f8b137c27c458d8b1a163c3f047c3893213523d6c2eb1c191e5e1a684f88f2b06fc15186850d0e181431584fb0b22108a3c8c34f13b903de14580f705611df62b184e30a75043600d810c8ddf01dc03a86ee8eeb358c6b885371aed1d8626f875f89f61d6650187008eaf01c403a855d0396091a3a9c48509551d1e24b87468e9f06f4280474d87760ee4643447b88f6173a160c4870955019e03380ab01520b023a3c07700e215441e945658aca1cfe31584208e7b18ac2b24739893e0f4a330c521098615342bf435399a6331c0b48c7e80cf0bec400806706a519163ca868686a71f143ba420789f606ee3028684828f09f4150406780ce1eb2098c49508ea26da095cccd02d231e2033c2fb1002042c038807500e62e5c330812b00ce1ce43be87fb09361d643ab81490102323a033c023045a0064753806700e601d468580ab004607bc197874680cf02ac01181ef045a028403b807100ce01d40dd81b906a604c43228cf11ace32ac02b8207065e35ac6b28d3107c609540a3464580e201d40fc8c3b185a0cbc6308c4d057a05a439f413182620bd43be873c86a7028400c807500e6344c0fc8065188904ae33085f30216) (ReplayFast.packedGroup 6 0xc4418a84b315e626d4597895b14160c942a284a50812137c0e0827d0b96048c6a4856919de18cc15d829e9ab315945834b3d9ab2041c59e4d598bf2301e2b286d9164615946038b1a9a2f0c847024c078aca256c68b8e510aca356413d85a1051a350c76f8c7f0382282c2d38aa9180e1c04319829f05ba23da6accd171ca215946a18edf03822c1c6ac8a0b17de051471a8aa91bea3b1271ac3210aca31fc2d38e058b3219ca6acc565160e31fc7288d431a2e1b6413e8d59028a074c47b82dd053e19fc70286e31d8935662b28b0718fe3b7c68b86d90c9a38bc00e802b1c0a2aa41d983711ab138162d384cd176537d67708c069acb155c1eb4d4b882a2d7a68bc5651949344e30783fa98f330ec5f84aef84fa0b7c2a487270bbd19e613e82df0cf119ce17786728b4f155c6b345658aca1b6458685650db217a42fd8b211e1635922b2c5a70eaa1592548c77f084919de773867e8acb159468986771c0a2b9458a8af9134a2b1420484df15ca253c4fc8a970b96070413e8e43180d1e9e3d38b148cef159468985e9093e3c1c63e8c8709be2be42038e050ff62b944a789f91e1e172c0e0827d0cee15a411b863300f20a9407381808acb169c2b248f38382345a2b2c7551a261b642f48e0518f23c2c7888d4b11e63be413e856491e72a045518ad315de23cc2318ed88acb137c71a856515220fcc5344565880e137c2e5845d1bea15941cb8cd09e232a4c4cf8add13e22c0c55c835104fa172c22e840509be159271acab5151a0e5c6fa4c798bf61fec63c8af115ae256450481c104fa137c2e584051e212d9e0dd8b6694970d445254df58b9610246fa4d5986a20e5c6ac4673851a38d433947a795f22a5c3d38ac49d07009c7414f0f93f22b9478789a49e23152437b87ca811b02345fa4ee39dc62c622d3c49d0b4d3c3e2048f0d84fa172c3254f09828a05ea6facdf51b2d169e3d985a71e11345e68b89009e17127c7834f0981fa121421b4f078aae1a52782c1c1176a08d431887009e0707043b04f01824e05ea77fc02b08313bf60e08d0892eb0d3c4ba47a7872e0d445f88c1b0d9e051430b87a706293ba623487e89dc31b8c37b4ed986a22fc4767cc3b0a011b6636c8ecf1ca30a1c5a046d99ca23bc436c81451a263b6473082fb0eaa0cc45ac825b0a520bec63e8af91dc2101c37386cd04f2032409c81411d73039c22d84228db3344c76c8e611ca23ba429487fb190e2be420382fb0eaa0cc412d832504f20324063817902fa039c36c85f302823ae422d827b08461b4c3198e090549394e72984589dd30a1c17b8ee88fc309f420387e09ceb00ac73a4ef18a52321a76cced91cc23bc47674ef9939a0fcc4e34ef18a523bbe2fd8aa707e62a1276cce611c0a3b625a0c2f516813bb61f480629dd710542db4ee98c9a0ab2773c6e3091d3aee3718eba9aff09f40dc8d7e8efb0e5c3be4ee38ac62c42770ca971d762be275cc3150622098475c4ddf8696377a76ec5f915f119ee0d2867a9d9f350c7308ecf1db317e47384ecf9d9e39847658b1b15f2101c76f89f914ea3aa4640827d0b8a11b45f886c90a92138c768c52316213b3e7288ca49d970bbc75e4ec58f462aa41cb8b2e9d7b0c841984ebb880e366a75ccc17044a3ac600e802b06d53abe101807904693aa654b834b14e93a9e1ae850c9cc717142e089d484bf127c2ad808d04bd2ace562846f14bd0afe13e85c5057d2aae0548e628fbf2aac3ef8a53156539d601384191ce93a8673e830e95572aac7518ea095572aac561846714a93a8e230846d14c13a86539845f15c52ace559846314b93a762e285c113fd3a6e252899a9d2f031c13c4e958bf62a0a747c311062601d473e4e8980e601d41894e85818e2e12741c1591c5d39fe4a38ed3128139f61498295005939ee05980a704f139e62e185c513bd39de076876b032539d62dd85e9052613ac2db4e51893a16ec2f485f50aaa141c7288c809ce32aa41f98a869ca31274728460b80ae182a150c4030b2a0a8421d4e6d86420bbc3394e6b83720a7a734c3ef06f5398e057818d1bdd39862dd855b1acd39462428e509cbb0ce41d94e5b888619243734e59828a2fba3acc58f0eb1395e02480929ca303f421e4e458ab226da43fc1c110fd38fe2c982a49c7b012471dc0c7012538d62a2830e9c63126c046836307ad38be18a831104c2089244dc2df05c6226a716c5bd0aae126c4db4e25893a03f421d4e238b660c3a6f8c6830c860a946f884fe9c370d3453a4e09929e06e44744df78ba616da6f8c34901ce10ea6f3c207054d0d1e2aa83469bc72aec49987d71199305e60b82249baf15541d98273068d373e1128dc9864a0c3a467c1b9119d370e20287e9869e1fa439fc73f0dfd36fe24c8db182ba0c526d6c34b183536460ba82469b172c8c6c0c5f91619305e2758c169aff0b7414f4d6b88d20d3c2104d678bd2368a6b2ca7907e62a726a5c98507e625f26a1ccc5136927761a889dc9a530d3c5394d1d8a5226aa68dc34d14bd1e9e10187a69a2f06fc4414d13851a2d2c19085d105e215141684645880a19122e4c27d0b921522685c5c112cd342613e829e9a0f06ec1534d038c8a051a67cccbf10f133ae1018b4a99d321ac1f9884499cf1d646034cd584fa0b7c14f4cd3880a108a525c34f149533461a78a5090ff))) (q (q (ReplayFast.packedGroup 6 0x3c743f8c01d005632ea310c5551bae0d1c273814b19760eb400e80b304450676066810e8297139c2aa85430a4215c41a383ac806b00d40a585550b76127408385f50b5a16bc21d850b0561052e01a814b0396012c2aa85bb033a17d417fc5af1681067624f8b4c829700d40ce85550b7617d40a585af103d06760bb89be806b16ec01a85a704e63a146f841719ce22c6a072c3f3155100d601a80e50b76155424e85f50b56143402689691e6503962dd8555006a12742fa8e010b5a12740b8850b087500d60f28555006a0b6c0ce80e50932127c0bb817504e60cc4063826f170a025c286801d0b66139c3b7822905fe3c92072c555033a148c01a81e50b0616ec2fa85e70b5614340268a31000e0e4c063806f01ca12fc13980971c72161c0f08111076e0ae41d183db0f62093c0f4805703b5039651880070b4616b416d81e501ca0e643ef81e103ea1ec41948e5281cb28c41c9806f000e16bc2f385ad0912039421f8e4104e6077c0bd8e390b0e04a408882b907460f6c0f4824f16c50676025819d093e3cca0cec04b03ca15542dd85f50bce067413981d10056068c3e18dc103c106760258f330b7615542fa804b006a0b6c0f2809103a200ac0d1819d07321f7c19885af1c2a05040c48e4c833b16bc2f384891c2a0cc472681e10162391a01ac165033a052c24c849f02ee05d401a82731d0900d62aa852303ca14342d984e909d6139c1398229006a0cc4137876f02860bfe2448e150272047440b421184c208aa01ac3b303ca08a419784db0b0e1dbc17780350276116c0cdc12f0fe2256a097ce9d0bbe1ca436585f91e4d00d6177812f006a3a0c10882ff1a4631c46bc8d410336338a17fcf1f1c0a3a742ef82ff0e521c6c2fc8ca5080e2be2108cd1f18c635a469d8cdf033707e40cd40359d0635346a38c7f19b6343c01a8d56829715540f285bb0bea16ac180850d1462052a0cec1e50aaa16ec0ce8499155e0c043108f3c841f14dc108419d9dee07942aa85bb0a463cd40bb81710bea0c0415c85a30b5a077c0b282ef026a3c04607839903d208543ef820f1ca611640c6819c9e6b3cf424f8f349e7b012c2aa85bb0bea2e940bd8f3b8056009c6fe8e4101623ce672a80069e6f0d141d64f3580963cce0638273012d36b65438ad9155236b45834df18bd215542dd8aaf0a7e139c286804b03a237c46ec464b8146192a798c11f1c2a26ec797c26503e13cb60b881429e570fb41be4f1f9e3e256a794c4e70aaa1dc429081a51e3900d606780349e4f2be45628ea917e13c960bb81429e0f22e4469846911cd1fc65058a47165e2aa43f88b068233175478885b681cb122408c80ef1e0e0392791c3371e313c860dc8ebe9e3f2cbc1048a469e3b14842b982229237247c235891a9e37120c26c4f1985120a2c0164f11851e3c4278bc921129a11a449c4f1583160502789c94f129212944a14f11852200b2133c26703e103de07b82b1051200b2787cb151e1b2a5c1cb8af89e0f036c09c4ef98bae105c14885b69d8b12746cc802d01ea10da741cec515673a0c5594e059c0a28e2773c13302f138562eb8e148e73024439c4ee181f60aca762ca8715b211a458d4e8388da11ac53a4a1188da284273fc0d701b216da71ac49d0301381650c83f3143d2c3e47381e3161d37d613580b49be305d42fa46f386461bca6b0c5530bce2abe24c85f494cb095c13c49319b761d9c1d28dc0923b24c42368461123924c649884671235296652c846d08c2299252cca5908ce2aba6aec45b09b135663de8772977f2efc14f4d178bee2822677c5c315e1339e2e28a0889a312642684c7f9a9a357429b8d60980f0cdc1bf4b678e52177a56dc407080a2b6a577c1c112b515a61a88568920f241c29f8aab8932397a4a3c49909b1241e29f849909aa241c1f684bc920f055c555481f85b60ab236cc2f7066119e630686da8c97029c25e45dd890e2bd22b4c34f149d15961a6874e8a7f14fc36c8b0d0bf214fc2b286d9164514fe2b28edf0cf2192c2b4853f051a09ec2b285dd1902253c4fc8e2d03820b7c54b8e1b16ce0a7a33cc569103d192e2ee8c070ad214fc14685a104f615946528c81129e27e42d381c105be339c54b45dd8a7e0a1c2b28d428ad315a42fc8c071bfe301c24e84df0a7e0a3413d85650cf2241c4a089470b96102432586e70bba39fa33cc5650a7e09ec143828d09be301c2da8679093a07046f886e7160e31fc5798d971c5a0e5c5544679893a25b44cc85cb133a102432586e71da617760a28e008a7f14fc2b4c5651dbd14fe2ee8dff09be15a42ee853f0cf2253a29fc56516962fbc101814519022b9457c8e2d08122a5c1cb853f1b3519e667781c115de137c2b48e7915ca2be44fc84090cf12bbe2b4881f8aca2c6a3acc75909f51e9e2e985b709df13bc40f45dd8aca177476f464385de0cc22eecc0719de15a42b284df0f4e329457c85dd129e356420381c10cf2190c4fc47a789be301c67785690aca32946408af90f4e169c2038d1713f217145774d599d462b12677c5691682269259ec35b087519ce01581d48ad317e42b446438642175c3394569980e37fc6ac85650ad22d2c5f78545028a39b42ea8af312b62ca476986e70c861f5c47b45699ab2159459e8e830ad226d40a28af31da61b9c597840909be3c3450545698c9a) (ReplayFast.packedGroup 6 0x139c28646fb866e2052353c6fb1f3d083e127820e863b2e0411542bd892a10ea0f5c189024500461ed8335073d003e02b82bd001e3a047498e9f002207aa007c00d001e1a9a043c06f010e15b418e4fa1876e36aa7cfc0c901692d863328b60921f243c7634d2f899613046974f9d994a32466a180e919f10d4e6488352888f113422385b696bb2f541df8b5c9f37256c7ccc5f9129d26ee78889ba9f2f175c22c437180a60dc27cac0490211183e1dc860f0a6e1b0400a839e9e830144084460f87723d021fec60f07f93de60268f78908f101c423848c82b703840ad4f93890e11fc2594f91881e37da641c40508c2108a1eac55b07a92e3e5c78c8299ff01c4039849d02f90f5624d836107a91986139807518c614fc2d98c350cc1333600c802303ad1bbe2a986ee9983157c6d146f18de2146a095c12b1981325e64b8cff02d633327c7cf21029b053466f4c5f82d63262330c0ad015601dc03a866098af315c29b8c5e9f1b10c41b749eb80ea01cc4f54f8b86e60f4a5e9c49b06c22f4c4b44f8981fa2d227c3c07500ee1ae25dcc55d06ce2ee27c2c2471f07031c04a4f8189d607144b44e718b7639c27bac3b50296013c7ba476f97121dbc2a14f7f8be2397a4d0c5870a61258e2dd85b90a61252e2fc896291fb1684631806691c722344d081bd11f91aa602986a906dd21fe43f894b0372238a346c593053d1a06340868c9efb02fc0304e439c8613e27bdce8b0f6d172626e85c89d1f03047474ac390d203a45614f798b7616f4337480d81d2203216cc5d505b10c1e13f8209060d3dde2a984ed0a853dd610e822103a91c7e2de871e9ee706fc16e827d0ec13dc622483b083df09940f7469f803a1a7a04dc04901353dbe24d836108693db61f883e90e81303e0c38c0e9cef17cc0be4911819a39da47cc49902b9031602080c490f7244447c81bf10f53dae79c8339000d212620788489ed304c424a84751ecf014421a4df39bba10146f94d05823e04fa665c3f104d130d62768c349923332c648816b1a09335e24e843a999f15bc3a04ccb82da3242646c16d02ce3232661c2630455327624d843c98f7327463d4c839906332c0b48cd6993b330c0b48cce992332740b38c90910323b444881c1110115f60dc81bd135109a6134857c9ecb00941b64f638bee21da087c0d1021d3d865c082229c27119c2e182e30bbe384c7354f5f87d22dd27aec5db0a613d6e3d481de9eb300c403040df82621254241814309a604ec21b82ef0316037c0914f5580363d527abc28106093d56014836c898b13147394f53892a3c6a2cbc5970c5119b6061866c9ea30f9c19f83829e9f074c0af8f4d850a0ba402782ae9e971dbc5c3850c9e1f153c7874f4995a6120c58a4f479596120c5864f4581d2051a7a1c11f02811d662c587589e830f6c1fe4f3b9e3200b407882ae9a1f0bac1428d0f1e75041e0838e0c99c716fc6714f3f8bce154434a45718ae2150a79ec2e90e313cee1758f309e6b122c68a43118622168418980751ace15442af8dee842f087c10b853e9e67147c33e4f27888206720d9c227044606cc2564f2581b61eea787c4e70a85144e0f185129e033bac7644ef7828e3bae3bf8b449da705247694675817e19d2761c27f0a913aae405821d1c45202e2a9880a8ecf018c2ab87669d531eb40eb4c6b85d60aba61ac54d18d52f662af8bd88a83150461a49698ab625a2383c5e91e750b062e882f30581068602b81a087a30f6c38343cf87a217cc1e74e8f870e00dc0304e85997614fa6fac2711be939c62ae89b69c3b1be42804e0981d23b22702c05106d5300e2418c029c03091c135822a9be308e45a54dd7815e02c42be43d580e201dc1ea4dad9e5611626c1c12105a935e608b82d4818b031404b4d69880e10926abc4131bf935361d980069a8302c403180068fe313ac3f84d3b805a05647474d238bae3baa136c24704da08aa68fc1d11a1f068c70a4ce3850a2d7a66fc2090461336e02781d0997717a45574c7f86c20f5a638c35f082210ea635c56f0a8530762e98c1c98c701cc03a83148fe315543f84c2198d6088a607c18d0621095e12b822696e717d4761817c8d67095c12e85428557095c111412f80a638741b54035806a1554097849904e60aaa097c035025e09cc2aa849d05550d1e01e86b2855716ec2fa85ab136e28c4155850c825f00d42aa85bb068e04bc4db85f504e60aaa5b1c1a504510aae0be81811e763aac155833082970a1c157412f84e63a0c097803502962d0407d82f5051605e4198819b830a37f20a5c12f093e0d1c0cd80f903a23bd4015814b07660dac0b885f914722b144a78f0f162a3aa41048d828337127c0978347006a05e43c68dfd030a2dc40a58dd706620b6c0c182ef1842148c0cd478d804e1e32097c2731d06394429f84e7093e0d1c01a814b1dea0694027852302f20514186833105b60bbc13b858716e60e3c0978dac868f00d42aa85bb068e26dc2fa85ab0a1a28c60be818100e63cec06a8eab00a2001c19c802c868f0d1c40fc2f51dc118861d984e9067214321a3c49f006a09cc518833104ee0d1c310881f02e217e44d288e91c123c3c1718d50903f207c3b84347893e155429f84e702961434110830d0b0e2dcc0bc834700a232ea518ce83093e0b6c291817105de04ba40fc55509ce)) (q (ReplayFast.packedGroup 6 0x10d442483371e552a3e788802d09ea1f02533c0191ec927be42b846d10892676014801f021125c641d82a68cef052420386771d91180e0558f110c0520ee4b9883b01d228a2338c0530ce1237e6ed8f408c07175c30189ba8d5702e43554837881e2cda3cbc5150cf91bfe2d982648c2309fc7de454b944a20dc07489708a73033435b453584a209346b14427884e1dfc16944f98efe0a92221c5a90b4216bc2da831c81bb03740f5427b81c20582072c48301ca0a3c22185f913f209ec22d848308f20ec40728289051e16cc73481b109860dfc22185f915ca39e420d8af91e92269420482df0bbe1ca438d84df1fee3d1a221c47907620dec1f685b31cd203940d884c306fe0a3c14480a7090a116c13d844309f2152c29c8a7f14ce14d44e2453988f20ec4734837f06f6029c1f680e5051206c414785b30986110c22d848509f2152c13d85390c220fcc54789cb0a6b172c29a461187e62a8229cc479076239a41bf837b014e039414481b1051e16cc261844308b6121427c854b0bf614e437f8b2a8a7339a41bd83ed04f62bcc29c85348a9712142d984c313de2c0457d899d1ee6237a27ccde10a463a541f985fb1549110e242847909062bdc5898ae314e627dc20485cb08862c2c6f085231b2a2c5a221c483090a29cc13d85b509be152c30284f90f2e0d2454a8be117e5039623c83b106fe121424180e5199e320207bc5c513d1039676e848308f212141bd80ad1fea03946c384090b86116c76f83ed016639a42d9827b0b6a03dc25285350bf6110c308822b044a1b5c73e82730e363d345dc84df153103de76e848308f212141bd80ad1fea03946c384090b863b7c1bf827b0b6a106c07b843b06923fdc7a384df1c853fde29185f71631361e2fc8ae48dff16bc36ec5bd09361b72072cedf0dfe0ec41bd80ad07da2bcc0598e6908b6129407286111b0e378455440e58b6a14e45438f111e9a03926c3c4a5081209ec2da86110a6a110c11586d71cfa1c6c7a684df153514e62e58a0a8a6b102425284430dae1b9438d8d970a6a14e46c346118812184276ec483090a3b745834ff581e604040164be1893610c408080fd079e2f841e64def9d1237ba7f4ce811fd103de24e80f69f2316f47c84a318bd228c2008c3b900213fc62ce8ff09797179c5e54b3d89362cf2330c7850cc11c762ab871c9eb302e47ac4ccf8a9a333a7b4c40f1ed138de0c18e369e3b153478e426d8ab209b21e8c3d907a138d607e8e3491e70a5c47946b38a9a1aca15fc2df057d3fce1d883d28d4b12b429083ef0d49381e0278e069f4f09047d34ff18b4a16cc2d589ec9fdf30ec6ee4fed8ab21c7a7f4cfe90a7d3fae2e584dd03c614427f4c55f1acd3f9e09b8236836b07b40da45138b96144a247c4071bf2123c784c0e71e113f961d881129fc713944b44af58b9a2bd27f0c55f136d3f7e2de8b389fbb125c26c457f81d2109a27dc4fb03760b4a2b1cb291662158c59742eb85d63cec07f8e0c84c7148425682630afd3f6e24d84349d4b01b47524f8d80a23e327ecc78d17d537de2728df685a709fc152426585a60b5413281ac9faf0bdc7eac2ad0b5212aa7e9c0c502713f460df8ed89d0315446b348dd86420a3446e4d1f8a9e3a02022c11f1c3e01147888d1e9f9f343c79e4597807a0d542cb80849c7f070437c8e111c7e13ea346c1c10df2384434684fa9f9b0bcc5c644bb831612ea7ddc5f711ed33f62ed8c80977f09fc5df4c7387d23eea461c3bb18e522d63a68cfc915f22bc45a88c297070d0c1bd497786a225da45acb83115e0d2c45a48af915e2e0a786ce47079d1dae17a82ac8cdb19b43b5869298c303646304de7895e135a5e5c5530d292cce06a815c8e5b012404a40f781ee126c396848515511cb607b872d090a2a1a4f6c34306fd1cb607b849507e61bfe2428b1a81ef12542ed8edf0936125407b85f91e1903de4f6849501ee3b6a313c1bf1bcd03de24d849501ee0f062fc8a9681ef10bc22d85f9092a0fd458c80f7161a137c1a687970dfe189c1e080810e5903de24a83f51632148c58880f70e5b09cc4a740f78b8212543f3808111d21cb44d287ad01ee27e40db82e116662f2a396c5c105c606e42ef87290e5a19047088b33046a3c844fc8fcb84062d2c51c4fc985c62692674c2e311d127b624d884f092a33a207bc5f301ee27b415848058056088c114826310093f0e0df8fc3054d3f1e013801b03a93f162a9821d048d1d7e2fc875f0bbd2cce33481e303fd1b862f38b328ae715cc3704fc19e320ac27a6c36317e51f6e7a68f3c8ebf163c2c58af91f822bf43ed899f11c206fc171875e9f8706ec27e47db8b862b742e289f10b822bfc7e087db023e11f47df81ed1e7a0ddc1758ea9008b013c022813e9d5300b40788ea89f83170457f852302c53efe14282eb1c293ef60df87609f770ce47234fb98a8a0b627dbc4a515e1332e6ed88f8975f16ec5d740018bce332c000416b84fe070418382090e1e05ac1524fb5881e3dba07bc35f06ce10cc07b4fb38aba14327d8c63901d9326e2308c9a9f5f05143e84fad831a12ea7d5c553043a14827d4c55f0e713e9e063804b012e368c1c84fa5878639727d1c18502f11c5606187149f3f15e42bf83eb0a413a7e14382b085db0a1417682ae9d272e1c76a85231e9d06b60d681f09d03) (ReplayFast.packedGroup 6 0x3d61ea836101e931c65e983d506c2126c2ad8c7107ae012c74a8f810126029c7238de096bf2d7c277811881e70f545e9896901e6040441542b185621d5c0e58ba3055a03fc829505781d20a9a7f0c4891ae53f0624d85bd1fc13a9e2c88424966b01d403882468563072c2af82b1166a16cc7534b3583961d5c1588fc10b662f62398c73116692ab623c840f1fb5288623e8fdc941f283c2338a2094af2ab452b505588ce370a829c35d1e31409e2ad861e883b10743e25005837e342278bc29f0b1e177a754c5791b25244606189109ce312747384ea189ca409a740c49f1d013a4e1398e929d13179c8024a318bda28c2130c30904c1037616480dc967b104459e491f8bda0104021818092373aa40eb460f87b6183a128c2e30c4d003e128800e90a3214478b48539d123a82428c91b123e11bc499446590a611ac2328850921b3774486505186ee3c62827c34f069a286a826c5db191e11845784cdf8bb6337a825d04b14d2118452f504b88ce11b455a4bf581122fd2824c4990e7603540be4e9784b63a5a823c10302613fee0c68e4a969b09045a64c8d828232340f54ea395e210245824d018c6635fa646c14301a6050263dc5e91ff5294e529846b1d45317e63d8c8d18be3402685c5c51a1503d62d880f510552e4e2038b929d3f0ed41438e9e82b7056c0c28b35966a0aba822c0c303b5410e4fc846b13b5410605180a71bd51dce1928772a07f164427f503d89063f7281dc14500f205f281cc5db194940de13e84f89ab302bc1928d58a06b09fc27c50338bf227e276ec27f1db940c62fc88e8955b119c2368aaca05f0c946f5502d826a0cc2815c04b009e060277dc5db191d31ae142810318d53be62fb88f499bf11bc77d4cd799be04dc3674c039b323fd460140f581ea335a64ac5bb0bce139c77c42679712099c2a1411b85de0ca408d82ce94a7294c5624853992a214a09fc047027d40a623c8fb4a04f13a46dc457b8bd215ea812c02b003e07520d9c1b30a353ee6436895301022a727b3c5f911c53d5e146832117de2d2c6118fb894c7193429f80e2865716f46cc811885a30b4416a832b0e25295e531846114ad35e600d808b161530b67b38436906f3da423a836d106d2d9e1468321185a2fba083c2e9020d2a3e2f38a8e8f4f0a446bc46998bee2c82181ccdf0d360c0a27cc40501d213e42114415882a1e9a140ca87204a0a02341c475106d0a064e3901f00ce0a0450c86831ea63b6a341cedb14be211453c8b6708b611845348fdd06d229441a88683062e1d6c139897d124603a45e14683a04e3d5c34c86831e8a25f43ad82f51bce37ac0c28d2096cf211452f85c520520c5c5b38e111e8a1d6c4be5029908a17145b386971eae409e0a48a6c85030a04812c9c705c222ea38dc3311c9606343e142819db63c6c80f89c70b8a286453c8a5f050222ec38d900d88b6251a38dc71b12fa06fc734471b8932403454084df0bbe1ca438d9023880e29b2810c091093e05f280fcb6b150d40762ba85770169406e1d88740a033082434e5017970208a280ac27d17551a761cb840902921a742494ffb9fda16f424e8ffa9d3f3a7c3264f0382ae37d265cc27f1e0530ce61983bb077232da619cd89077e32e2461c8c307720efc61950138b6a2e0a808c18502f53c6e24e8f1a9d3f05745998fc71d3d15ee24c857b0dc2241a740cfe11d02241a807c0c7013140362df86e093bb27745b3500b8abe1a52804c5bf050a2e0a60cc4dd18322d1a79fc49f1e7d3d1e0578eff814609e26dacdb50f953ae65a78eb905d9388e2af8091048d36d67a3870094ef009c77f4a5d843a388c7d5443b86ce2d5c21d456994ba15a453b4bf982b22fe2618c55b1b69115e2ab8db486b70d6c7ed438388ae17541c148c3918630c2803c55b200540162a89003892e1f32800cd2b098e35526a4c1fd03f635227ffc1f718a93ff662784c718d93fee370853e9fef020411b4dfb8dee1c0474886310c6605aa59fc7331cda2d62221c2f5020626fc221875b1c1a2cfc23c80dd191709d409c4443967e16d408182f51c1a37ec21c844302161cac09f4443820626fc59f85b50872014c14585a90f66322c016835f1fed098613084429fef3fdc4df4ff981660cb27fbc05303aa28761398530942b287450683f7142928761f983f91439322e1448b3e871b13741c648e390fe238a095cc8b0255325e39a8ead092e044a645cc9702da059c6454fbd895a38027b7c32906613d9608f813c9e93125420c4f478c62337a77dcb1714e22b0276ec57f01d213e2305c06b0c15020e01e8169010503de2e180f6996b01b4034806f19693a566cc843a916b3fd421c42eb80ee22d41754ce38bee2872644c5f7154d22d61a28ce28e9b13b42db44c58e9a22d41df8c8881a3034426240018002001a303cbeb1e8214321c6c6050c0e183427e838d03f214423a9c2f30ba21d4a405c3c90ed913d67d583eb1015086e2a984f50436150a35fc0750d7d056e0c2830b02b539e62528a689cd33bec2ef468b8b7a1a2a6dccf2b1b71247e236846b123d390e47988931b0f06f40df890097f303bc0bc4be188be2bca59bc18906612c4e71b81789617066c0bc4b0187a62fe41e64afb8b0e3c3a57bc1bf177d2b8e7b785b112d118b62318409094a18b254cc40f08f210d254ac40f08f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197473785e50d22151c0b48cf119ee002c67a46919a322dfc6db41c98a16072233dc7a9030a23e43e6467387be16a605d8e2a8497092c1298c64853b0bd40718527053a3cf41da82b31fae0bb481645639a8a32b41178d6285db2b6c1c0429d81c614a417a82731f8e0a7417682f8896f36f470342f98ac60cc214ec0e30a52149c14e804f03aa00ac1bf429d84e6038a11cc2f503dd038e17a80e30b5209d407141dd94b22bb4568845f14fd038e0ee80e305ea2d3c13441dd83ba2e7a071c0e305ea0ed479e8a7101c61dac14485b30b5e0bd41da85bf047214c40ee8c7c839319cc1b740e385ea072437b81dd0b7e142c295853106de00ac01481d501c6058414e8285055219ea14ec36f06721734363829d1f2612dc58141c983ba3b040ee81c914fe29f42438a6e839307740e482f9165612241c88c3107ea2a8217cc1c90a4a2f820e4c1c905ea0be46ac8e9e85f30bd4298852b0b9a090e53882f50f5a0a147a7812905a907260e5852b0a62090c071c5cd039216fc2f48e0313d60a1c078902d09de16dc19280e31801090e0e585310a56090c76a86910bd616bc2f682f9205a2b6c1c881e100c70f5c0314691839614c429582430392070c17382f905160bd433dc6d90ac707ac64542e78b7e0aa407885628487121c0e1829703ba391c17a82b50f5a0b9c094902d0d2237c40ad8e670722090c33d8d93053919ee34a82eb079e128211ccfb30aba08e42fa45798bee25621e4cddd127d08e6700804d07923e0a0f7c2750b5107760ee82f50b5209d40eec2f504720ab415980ff076a1c640ee8f5d03de16bc2d9857883df0bd438c85db03dd08e633d82390396202c3ad825b09ae192c13c480b99fa077233dc23905ea07742ed84890eb6316c07881cb04b609e405182a91baa142433d8e4d0f9a36fc725467b85ea07742ed875b0a5e316c09482a90baa147c16a42399eba0772119c2390cf507be244826883bb077416d81ef046616a659282b2846709d40f7c1dd05b608cc38c81ef05b609a20f7c1dd05b608cc15980ff03de14bc29882ad0b5e0ed438c84e5091215e6803880b14e1158e28e84ab8686371c5c142b1850a16fc6469008846707bc0ee82db046614c40e585090a5e16fc640875b04b6375462d8279055203c405180a7056229c46df89b68563175416a81291b524022134c141166e3032119c51f0a5d07be0ee82db03de09d42b141ef895607bc295857903ba0b6c1568719076a16cc2d782b301fe0ac453841ef83ba0b6c25582b31fae0ed438c902d03de2b6c13441ef83ba0b6c25582b31fae0ab481682610cce149416d82ad0b5216fc2da85af07621c640f78fd708b60ed455b82331176330c46bca6d1cf229d2119ccdf0466235c661cd491ffe2b1a255c4ab0db1315e54285fb14e912ae0ee82db18b603fc62b85250956029c13881d500560dea255c25b03ba0b6c62d80f118ae173425581290552330c50282d49b27151c0f44cdf8bf6370a661c25b04f207240e18e2119860ec40f04cc38b9a16fc5c185bf191b0d0c6e34c5b855e037409c4c5783ba0b6c602c6d90247048c5a78c8c824714ac0e381cf0396096c13c80a11e7600a405183910cce1424282850b0b7e048a5f0c52b03961b6412d8279014e0e02091c5e119be3934091869502720aa42db84a1068a0f3a5bcc387195d2b1e62b8c5a954b02fc0cc46f780a2014c15945639fae04cc15943538ab61a2a119cf81163107760ee8667154a407c333823317c22b62119c2f50eb6199c37b8c050ac6401c2728ad910f22bcc1a980e701fe202c11946f7991e2f8437b4aa583ba199c80f81dd08b6199c29786f709ca21e422d86670eb60bd41a980e701fe04cc180900715b2202c1198af290173e0c17a8ba30aba072c1588eb1076a330c1234233880a108c367813704660ed40db8aa91fee256a119c4230d9e04dc554895b1e3e020411946f7991e1bdc3f48b228def101457942b185ea2e8c2ae81cb056209c45d7836b0672202c75883b51f79199e17a82c1090e3a547ea41dd83ba320228bc3f31549077617a81dd1fae2bd42bc82750a2e3b8c6c98c6f14ea0e246038d8e8a2f07742fd8fd704ea2bd454282f50a2e2de4285852a8a2f11a42318ab083bb0bd42df845b0dee3cf43d682850ba206dc099812906020b540ee8b870a2e14942db84031d5217ec54288d703fe199c37c86cb0f963ae456346f78dee21ac37b887707f2211237bce8d0dee149422d8ea994ea370e5728b0d1b862b1237bc6d905ea1bdc7018287076a0c940788ea88def1bdc7dbc5fb15093e067db8b048def14941fc8b210dee0d3c56b4e8d85ea3a347018287076a03c481683251d5305746004e8d8af214ac17a8a711d522e8c2ae81cb056209c407f872d0a060dac75883391f792b6e0598e8c956f06347fc8fac8def1f1437b86e3156e2b6c7744ab7956228947698ab69dff01c403b83ce9d530d4c36c48eb870e34f246bc8d111d6370c46b4e479c8e26c22b1c5631d51391e7238b9f08b61d547058fd71d2b09d417a8c8d0eb5391e7238b9e86a7052c159815b07220d4a723c2f518fa2bd47eb852b0a1609d45bc8a8098fb121c63e4de1869e3b3c5fe4cdf85ea3cf43d68285038e04a48168f2f05a929be2fd8a6e94e30cc4725825b1dfd296e5388cdf14b50f564158f110f81) (ReplayFast.packedGroup 6 0x2c2c36c40f1903e00be17a800b035211ec07885af055a070c01782f501e20abc00541c383962872017c2f5005e03c607881a905ea002c23e8f4281e303c4033827704de06a417a800b066211f40a08de70e2503c617a800b035211ec1a281c303520bd400580f108fa050a078c34500ce06a417a800b0b7e0aa4027875b04b609e405182f70b3e11f4078814109ae11540ed42f797fe3f1c23e82f7102d0d160d483ab05ea0ab4005847b0a622e8c3ab834487570bd41da8a708353002c3aa83ab05ea06a400583e104e60abe2d782ad07220814157850b03ce3d6c0b485ed0bd60c641eb83bf109d0abe2d782ad055e013c0af43e187560bd40d485af055a0abc0058531039603c47e7879906ee369a031c5ed0bd6179c0038f6b00c50eae17a81a9005f16bc15685e71ba600ba0e1c1cb0a6100be1c98ed5005d06a6005875503523cf41f081cb03860eac00585d7050a1f6c2df84430d8e3bfc68782850b7e352c48d43e1801606a479e83e11a1d10062a887f703210f860d4800b0fb63cf4640852302bf057c7df41c9a06223da0d4c3ab05ea019c0d4837303920acc157839107c107260d48c8104e60eac2218e3d0802013c1b981c9079d100664082731c7a06a41b9806707560bd415683e1868a0f3a0d4cc8100ce0bd400583791bd62cdc1f08c8105ea09cc033800b06f237ac59b85d3075616fc71e8447009e0aa420081d503520502223c00b06ee0de42e9827300ce09bc2df83b5055a16d41a28f61186a3c3220acadb0661100615485bf0b3e03c40ed43ab80161d541d58c8087c3322c15943ab888612842c487cc868b1bdc79142f98af2256a007c0c3001d0bde26c84d7096223e2175c4b1095e37aa173c515088d06a60d4844685cb0dcc1e742b7983a105401642b186e62e643b8429d8bce13b47c8428185020fcc1fc88c4850323941fa88c081c710d42f9850c8017002c17a80e304ea0aca005c0fb0015095e5418a4f07ee29ca071c00b01f6038a005c4430015092e2aa84eb0a1908e62a6856f2035048e2b883ac80cf27ac03340ff84b609e2005c23905ea002c091824b0ed626fc1da828b051203fc2a682730b0e0aac0ad424b85ea153407182730662013c078858702b601d40d28b7117fe3cec81783ab0ee1052e5ff815a8247002c0918531029614ba121cef911ed048e09189bf01fe1dac144828b05ea0ed479e800b0bce199c121852b00ce153c68f802d0d2a0d742504243824626fc7eb902d04b60bd43b582890b660ed400583b10a3212b426185530445073e0fb8c5c83433e7c2a1412385ea048a0a5c3b10a321dc2091c00b0342090c2978123039e071c2f382e70295090e0d085251809068609182870016179c2df85310a560bdc27685cd02963dd473f87731b61056e2a1851b00ee0642091c2f50016179c5b8815b024614c429786b9038e0bac134412385ea1b6457a812282b72dc417a800b0bce056c298852f0d72071c0e582eb14e1056e5b882f50016179c2df86d90bc2038c09182a909da14942db824309da154c377865b068a14820a8c05106dd038e17a8c5b0661002e17a81ef0015034676d8a8680170bd40688f3d05660ab4145815102820bd406882b3055a0a2c79e85af01c616243e6815101fe09dc1398093076a095c1448ae10b0e019c79d80e7053a160c14b8489205a068456d876700160a04291838080170cdc00540d185ea034470682af05160be2068c0e30b120a7407880d1034204a417a833104d20c840ad40d181c60aa40788e9305ea16fc0688129066209a416683b103c240241a180ad096d076e0278dc50b6e381c27481d481a30aa407182730c9a034402781c901ce09bc3de8e930722161c0db829d05ea160c0a08489076212fc22b82b703b6092c4618a4d1232283441e8a4904120524622424b83f60ac469f80c107b60b920edc24b03b634dc69a8d39193234c419a80b90c1d0b9620086c31d323d647478cb6856f22dc43e88b31162228445c8cd719050ac605f8aa50cb2197474c85e51eb21c5c200424b958e230c52641db817e2a9432c8e991eb2018401b8cae81a3038c139804f039203c474985870b120a74158815101a2068617a8331028219ec244415183d63b5a068c29d01c6161c7498273009e07242c483b103c21f34158839101ce09bc3de82f50b060a5c005ccb5079e050424484bf099e002c02c80d10496230c0d0815118de19cc61741a1985231441ef80bd03b505461258059196a054415d8c3d187e0f848224151996a0adc412871707be0f740b48d2481a3034417288eb070e30cc6c48cfb1b1e34841f181a081a30f3c0fd80d10576131446388bd0fa622fa005c3cf0016151c5638c4b1856310c46181508a8f0f3c5bc85470b020e1c6b7458181722a9432c865d1d321794355869105c205a44398855109a21841a583971af50ac61c883b103c20aa4078804f01c609cc13787bd05ea160c2df829702362d2c398858106620b341a182b11b7a37122c0c2b5076232d416a85d5070205041ec8489097e002c15b80d111d60b941c38c3319f6068469042e5870e32da15bc05904960adc2d48c37188202f430542b79852309c61280c30c1503460fd82b705ca160430c86ab070e32ca005c00b189630ac61c8c4301760342005cb790016151e1c38d34801702e40188aa50cb2)) (q (ReplayFast.packedGroup 6 0x16ec24c8aaf136e084c518809f1f4a0ae4003839303c2067c720818f0f62077c1d181e905ae083a114c5db03de00d464081f304d63b2c177822884d7176c38981ef844607cc0f784e5076a09c47d9876d0e4a09ac195c55d048e01d42728fb30baa16ec5dc835f065638040d5862103c22e0421585f484d70ed42ae81ef09ca3ecc138876d048e09ac0f985230446002c758822b1d7a0b6c32643b583de148c2ed8c8103de088c0f98f57076a08a2326c5db0e2d08a629181f30016092c114442d8bb62e441718ef88497047c326847d164a05020f7c1ef1ea6176c64081f303de0bbc2aa842d0a1a092c2d98f311fe110b617782770e4a19ec2168433028519ee54a8c06859f308c16745a584e614ba0f7c67b0bb632041da81ef03e616ec2aa87f10a1a16ac2d985a51e6227b233dc47b03de07cc2aa850d09d219ec1bf41ef83de176c64083b503de002c46f81f30bb609dc392851a83df11ec1da8eb10016237c13b826f0e4a07c411181f31cba078419885bb0c9a04e416482cd0a0607ba38bc5f71722323c2c688768a8b148c67e432b8bd208641954451892a135426c84750c9508a62ed85f7172215e480f8ef915e2291413f8e12836b0a3c0da42278baa38e42a28229044e405c0d880b305b211448094713806a14ba382cf5319011bde2fc8ce88ddf103c23c85d7023e394a12bc13304ad084619082108d8f12648248c928cf7047c23e8ea08c9b11f47b242a98bf23b6c2338ae484470aa429182228553347c273854f0551167e6748d428aef116c2bb87de8aff116c3ef88df05de34122bbc2ef1e85146e0a18489023e04e2111c22319f911ee2ed852e84473d4c11185db04e615c42974223876a146c0f98ebd0bb6347c273854f0a5e3ac423d85750aee2dd411185208a371fc40f983b51d7a146a1dac2ef03e7002c0f983b50b3d07ce0f983b51a2d07ce1da8ef90bb607cc1da857f1e3632022bfc1f30c9a15fc2ae85bb0c4209c43638aaf0cf51b1e2d580071f661c9419783008c9b15fc0f983b50c9a16041da8d1f0bee17142ef87290d960d245828bf115ad19362ae864c8d231574275882b011638022bfc57f0cf70ed467e457f83e619ec1da857f0af235fc32d867f08b61b8c26885f709462a9c56b8b2d17262c1233dc1f3076a33f4339c54f0c9b179c2dd8aae88d711ac32d457f8ce60ed62ed803503e70ed444f83b503e6002c32643b583e60b8400582df112507ce1da857f13b61a44139857f076a1b1c34885230fe207cc33d46d99162119c465467ba01e23545468857127619ec56746c7876a15fc355c00b132115fe355846d0afe271a355c6ab0afe20c42c6c0e90b1a307c2ef46ab801625bc2bfc6ab0016331400586ab1046002c35585c50d8e177c39486cb0db2221c442834b0afd1b6600586910d560ed43f886c70a4607cc13985c50bbe1ca4365900f130a24044be89af1bbe02040f1899b08fa32c2363c00b0d7311b44be46ab8d220ed435586b91a3e0d244f7846d20461a2a355c691076a1aac35cc5c50bbe1ca47088f451026196c139881a8d5727bc23685231e8a1a143068a8108da171445d8a7b03c6138c28846918bee28241da8efb001617dc4d985f710ee17147a286330e5e177c2368b6a8b3f17dc2cf468b81d22a447a2467b83c606e40408ca28ce7002c5cb45a98bee176c647901f172211b42d443b5876a09cc33346659fce1a1232dc5c5140635fa1dacf530cca196c17182df0769196e005865b05c2252a332cf530bf2253c7a98edb0cf619cc3328f530cce17e481981b91afe1a143348523071608040f18b108cf73d4c7cc86670a4619947a986730bf219ec2ef87291c2235fc819467b8b8217144fa46739ea6002c66246679ea633f2332cf532061196e2fc888c8c1f183c170864d85c625ba307c89305be227a2d4c5a910ee282439480e917c5182e07488308b53177c2cfca0905be26ca03dc25300f515fe5f8857f111516062fb8a5a8ae314646d587708ad33e1439680a5045505862c3876e824705847278027015e088c091454791462284453854388da2fc228dc2ab15f513162fb8ad713ba322225bc5f7148911ee7878771044602cc5ba445d9b56333a0f7c55503de376c286445588f226e2223c3a701690a2e5a080fb05ea26fc1458331161610560258b4c87e317ec4eb43e184060f061c786b8876b17e444c43ab880e101442c43a98bee289217fc86910aa117442e414b9f8e052a0f7c2ff0a19072e0f785688247048c0e54287850e2c721a2c02d18c2034c22c42ff8cca2fb217bc5730a85098e1f8826283ab15440ea42b3862a372459942af815e373a154c3730d1212b2144cf1518190a1e51e820912a1068627988050341095e062818083df07bc564834b069e2a6a0f7c34d069e2a2a0edcd9504ad053e2f3814e83ab179c34541cb8a9a3c7425641c39d9a2bf20d4cb0715522c8c76c8ad883430ea438240f187822aa2017cb1b160e1294579400b85ea07bc0058769005d019e2a881a0801700bc17f802f05ea019c139800b03963b82033c02f1ca200bc17a80670b7e03c4159850902723e9c58940f181f600ba033c02f168203c40d4902500ce00bc17a828705523c6402584151bd63e8c19841a9805e2d0407882a905120754025828b050e06a2005c00b0eaa14c20d4c02f0a62) (ReplayFast.packedGroup 6 0x107465f445d998a07560ea871902aa276c7b988d483ab1c640aa845d03aa20c222ec72f083b09f42e284df1e8a1634342867f0c0a10742a441d59ee6204a0aac5770bb611742af859d0936075443a81551c5a2e7a0aac5bd148617d40aa8149160507562ce81d50aed16762d4845c89eb179c2af84970e8e17d42d0859d09e916a613985a88b0320c4821858d13b5117622e875919f9117638f87310eb23adc2bb8e2d0b0217e461a8a392062080c22e47598aee40f438f475783821d62398c71f1ea633122d4c5f719ce16a238fc71f0de71bcc662471f8e321c7c40d893b0b1e248a38fc577092e1a34394871f0e5e17146ae85de8e5f276c2c789c68e3f1a3439488310b8a27bc2ef47198aee125c3ee8d5d1322177c394879112f91bce8198f990b8a1a343948ab30bbd13d63f984f504e21bca348c3e91bd515de27b85768a870d3c2a1457780161a442bb8c888e2f37ec3e546918e1e15922bbc60f0aca1a442bb81b70bf240cc68486850c0a386c28045778aca15dc0e980df0e1e1c4e2fb85db1df228247b98b9e8e1f09cc0e945778aca06dc2ed81d304e615da348c5650bb608740e9432b86563802212c3510849159604c85650d223cf437bc6f719891bfe44488fb0fae26522b2c0990d223cf42168099013e3d4c2b282e311de027c348809905b63d4c2b282e304e6092c76588af102622b4479904b1dba23522b2c6911e7a027c4d586911e7a026416d824b04e6224c4cd8901130a26444be8c9b1876159235cc89b111e0b844b246918132002c30744f18eca0b8c3c4428b9ca20a2a208c2dd200906d627881b486b710441ad431b8bce374c00383ed181617b40c6831a8cf716d4531460b80ea1bcc71c458f88da16322bfc273190115de647829706a2140438086331a1215dc30582a688d717dc1398b2088bb06fc0d785f9197e10f60a48af8832317e451c4099813209cc21e40f79f8a09c4038808b01ee1bcc27a85b30322056444b44519f5613d41d6443d813e3d7206fc5bd01bd10de2ed821d84e62e4207bc21d14ba0c4c75583eb1e05037e2f385531671026604f80f71e7a0264228846b11e610dc497868d0e5217e46448a97087a1c04319829f054e163c07380df0bbd10f63e58b471546117454f4437813211ac07b8f3d08a216f42ed84371f3217e4640843d093a31ec3708a3919722c5221ec46b013203dc47984371f3217e4818886b010210f438086310c661c3c75f8fca887b159476d443781ee3cf404c8f5308a1037e24a845b086e104421e836d008e037a235c0f71e7a176c6a180f71e7a02642288f1b013e03dc79e80991126361c4c289010bb615fc23587010c6208d45c88203169625cc10489b10cb730d4296446b8aca25f2228c45111e611ac546865b0e0218cc75f8ecb143d196e668850088d71144479846b207217e41a88bbf09a73b2c51c446b88d61144479865b0d1a1ca426987010c660a7c2c7900d0bbd196e49d8351177e3b2c48b446b88a211ac546884f0b1a11b4528446b91e611ac2bb86850c0a134e28084d306a223522bbcebf054e3b2c41d44d38e2e1d3a235c93b10360d440748bc088a3224c6c38991130a267c35c8ed88133027c07b8f3d12a626ac47781b90132176c1778bcf179a1a446c54099813e03dc79e846b0bb6362c7dc89531e7a26ac47781b901320bbc653409988a20262235c86d13562b2c33d858c81ef002c07b9031013e134c07b846b1b023e642fc85db134a2a5c4fc8d7f19023dcc3428b15026e179c61a854d04061c7c387808110d511ae00580f7206203dc04f8d811f3240e42bb8a97139a11ac4c2457786a217e43a789a513f2340438040f7801603dc04f8f5311aa220c47788c9113e224c1a885770b6306ec5da40f79ea6002c04f80f70b62361c32d809f0bb60da438c871717ae2f54348caaf0b1214c232dc909125e24ec2e289dd08da248a2d8c9ab13fa254c806865a81ef002c04f86910dfe361c2d887290e321c5c389845b08fa03dc2ef4719939a26145468a5108da196a38bc3511a351c4e04f83690dfe361c6ad8d2d13de403c654857f02da2f0a2d8c6f90d1a16c428046ff903624244978901127603a41a882510b221a2a348c9ab13fa254c565865b0cf711b453c45b18b6225d44bf45b18aca25da2c0c5db0bf240cc6a18b1111e640522bfc8230102261204dccd90136329a2bbc88311de3bf4449456988da323a269c5db013e14b2215c47d09a50d9e28f8e1484cb283c2308a1082430484132432b809215a216bc47908550b3e2078479116909ae2048ec2844716c42d586fe83e72d2c5f78b89059d07be2fb904c813f027c22d822303e6176c16b8035128e0cac2ae82710c3e1c942bb8e7106ce0d7c0f7807104763b14013826a8657027c22d82d70bb600d44a381f3065616021eac36706be0f52215c40f1092047c7958ea106be038a16bc09f085607cc16b82a905de3dbc377442b9ea60b5e005809f08b607cc2ed842b0fbe047c75085f714b6155413b82d68857027c0f9904b076b0bbc125432b85de03f471a80c502850b5e28687250afd09ae348802d036a14ba0f7c55d0c3e09c4392832b0a5d027e2ed81ef006a027c6404229893a0bbc07e817b030238dc7e9409f9ea6176c0f78035044607cc15a82290aba09c430f87251d62376c640855d045a))) (q (q (ReplayFast.packedGroup 6 0x362a0d6c5831901068e1f386a48257068c133401d803a149c29281b2803b00743aa809d9c3e0dfa00ece0b0ba216e409f82db03e214a404e87550f663af4321827704de3e4c095801d0f4e06b40f28133161506b614588ee803b3cbc0d6801d0e0e17b404b817c82573c2c0468065040a0b4c1cd409d85b607c4294813f0ba21ecc7058ebd06620ca46f5886d027e23bc7c98e4f07023ab4099809d025607dc62f4381827e23bc16d828b060b3cbc165801d004e2eda145c28b039e0b4e2638b0c822b127c08a428b8e3207dc0fe8c4a83e31d5473d8380839f1c7c6a481ce835b06b40f8422990da08a44d541ad94ee06b213dc35d06ca3c42114c0e9159506ce09f81a9961a17ec590413f801616a409f828b100104fe14585a9027e26d20b5ccab0a0104fe09f85a905160b6c0b582731ea623dc64781bf203e092c6f08af282d704fc2d4828b05b605ac765849906623dbc18b830509aa0fb46f5416b849606a40d9823915de3b2c7a9816b03bb0774114416b8f961c040b5827b05a6145c51342d389be13ec36c869a84f721743598854845329044398aed206a2b420d9c4f70a5906a65778ecb148e23dc4ad88791ea6323c07482d30d0a18143a7834f203d05ae31a86330c62210c4908a7f02d6285a09fc5a91a861d1c2d4828b09ee0b6c09f8f6f04e63b2c13782771bd6074c1148aef1636256c27b8a471b6a3b7c2a6857303660fa41d38d2f035108a61398228827f1d1c2d4828b05b609cc13d8ecb129a21a44738aef146e04fc65280e905a61a143028d290e9d04fe27b813f129a21a451b86d91dbe13dc11c852c84f72bbc67c827b194203a47658a4705a613ec34385910c5635ac543427b9d962bbc27b81d30dee04fc52384f70bce16f467c8b07005e12cc0a48d110a5a1d3413d859c8e9b36746ab41f3864207cc2ea8b668e8f16a4640473181d2234a34dc93901d220622d4c2c1001616a41398fcd0ea61a6c4748c8714ea2694572872f837e378234dc72f190e17ec4d98a85037e1d1a348c69b11e90e365fe838d0d9d16a62e88e0b08b61d543d986911d961cc43a685270b522b143ac8a748b53002c3ab875912fa28645348a7b04fe16a23acc34f1bc2140463c8adc8eaf28a45678991156a1d5c52f474d8eaa1d343ac8a751bc22b923acca23158224cc52a8db5157e3cfc1fa8a888e9b1d546438fb70e8f37842fd8af08d231cc47658e0b001617443d9875508b61d1c348874d108229844bc8a13206a2952348c5271c163b2c2e887b30eaa116c005875914be25f43488a688eb31d641a78de110be28bc76e899a8eb328a45678991156a1d5e13f84dd0c5a2ae23a3c74714ea1d365728de115891d1e00587fb190e17ec3488af08e63002c721472f8bf623d2391c1491a211c7e6a48c548e33349c0fd8c488d3717ec474430589322e444ad8a47038209fc38c82d301ce1cec0bd8079028a08dc34d83048e331a1433f81371d2208dc81d8ec68e2712cc38947178522360a389c02f19c91bde4ad8b2f10f226d436c8a468de70d3c4bf46e98df22d1a2bac57520360fb45e446d983821c5a359c40508be1fa22d4c4051831145e6f08a2c89e713cc6dc41db83b62c5c28b8a828517002c16d828b0dee3d4c12585a88d23378450c9035108916a62d489911336224c4be8d871bc116a617188f3117623546f088da84533b2c114849d01fa05ec71a808d167a079409c8e370642075429f459d8baa1d320f6c28f03da3852230c6d908c211b445944f5848238d2200c1e500ca011c1eb4367823e3d0c37a813c864707941eb42f588f209d47a1428b8bb613dc50e413f823e11e4296836706ee0a3c78882cf1fea04fa131cf770a4215d479b42178076066e05d86d082b3098c25640fb82aa019c14584f702aa019c07d82f51dc202345a4872280cf183c03340df9c960cc2033c15501be066c7c4819b02aa3c6c033408986f60fb43e14067833605542de80df093e053c033819b01be055467e85570dba369400380fd1c6a3e945f940678336055467f80df093e03f471a808d02f64044044806709ea241c0ac8401042d019e0aa80df093e066c07e817b0f3a023427a89071c5a0564191840100cd13d60aa80df093e066c07e90111c9513462628e06833713442ed819b0afd13460cd86f2888f168c3744217a03a085a046c0f90119085e2a88b65095a085c223445d898e238a0cdc15501be1174048855f033624c43e1419b893e02440be9049169213d40cd81871bf9066e268819b205911760aa900d08ba167422e8b968b3b16a4394868d0af111760aa80df09ee3f7422d82730b3a16a439486f91c221a3422e890711e61f2c75f89128b53177c2e28757121116760aa80df1fba116c3ee85df0e521be46268785093e13dc22e890713621c6c3e288070692061c348871c88bb3f742ab8de5189a127c2ed814f0d66168422e8c0f144212f47b6852c88bb1e14820871b100e061c61082f681bf11742ed8c8101be116c4a3815481bf11742ed80df190113160158c7681bf13dc110845d0b3a17dc3898ce701be13122cec45d172d16067648f091d8d07560ea8d3a8aef061c3e1445d84e6107627b822183a602620aac00b0c1e05520eac22110a50556005815503aa10742fc90331ee623a220eccc503ab15dc81e81d502aa176c22e8ca50b02) (ReplayFast.packedGroup 6 0x8ec0f381e10076150403d83a2822316ac5ec85e70bd20e042ae822d0722091c5ad8fa50e56001c0f082b90726084c08883170f62063c0cf83db146607a429b824f00ae3a921c8c5ed0aba142c1eb839107030e0428587b487030e0424f85bb012215745a4902101aa0234415850d146217d21c0c0771f510dd6704867f0dc63a443d183e10fa10d962038ee886bb35fc0dc866486a713fc194c62b1d4d0c9e10183c109250c8e77687c2863702fc0cb43198b7614342f585b6860b142c1b44303905e03a44ec42ff85c6258217bc2dd05c2266216fc8d905be222217ac69b11fd0b5e16b888085cb40ac0e842d785ae15f457788fe85af23b42be895085a7007c031802b15c20cfc0f040638bd2079403280a71c4e018a166c77113610b2e005897d05960b7445d42cb803a271a164c2f11d790b0e39481b70f1d0ade2c98600855f06e47c7427b803a09ea145c97d1d7e2862143c52306e509ee4e288b905ba25ea133c1cd038a00b2125c46505fd089e2aa82750e5614320dac935119e262a082c10501f61da40da801d09ea02620f9c053009a38020dac0fb003a1072082c1b5020a07cc07d801d0dba089c0038daf06020b0c0f042279c4a3e9471a41b583e613dc07d8dd30aae38c424e87f71b3216b42de8fa91d0a089c0da8bbb03a507ce6ff823883bb31a4636848b188d070e0e18ae8810716ec04141b389ba14420cac51916ed04fe1ed83b90ca5048e157815d1c5d020e2ad8d9e804b3d8c43c401d8016007401280830a4a13c4400408381060072012c01d015a009409f87830eba0b8c3f5875506f5046605486ee81070094010801900462e6a00ec00b003a048c2ae81b30b760b6c19883291d9612fc15a808302ca1b1c5578d6104ce079412082050c422eb40ca81e103be19641658e6f1b25020e16d801d0366048c2ae8ecb04f60a0413881f304e63d4c12582c1045a0a1c0ee861f039a09d41208083022e0dd4016408389ca16ec09c899d0c0e036408c8f5b040a0c6404181e6850f15742858eb10eda15d47004281892e2ebc18d84d484f709cc160852e824706cc160813f024507b618b8006836706cc2bf801c822b16ec08a41b385b600740d985bb03da14a47b782671dde2a5c53a83f51631099e2af8091093e2dca108c2730a5507de2ae8f4a83db0074139801d036607dc0f6826704f607b410881f70366007416d85250aba0a0430f8275023e1494143899d0a350a1e0e6802d0c0628140b8428191be1494395851a84f709ec10841ed84220b6c00e81b304f607b408f827b050209ec292855d0c3e0ddc2ae84e517b216ec78882b70bda09041eb428189ca2f641ae89bb06520de46fa427b8eaa14ba133ceb103b9084610881b30a4a3202108c52f03ee0dfc0d9802b003a0b6c2ae826717f60cc410882751ea212840f086948423007c015855d1f0a08442508bca84cf0b6c00e81b30aba0dfc274835d0a1a07cc12083a5079d088e14088ba8243175c7888121005907de3a98c8083e70cc41948df483bb157427581c50a1906ce0d982730039048e0918b2282e3175c38b4161892a120c6018d9906be10d200ec01d05b6092c0b8816103e6027c0ee8523013907ce00e817103ba05842ed803503e607dc6268e3b003e0d946e0871c83ef00740ee8171092e16ec37041dd885a05820b8c161027e048a0b0c171003a0b6c0b081dd06623dbc75e83270f8607dc01a81fd9cf612f20fbc4af072a1b1a0eec01d05b6092c00e817103ba13940b085bb05b6148c7a981f703fa088c2f985ed0c3e0cc470f878d04ea3f647a486bd0271088e00e817103ba148c73d8f47097a13520fec52305b63af446f872b0286116c1a488f71722256c6478a4710f206e476e41f7803a05c40ee852302c2156c0fb861f072230c20fbc5231cf60d741bd41dd803a0b6c125801d1ea607744ce837e83bb0b6c00e817103ba07dc0fe8065003e0dfa0fec3310bda16ec09c82cd059227b20fbcb5109a9077682081dc83e731342aa85bb08ae36ec1ae83e91caa2f720eec1610a5d05c600e82db049605c409f82db02c226a44a888ed03723af451e853104722c741438331062e0c0a0b8c52d02c30b0400e412b88ea3ed2017cfc911d10076017812b003a167a095c5f9005d048e47782e3135500be00e8d43003a05c4145801d05a6099c091802f05b6148c0958e1f0a162e1c70a8f1100960b92095c2db023e16ec2eb8523044600d42aa850d06ca09ec1ae872b13760c1470a402f8a4604ac00e8035096612243ef82db03e600bc2aa816103ba0bdc6af412b803a00d425984890fbe0b6c0f9802f0aaa04ac29181dd85b607cc3ef8489096600bc0b083811abe07747ec8b630e263614104883a82c312cc01781fd03ee31d46be872b1e9504ae11c84e70aaa05840958f2902360e9c6f541618aaa357c0fb81611af9048e169826705b6048c17a852305ad048e16d82d3003a099c01a81f3005e12cc191812319f22c1c76f8aa915e6291c78f827f0d39048e16d82d3003a099c01a81f30a46099c273828b05a6007401a802f09660c8c2aa82f71a3e0d7c4ad8b0710f2291c09181b90e450bde27385551c3e3ca409583ad023602cc0538b6f05ed0c8e2aa836109360c8c1cd8352870324e44a08819206a2452169c01d1901099e00e82668517007447b4267827e)) (q (ReplayFast.packedGroup 6 0xe42278cf301b2033431f8e8b0c6e0d1c04280ed1ade0edc20d80470d45043e2c180bd0092337401c83b11ae20eec1ed80850c5217941ff84bf09660c6c6ba410980621c92072c5830092337401c8c590e2235bc0728f5901a218741db83bb0bca35c40848f5f1ae904263288d3281cb31643888d6f0b0602f45f28be701660cdc6b883d10f260eec31186291cde17941ff84bf01b2301c28e85150a4e0cdc244842901ca16da06cc04919ba10fc227819d19e5035e19c843f00923374059844f19e6067431f8dd11d1618647ac8c59008e34cc23c8be90f6d02ce6d583b1087e00c41db83c3195a02cc679872501f902ce0248cdd033a18fc74580d880e7114c1d84011806200443928011066e0ec46b8807306f60fb462c80c1097e02cc6db86c11d16042406b8cac821301240f340d98f6e34ca059c0110ce20cdc1d88d7100e6301c1bd83ed016600c42c180d701b20da404f85251551036624b8ff30abe09e206bc337009a31341b54073876e0eec1b5804d1959004625f804919ba35bc03980d70022316474780c10c3215b406c83dd1aea061c6998d1502ce064a06ccc591d1e18742f284bf01a635c47d08652802335bc25f804919ba0ec46b8806f07b60ee4699812d01861f1c6798cad00ae325c0b28193032e195c32e80150bca00441ff85330ace160c6eb8d7681af01cc6b784bf1a66035c62c80d303c1035e1d882151ade35c41dc83db00de030c25f804919ba00c402b87c7195a01c464b81650326065c32b865d049200542f280b500220ffc1f785671aed034e7478bc7027d01ce0248cdd1ade00c46b9807319e6033469984d70cda05b40b38cad1a2a061c39b84d880e7251c26b8d331ade35cc1c2804919ba107c41f804919ba059c7928d148093036468a8d3301ae35bc02480d3002e12fc018807301860424656803d02d21b42084cfdd0e59036606c804909ae005a06cc0d3030e2cca01bc0371ef9035e00b80d7092e10cc19b8e0481af012426c801681ab1c9462c404981a6005c5f28be7009203546b7805108620cdc084866f1c0a035c24b855b1fe63e2c2728c1c81ab04cc62c810f07ba0f6c6ba8f711ae1012600b803101a61cb424b8e57009211d42188fe48093005c01880d30e5a125c72b813318b201246b78113021e0f747b88d748093034c024833702120dbc06a80d91a29043e0698017097e01cc7478bc70ca5034e00b84bf02ca34cc0878d6f0186064c32c8e991d1e034c62c4125876e0f0c19683fa821f043c00b40b981721ad47ac410f8932136424087c281fb31641c5844f1ae5034e00b8133128d03467ac80b90e19032e12480b480e700c41db83bf0e5a32b200bcd330016034c07e810f025233cc068847f006204cc62c80731ade00dc02a845b01ce2f9c1738e8f14d2184c30a8e670ad604940248e570e5a3e543fa83b701963454739806b0b96005c6b883c52015005e31d833500220e741ab8355002e137c2038df905061cf2092cd6f195a0efc1d883cf14a1043e06980731ade0b9c0b28133047d034606880d300e60b9c6b740d380e635bc6b9839118b20e2406880d30b9e12ca069cd750b9e35cc0398d6f01a631641c488d681a701cc6b7812519e611041c28a6880e7014407e8be517ce19bc19b836b076e01cc68a81e90212009c06580d701a633cc08784e5183a39fc2e687df1fc1043e19b837306fe0df47958689056235c421f80b307b235d4087848b0c7e399400a815307420bf4115877481b3034c67980d901ae0cdc5f28be70a0637346e5865f1cfe0f641f6837f1ae235d421f844d0916043c6b98647098217f4254410980163d02039c0fd00a219bc19b836b0ab62f945f380d500e6368c084407380e60cdc78c8da7055907a607e80510cde0cdc1b5855b17ca2f9c6d140fd83d203f40a0839180621bd207ec1e91ae603f41c5812518b103f60f48d73096a35d426080fd024a0e5462c839107610e566b88d7514d6308c79a439183d235cc1c5841b087e114c6ba84c108e218f46998659154907a623c81e885cf0e1c0998c5883d310c46b7841b02660ec462c8d71070e00dc74783b9066a2ea430a40b7999a1342052c0bd07fa0212051c3bf0b2d00c617380311aea34cc26383dd014a02dc1ca83fb0d8a15b40c9839119ba34cc05181e8872b0efc1ca8d6e872300c46ba8d33098e0f7405280b7007205b41c88d6f072a344c0424395814e0edc1dd8b751ae10e461df8d13068d08fe62c80370ce900c63258d33047e031c65680a5016e00c42248d7309961d22196c3db1ae10c6e2638d3283cf079c69942e7818e32b20f0c3b11ae102960528d73071608fa052c0a7014a146406481e0814b02dc05380a117ca2f9c6bb83df072a35d41c88d6f0cfa0cdc75a879705ce147421f844f19e6015c0648c59018e32b46998069098e0cb466e843100a239fc82880a51e8235b40b2825506350cb60b686fd0339029605180a5014239f4788832c872b12046b78391870e08fe0648c58842b04b467941e982ca05a45998d1483cf1edc66e41e198b20e1c33e8d6e829b053475f4067803a019c35c41ab838236d20bfc17f04063eba0c7c45f1761044600381e11c42302403dc01d060100ee2f6855d022200ec285823f07ad00ee2f485e7022206ac2d785ab0b4616b41db822d06321cac109821500b2) (ReplayFast.packedGroup 6 0x148c2aa847d06fe00ac00f8095017902161a58a688097021429480190046012c400809f012b002c5d240858a520bac051800b019615544da85bb019a2abc139826f0096021406181870129030e2aa85bb136e1254139826f0096028c06780c31bde332c60b40cf8aaa148c13b827304de028c2dd85f5065e125426783210bb239d4112826900ca089c00d85b31b7d02160428a46819b012c0518eed0bd2001c0c685291bd600d4523800b04e612bc04289b4819709cc291804b0016027c70f8f2a810b09fc5548b2f15e62c1c43c901912b5012e2948035189a125c05185550b76012c2fa84470b5a16ac2d7803b063231cc04240c5860625b2025c4970aaa16ec2fa803b0095030e1878313052a23e2060c5c31cd102fe01d8bae817b301c7f8850c817713a428640b98b76125c0a740a3850e028a059c14906e9028e2c38770812b06346f740938b7637da025c50b1aca012c71d40879c8623bc4a981b9135502162ab83d3018e2c02039c01d001625b2038c01d0bf62822030c0e910c9017e24f809102fe388a02bc02300ea006403b81d90aa6148202ac5cf00ca006c02181eb027900fe01f8abb1de2329201fc4f7194a00fc024c527190d00fe01f8211126501060fa8004807f321c652803f119a08b400589890082274400e82c90a4e288c55e8f210376378a020c03f157623340058989037a35fc34286050a4e2d1c55e403f8a52329201cc889037a23ea01bc49709321592019cf6705ad00c62ae8246802703fc19840119346239c16e89f6801b13646404005800a34ca004c43f096500160308cad000a01540094005800a131c061800d1ae201bc00487151c9100260048d6f0df635dc0308cad001235bc0268be517ce093c6b183cb16f500260308cad000a131c0068d7101a6004a002c00d1ae20f6c0088d7500be00dc6bb80331ada00446ba80490062030c00280390a6a00fc35f4005802235cc6ba800d1ae2012466e8057001233cc0208d6f083e0ee4002403f831604f201cc0111ae600340438d70806f00dc6b780111aea01240204037806635b412a80111ae600346b8806f0092337420f803718b201c40048073007100160068d71066a012466e803f06aa1ac400280ed02ca059c6118d1480e70ef435b4071801a35c403780111ae600cc6b68255006e31640248cdd03ca32b405d83bd1ef63bca01bc055071202fc4a28036806700446b98d75001a35c40248cdd0062018406184cb195a01c435d8d7700e6316401980d307163df46b786130c3a013433585e5024a025c5bd8415045a358c6a2819f041d01ce030803880bf35cc02483851ade0106390813c802300446ba403983ca32b2009c1e518b10046024844909020fb41bd834100260af4008401388920fb41bd801f009200c403284bb027100360068f711a66030c6ba84c7033219541d8800d1cce0362006c013195a00346b783c31b55003601c8013195a017c02080731aea003468a8d73009233740188095078632746b783850982107c049847108e610fc2ed8011010a092a049c04919ba033c36f8637010a1a4a02fc0731aea0e3c02f408582ce34ca01cc1651a66012466e8d73001a3454067866c801b004c6568077006200346ba83e9030e02d401c81650f76393c00d802901c2024c6e0825b0fe500e66b98013195a00346ba83e9172a35bc0248cdd083e00fc01c8cf31a66132c4884039801a35d40098cad1e4a3cb40098cad001a35d47928e3701b60fa40c3803100ee02d40208dab078e0cfc6e0821f03aa1aec0ad400d802632b46b9838f00923374260805f014634cc19f80c30326196432e8e6f0bca3c9c679818301b600346b783c30166194401c8077006202d404283ae801b030c26081930cba179432c86390caa01dc1c7804919ba00c41c286930ca20024006803901961c52051c013195a0e3c02f80411ae613041ee80770092337401881650e6a0edc1e18d6f007e107c1c280a307f61b0c73786af0c7a3c9c1aa835908e633cc199815507ce1ccc1c18f1105a1028e0618d3280bf3164060805e810b0104062802d04ba086a009c04919ba004c699406180923374009c16d0025017e6b98d710092337462c8033071613041ee80610c3a17947d083fa807335c41f585851aed004e042804919ba00e40668cf30146004c02f822d017203f419b8e7b06f502e604280b918b1017e62c804919ba00e40668cf3019e345405180790c9e03f419b837f16b217547368b13167d00e605180130092337401c805f0166021462c80d11eb2193c1db8615045a18dc07680eb08360a5c097822d00f200c45328562810b0424051405f80be028c0248cdd007235cc6b883bb010a042462c40858716034202fc0a3017a012466e8039010a316406a8d710f26188c74c86391cde0cdc240805f01da03ac6ba841b01b20044338837f0912351429281bf0385035605180d7076102e669984cd017102961fb8a84810b028c699804919ba12040428d750762131c6b883bb0f8d028e05e8d6f068e18942b68d33099a064a009c0bd0092337401c80e51ae602946b78385083e0d1c051862300263ec2052c0e51ae6160c0248cdd007200c40878d7107760f6c052838b01a9043e2c1804919ba00e4059810f1aea0f747d080a4821f0394039c04900e604f2072c0e5021e021605e804919ba)))) (q (q (q (ReplayFast.packedGroup 6 0x304005899f0202027c082810990c616340798ab8820b0334583803502c50406005899f13e2033458380c101fa1d7c3948e11036e3afc7658a3481fb033458388e1003a0b844f840cd819a149c07e8b04819b2bfc0808afd019a27c416082f315f22e3456e83f315260414242835b06fd04162e388e10182056c55c40cd91c2040457e8aff0016267c06687031fd61d5456e410181fa14a458240fd8bf6015c57c40f5813e036612f80f50179030606c8b0708da11bc2338ab915f22b7482381310d0637fc4cf809501ce0d240608155178600644a440d988b60152060cafd0056058a05bc067113902be398889081573bac15340a588c609ea050c01d1306231c16e89ca8127024c17b82de8127007407e8894811f02bc192815702f605f41888b7d0625021624c817d0aee1b1a03ac7d7165230d4101823080bf039c02f406d837208c2035c9831042020447f4053811e002c029806b00da01d400e87870ec617e43f2802b0fda06fc0d780a30f5501d603a802b010a014a03ac07500a5023e02985f70ff102162fc87e480ef2d2c174812480eb03ec3f6406f894a365c20485c708c6396a034c1b10555014e02987ff00af121c02a40538fca1ffc00587d900aa121412c875508b616e4035806f00d2015c376862f0c6a01dc3858075010a1f2460d881d00a6359c3a2408580aa12143e784a508121d5402a848500ae1bb431a870b00ea18bc37386490d9a116c0358069103a021470787ee810b16e42928527010a1d0c74080a50f5d02166b58ddf0e963fa43df407780ae1b9c32486cd0ef61ddc3bc8409094a35ac0c7853d0f0101d602b86e70c921b343cf87a10f36101c2528d6b031e14f43d2405780d601bc3d18d970f91014e3aa80850f7101360268051803a03ea026c05101f6013408385db00ae014c6a1404d809a32fa02bc0510bb617e464081051621014e2ed81c1175617e413e827f09a60422028c0fb1d960144529805301f600742ed85f91a8628e457281c10181014e07d804d0ed232fa028c22d09ee03ec0288f3d0fb6057a028c0fb003a176c66281c10d1a1ca47418046809b002c2fc88e902ca05540268b150faa1c0431984df0bb6320400e822d09ee26940e98f2104a2159451c80e91c5a3292026c5f911d206f40b28155003a028c51c804d16221f5c38086331d7e002c4d2404d8bf2176c0518a3911d206f4640816502aa007461a82030016269421e81ae808f00742ef8f170b16081a01dc0fb1b0100b609489a4804301d403b80ab015a1bc200cc0210052006423c884918d60fb4016837700763ce46058fdd106d00ee1bb85d7081e16f46e28ccd18222d84167402d90920fb42de8a9506fa17b45d04021805a008423c8dff0032175c20785bd137210d408085f30bda2cd47c2834317023fd2016c02108f2047c014869f1eaa299c19b8ff5005a011c09d402188f2047c207855f155a1ab41b18b350052006420784311f2e0cdc1f68f2b06da008479c8fdd1815008620785bd00422d7a014c01900521f0408f84791d4100a623c85ed0b562ee401d8029003a103c21a8e5d000e013402782c506f23e5c26c8c0a809f36bc180404d8bda2a5200ccfcd0b6600640268bb90d0611e4027852303ee046c377404f8a5e0ddc78880a105de0d9a026cdff00320a44147828d050a16bc01485d7081e16f423c8aad08aa10d405b85f3065500661da8019051e0a4408c833700590066147828d00523da4027805100a601340f9801904da17cc23b81810aca076a027c40f0abe023c7a6804f1c01006600f8019081e30b42f981f3059d00a6014828f0522015c0498077067e00b2049c553005216cc290807500ae0a3c148802d10920ddc139815880af04042a980290b66103c02b8f4d1b5612b400f881480af00a414782910aa6015c59a802d066e115202bc0290b6631ac0498f8700ad024e22a8029051e0a4463585e707aa075a014c5e70f82047c23c80d880430bbc04981710052006c01380210bae0d141f68f3281270a4401380210052105c00d801d1f1a04cc2dd8301012604820cec1b9037e21fc43d8f01126906662d88efc80ab0bec02a4193837e06e4494418d837e0d4415186850d0e18141a94039825e00e44c9412f837e04ba0c5cb4515ad060e22f8cd2802f073c00b8d5503f231b20b6c64b00c9050e57589ff159e29ec478840508be0b74681413d827a050c5ac816c82ff21c40748ace8083078c02040558b9e382c6f68269019201520b6c1e5171d056e1a7838c82a7196c298413fa0963d4c1544123973a10e42da841318c6099c091867b034a3722097c1b9127904a67648a38824b2dc47ba8232822717ec4fd410f8bf62792084c0fb13ed03fe2f98d9081fb007417f89e68047008c00c81d081db137420881bf040d03ae00e82f10601039607480e1837e0a9c7e183290d0d036e571809e81b313b427940d785de237205fc59b0f5217ac2f6870705ca09045b981851d0e075c05f85e71a8103562f382d31a9903465b5802b1db5033e58789f680ff163c01f407d872e052476486850cfe1a1c30b86e31d22186c6cd84910fa205bc2c8840b081a082c106807f00fa14ec1f285e2819b06fc37440cb85ba078c002404185ba0102061c33105b607fa05ec969013d028e76580fa812b0074307404b8a5200d2015c04b09ae) (ReplayFast.packedGroup 6 0x16fc3958a1d0a62079416b8d6502b105b600782ef179a09d45a1405b801e16ec2dc85bf00b605b41778139179a2874772416d8b7616e42df8a1d010d04762f885ef080102d61a780d0801f258c076850f087e16ec2dc85bf04e609bc13b81d311fa161c0b6832f1efe05c41bc80b5023a003c01d82d6801f2ecc5c58bd117be2f141ef800e82e3147c076416d8b7616fc13981d3010e2f32076c5bb0b7214b2068c0d100ae0344076852718ad03b653d80d101da14a40b68a8481db002c4be88bb14f206fc53c80d11176002464f80ed0e0218cc4e382c905150106287804082db034402a85fb090e29d2089c1210225034654380d116d5058e1d886a509da3fc2068c0d114f22a1c07d80d1150e058c139892282c70114394800b003a29e4346897c81a30344543404788da011a0afc5c50b82398c68588290b1e270a0adc5f90e5226943c78a3882b3019c1104157934a3afc51c40d586020cbc06a41439d7e25c20a0d033141504f60bf814282770d7c05d4129998a39a40c841219d9604fc09041259c223b24073849f0d2e020c39d83c303da1602090c13d0ab61394092801d008a1ca470881211d7e06dc286834902760e0429181290d9605042fb83c9126d05060dc8ef8824304ec09e83810ab604a427280450e521b2c09081b70a1a0d240a0890d1215050609e855b09ca04840db850d0692049409480450e521b2c0dc85468243148c09483a9008a1ca4708801d024a1b2c09d813d0702148c14f85950ab616ec2ed84210692409c0c8849f008a1ca4708801d054e039c14b8120827b049402287291c22007409e809f036e3afc2918ce2827b049400e80450e52384404f81b71d7e04ec09486cb0bb600d42fb8a251456377c542413b8252049414b80450e521b2c708801d0276027c0db8ebf04ca04f414f82a70b2a05042fb854b005640e20a0c58d08420d2c419413d9436163441a413b825204942ed813b027a1f7c23081b90502247209ec125025204ec291813d028217dc46881b9050224da0a0c5db0a4604f40948ad4827b156c272813b036e14341a48125008a1ca4365801d0b1a0eac210413b8252049414b801d008a1ca47088ebf0a460a9c2fb854a8253049429184e5017a007402287291c2206dc75f84b6824b002c662800b00562e5a023c46f007d01162ed8045190201142fb801d1ea60ed467781ef0bbd0116022804708fa011c02282ef1fba3d0c4a382750ac9011602385f90bb61f9c139894f009a362c092845b1d060bbc005804501b504962ed85f9003a09cc4a7804d1b16177c2e08ed0808f17e400e804715ca170c15485de808f09cc00e8125027e177c2e18943008e002c4cd40478382011a092c02b15d2170c2ef846714f10486557817b0e0e0b9203ec55b18fd014e029807c8237014c0cb4119942a28e2089c52d005614ba084c351037e00240c685930b2a13fc61d8424820b3a443718149064e1f42080c8f70013002c00440fd82360152052c30d1625024e1a686f280e703ec34c407180563312037c2e301fa0b7400e806f0eaa00bc29489fd13b6271c39789e880df01bc16e807080df015416e801d090e27e2021c1b91fed00be24280548013040402a800905c20b744da40098202015400e8a0b0202015400485f9005d002608080550012024c16d84d7096212bc02184530281010e198825b01921a9a004c1010012135c03980090056040416d80a5087e00744a38055085a20bc09e8289008605b2004c10100aa00bc2fc80c1020201540178073014a09ec00484a500aa00741fc83f3140e272c0828c7503ca10fc2918b2900de0e3c60383ce820b00740fd8d7d0a4607d2052c055003a04144e080a50021041602a801d0596119c22f8f5313b101ce080805500ce01cc080805502090406060801d08b604043aa8485090e042409089f9003a0494165810f0232044c1f881bf0bf60d3c1b28bfd1fa2280436789c91e7e181441684fd0b2613e2092c01d0a4e0494252812912be259c4ae8ba712c904a600e89c7003a149c09284a5081204a44ea89d309ba383c31686d7053238fc13989028253007429381250e5e27f2092ca6913c2278c4b089cf037e0d3c26e84070e7e13f2090c1090202121c242875508b6030416e81210a4e04945348993130e0d3c20384210d9e181413986fe824b149c16e89a512fa172c252840905ba049409489a703c601bc7078df3071e1b6c1a5860d1302144c28885570ac2136c27184ad136104a62e5834f1be504964c5898d1fd619e4707412182020b7408dc4870ff5042608084870eaa116c06085290596042416e89a5023617ec4cb411b85ba149408d85fb1359046e2e584a50812078c0378e0f071e1b6c30685130a22158427182cc821304042948487021104662fd896a8213007403889f882030404082c2dd003a0b8c50541019a860404033802b085904066a1847d0126120c080898f020a00ac5c841058a6226a413982d71bc1040600e895d05c209ea07ec01d05ba282a017c01d005e27da066c11d01bd030e18b80c2818329b406088e1019a2c1c07e875f0e5238440808afd0016267c0df8ebf014628d2080c0cd160e030407e875f0e5238440808105036e002c66a899e820b040447080cd160e030407e875f0e523844005809f133e35fc4a483810211040607e80cd160e)) (q (ReplayFast.packedGroup 6 0x28c70e80931d7e413a00ac037017e0a5c068814b002a17a400c805f0322374c09a807280bf00542f480d4803300dc7e08015829602fc07d80450e521b9434b8e110e4e0ad41db80370182075402f80190122102426f84e110ea05246f487d11d8e124c253824d063e0e7c00a86a0803307540f380bf01f601143948e11006e006475f81bf11b5079e07d80450e52384405f81d51d7e06fc36580d10182150c46a41d5817e03ec022872903d2039c2ff81bf006e079c00c88a503da07a407380fb03ce02fc02287290df21f141a484df0bfe07547ed85f9090628e20f6c0bf01f6011439481e901ce17fc0df814b115107a607d80450e5202fc0a586f903da06fc0f480bf03da06fc0f3814b17e622a426f80bf037e03ec01b8019114a07562d68403017e0a5c07d80450e52384439380370b86152414d85f903aa00b20f6c0fb008a1ca40a586f90f96290a0f4c3490f8a22a20f3c0fb008a1ca436580d10182150c514414b806e09cc2f380d5806e075467e40bf801610dc01b404d904625cc769899a806f03ec02287291c22007427b80370146245c02680871d7e2402026c0bf01aa00dc4ab854d01f6011439486f909ee3cf43ed81b7029615bc5a38954806f002c02680fb01aa007402287290d1a02fc32086f909ee074c0438221136200dc5a38501135e0d246b28eaf1869035607d80450e521be427b87cb036e3cf404340bf8af203ec00e80450e521a3402686cb0df217dc4d98f3d0f5a23d40db80e70faa2cb47448aa70886016c56b40918b8609aa044c07301a101ee04480c10bce02fc04880d503ce01ec0ef839b0916112a0f3c08903ca02fa06ac089017e02440f28e331d6604e416d82ef01a902fe2f685eb0bce17a4700870702f902262f685af1682090405f817c80f717a47768007065e01ec7fd4085810a1bac50e4085893215745d78129010a022c0f382d31b5211f404441e7803a0bbc02741e183c200240d8824283c30b6c00e871a83071a1c315818301a1076622f80d083af155c09141d58abe125c09141cf808a02520e6cd8d1b12122c69041c583820a9a02fcebf1d9206dc02f400f801e27b20e1c00f1b95053e007814e837b003c25541bb801e2aba0d8c00f0af506be00786bc834f003c703419f801e0c720cbc00f170506460078bdc831f003c370418d801e33020bfc00f197505c60078d2282db003c5b94161801e39fa0afc00f1c8904a600789b6824b003c1a14123801e17d208ac00f0b6d036e0078fe881b3008c33340958076027c04a80d90076025401180630016034404f849f0ab6176c2fb8b911902323c7308115088e37946d28ce708da29142d783190bbe049439440958076027c01180630016176c04a80db17a63f8c22d80e71d3a177c3948e110bee2e440a38a08812b008c031800b00ff034403ec5db0ad21932011c063001600ec2ed80d10056008c01a80738bb617e46a1807f197d011e01d8523001601cc68f85db004600d40db80d10056011c031815f0bbe1ca470885f9134a335403f882680e7034401d802b0046011c03185230bb600d4005815f0bbe1ca4365834901822fc465240238076002c13985230046139c05e8e1f0561008e01d82730bb600d413b8023093631c472b807c804700ec2ed8273006a00ac031800b01a2027c0118e1f0a160304039845b08de04fc4d289b9059e039c0d281a7056628e454b87e310d6014c58a40738076002c13985db006a148c04f878d1c3e01cc0ae80b106f901ce0058063007600ac13985db006a148c74e809f036e1554094850b1c3e14143478b57024611e41bf40638016025201dc03b02da28840b6806301f605c4005816114ae08a424b80c101f601cc2ab8c4d0946192c580838f108e2b2a0b8c16d207a00ea031c00f02da127c04681610016074c03985570bea018c043821282db0584005815882c303ec23540eb81d6247c6d741358ab21ce208fc34d01a1047600785a681db0fd406840c99f0e3254273840f093610ec5474067839a07142ae8fdf0ea2058202dc351207e1092019c38701a1007e1c580d0801f003c2dd85b91341003e2dd85b90a5a007c00785bb0b7217bc2df853104e6074c80d80670b7616fc0e980c90e56079408e8032803f003c1d885f10b7616e42de85ef0b7e14c42968273199e074c00f8ff306d200ce019808716b900ce01980d1001e16ec2dc85bd124a24b4494892b20aa249a019c5bb0b7e08b40e98033045a03442f885bb0b7216f402d80c90e56079408e8b6903960e142b2825716d9016e116803300b616ec2df8067810e2cea02dc0d1001e17c42dd85bd0bde007c1c3806716d1007e06883870716031c00785f10b7216f42f783b11ef20f3460a8097201e122400f80888067016c116800f0be216ec2dc85bd0b7e13643ef803317b5016e2dd85b90a6214b4116805b00f2003c2de848901da003c2f884d5066209dc11c83ed0c1503b62dc85bd0be216ec2df8135030203b41b4856505ae072c5ea40ed801e17c42f78ff280b717c400785ef00f216ec2de805b00cf3fcc1b4405b80f2003c2f885ef00b63fcc2dd85b90b7a072c11685bf02b1016e5ea822f17ed003e00785bb0b7200242df806711ed003e007811f00b6003c07685990b420b5419782d880b7003c08f800f00b605b40b882ef168505c62f885bb0b72) (ReplayFast.packedGroup 6 0x15c003806b01d2013c647406b8016015c0278b90800f001c02b8025009f3d4c003800b00ae025c004802b04e6044c043810703a6013c7ee836901e614046a7870105de18c431980c51a1201ac11b4097815e030a027c47d08b6002c015805704e6074c0038f53020e021c089804f001206441b480f31a9e025c17780c4812f066428089911fde266a027c097009e001c3d485a301ce17745a98024812f002c015804f000e1ea42d18f5301ce1774139811316a6041c2f3803b0bd201dc0d58822809f079400387a903be168c10281670bba01c2003c49909aa001c073849902f6251c04281871cf611f425e400781ce1f0c24c817b030e1e146f583e9012e17a470b800700360cbc56d801d009d025e24c817b030e09dc042873b0322025c00d81b11bf9004e09180c7048a004a0e5c113037e087404341a18126129404a418d805607220bfc9850056047c08940d18226018c449808700e9017602e80d082e30e24068415f87f203420adc46901a1055e00e8156816f007405b41598012189a0aac0090c21004600e8010829f0024157414b80122bda0a1c009040104fe0048e6a80df01bc3ca40a1930a02840a34135970a2c2a03fc27f04fa01fa095ccab1ad213fc3698593197904861f980d0822b02f404f801902120222000c0011585044e0008b2282230004783406b800201aa080c001020101d600080748143000405040c580020312057c001015d033e00080ce80230004008410780020bd207dc001165103d600081da81e700040e540d980023c7a06ac0011b65032600087fc8187000440840bf8002276205ec00111ed02e6000893881470004598409f80022aa204cc001148d02560008af28127000458d408980022b6203fc001137901f60008a2680ef000441c4073800222aa038c00110f1019e00088c680c7000447f404780022272022c00111a500ee0008b2e806f000450540298002256a00cc0011369005624b814e800317dc01480190002179c00a8b210a9a06ec6c04029803200042ed8673006a33f200cc0190052176c2d24019802a002c01b8019135500de00585f7003201c44d940238056350a00cc023001600640e981cf0e52384401b4023801600640e980930ac90066014847b0056008c00c803b037200040058063008e056c02240239d96008c0148ecb003200ec0dc85f700c628245938cd504fa078c3428681057e19a4061403b8af200ec2b281b70016019c0118063008a3b2c3948e110285019e015803b0aca06dc005806301b20114765815a80770004273854f00c615e40158023008a3b2c39481a11c221b9401d80bd09360d840648f2905423c4c1c7848d018100ee2bc800b01a200ac0318072806f002c0318015135608a404382a6805300a401b803a809b125c0944037805200540008037051a0a3c026869880a306d40748802809b09cc1558c34806f00a47ae80370472000201bc0370052014201bc001006e013427685d50bce368408a404d800200dc27685e71f2217e400085510052179c00a8b0d200601143948e1100c6005404389ab1d7e0a9c51f817f045100de01480150bb6362c00084ed0bce05c42ea8115006e154c2288263010a2dc42b2403780160564014c0010ae2000405c85448003018c0338077006e013400580f5036e000402287291c2201f4014404d80fa01fc0008067008a1ca4708807700c6013404f81b70051013600080c100ce011439486e51c2200dc03b806318e203cc81480e7036e00b4153804c80ff110c01b407d9d96019e000802319f900de00085db1902002c03b800100c6012c04440298bf2055a000c00b005201dc03e825f00fe0ed4068802900ee01f401b8067092e156c0158095037609d477a847d08560ae41cc8dd3000211b41c9853715a501fe03e80670052125c03b855b027e01fc04a81bb025209d40e8871b07321c1c403407f8bb6044c03b407d805201dc2ed807f0256044c06c406780520a0403b402980ee027c03e802900ce021403fc00b00ee00ac031807e805301dc00580c1013e06dc01580450e521c240148121191202644d989b10efa26ba04cc0c1008a1ca43728e1100c63afc2fb8b2d1d46291472c8d9a805301dc04f807d036e01dc01480450e523844005802b00c6176c04285f71722323c82b887680fb01f424c8077013e0c8c04c85090222048a04cc49904ae251a03ec077013e06dc01585db00fa011439485f7191215e45cf864110ee020411a820304122d2c522407d80ee00ac03180d10016036403e4037806e0362049d03d00a101de03b801510da0264565801501a2002c04989aa81333d4c028409380c6163a03bc01500ee1a62048c07b031901de00a8077147e00ec0288063002a0214048809904424094174844307660dc454e8415186502460288085018200ec02287290dca1b2c24c80191fba313422d84a3091e01143948e1100c600544a98acb1e42041c4d5407780a2047424c815f0076018c04c8077044101462ed80151b1500662fc8018806f176c09581128033005447488ef00563be200ac05101f6005404c8019008a1ca437c81b7023e140200cc5f70146006401b8091012601ec7f64093802a2a9a048c0150032110c50f8015130a00540aa85650586011200cc01901f5017e0428c808033034402287291c2200540058099036e))) (q (q (ReplayFast.packedGroup 6 0x5638280008023110c000c00b0022212c0004011802206b40004011802203540038019013e020c00a81130076137c0ac80bc803303b40004011802200247dd80008023000400882970b0600640448c81004a013c17c8e090d0a04dc021849700c6025421584a30cee030200cc0010b06323c00882970002160c64080251c12090c342860500320054140803b0226072c3e540198002160c6408011052e013c0648025013e045408980c100a602cc01d40118002160c02f82970002160c6408fbb05f2001c24c800903720a9c342813700da08dc03c817d1e8e05b400880d90a9e005408a81128023051400085831902001c03e80af018200ec058809e800300ac00c8011006e0004177807f014609cc7cd81c9037204fc3428605026e00a401d803500ea044a014c037005100ae00580191a85004600580191f3a00ac00880c08053053c04c40118146002c00c8d43194a09cc0a08029002100ae177800080473e6c67c808101e1000600580a304e601140e98047014609cc011800100e200ac76581410082148c07d4047814600ac00582730096008c02281b7008e329467c8f9b0cfe026403480c08097011400580a304e600d40e940238146002c01180a300161c3c022c00b0032350c00c8045014609cc02581b91f35012e022800901462f3c025805b093e075a02dc0a300320114004800b04e6329467c8c9119b238f4653805b1a5605a46868bbd1aaa1324049405b800203040d084b31aa9012e00c80450012002c051827300963e6c65280f119f23244040809a8097028c02580a3003203c46528037008a0024139811302120d4407383311a9e09dc08681348033016c022806700160062033c00b014600ac0e5802b0226001c035405b808a002c051802b0396002400382730226264405c81c50d0a181402d87d50075016e015811304e602e40038009038a1a14302813700e90116051805b031a072405182730016021c0898071000201cc0228893000e02d4213405b80e2011400580a304e6116c03381c9000e016a033c02b0221016e449800100e609fc089808700b6019c7ee81c880e3002c44980a304e6011446d81c90056001c043807703b201c203bc02b04e6220c24c808f03c2063c039814d007501c620288930186108c27c86d304fa18cc05b82a680d33a442038149020a0312031c00703063b22026c4230efe00b2023c04d003a002404b8046809b3afc03b82a6806f01f4056853e803f073401981dc80030004053807d0a7e17cc72f4001800200dc00f85570099007e00080370056044c06b8063052e003400380c100d2273454680a1080e1a1433f86050b92007c07d4069800e00ac089800d00d202e4084888280d3001c089800d038201a413e80bf06a204aa034c1130382001c006808900b70d441528cab0d0e18ac02d403780c6003406b80010282030401b8011194200a60ad81010fc1004614b886b007e004420381470fc21a2c3428669005100de14b804e805302d4428815b022205c408981b90286148c067400181463b2c03185e9000200a401b80091f7500de2c18037004a32040a38685026e01a401d8fbb028e1a14302858306ba2c7c0388083022501a62c18c81002a010e04f80431f750006031800d000e17ec000404f809e0222031c00b0bd20034031882313222e446a1802b000e0644060898502fe35a43678605026e1824663839701a200ea00fc5230226021c05a8500801b007c00680690886074a034c0bb01e6110c00681131ea603340798443001a09cc7a98113018e02a416d80f5020638b40718069007502a67a980f304e6110c0068113018e02a408380f502061cac55641079ea6041a054cf5308f202a4083c00901e60722054c0a91aa5040e07980f081eb048407a89f880d303cc006852d04e6054c034829c81eb047c09089a50332253a071cd4300fe1d82066cd4319020704013c2731f35007e00680f314390036079800d020e002c063800d0262148c0fa847904e603cc013850b1f3605040e480fb03c6350c0dc8d7f0d0a19a40a1801f1a8d009e22a800d801a009c2858a98801b00340668479004e1554207813b0a46111c6d6400d81e611e4013800c819b009c0668a990a0e04a205dc0f30e0902a600f8c52804f031c20785f3086610bc054802701c602ec2d984eb01ea042c7fa40f598c60b3a013c49d023a009c081849b092a03cc13980f4823b02a4066c127018e0332054c0c701e610bc750811d086617cc28684950bda103c29785d306ee11640b081a706f202a208ec4330be6143424e8273023a040c013c027052637640d28dc902b9047621985f30a1a127424d8273036e030424a80e70206071c6a18f9b01e233e402380810d0e186c0b781490131040e0818cda808f0a9c152800904fa011a083c131190103ce23b8054818f21241f682ef076a3dbc25c40a9815212e2062c3070075014e0038053018101f6047854f014d01de03b80e900f902c6121800903720a9c6478ebb0cfd029e05385e903763202053c035011f02b4047853f0a5a3204276854d023a333c19f80a70759023e55580ad0162126404787c30932063c0fe40b1815a241a057c0ad0aa2241a010c5e903761984010853e815b02142bf40a78162029c05681a280e30be4040809e80d702d40b5404f803203a403840079ea6) (ReplayFast.packedGroup 6 0x14a402b8015002e1a1c3158b45190d005e0008013000e14a400281f5002e00140018025141200247a280188027000400680070a52002401282c90026057c00f80211d922912010c0150d0e18ac0c5401f8002001c006801302be14a400a875500aa116c00f86870c562ac400dc01b0845007e0008007001a004c0128529059200243aa8ec902be28aa00dc4070181004e00082c90012005402b875500aa116c005803f005a1a1c3158423080a2b92006c001001a015c001886b000e17ec000852900250066065886e801b00040038529002a015c0068024802f001400a8acd004a01044eb400d81d2321a003c001002e00243aa8005000614ac1398019180e0004006800500060154013813319b2001c5aa900080330004012800900ae1d5400580150372238c09781b500323bdc0ce82c912090066012800b002a014200bc005001614ac3878001001200940df8017000a1d546038d4e802f000402a811f016a003400b813303ca04b46958cd9194e14e467640178066314a006c0050a56002c38740058002000c01280150a4e149400288f50012003402b803f10ce2c2405a80e4801b00043aa8001000a005c2928527003223d40048025001a2b9c05a80e0801b000447a8009004a3c0477b80ab037e003416489fa8033000400a84bf0091001600080050a4e015c348400580021494001800b002a006c0028228800f001c012801500c200fa002c0150036001c00c8003004a002c41d80051909006e000801b00121494001800b002a057c010802918221aa45f58ce1016a007a014c0010a4a000c005801500aa33644ce813302a2009e62980331a9d008600085250a4e009c0d4401b800214942938025037e015c0d440198002149400180250016005400c81bf0452000400c80150bf6007c0008025037e0b24292801b00ae27ca00dc0010012009402a845b0fc2030200cc5fb00020b242928003004a015422d801500321d5402b803f13e62b7c81b88648033006c00480251a0e000400d802500aa116c00a8019003f015c01f401b80021494001802500aa116c00a80070bf600fc074875510ca216c05a8ecf1bb9005e00085270027000c012801515ae03a443b4011800e000c0128015101a00fa007cddd182602d44074005816a052a001c00f004e000c01b800f0006088c0078011002a0c140008755001e004420a82750662096c0b280010762002c02a8a05032a00140098b550cc61494262401380b230cc009805d006634f46c48d8f1b1a0f8c12984c70235004e6278c67185e3ff401e819a802300040108003001e007c03d8331002a1d5400b823b0116004c060817502ee04e40c480dd062a00a4008811701bd004600080dd002a01540f5801d0022006a014cddb06d60cf419d81af03d5005e00087550042003c00f807b0662005400b802901ce03bc015802f047a1a540b986a30002007c11e80c10042000c007808500f60cc412d801500aa088c004801b032a0ec42f080110e8216d40cf402f8006003c00f808506620c5c01282471cee088c0a28009121e0462015c0010662007c010802901de1d54001807b002a00ac12380311cee0c2c008852a8057000400f80f700aa0cc4010802901de005c3aa807b04c208642f081bc805306040bc8139014a03fa010c001003e09c4198805502660794032802b030235e418680fe803f0cc412d80031c32000400a800f00420da40018e7b06623a5c0b2802500161d5402b8fad0052007401a83b1115e30cc0c9801f2002034c6a840298002000c1988e97002e015c3aa8e7b04b609e401080290f3238a47138bf90a7e13bc0ca802e806f0024111402f800217340cb83b10612130a014c0030a5500860008525000607c200fcc53189e3ff410b8c2e80372d541b9801e802f000400d83310eaa03e409c8b0b059207aa007c0010662096c048805701b6000c73d82791e8e1e2c5fa80ef1bf9000e000800f093e3c2c0758ded011a000a007c00f00021d5400b800911b5005e00082730eaa015c294800b03a600541b484b3006a22bc01c9001007e292c586400f84e6000421f80571bda09dc2c4800f004214fc1928162801f00042c48ded00ae002c29481d300aa178421f801506d2149c014801d01d63dbc34a80c1096600bc01a800f115e037400b403583a6353c69e845d1b1900be163800e802f10fc259801d0f4e37f40158139002e05dc1d884a518662a5a015c1e51dcd00a60008ded087e149c176400380020bec2f582d31b5e000a013c0570001009600080250016347401340258002002c02b89a505f600a405a8025018212cc017802b1d363632017c001004e00942938c068057002c00488928053005435540278002002c07e40258eaa0002011c5290d210056017800080070004664869515b63fec00a80c11caa000a00cc2b700dd00560c280de802300042e681250832070a006c8f5037e28ea000c0011ea6320400a80110002003400c85231c5a08e401d81130392350c0aa80988033004400c800104e6008c01b849d031e021c01d8113004e1f2c380863101b208d403c8e34804703c400c8113002209cc0438025004e047c28087011a86008c3198f05024233ac0ab4025802209cc00c81130392002407a80f08033148c00ac5a50002003429680150aaa006409d837e80330044000800d0139)) (q (ReplayFast.packedGroup 3 0x2e000800700ae23a2004c001000e005402b805508b6002c004800d002200fc44c8405003a0b24026400d8012001c44f8001001a001c164801d0006009400788131c1222b2007c007002a2352006c003000e0054343862b001a2354000802500aa116c007400d8002001c02b80228013000400380150eaa000c012805508b62024465889501d2007416488a51d921a1c315801a800f000402b8755000e004c004800d0032277a006c0010012004c02b801713f10026000801f001a002400a80570eaa0014012805508b6032c5758017007e19140a3401f802600140fa401980021d54294810e802f17ec000800d000e) (ReplayFast.packedGroup 2 0x20bec00080070eaa236c003801511aa002c0038003004a00146098812800b00240038003004a1b4c31980051e8a204a002c0010d921b54367860d080a002c00485cb056a001c00a8755000a000c012805508b604f422282bb0bf623d429481b311dd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28985 : (runProg 6 (evenMask 217) (s28985,get4 s28985 0) p28985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h15 h40 h63 h64 h76 h80 h84 h88 h94 h96 h99 h100 h104 h109 h116 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s28985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4732 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z994 u52 52),Z5503,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u40 Z2055 40),Z6536,(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z3319⟩,⟨⟨Z267,(R Z5071 u84 84),Z267,Z267⟩,⟨(R u57 Z1248 57),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,Z6892,Z2280,Z2280⟩,Z3564⟩,⟨⟨(R u76 Z481 76),(R (R Z5207 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1461,(R Z5833 u109 109),Z1461,Z1461⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7294 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5367,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z6148,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R Z2877 u127 127),Z7654,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4950,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1067,Z5542,Z1067,Z1067⟩,⟨(R (R Z2157 u46 46) u58 58),Z6700,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u71 Z318 71),(R (R Z5103 u84 84) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5748,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2396 u109 109),(R Z6942 u80 80),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3608⟩,⟨⟨Z535,(R Z5256 u100 100),Z535,Z535⟩,⟨(R u96 Z1580 96),(R (R Z5861 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u99 Z2658 99),Z7354,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3840⟩,⟨⟨(R u1 Z823 1),Z5397,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z6240,Z1895,Z1895⟩,(R u121 Z2953 121),Z4387⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4995 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1114 88),Z5582,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2196,(R Z6764 u80 80),Z2196,Z2196⟩,Z3425⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5141 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1364,Z5771,Z1364,Z1364⟩,⟨(R u40 Z2459 40),Z7054,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3690⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5283,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5984,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2761,(R Z7457 u80 80),Z2761,Z2761⟩,Z4068⟩,⟨⟨Z882,(R Z5447 u100 100),Z882,Z882⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6340 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3020 57),Z4539⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5034 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5673 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,Z6820,Z2245,Z2245⟩,Z3501⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1403,Z5798,Z1403,Z1403⟩,⟨(R u57 Z2515 57),Z7129,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3727⟩,⟨⟨(R Z650 u109 109),Z5318,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1755,Z6052,Z1755,Z1755⟩,⟨Z2825,Z7563,Z2825,Z2825⟩,(R Z4184 u84 84)⟩,⟨⟨Z922,Z5475,Z922,Z922⟩,⟨(R u7 Z1992 7),Z6400,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z3105 116),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4912 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1032,(R (R Z5507 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z6568,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3323⟩,⟨⟨Z288,(R Z5079 u84 84),Z288,Z288⟩,⟨(R u121 Z1270 121),Z5710,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2289 u100 100),Z6911,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3570⟩,⟨⟨Z491,(R (R Z5221 u63 63) u127 127),Z491,Z491⟩,⟨Z1484,Z5840,Z1484,Z1484⟩,⟨(R u116 Z2599 116),(R Z7303 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3803⟩,⟨⟨(R u71 Z748 71),Z5375,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,(R Z6176 u80 80),Z1833,Z1833⟩,⟨(R u116 (R u88 Z2917 88) 116),Z7742,(R u116 (R u88 Z2917 88) 116),(R u116 (R u88 Z2917 88) 116)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4961,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1074,(R (R Z5550 u63 63) u127 127),Z1074,Z1074⟩,⟨Z2164,(R Z6716 u80 80),Z2164,Z2164⟩,Z3380⟩,⟨⟨(R u71 Z324 71),(R Z5111 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1322,(R (R Z5752 u63 63) u127 127),Z1322,Z1322⟩,⟨(R Z2423 u15 15),Z6951,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3613⟩,⟨⟨(R u76 Z576 76),Z5262,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u96 Z1585 96),(R (R Z5868 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u116 Z2703 116),(R Z7399 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3859⟩,⟨⟨(R u65 Z847 65),Z5406,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,Z6260,Z1903,Z1903⟩,(R u121 Z2957 121),Z4408⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5005,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5655 u100 100) u109 109),Z1129,Z1129⟩,⟨(R u99 Z2220 99),(R Z6779 u80 80),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3441⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1379,Z5777,Z1379,Z1379⟩,⟨(R u64 Z2464 64),Z7059,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3707⟩,⟨⟨Z609,(R (R (R Z5291 u63 63) u109 109) u127 127),Z609,Z609⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨Z2770,Z7498,Z2770,Z2770⟩,Z4096⟩,⟨⟨Z907,Z5461,Z907,Z907⟩,⟨Z1968,Z6354,Z1968,Z1968⟩,(R u57 Z3033 57),Z4555⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5040,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2253,Z6842,Z2253,Z2253⟩,Z3512⟩,⟨⟨Z459,(R (R (R Z5177 u63 63) u84 84) u127 127),Z459,Z459⟩,⟨(R u96 Z1421 96),(R (R Z5806 u63 63) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 Z2541 121),Z7176,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨Z654,Z5323,Z654,Z654⟩,⟨(R Z1759 u100 100),Z6070,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2837,Z7574,Z2837,Z2837⟩,Z4211⟩,⟨⟨Z941,(R (R Z5480 u63 63) u127 127),Z941,Z941⟩,⟨(R u71 Z2018 71),Z6416,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z3157 121) 126),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4919 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,(R Z5523 u100 100),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z6592,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3333⟩,⟨⟨Z293,(R Z5086 u84 84),Z293,Z293⟩,⟨(R u121 Z1277 121),(R (R Z5724 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6922,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3581⟩,⟨⟨(R Z517 u12 12),Z5229,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1496 u94 94),(R (R Z5846 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2637 u35 35) u52 52),Z7317,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3820⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R (R Z5381 u63 63) u127 127),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1873,Z6188,Z1873,Z1873⟩,⟨(R u57 Z2945 57),Z7758,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4965 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5559 u109 109),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2177,Z6723,Z2177,Z2177⟩,Z3386⟩,⟨⟨(R u71 Z331 71),(R (R Z5128 u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1339 u94 94),Z5758,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2434,Z6967,Z2434,Z2434⟩,Z3637⟩,⟨⟨(R u76 Z586 76),Z5268,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z5872 u63 63) u127 127),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z7411 u80 80),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3866⟩,⟨⟨(R u65 Z854 65),(R (R Z5414 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u109 109),Z6292,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u121 Z2961 121),(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5012,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2230 99),(R Z6792 u80 80),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3456⟩,⟨⟨(R u1 Z398 1),(R Z5154 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z5784,Z1389,Z1389⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7070 u80 80),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3713⟩,⟨⟨(R Z623 u15 15),Z5301,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1729,Z6028,Z1729,Z1729⟩,⟨(R u126 Z2806 126),Z7525,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4123 u84 84)⟩,⟨⟨(R Z911 u84 84),Z5466,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1973 u104 104),Z6366,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u121 Z3048 121),(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5050 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z5690 u100 100),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R Z2264 u12 12),Z6852,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3522⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u96 Z1427 96),(R (R Z5815 u63 63) u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2548 121),Z7215,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨Z683,Z5337,Z683,Z683⟩,⟨Z1763,Z6100,Z1763,Z1763⟩,⟨Z2854,Z7591,Z2854,Z2854⟩,Z4239⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),Z6448,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3205 126),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4935,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1054,Z1054⟩,⟨(R Z2131 u109 109),Z6660,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3355⟩,⟨⟨Z297,(R Z5095 u84 84),Z297,Z297⟩,⟨Z1291,Z5740,Z1291,Z1291⟩,⟨(R u126 Z2390 126),(R Z6933 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3593⟩,⟨⟨(R u76 Z523 76),(R Z5247 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1564,(R (R Z5851 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u116 (R u99 Z2645 99) 116),Z7326,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3833⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),Z5388,(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1885,Z6224,Z1885,Z1885⟩,(R u121 Z2949 121),Z4364⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4977,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1103 88),(R (R Z5571 u63 63) u127 127),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2186,Z6751,Z2186,Z2186⟩,Z3415⟩,⟨⟨(R u7 Z335 7),(R (R Z5136 u84 84) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1347,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1347,Z1347⟩,⟨(R (R Z2451 u109 109) u127 127),Z6995,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3663⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5275,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1692 65),(R Z5972 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2738,(R Z7422 u80 80),Z2738,Z2738⟩,(R Z4052 u84 84)⟩,⟨⟨Z875,(R Z5423 u109 109),Z875,Z875⟩,⟨(R u40 Z1925 40),(R Z6304 u80 80),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u126 (R u121 Z2992 121) 126),Z4519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5021 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5668 u100 100),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2238,Z6808,Z2238,Z2238⟩,Z3471⟩,⟨⟨(R u65 Z422 65),(R Z5163 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z5788 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z7085,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3719⟩,⟨⟨Z631,(R (R Z5311 u63 63) u127 127),Z631,Z631⟩,⟨Z1738,Z6040,Z1738,Z1738⟩,⟨(R u126 Z2813 126),Z7540,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨Z915,Z5471,Z915,Z915⟩,⟨Z1977,Z6380,Z1977,Z1977⟩,(R Z3069 u127 127),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5056 u63 63) u127 127),Z247,Z247⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u76 Z2272 76),Z6887,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3531⟩,⟨⟨(R u76 Z477 76),Z5194,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1436 76),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7232,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5356 u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u99 Z1808 99),(R Z6112 u80 80),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2872 u127 127),Z7601,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4275⟩,⟨⟨Z973,(R (R Z5493 u63 63) u127 127),Z973,Z973⟩,⟨(R u40 Z2047 40),Z6472,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u64 (R u62 Z3276 62) 64),(R (R Z4727 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4904 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5504,Z1023,Z1023⟩,⟨Z2083,Z6548,Z2083,Z2083⟩,Z3320⟩,⟨⟨Z268,(R (R (R Z5072 u63 63) u84 84) u127 127),Z268,Z268⟩,⟨(R u57 Z1250 57),(R Z5705 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2281 76),Z6897,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3566⟩,⟨⟨(R u76 Z482 76),Z5212,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5834 u63 63) u109 109) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2589 116),(R Z7295 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3786⟩,⟨⟨(R u71 Z742 71),Z5371,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6160,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2878,Z7661,Z2878,Z2878⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4951 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,Z5544,Z1070,Z1070⟩,⟨(R (R Z2159 u46 46) u58 58),Z6708,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u71 Z320 71),(R Z5105 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1312 u58 58),(R (R Z5749 u63 63) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2401,Z6946,Z2401,Z2401⟩,Z3609⟩,⟨⟨(R Z545 u67 67),(R (R (R Z5257 u63 63) u100 100) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u96 Z1581 96),(R (R Z5862 u63 63) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u116 Z2693 116),Z7366,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3841⟩,⟨⟨(R u65 Z840 65),Z5401,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6244,Z1897,Z1897⟩,(R u121 Z2954 121),(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5000 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1115 88),(R (R Z5583 u63 63) u127 127),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R Z2210 u35 35),Z6766,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3427⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5142 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1372,Z5772,Z1372,Z1372⟩,⟨Z2461,Z7055,Z2461,Z2461⟩,Z3691⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5284 u63 63) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5990,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2766,Z7489,Z2766,Z2766⟩,(R Z4075 u100 100)⟩,⟨⟨Z895,(R Z5449 u100 100),Z895,Z895⟩,⟨Z1957,(R Z6348 u80 80),Z1957,Z1957⟩,(R u57 Z3021 57),Z4540⟩⟩,⟨⟨⟨Z164,(R (R (R Z5035 u63 63) u109 109) u127 127),Z164,Z164⟩,⟨(R u71 Z1171 71),(R Z5674 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,Z6825,Z2247,Z2247⟩,Z3503⟩,⟨⟨(R u65 Z431 65),(R Z5172 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1409,Z5800,Z1409,Z1409⟩,⟨(R u57 Z2518 57),Z7141,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R Z651 u109 109),Z5320,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1756,Z6056,Z1756,Z1756⟩,⟨Z2826,Z7568,Z2826,Z2826⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨Z926,Z5476,Z926,Z926⟩,⟨(R u7 Z1993 7),Z6404,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z3117 116),(R (R Z4669 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4913 u84 84) u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1038,(R (R Z5508 u63 63) u127 127),Z1038,Z1038⟩,⟨(R u57 Z2100 57),Z6572,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3324⟩,⟨⟨Z290,(R (R Z5080 u84 84) u109 109),Z290,Z290⟩,⟨(R u121 Z1271 121),Z5715,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z6918,Z2310,Z2310⟩,Z3572⟩,⟨⟨Z493,Z5225,Z493,Z493⟩,⟨Z1485,Z5841,Z1485,Z1485⟩,⟨(R u116 Z2602 116),Z7308,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3805⟩,⟨⟨(R u71 Z749 71),Z5376,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u40 Z1836 40),Z6178,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z2939 57),Z7744,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4313⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4962,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1075,Z5556,Z1075,Z1075⟩,⟨Z2167,Z6718,Z2167,Z2167⟩,Z3382⟩,⟨⟨(R u71 Z325 71),(R Z5113 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1328,Z5754,Z1328,Z1328⟩,⟨(R (R Z2425 u15 15) u63 63),Z6959,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3620⟩,⟨⟨(R u76 Z580 76),Z5264,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1590,Z5869,Z1590,Z1590⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z7401 u80 80),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3861⟩,⟨⟨(R u65 Z849 65),(R (R Z5407 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1909,Z6272,Z1909,Z1909⟩,(R u121 Z2958 121),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5008,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5656 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,(R Z6780 u80 80),Z2222,Z2222⟩,Z3443⟩,⟨⟨Z387,(R Z5148 u84 84),Z387,Z387⟩,⟨Z1384,(R (R Z5778 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u40 Z2472 40),Z7064,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3708⟩,⟨⟨Z618,Z5292,Z618,Z618⟩,⟨Z1723,Z6008,Z1723,Z1723⟩,⟨Z2771,Z7503,Z2771,Z2771⟩,Z4099⟩,⟨⟨Z908,Z5462,Z908,Z908⟩,⟨Z1969,Z6356,Z1969,Z1969⟩,(R u57 Z3034 57),Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5041 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R Z5680 u100 100) u109 109),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2254,Z6844,Z2254,Z2254⟩,Z3517⟩,⟨⟨(R Z461 u12 12),(R Z5180 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u76 Z1423 76),(R (R Z5810 u63 63) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2542 121),Z7203,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨Z657,Z5324,Z657,Z657⟩,⟨(R Z1760 u100 100),Z6080,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2850 u63 63),Z7577,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4221 u109 109)⟩,⟨⟨Z943,(R Z5484 u109 109),Z943,Z943⟩,⟨(R u71 Z2019 71),Z6428,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3197 126),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1047,(R Z5525 u100 100),Z1047,Z1047⟩,⟨(R u121 Z2119 121),Z6600,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351⟩,⟨⟨Z294,(R (R (R Z5087 u63 63) u84 84) u127 127),Z294,Z294⟩,⟨(R u121 Z1279 121),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6923,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3585⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5231,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R Z1497 u94 94),Z5848,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2638 u35 35) u52 52),Z7320,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,Z3823⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z5384,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1876,Z6196,Z1876,Z1876⟩,⟨(R u57 Z2946 57),Z7765,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4967 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5562 u109 109),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2180,Z6725,Z2180,Z2180⟩,Z3388⟩,⟨⟨(R u71 Z332 71),(R (R Z5129 u84 84) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1340 u94 94),Z5759,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6974,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3641⟩,⟨⟨(R u76 Z587 76),Z5270,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,Z5956,Z1659,Z1659⟩,⟨Z2719,(R Z7413 u80 80),Z2719,Z2719⟩,Z3868⟩,⟨⟨(R u65 Z856 65),(R (R Z5416 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u109 109),(R Z6294 u80 80),(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u121 Z2962 121),(R Z4487 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R Z5663 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2233 99),Z6796,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3458⟩,⟨⟨(R u65 Z415 65),(R Z5155 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5785 u63 63) u127 127),Z1390,Z1390⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7072 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3715⟩,⟨⟨(R Z625 u15 15),(R (R Z5302 u63 63) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1730,Z6032,Z1730,Z1730⟩,⟨(R u126 Z2807 126),Z7527,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4128 u84 84)⟩,⟨⟨(R Z912 u84 84),Z5467,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1974 u104 104),Z6368,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z3058 121),(R Z4635 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5052,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z5691 u100 100),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R Z2268 u12 12),Z6857,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3527⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1430 76),(R (R Z5816 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2550 121),Z7217,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3757⟩,⟨⟨Z685,(R (R Z5339 u63 63) u127 127),Z685,Z685⟩,⟨(R Z1764 u100 100),Z6104,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2855,Z7593,Z2855,Z2855⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5488,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u40 Z2041 40),Z6456,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u126 Z3207 126),(R (R Z4717 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4936 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1056,Z5532,Z1056,Z1056⟩,⟨Z2136,Z6664,Z2136,Z2136⟩,Z3357⟩,⟨⟨Z298,(R Z5096 u84 84),Z298,Z298⟩,⟨Z1296,Z5741,Z1296,Z1296⟩,⟨(R u126 Z2391 126),(R Z6934 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3594⟩,⟨⟨(R u76 Z525 76),(R Z5248 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5852 u63 63) u127 127),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u116 Z2646 116),Z7334,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3835⟩,⟨⟨Z811,(R (R Z5389 u63 63) u127 127),Z811,Z811⟩,⟨Z1888,Z6232,Z1888,Z1888⟩,(R u121 Z2950 121),(R Z4375 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4978 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1105 88),Z5574,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2187,Z6752,Z2187,Z2187⟩,Z3417⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1349,Z5768,Z1349,Z1349⟩,⟨(R Z2452 u127 127),Z7026,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3675⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5276 u63 63) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7430 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4056⟩,⟨⟨Z876,Z5427,Z876,Z876⟩,⟨(R u40 Z1928 40),(R Z6312 u80 80),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4523 u109 109)⟩⟩,⟨⟨⟨Z141,Z5022,Z141,Z141⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5669 u100 100),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,Z3472⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5793 u109 109),Z1394,Z1394⟩,⟨Z2507,Z7091,Z2507,Z2507⟩,Z3721⟩,⟨⟨Z646,(R (R Z5312 u63 63) u127 127),Z646,Z646⟩,⟨Z1743,(R Z6044 u80 80),Z1743,Z1743⟩,⟨(R u126 Z2815 126),Z7542,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4164 u84 84)⟩,⟨⟨(R Z916 u84 84),(R (R Z5472 u63 63) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6386,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3071,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z259,(R Z5059 u84 84),Z259,Z259⟩,⟨Z1235,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1235,Z1235⟩,⟨Z2274,Z6888,Z2274,Z2274⟩,Z3533⟩,⟨⟨(R u76 Z478 76),Z5199,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5826 u109 109),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7249,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5361 u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z6120,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R Z2873 u127 127),Z7606,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4279⟩,⟨⟨Z978,Z5496,Z978,Z978⟩,⟨(R u40 Z2052 40),Z6480,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z4728 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4905 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,(R (R Z5505 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u57 Z2086 57),Z6556,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3321⟩,⟨⟨Z269,(R (R Z5076 u84 84) u100 100),Z269,Z269⟩,⟨(R u121 Z1265 121),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2284 76),Z6901,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3568⟩,⟨⟨Z484,Z5216,Z484,Z484⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2590 116),(R Z7297 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3789⟩,⟨⟨(R u71 Z745 71),(R (R Z5372 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u40 Z1829 40),Z6168,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u64 (R u40 Z2886 40) 64),Z7682,(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4955,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,Z5548,Z1072,Z1072⟩,⟨(R (R Z2161 u46 46) u58 58),Z6714,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3376⟩,⟨⟨(R u71 Z321 71),(R Z5106 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5750,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2402,Z6947,Z2402,Z2402⟩,Z3610⟩,⟨⟨(R u76 Z574 76),Z5258,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 Z1582 96),(R (R Z5865 u63 63) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u116 Z2694 116),Z7396,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3854⟩,⟨⟨(R u65 Z843 65),(R (R Z5402 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z6248,Z1898,Z1898⟩,(R u121 Z2955 121),Z4399⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1118 88),(R (R Z5585 u63 63) u127 127),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2213 u35 35),Z6767,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3428⟩,⟨⟨(R u71 Z361 71),(R Z5145 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,(R (R Z5773 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u64 (R u40 Z2462 40) 64),Z7056,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3692⟩,⟨⟨Z599,(R Z5288 u109 109),Z599,Z599⟩,⟨(R u65 Z1703 65),Z5992,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2767,Z7491,Z2767,Z2767⟩,Z4087⟩,⟨⟨Z897,(R Z5452 u100 100),Z897,Z897⟩,⟨Z1959,Z6350,Z1959,Z1959⟩,(R u57 Z3022 57),Z4548⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z5036,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u71 Z1172 71),(R Z5676 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z6828,Z2248,Z2248⟩,Z3505⟩,⟨⟨Z436,(R Z5175 u84 84),Z436,Z436⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5801 u63 63) u127 127),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u121 Z2535 121),Z7167,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨Z652,Z5321,Z652,Z652⟩,⟨Z1757,Z6064,Z1757,Z1757⟩,⟨Z2828,Z7569,Z2828,Z2828⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨Z938,Z5478,Z938,Z938⟩,⟨(R u7 Z1997 7),Z6410,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3120 u128 128),(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4914 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1041,(R Z5521 u100 100),Z1041,Z1041⟩,⟨(R u57 Z2102 57),Z6580,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3326⟩,⟨⟨Z291,(R Z5081 u84 84),Z291,Z291⟩,⟨(R u121 Z1274 121),(R (R Z5716 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6919,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3574⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5226,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1487,(R (R Z5842 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2611,Z7310,Z2611,Z2611⟩,Z3806⟩,⟨⟨(R u71 Z751 71),Z5377,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1842 u35 35) u52 52),Z6180,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u57 Z2940 57),Z7745,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4316⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4963,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1076,Z5557,Z1076,Z1076⟩,⟨Z2173,Z6719,Z2173,Z2173⟩,Z3384⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1336 u94 94),Z5755,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6961,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z3633⟩,⟨⟨(R u76 Z581 76),Z5266,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1605 u127 127),(R (R Z5870 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7403 u80 80),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3862⟩,⟨⟨(R u65 Z851 65),Z5409,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u109 109),Z6280,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2959 121),(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5010,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z5659 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 Z2223 99),(R Z6781 u80 80),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R Z5150 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,Z5780,Z1386,Z1386⟩,⟨(R u64 (R u40 Z2474 40) 64),(R Z7068 u80 80),(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3710⟩,⟨⟨(R Z620 u15 15),Z5296,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1724,Z6016,Z1724,Z1724⟩,⟨(R u126 Z2800 126),Z7508,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4108⟩,⟨⟨Z909,(R (R Z5463 u63 63) u127 127),Z909,Z909⟩,⟨(R Z1971 u104 104),Z6362,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z3046 121),Z4584⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5046 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1212 88),(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2256,Z6845,Z2256,Z2256⟩,Z3519⟩,⟨⟨(R Z462 u12 12),(R Z5181 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1424,Z5812,Z1424,Z1424⟩,⟨(R u121 Z2544 121),Z7205,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3741⟩,⟨⟨Z663,Z5325,Z663,Z663⟩,⟨(R Z1761 u100 100),Z6086,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2851 u63 63),Z7588,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4224 u109 109)⟩,⟨⟨Z958,(R Z5485 u109 109),Z958,Z958⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6436,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3198 126),(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4921,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R Z5529 u100 100),Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z6614,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352⟩,⟨⟨Z295,(R Z5093 u84 84),Z295,Z295⟩,⟨(R u121 Z1280 121),Z5736,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2386 126),Z6928,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589⟩,⟨⟨(R Z519 u15 15),Z5233,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1498 u94 94),(R (R Z5849 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z7322,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3824⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u32 32),Z5385,(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z781 u12 12) u15 15) u32 32)⟩,⟨Z1877,Z6200,Z1877,Z1877⟩,(R u57 Z2947 57),Z4344⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4968,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5565 u63 63) u109 109) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2183,Z6732,Z2183,Z2183⟩,Z3390⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5132 u84 84) u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1341,(R (R Z5760 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2449 u109 109),Z6976,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3656⟩,⟨⟨(R u76 Z588 76),Z5271,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1666 1),Z5964,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2731,(R Z7415 u80 80),Z2731,Z2731⟩,Z3875⟩,⟨⟨Z859,(R (R Z5417 u63 63) u127 127),Z859,Z859⟩,⟨(R Z1923 u109 109),(R Z6296 u80 80),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u121 Z2963 121),(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5665 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2234,Z6803,Z2234,Z2234⟩,Z3469⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5786,Z1391,Z1391⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z7073 u80 80),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3716⟩,⟨⟨Z626,(R (R Z5306 u63 63) u127 127),Z626,Z626⟩,⟨Z1734,Z6036,Z1734,Z1734⟩,⟨(R u126 Z2809 126),Z7528,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4147 u84 84)⟩,⟨⟨(R Z913 u84 84),Z5468,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1975,Z6370,Z1975,Z1975⟩,(R u121 Z3059 121),(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5053 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1224 88),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2269,Z6878,Z2269,Z2269⟩,Z3528⟩,⟨⟨Z473,(R (R (R Z5191 u63 63) u84 84) u127 127),Z473,Z473⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5819 u109 109),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u121 Z2551 121),Z7221,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩,⟨⟨Z687,(R Z5352 u100 100),Z687,Z687⟩,⟨(R u99 Z1803 99),Z6106,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2863,Z7594,Z2863,Z2863⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5489,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u40 Z2042 40),Z6460,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4719 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4941,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,Z5539,Z1058,Z1058⟩,⟨Z2138,Z6672,Z2138,Z2138⟩,Z3359⟩,⟨⟨(R u7 Z309 7),(R Z5100 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1302,(R (R Z5742 u63 63) u127 127),Z1302,Z1302⟩,⟨(R u126 Z2393 126),(R Z6936 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3595⟩,⟨⟨(R u76 Z526 76),(R Z5249 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),Z5858,(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z7337,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3837⟩,⟨⟨(R u1 Z814 1),(R Z5395 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,(R Z6234 u80 80),Z1893,Z1893⟩,(R u121 Z2951 121),Z4380⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4991 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1106 88),Z5575,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2188,Z6758,Z2188,Z2188⟩,Z3422⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5138 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1358,Z5769,Z1358,Z1358⟩,⟨(R (R Z2453 u109 109) u127 127),Z7037,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3677⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5279,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1695 65),Z5976,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7445 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4060⟩,⟨⟨Z877,Z5429,Z877,Z877⟩,⟨Z1931,(R Z6316 u80 80),Z1931,Z1931⟩,(R u126 (R u121 Z2997 121) 126),(R Z4524 u109 109)⟩⟩,⟨⟨⟨Z160,Z5027,Z160,Z160⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5670 u100 100),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2243,Z6815,Z2243,Z2243⟩,Z3475⟩,⟨⟨(R u65 Z427 65),(R (R Z5165 u84 84) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1396,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1396,Z1396⟩,⟨(R u57 Z2509 57),Z7097,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩,⟨⟨(R Z647 u109 109),(R Z5315 u100 100),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1744,Z6046,Z1744,Z1744⟩,⟨(R u126 Z2816 126),Z7553,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4168 u84 84)⟩,⟨⟨Z917,(R Z5473 u109 109),Z917,Z917⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6392,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u64 Z3077 64),Z4651⟩⟩,⟨⟨⟨Z262,(R (R Z5061 u84 84) u100 100),Z262,Z262⟩,⟨(R u57 Z1239 57),(R Z5702 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2275 76),Z6889,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3534⟩,⟨⟨(R u76 Z479 76),Z5201,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1447,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1447,Z1447⟩,⟨(R (R Z2584 u52 52) u58 58),Z7266,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3780⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z5362 u63 63) u100 100) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z6124,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R Z2875 u127 127),Z7627,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4284 u109 109)⟩,⟨⟨Z984,(R (R Z5498 u63 63) u127 127),Z984,Z984⟩,⟨(R u40 Z2053 40),Z6484,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3317,(R (R Z4729 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4910 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1027,Z5506,Z1027,Z1027⟩,⟨(R u57 Z2089 57),Z6560,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3322⟩,⟨⟨Z270,(R Z5077 u84 84),Z270,Z270⟩,⟨(R u121 Z1268 121),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2287 76),Z6909,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3569⟩,⟨⟨Z485,Z5220,Z485,Z485⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2598 116),(R Z7298 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3801⟩,⟨⟨(R u71 Z746 71),Z5373,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1831 40),Z6172,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 (R u88 Z2911 88) 116),Z7686,(R u116 (R u88 Z2911 88) 116),(R u116 (R u88 Z2911 88) 116)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4959,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1073,Z5549,Z1073,Z1073⟩,⟨(R (R Z2162 u46 46) u58 58),Z6715,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R u71 Z322 71),(R (R Z5107 u84 84) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5751 u63 63) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2412,Z6949,Z2412,Z2412⟩,Z3611⟩,⟨⟨(R u76 Z575 76),Z5259,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 Z1584 96),(R (R Z5867 u63 63) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u116 Z2697 116),(R Z7398 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3858⟩,⟨⟨(R u65 Z845 65),Z5403,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1900,Z6256,Z1900,Z1900⟩,(R u121 Z2956 121),Z4405⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5004 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),(R (R Z5586 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 Z2217 99),Z6769,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3430⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5146 u84 84),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1378,Z5776,Z1378,Z1378⟩,⟨(R u40 Z2463 40),Z7058,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3696⟩,⟨⟨Z606,(R Z5290 u109 109),Z606,Z606⟩,⟨(R u65 Z1704 65),Z5996,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2769,Z7497,Z2769,Z2769⟩,(R Z4092 u109 109)⟩,⟨⟨Z899,(R (R (R Z5453 u63 63) u100 100) u127 127),Z899,Z899⟩,⟨Z1960,Z6352,Z1960,Z1960⟩,(R u57 Z3032 57),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,Z5039,Z194,Z194⟩,⟨(R u71 Z1174 71),(R Z5678 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,Z6840,Z2250,Z2250⟩,Z3509⟩,⟨⟨Z440,(R Z5176 u84 84),Z440,Z440⟩,⟨(R (R Z1417 u12 12) u32 32),Z5804,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u121 Z2538 121),(R Z7173 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩,⟨⟨Z653,Z5322,Z653,Z653⟩,⟨Z1758,Z6068,Z1758,Z1758⟩,⟨Z2829,Z7572,Z2829,Z2829⟩,Z4200⟩,⟨⟨Z940,Z5479,Z940,Z940⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6412,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4672 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4915 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R Z5522 u100 100),Z1044,Z1044⟩,⟨(R u121 Z2112 121),Z6588,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3328⟩,⟨⟨Z292,(R Z5082 u84 84),Z292,Z292⟩,⟨(R u121 Z1276 121),Z5723,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6920,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3575⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5227 u109 109),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R Z1495 u94 94),Z5845,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2613,Z7316,Z2613,Z2613⟩,Z3809⟩,⟨⟨(R Z754 u80 80),Z5380,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1871,Z6184,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z7747,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4328⟩⟩,⟨⟨⟨Z35,Z4964,Z35,Z35⟩,⟨Z1082,(R (R Z5558 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2175,Z6721,Z2175,Z2175⟩,Z3385⟩,⟨⟨(R u71 Z330 71),(R (R Z5127 u84 84) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1337 u94 94),Z5757,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2432,Z6963,Z2432,Z2432⟩,Z3635⟩,⟨⟨(R u76 Z582 76),(R (R Z5267 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R (R Z5871 u63 63) u127 127),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7408 u80 80),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3864⟩,⟨⟨(R u65 Z853 65),(R (R Z5411 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1920,Z6284,Z1920,Z1920⟩,(R u121 Z2960 121),(R Z4471 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5011 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R Z5661 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2224 99),(R Z6783 u80 80),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R Z5151 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R (R Z5782 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2481,(R Z7069 u80 80),Z2481,Z2481⟩,Z3712⟩,⟨⟨(R Z621 u15 15),(R (R Z5297 u63 63) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1726,Z6020,Z1726,Z1726⟩,⟨(R u126 Z2803 126),Z7523,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z910,Z5464,Z910,Z910⟩,⟨(R Z1972 u104 104),Z6364,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u121 Z3047 121),(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5048,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5689 u100 100),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2259,Z6847,Z2259,Z2259⟩,Z3521⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5813 u63 63) u127 127),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u121 Z2547 121),Z7212,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5326 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1762 u100 100),Z6092,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2852,Z7589,Z2852,Z2852⟩,Z4227⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5486 u109 109),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6440,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3204 126),(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4931,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R Z5530 u100 100),Z1051,Z1051⟩,⟨(R u121 Z2125 121),Z6628,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353⟩,⟨⟨Z296,(R (R Z5094 u84 84) u109 109),Z296,Z296⟩,⟨Z1288,(R (R Z5737 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u126 Z2388 126),(R Z6932 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩,⟨⟨(R u76 Z522 76),(R (R Z5234 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1553,Z5850,Z1553,Z1553⟩,⟨(R u116 Z2643 116),Z7324,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3830⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5387,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1879,Z6212,Z1879,Z1879⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4356⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4976,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5570,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2185,(R Z6749 u80 80),Z2185,Z2185⟩,Z3413⟩,⟨⟨Z334,(R (R Z5134 u84 84) u100 100),Z334,Z334⟩,⟨Z1346,(R Z5765 u109 109),Z1346,Z1346⟩,⟨(R (R Z2450 u109 109) u127 127),Z6993,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3661⟩,⟨⟨(R u76 Z592 76),Z5274,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5968,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2735,(R Z7417 u80 80),Z2735,Z2735⟩,Z3881⟩,⟨⟨Z864,Z5420,Z864,Z864⟩,⟨Z1924,(R Z6300 u80 80),Z1924,Z1924⟩,(R u121 Z2964 121),(R Z4507 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5020 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5666 u100 100),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u99 Z2235 99),Z6806,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3470⟩,⟨⟨(R u65 Z421 65),(R Z5162 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R (R Z5787 u63 63) u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7078 u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3718⟩,⟨⟨Z628,(R (R Z5309 u63 63) u127 127),Z628,Z628⟩,⟨Z1735,Z6038,Z1735,Z1735⟩,⟨(R u126 Z2812 126),Z7535,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4148 u84 84)⟩,⟨⟨(R Z914 u84 84),Z5470,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1976 u104 104),Z6372,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z3060 121),(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5055 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5696 u100 100),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2271,Z6885,Z2271,Z2271⟩,Z3530⟩,⟨⟨Z476,(R (R (R Z5192 u63 63) u84 84) u127 127),Z476,Z476⟩,⟨(R u96 Z1433 96),(R Z5821 u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2560,Z7226,Z2560,Z2560⟩,Z3775⟩,⟨⟨Z696,(R Z5353 u100 100),Z696,Z696⟩,⟨(R u99 Z1805 99),Z6108,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2864,Z7596,Z2864,Z2864⟩,(R Z4267 u100 100)⟩,⟨⟨Z972,Z5492,Z972,Z972⟩,⟨(R u40 Z2044 40),Z6462,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z4720 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4946,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1064,(R (R Z5541 u63 63) u127 127),Z1064,Z1064⟩,⟨Z2151,Z6692,Z2151,Z2151⟩,Z3372⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5746 u63 63) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2394 126),(R Z6937 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3596⟩,⟨⟨(R u76 Z529 76),(R Z5251 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R Z5859 u63 63) u127 127),(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z7339,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3839⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R Z6236 u80 80),Z1894,Z1894⟩,(R u121 Z2952 121),Z4383⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4992 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R Z5576 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2189,Z6761,Z2189,Z2189⟩,Z3424⟩,⟨⟨(R u7 Z339 7),(R Z5139 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1363,Z5770,Z1363,Z1363⟩,⟨Z2454,(R Z7053 u80 80),Z2454,Z2454⟩,Z3679⟩,⟨⟨(R u76 Z596 76),Z5282,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5980,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7447 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4064⟩,⟨⟨Z879,(R (R Z5430 u63 63) u127 127),Z879,Z879⟩,⟨(R u40 Z1937 40),(R Z6328 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u126 (R u121 Z2998 121) 126),Z4531⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5028 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1167 71),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2244,Z6817,Z2244,Z2244⟩,Z3498⟩,⟨⟨(R u65 Z428 65),(R (R Z5170 u84 84) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1398,Z5796,Z1398,Z1398⟩,⟨(R u57 Z2512 57),Z7114,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3726⟩,⟨⟨(R Z649 u109 109),Z5317,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1746,Z6048,Z1746,Z1746⟩,⟨(R u126 Z2818 126),Z7561,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4176 u84 84)⟩,⟨⟨Z919,Z5474,Z919,Z919⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6398,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R (R Z3095 u52 52) u58 58),Z4659⟩⟩,⟨⟨⟨Z265,(R Z5066 u84 84),Z265,Z265⟩,⟨(R u57 Z1242 57),(R Z5703 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2278 76),Z6891,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3563⟩,⟨⟨(R u76 Z480 76),Z5206,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1458,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1458,Z1458⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7293 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3782⟩,⟨⟨(R Z703 u94 94),Z5363,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z6136,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R Z2876 u127 127),Z7646,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4288⟩,⟨⟨(R (R Z992 u24 24) u52 52),(R (R Z5502 u63 63) u127 127),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u40 Z2054 40),Z6492,(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3318,(R (R Z4731 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28985 ok28985)
