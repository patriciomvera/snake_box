import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s26654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 8043681236124437119030) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027628456416746422278) (lf 7674728328156437577760) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 843877)) (node (node (lf 79791760605869320014209030) (lf 981894679258415176) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102815948431523) (lf 936845487771353136) (lf 102815948431523) (lf 102815948431523)) (lf 114912724082829) (lf 2007251)) (node (node (lf 3288473613) (lf 102265050841116) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 828755799051681800) (lf 106114751783085) (lf 106114751783085)) (lf 14698569923) (lf 3260685)) (node (node (lf 120407194837147) (lf 123156845821996) (lf 120407194837147) (lf 120407194837147)) (node (lf 864793395251757214) (lf 936849886958714892) (lf 864793395251757214) (lf 864793395251757214)) (lf 123710025195679) (lf 3293511))) (node (node (node (lf 1335429) (lf 10470121500) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 9150639008433912496192) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 828759099599880230) (lf 44535120453641) (lf 44535120453641)) (lf 598057)) (node (node (lf 42334217805837) (lf 1117021359777448042) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 5682263782215928414216) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 5436465227) (lf 206716307161204)) (node (node (lf 14027071633) (lf 9150638988642703196188) (lf 14027071633) (lf 14027071633)) (node (lf 1396180759362289702) (lf 7674728314962298044424) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 1630359) (lf 3195163)) (node (node (lf 1279039888305635348) (lf 123157516910646) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115288670369) (lf 6493974571253223391252) (lf 106115288670369) (lf 106115288670369)) (lf 15101321425) (lf 3391829))) (node (node (node (lf 4630585349) (lf 126453166161960) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 9150593979034708475980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 936859236700815496) (lf 7674737344151785357360) (lf 936859236700815496) (lf 936859236700815496)) (lf 1071985919098699946)) (node (node (lf 7526974222789667537028) (lf 864785690750451736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 6272586614173472079880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16040714443) (lf 1810621)) (node (node (lf 7748434236364146507923) (lf 15435874344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 7231790286609372577804) (lf 136352328261814) (lf 136352328261814)) (lf 50033349713947) (lf 3260711)) (node (node (lf 8117414155484147122316) (lf 119859653066816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 7453367392674450538516) (lf 15235375299) (lf 15235375299)) (lf 15369789603) (lf 3408225))) (node (node (node (lf 13221798021) (lf 14630838362) (lf 13221798021) (lf 13221798021)) (node (lf 3288670247) (lf 720657312494387220) (lf 3288670247) (lf 3288670247)) (lf 8043708269824413548682) (lf 16040911023)) (node (node (lf 1302673) (lf 981894675969933336) (lf 1302673) (lf 1302673)) (node (lf 1433771) (lf 828752500516749320) (lf 1433771) (lf 1433771)) (lf 123709085556881) (lf 3252619)) (node (node (lf 10256632915856673923078) (lf 1008922871206674472) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953559213) (lf 6051252709085342334988) (lf 12953559213) (lf 12953559213)) (lf 14832853197) (lf 3522875)) (node (node (lf 1302679) (lf 123159530176596) (lf 1302679) (lf 1302679)) (node (lf 125907840344261) (lf 828750302701420570) (lf 125907840344261) (lf 125907840344261)) (lf 1099008066820014244) (lf 3359091)))) (node (node (node (node (lf 548869) (lf 1105944) (lf 548869) (lf 548869)) (node (lf 1008894837821505680) (lf 8486529194683838267446) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736546106338197510) (lf 6494001601647080685604) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 843817)) (node (node (lf 109960357789828) (lf 1035940073810214988) (lf 109960357789828) (lf 109960357789828)) (node (lf 129205167055019) (lf 936859781019861066) (lf 129205167055019) (lf 129205167055019)) (lf 130306155323589) (lf 1728691)) (node (node (lf 5435957257) (lf 123155772080156) (lf 5435957257) (lf 5435957257)) (node (lf 97318457409680) (lf 828759097586614280) (lf 97318457409680) (lf 97318457409680)) (lf 1531287650685304852) (lf 3244303)) (node (node (lf 120409073901723) (lf 8486367059599694495788) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 828744804740546580) (lf 175926222913568) (lf 175926222913568)) (lf 14967070927) (lf 3244363))) (node (node (node (lf 1597575) (lf 1035913685531148316) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 8265096218100487585864) (lf 15235080355) (lf 15235080355)) (node (lf 4899512329) (lf 909828290939273254) (lf 4899512329) (lf 4899512329)) (lf 13355992209000575549482)) (node (node (lf 81000834017453136398098442) (lf 837755296490422296) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 6493920521460625080328) (lf 97318390292621) (lf 97318390292621)) (lf 5302214727) (lf 1007707)) (node (node (lf 1543675923) (lf 1026915279751708712) (lf 1543675923) (lf 1543675923)) (node (lf 12416639127) (lf 8781541966586139164680) (lf 12416639127) (lf 12416639127)) (lf 1843413) (lf 3391773)) (node (node (lf 88521223397517) (lf 136351656640566) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 7453205263087864905748) (lf 1597507) (lf 1597507)) (lf 15101305041) (lf 3539285))) (node (node (node (lf 2483200005) (lf 900814492802809900) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 9150593986731289870426) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1071964475802632260) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676941)) (node (node (lf 253969) (lf 12885426200) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 7674539163777948139528) (lf 1433647) (lf 1433647)) (lf 1712209) (lf 2105567)) (node (node (lf 83418980732527781374738436) (lf 1053944574500093992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1414197357163462682) (lf 8191020978444014092300) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 121510733373595) (lf 3195179)) (node (node (lf 2214846487) (lf 112163608428616) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 7231844335302459260950) (lf 55530505183301) (lf 55530505183301)) (lf 15772442819) (lf 3424613))) (node (node (node (lf 319495) (lf 15301959780) (lf 319495) (lf 319495)) (node (lf 2751766537) (lf 101165808132128) (lf 2751766537) (lf 2751766537)) (lf 8634058124478159274122) (lf 7449747505)) (node (node (lf 1433739) (lf 1117012562409111576) (lf 1433739) (lf 1433739)) (node (lf 1958063) (lf 8191093033839028895752) (lf 1958063) (lf 1958063)) (lf 941365585509941392) (lf 3482023)) (node (node (lf 819742003734659206) (lf 1008926169741606952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953542839) (lf 7231844329804901122060) (lf 12953542839) (lf 12953542839)) (lf 15101304989) (lf 3440961)) (node (node (lf 35736342732825) (lf 136353669906516) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 828753601236353050) (lf 125908377247941) (lf 125908377247941)) (lf 6912794663) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 109960223064088) (lf 548875) (lf 548875)) (node (lf 1008911880453062800) (lf 9150639005135377612858) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15503777987) (lf 8781397866791225835556) (lf 15503777987) (lf 15503777987)) (lf 991333)) (node (node (lf 221195) (lf 1026940570868416602) (lf 221195) (lf 221195)) (node (lf 8633913991695816810634) (lf 6051162634893771505672) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 121509793800333) (lf 958549)) (node (node (lf 9731940489) (lf 136349911810076) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 882806691161735176) (lf 3959873587) (lf 3959873587)) (lf 14832803989) (lf 3195157)) (node (node (lf 8043618172539944263818) (lf 9150611975841031946284) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559201) (lf 6272586620770541846548) (lf 12953559201) (lf 12953559201)) (lf 1827023) (lf 3457357))) (node (node (node (lf 1335443) (lf 100064886702120) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8634058121173113978952) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 7453376409769309945894) (lf 110514274869385) (lf 110514274869385)) (lf 131407411962059)) (node (node (lf 95118293082253) (lf 327704) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511141) (lf 6124994647185017716744) (lf 103915728511141) (lf 103915728511141)) (lf 7449731143) (lf 2105581)) (node (node (lf 10403094675) (lf 12482723880) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 5534689831825006821388) (lf 100617327796375) (lf 100617327796375)) (lf 2040033) (lf 3178785)) (node (node (lf 103914654638221) (lf 116560715481146) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 6272631656766815633428) (lf 13356277955) (lf 13356277955)) (lf 141302345375905) (lf 3490139))) (node (node (node (lf 10000343173) (lf 12214919222) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 9150639026026098540640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 999913478834339920) (lf 120410416455883) (lf 120410416455883)) (lf 1957999)) (node (node (lf 385035) (lf 14630469656) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 828750301493461000) (lf 3154468903) (lf 3154468903)) (lf 6510223437) (lf 2105569)) (node (node (lf 954848892909928580) (lf 1035933474257109032) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824107) (lf 7674521151578461880332) (lf 12550824107) (lf 12550824107)) (lf 120410684874907) (lf 3522861)) (node (node (lf 6375596055) (lf 125357748158536) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 828753600967917590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6778560549) (lf 3539307))) (node (node (node (lf 1368199) (lf 16643981319) (lf 1368199) (lf 1368199)) (node (lf 58826892337187) (lf 101166210785318) (lf 58826892337187) (lf 58826892337187)) (lf 42336231399437) (lf 958547)) (node (node (lf 1695879) (lf 864776894657396764) (lf 1695879) (lf 1695879)) (node (lf 35737416622121) (lf 828753600028393480) (lf 35737416622121) (lf 35737416622121)) (lf 6107603027) (lf 3211529)) (node (node (lf 18143619751945) (lf 1035953265466703912) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581215) (lf 7305649320498383061004) (lf 1581215) (lf 1581215)) (lf 8265136760400524181660) (lf 3178821)) (node (node (lf 87045020344130017658339344) (lf 136354072559706) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172896167502018) (lf 6493992592248802672672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407143526567) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422855203) (lf 9150539929242110165056) (lf 3422855203) (lf 3422855203)) (node (lf 44535120453701) (lf 7305703376888051138596) (lf 44535120453701) (lf 44535120453701)) (lf 8120999977)) (node (node (lf 1269899) (lf 1035953267949748324) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 7231754255613330292744) (lf 26941055131685) (lf 26941055131685)) (lf 8707854109071898132620) (lf 8121147495)) (node (node (lf 10805715081) (lf 8486403079600620503068) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 999900281473581064) (lf 12550824099) (lf 12550824099)) (lf 1728711) (lf 3277079)) (node (node (lf 18143888236565) (lf 109963377180726) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953460897) (lf 7674539170375017906196) (lf 12953460897) (lf 12953460897)) (lf 193520556818512) (lf 3244369))) (node (node (node (lf 1089541) (lf 116557561364520) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 8486529204579442917448) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399365) (lf 7305703380186586021930) (lf 14027399365) (lf 14027399365)) (lf 1071986469458690250)) (node (node (lf 112710479093893) (lf 123151745089560) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 7305586267904576503816) (lf 130304007577741) (lf 130304007577741)) (lf 14966989007) (lf 2007261)) (node (node (lf 12013723795) (lf 14227767336) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 6124985642184786214924) (lf 12886417590) (lf 12886417590)) (lf 16711950537) (lf 3326241)) (node (node (lf 6936696433977169445004) (lf 126456320278586) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624729795) (lf 828753600833699860) (lf 13624729795) (lf 13624729795)) (lf 7181492323) (lf 3244383))) (node (node (node (lf 11074117765) (lf 13691314252) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 1103463281961631756) (lf 26940786663461) (lf 26940786663461)) (lf 129207314784459) (lf 131407411994799)) (node (node (lf 647215) (lf 15704342552) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 7674566185375712411656) (lf 11879702695) (lf 11879702695)) (lf 123709085573325) (lf 17248821441)) (node (node (lf 116558702747780) (lf 1035937872303685672) (lf 116558702747780) (lf 116558702747780)) (node (lf 846779546229620890) (lf 828747003226963980) (lf 846779546229620890) (lf 846779546229620890)) (lf 990912328639266970) (lf 3359035)) (node (node (lf 14966595743) (lf 119860458373196) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 7674755344256643710998) (lf 125907571876035) (lf 125907571876035)) (lf 1099008066820260036) (lf 3408241))) (node (node (node (lf 79790579942186610048679940) (lf 1116994971498381370) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884532267570048622602) (lf 909820591069544490) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1495239061920055308) (lf 974899)) (node (node (lf 7600842271574581133446) (lf 94568469331996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288703017) (lf 7674593206973476683784) (lf 3288703017) (lf 3288703017)) (lf 14295916691) (lf 3326217)) (node (node (lf 50031738740763) (lf 105564659515436) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532079) (lf 7305676342096147333132) (lf 1532079) (lf 1532079)) (lf 1576312652513787934) (lf 3162439)) (node (node (lf 106113677910173) (lf 128658162139236) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172895966150788) (lf 7231916398394055458848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130857387704486) (lf 3441021))))) (node (node (node (node (node (lf 90117) (lf 85770966892568) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 9150503894947532996662) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 8781532972581023940640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 6913040425)) (node (node (lf 79174032212100) (lf 1035937874786959432) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204227498147) (lf 1071953476592713776) (lf 129204227498147) (lf 129204227498147)) (lf 130305886871749) (lf 2007219)) (node (node (lf 5435957261) (lf 105563585773596) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 7305676339897124077576) (lf 106114751766673) (lf 106114751766673)) (lf 14698569875) (lf 3326221)) (node (node (lf 102814874558611) (lf 136350985551916) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 5682272796012252938260) (lf 1581121) (lf 1581121)) (lf 1843423) (lf 3342663))) (node (node (node (lf 1597573) (lf 864776899690758172) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 8486421118188385828936) (lf 15235063971) (lf 15235063971)) (node (lf 4899528713) (lf 7305703377987562766374) (lf 4899528713) (lf 4899528713)) (lf 1925227)) (node (node (lf 80999653353768227677749252) (lf 85764591550488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 5903624711100845686792) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 5436465223) (lf 17249018041)) (node (node (lf 14027202705) (lf 918828887084204072) (lf 14027202705) (lf 14027202705)) (node (lf 12416639155) (lf 7453376393276635529224) (lf 12416639155) (lf 12416639155)) (lf 14967005383) (lf 3244315)) (node (node (lf 1279039888305635340) (lf 125356540198966) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197695665) (lf 828750302298767380) (lf 141300197695665) (lf 141300197695665)) (lf 15101321377) (lf 3424597))) (node (node (node (lf 1409392645) (lf 128652189450280) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 9150611993433217990732) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 891820490707484740) (lf 1663051) (lf 1663051)) (lf 15906726117)) (node (node (lf 7527046280383705464964) (lf 1008900880973791256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 828747002958528520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14966972615) (lf 1153055660864929980)) (node (node (lf 1220629) (lf 15704342568) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 7305577262904345001996) (lf 16644571321) (lf 16644571321)) (lf 12765696389844703002698) (lf 3309863)) (node (node (lf 8117414157133615890572) (lf 123158187999296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8338874188302428700867) (lf 7674728321559367811092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15772475619) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 14630871130) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 134702523645972) (lf 2751782921) (lf 2751782921)) (lf 8634004080183119200394) (lf 1076488969238724782)) (node (node (lf 1433745) (lf 1008916274136809496) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 7231862342004387381256) (lf 16040452267) (lf 16040452267)) (lf 123709085524113) (lf 3260675)) (node (node (lf 10256632915856606773254) (lf 1026937269984591912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 6272613637970259607564) (lf 12953559197) (lf 12953559197)) (lf 14832853149) (lf 3350935)) (node (node (lf 14966579351) (lf 125358553464916) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 7305631313796454940698) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 3252619)))) (node (node (node (node (lf 548871) (lf 1138712) (lf 548871) (lf 548871)) (node (lf 1008911880453079196) (lf 9150449853951027707962) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512067) (lf 828753601907441700) (lf 13490512067) (lf 13490512067)) (lf 8121016393)) (node (node (lf 109960827576454) (lf 1117004867103031372) (lf 109960827576454) (lf 109960827576454)) (node (lf 129205167022243) (lf 5460866824533992112136) (lf 129205167022243) (lf 129205167022243)) (lf 114912724033677) (lf 134155586912434)) (node (node (lf 3288604689) (lf 125354795368476) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 7305703361494888349704) (lf 864788446912544912) (lf 864788446912544912)) (lf 14295916741) (lf 3260687)) (node (node (lf 120409073868947) (lf 9150449846254446313516) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 7674521155976508391444) (lf 175926222913568) (lf 175926222913568)) (lf 1827035) (lf 3293515))) (node (node (node (lf 1204363) (lf 94567328481320) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 8265123239698251857992) (lf 12013887651) (lf 12013887651)) (node (lf 5436416009) (lf 936849888703545382) (lf 5436416009) (lf 5436416009)) (lf 13355992207350703931434)) (node (node (lf 81000834017453136196747268) (lf 864776894657298456) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460059301) (lf 828743704423596040) (lf 103915460059301) (lf 103915460059301)) (lf 6375989323) (lf 1007675)) (node (node (lf 1812111379) (lf 1035922479140667432) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 7674755336560062316552) (lf 101717107859607) (lf 101717107859607)) (lf 1745097) (lf 3440925)) (node (node (lf 86322065875085) (lf 105565599039546) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 7674566191972782178324) (lf 4765294659) (lf 4765294659)) (lf 123709890896033) (lf 3359067))) (node (node (node (lf 4630683653) (lf 1026915282369413164) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 8634103167064992415834) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 936857586492899398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906676909)) (node (node (lf 385041) (lf 13422362648) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 6051252706886319079432) (lf 3288719403) (lf 3288719403)) (lf 6510223439) (lf 1958111)) (node (node (lf 117108525670547) (lf 954868679756480552) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104749883086422042) (lf 8781316788803793485836) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 122610245066955) (lf 3244331)) (node (node (lf 6375612447) (lf 116561655005256) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 7674566193072293806102) (lf 55531042054213) (lf 55531042054213)) (lf 15772442787) (lf 3359083))) (node (node (node (lf 581639) (lf 15435874315) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 101165808181280) (lf 3288670217) (lf 3288670217)) (lf 1679437) (lf 663601)) (node (node (lf 1695883) (lf 1117015860944044056) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 8781388844198808289288) (lf 1450033) (lf 1450033)) (lf 1008921229322190992) (lf 3514795)) (node (node (lf 18143619768341) (lf 1053962166686400552) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581243) (lf 7305631306099873546252) (lf 1581243) (lf 1581243)) (lf 14832804045) (lf 3506497)) (node (node (lf 53328528777241) (lf 123159932829786) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 7305658335394219212826) (lf 117111747289221) (lf 117111747289221)) (lf 65428391780423) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 116557292929048) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 7822320312737077985344) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 7231889378995314442276) (lf 15503843527) (lf 15503843527)) (lf 827465)) (node (node (lf 352267) (lf 1117012563684425818) (lf 352267) (lf 352267)) (node (lf 8633913990596238000266) (lf 6124949611188743929864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8707854109071898132676) (lf 2040053)) (node (node (lf 10805715085) (lf 8264979100320919928860) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 891813890416492552) (lf 12550856883) (lf 12550856883)) (lf 14295802005) (lf 3162391)) (node (node (lf 8043618171440365453450) (lf 9150638997438796218412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526449) (lf 828747003763834900) (lf 12953526449) (lf 12953526449)) (lf 1826975) (lf 3490125))) (node (node (node (lf 1597587) (lf 102263909990440) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 9150566955237920948296) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 7674737338654227218470) (lf 14027399367) (lf 14027399367)) (lf 131407411962027)) (node (node (lf 112710479126669) (lf 105557411561496) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 6272568599774962565128) (lf 97318390243469) (lf 97318390243469)) (lf 7449862223) (lf 2105565)) (node (node (lf 12013707411) (lf 12885426216) (lf 12013707411) (lf 12013707411)) (node (lf 12282290327) (lf 5682263784414951669772) (lf 12282290327) (lf 12282290327)) (lf 2040009) (lf 3211553)) (node (node (lf 121506840682637) (lf 119859250413626) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 6493992585651732906004) (lf 13624713411) (lf 13624713411)) (lf 9445746397716005126304) (lf 3539291))) (node (node (node (lf 11074084997) (lf 12483387450) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 9150621013826612281444) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 7674737355146901635140) (lf 129206509478091) (lf 129206509478091)) (lf 7449960551)) (node (node (lf 385031) (lf 15033171992) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 7231844327605877866504) (lf 7449468971) (lf 7449468971)) (lf 6510223433) (lf 2105537)) (node (node (lf 116558702747794) (lf 1116998268757737512) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550824091) (lf 6051225687487578062860) (lf 12550824091) (lf 12550824091)) (lf 999920078253867210) (lf 3178801)) (node (node (lf 10805829787) (lf 126457259802696) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115943859833552900) (lf 936849887629803542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13134604253569890156580) (lf 3244399))) (node (node (node (lf 1630343) (lf 16644104312) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 134702523793446) (lf 58827831877675) (lf 58827831877675)) (lf 44535388872717) (lf 958515)) (node (node (lf 1433759) (lf 1008892084880736284) (lf 1433759) (lf 1433759)) (node (lf 3288719401) (lf 7231871349203642138632) (lf 3288719401) (lf 3288719401)) (lf 1745107) (lf 3227913)) (node (node (lf 1269787) (lf 1117018059967332392) (lf 1269787) (lf 1269787)) (node (lf 12550856879) (lf 6494001588452941152268) (lf 12550856879) (lf 12550856879)) (lf 1826911) (lf 3195205)) (node (node (lf 87046200935750735069642768) (lf 125359358771296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7822338331541218279556) (lf 7231862355198526914592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 127008828350631) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 85771235426332) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 9150566950839874437184) (lf 2886000675) (lf 2886000675)) (node (lf 4899528773) (lf 828755801064947750) (lf 4899528773) (lf 4899528773)) (lf 6778593321)) (node (node (lf 1400971) (lf 1053967666459263076) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 7305541231908302716936) (lf 26941055131661) (lf 26941055131661)) (lf 8707854107422429315212) (lf 8121147447)) (node (node (lf 11879456905) (lf 9150503880653881835548) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 1071957875511640072) (lf 12550824083) (lf 12550824083)) (lf 1728663) (lf 3293463)) (node (node (lf 18143888236557) (lf 112162400469046) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248559265) (lf 6051252713483388846100) (lf 17248559265) (lf 17248559265)) (lf 193520556703776) (lf 3260753))) (node (node (node (lf 872488965) (lf 119856096297000) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 9150611991234194735176) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455598217) (lf 7453277332776530870314) (lf 114912455598217) (lf 114912455598217)) (lf 1071986469458690218)) (node (node (lf 112711552835717) (lf 125351036780568) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 7674521149379438624776) (lf 130303739076749) (lf 130303739076749)) (lf 16040730831) (lf 2007229)) (node (node (lf 14161207443) (lf 14630469672) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 6272559594774731063308) (lf 136352328261814) (lf 136352328261814)) (lf 136354475966664) (lf 3195173)) (node (node (lf 8117288054694580748428) (lf 136351925076026) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161600707) (lf 6494019607249497178132) (lf 14161600707) (lf 14161600707)) (lf 15504023779) (lf 3277151))) (node (node (node (lf 13221601413) (lf 13691347020) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 666609718919331852) (lf 22542605918217) (lf 22542605918217)) (lf 129206509461699) (lf 16040943823)) (node (node (lf 81605370723245044590002182) (lf 16643981336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450159) (lf 6125057697579801018376) (lf 1450159) (lf 1450159)) (lf 123709085573321) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 1053952271081603112) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559227) (lf 7305604284502109274124) (lf 12953559227) (lf 12953559227)) (lf 999919527894007962) (lf 3391803)) (node (node (lf 10671579287) (lf 123158993305676) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 6051252716781923729434) (lf 117111747289283) (lf 117111747289283)) (lf 1099008066820260004) (lf 3457393))) (node (node (node (lf 79791760533807327459983364) (lf 900825487650652224) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 936842188833816618) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 114912724082885) (lf 811091)) (node (node (lf 1187857) (lf 7084324429206577840156) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 8191102041038283653128) (lf 4362477613) (lf 4362477613)) (lf 1794259) (lf 3178765)) (node (node (lf 85231410240267290920763402) (lf 109962706092076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532063) (lf 7305703363693911605260) (lf 1532063) (lf 1532063)) (lf 1576312102422429726) (lf 3211591)) (node (node (lf 123705863954589) (lf 136354743648356) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172896167501956) (lf 891813892027105312) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 127008761233574) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 85771235328024) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 8412670160794827784246) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736542807803314182) (lf 7674737335355692335136) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 991335)) (node (node (lf 900799099506311300) (lf 1117002667811340360) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167038635) (lf 114361558278224) (lf 129205167038635) (lf 129205167038635)) (lf 112713566560397) (lf 1859795)) (node (node (lf 2214731785) (lf 109961632350236) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 7453250292487068925960) (lf 864788446912544912) (lf 864788446912544912)) (lf 1744981) (lf 3162383)) (node (node (lf 120407060603027) (lf 8265006130714777223212) (lf 120407060603027) (lf 120407060603027)) (node (lf 21475369008) (lf 5903633724897170210836) (lf 21475369008) (lf 21475369008)) (lf 15101321423) (lf 3162443))) (node (node (node (lf 1204359) (lf 900805696709787676) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 9150503904843137646664) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 882806693175001126) (lf 5436416069) (lf 5436416069)) (lf 61030076604459)) (node (node (lf 81000833945388945089052676) (lf 774704900767711256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 6051198663690790535176) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 6376005711) (lf 140754200461496)) (node (node (lf 7674638256168252833928) (lf 954857684640038952) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957911) (lf 7674737322161552801800) (lf 101717107957911) (lf 101717107957911)) (lf 14966907031) (lf 3277083)) (node (node (lf 1279038238836817932) (lf 126456051843126) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197630113) (lf 7231844334202947633172) (lf 141300197630113) (lf 141300197630113)) (lf 141302345490641) (lf 3473749))) (node (node (node (lf 2483134469) (lf 136348502523944) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 9150593983432754987092) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829174317131) (lf 909834889216999492) (lf 58829174317131) (lf 58829174317131)) (lf 15906726093)) (node (node (lf 7527046286980976582794) (lf 12214255640) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 7305604282303086018568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16040714439) (lf 17248936159)) (node (node (lf 46731190542357) (lf 16643981352) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 7453151215494289850380) (lf 1531963) (lf 1531963)) (lf 12765696389844703002650) (lf 3326247)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7674755343157132083220) (lf 1613893) (lf 1613893)) (lf 15504007363) (lf 3490145))) (node (node (node (lf 73735) (lf 15033491552) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 765696606900404250) (lf 26940786647049) (lf 26940786647049)) (lf 8634058124478226456714) (lf 909393)) (node (node (lf 1695889) (lf 1008918473160097816) (lf 1695889) (lf 1695889)) (node (lf 1433767) (lf 7305649318299359805448) (lf 1433767) (lf 1433767)) (lf 1008921229322191048) (lf 3318163)) (node (node (lf 12282159251) (lf 1035944469373550632) (lf 12282159251) (lf 12282159251)) (node (lf 12684992669) (lf 6493974566855176880140) (lf 12684992669) (lf 12684992669)) (lf 15101305045) (lf 3375425)) (node (node (lf 1826975) (lf 126458065109076) (lf 1826975) (lf 1826975)) (node (lf 117111478853765) (lf 7453205266386399789082) (lf 117111478853765) (lf 117111478853765)) (lf 7449927751) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 100064618266648) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 8412697184591615311930) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13893181639) (lf 7674593222366639472676) (lf 13893181639) (lf 13893181639)) (lf 8121016361)) (node (node (lf 1138699) (lf 1117009265149542484) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 5682227753418909384712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 121510062301325) (lf 991349)) (node (node (lf 5436088337) (lf 126454307012636) (lf 5436088337) (lf 5436088337)) (node (lf 105564995960976) (lf 7453277314084833198088) (lf 105564995960976) (lf 105564995960976)) (lf 117112149942421) (lf 3293455)) (node (node (lf 6862900449933387776138) (lf 8043681230626878980140) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559225) (lf 5903651739295679725588) (lf 12953559225) (lf 12953559225)) (lf 14967070879) (lf 3342667))) (node (node (node (lf 1335435) (lf 1105960) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 8412697192288196706376) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 999900283486847014) (lf 114912455614661) (lf 114912455614661)) (lf 131407546245323)) (node (node (lf 95117487743109) (lf 1035913683047514136) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 7305577260705321746440) (lf 95119232770189) (lf 95119232770189)) (lf 7449731147) (lf 25502367860)) (node (node (lf 1812127763) (lf 1116987273641295912) (lf 1812127763) (lf 1812127763)) (node (lf 12282388647) (lf 8191264170624869285896) (lf 12282388647) (lf 12282388647)) (lf 2040021) (lf 3490077)) (node (node (lf 103914386186389) (lf 109963645616186) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730115) (lf 8781370836397368541204) (lf 5033730115) (lf 5033730115)) (lf 17248821457) (lf 3391835))) (node (node (node (lf 4630814725) (lf 1035922481624170540) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 9150612001129799385178) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 1071965575314260038) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15906480301)) (node (node (lf 647185) (lf 13690830872) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 6125039683181291503624) (lf 3288719399) (lf 3288719399)) (lf 53331750395977) (lf 17181819102)) (node (node (lf 117108525670533) (lf 1008911876090232872) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107371) (lf 7231799293808627335180) (lf 12685107371) (lf 12685107371)) (lf 122610245066907) (lf 3309867)) (node (node (lf 2080595991) (lf 119860189937736) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 7231862349700968775702) (lf 55531042086981) (lf 55531042086981)) (lf 8634112179769926238370) (lf 3457387))) (node (node (node (lf 1122439) (lf 15436177510) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 936836691678330912) (lf 1400875) (lf 1400875)) (lf 44535388921925) (lf 202317522141232)) (node (node (lf 1302663) (lf 1117021358502264856) (lf 1302663) (lf 1302663)) (node (lf 26941189365801) (lf 6272640657369000624136) (lf 26941189365801) (lf 26941189365801)) (lf 1008921229322158224) (lf 3383707)) (node (node (lf 13745439023113) (lf 1117012562409111592) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581239) (lf 7453205258689818394636) (lf 1581239) (lf 1581239)) (lf 14832803997) (lf 3522881)) (node (node (lf 53330676293661) (lf 126458467762266) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 936849887898239002) (lf 125907840311429) (lf 125907840311429)) (lf 61029808136231) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 119855827861528) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 8043681241621995257920) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 7305676355290286866468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 827433)) (node (node (lf 614411) (lf 1035951068926492768) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 6272523563778688778248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8117504253868195217548) (lf 2007269)) (node (node (lf 11879456909) (lf 9150449837458353291292) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 909828288926007304) (lf 12282388643) (lf 12282388643)) (lf 9003002017000365523092) (lf 3211543)) (node (node (lf 8043618172539877081226) (lf 102266795671606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526433) (lf 7305604288900155785236) (lf 12953526433) (lf 12953526433)) (lf 1843297) (lf 3178833))) (node (node (node (lf 1597603) (lf 105562176487464) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 8486511190180933402696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 8781541983078813581350) (lf 114912455614601) (lf 114912455614601)) (lf 131407411765419)) (node (node (lf 112711552868493) (lf 109955994943512) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 6493929528659879837704) (lf 130304007577765) (lf 130304007577765)) (lf 14027448523) (lf 2105533)) (node (node (lf 14161191059) (lf 13422362664) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 5903624713299868942348) (lf 828762948696850582) (lf 828762948696850582)) (lf 15101239497) (lf 3244321)) (node (node (lf 103914386137229) (lf 123157785346106) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 828752501322055700) (lf 14161584323) (lf 14161584323)) (lf 1859683) (lf 3162463))) (node (node (node (lf 13221568645) (lf 12886040640) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 9150639028225121796196) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221763) (lf 7674755369545411149892) (lf 120410282221763) (lf 120410282221763)) (lf 13503516619794991923246)) (node (node (lf 385055) (lf 15301640216) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 7305631303900850290696) (lf 7449468967) (lf 7449468967)) (lf 53331750363153) (lf 17249018081)) (node (node (lf 116558232961156) (lf 981894675969933352) (lf 116558232961156) (lf 116558232961156)) (node (lf 12550758555) (lf 6125012663782550487052) (lf 12550758555) (lf 12550758555)) (lf 999920078253867162) (lf 3244337)) (node (node (lf 10805829783) (lf 128656283091016) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115943860034904068) (lf 7453367393773962166294) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 125909316706469) (lf 3285391))) (node (node (node (lf 1122313) (lf 16644137080) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 101166210834470) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1495239061920104516) (lf 1007735)) (node (node (lf 1695903) (lf 1026906483658653724) (lf 1695903) (lf 1695903)) (node (lf 4362477615) (lf 7305658325498614562824) (lf 4362477615) (lf 4362477615)) (lf 14698586323) (lf 3260681)) (node (node (lf 32437673631771) (lf 1117019159478976552) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550856863) (lf 828753600296828940) (lf 12550856863) (lf 12550856863)) (lf 12913153249393756454942) (lf 3227973)) (node (node (lf 87046201075363972919820304) (lf 136354475212896) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 6494001599448057430048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407143297191) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 774704907143184412) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 9150593972437638709312) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 7305676356389798494246) (lf 40136939708425) (lf 40136939708425)) (lf 991305)) (node (node (lf 1663115) (lf 1117018061242564708) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 7453115184498247565320) (lf 24741897609229) (lf 24741897609229)) (lf 8707854109071898083468) (lf 7986798647)) (node (node (lf 14026940553) (lf 9150566931048665137180) (lf 14026940553) (lf 14026940553)) (node (lf 837769598262853778) (lf 7305793433487435923464) (lf 837769598262853778) (lf 837769598262853778)) (lf 1827015) (lf 3326231)) (node (node (lf 15944730714125) (lf 116560447045686) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 6125039689778361270292) (lf 106115557171377) (lf 106115557171377)) (lf 123710025212113) (lf 3342673))) (node (node (node (lf 1409359877) (lf 123154362794024) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642914) (lf 9150620998433449492552) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490495625) (lf 909828291207708714) (lf 13490495625) (lf 13490495625)) (lf 1071986469458493610)) (node (node (lf 112711552966797) (lf 128649974317080) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 5903651732698609958920) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 13893198023) (lf 1941725)) (node (node (lf 12013756563) (lf 15033172008) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 6493920523659648335884) (lf 136352328261814) (lf 136352328261814)) (lf 1794139) (lf 3162407)) (node (node (lf 8117414157133615939732) (lf 109964048269376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235342531) (lf 828759098391920660) (lf 15235342531) (lf 15235342531)) (lf 15772459235) (lf 3318163))) (node (node (node (lf 11074183301) (lf 14228185172) (lf 11074183301) (lf 11074183301)) (node (lf 2751782949) (lf 792710508485935116) (lf 2751782949) (lf 2751782949)) (lf 129207314800843) (lf 16040943791)) (node (node (lf 1187979) (lf 1116998268757737496) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 6272631650169745866760) (lf 16040468655) (lf 16040468655)) (lf 123709085556937) (lf 3195139)) (node (node (lf 10256524826167014998022) (lf 1117002666804314152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 7453178237092054122508) (lf 12685107373) (lf 12685107373)) (lf 15101305051) (lf 3440955)) (node (node (lf 1302683) (lf 125358016593996) (lf 1302683) (lf 1302683)) (node (lf 125907840311491) (lf 6272613645666841002010) (lf 125907840311491) (lf 125907840311491)) (lf 1099004218327990436) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 1035933476740448320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 101166881923120) (lf 102816082665643) (lf 102816082665643)) (lf 121510062301387) (lf 811059)) (node (node (lf 1140957193) (lf 8264916049926136627228) (lf 1140957193) (lf 1140957193)) (node (lf 4362477609) (lf 8781397851398063046664) (lf 4362477609) (lf 4362477609)) (lf 1728707) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 116559775957036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499311) (lf 882806691430170636) (lf 1499311) (lf 1499311)) (lf 15101321435) (lf 3227975)) (node (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 936849888300892192) (lf 1630279) (lf 1630279)) (lf 130857387475110) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 94567328481304) (lf 286725) (lf 286725)) (node (lf 864779649745649808) (lf 8412697182392592056374) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027736546106405347334) (lf 8781541979780278698016) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 843849)) (node (node (lf 900799099506311300) (lf 1117002668079775816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361715875) (lf 114361558327376) (lf 129204361715875) (lf 129204361715875)) (lf 121510062301381) (lf 1859763)) (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (node (lf 105564995961004) (lf 8191120055436793167880) (lf 105564995961004) (lf 105564995961004)) (lf 1531287650685304900) (lf 3211535)) (node (node (lf 120409073885339) (lf 8412580083304722071596) (lf 120409073885339) (lf 120409073885339)) (node (lf 21475368992) (lf 6493929535256949604372) (lf 21475368992) (lf 21475368992)) (lf 15101321375) (lf 3195211))) (node (node (node (lf 1335431) (lf 1008892087766876188) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 8043735289215570313288) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 891813892429758502) (lf 44535120437257) (lf 44535120437257)) (lf 13355992209000575549514)) (node (node (lf 81000834017446539126980612) (lf 10469212184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 6124985639985762959368) (lf 97318390292645) (lf 97318390292645)) (lf 7449747535) (lf 1007723)) (node (node (lf 1204243) (lf 1008900880973791272) (lf 1204243) (lf 1204243)) (node (lf 12416639143) (lf 8191246156226359771144) (lf 12416639143) (lf 12416639143)) (lf 122059885166742) (lf 3326235)) (node (node (lf 88521223397525) (lf 128655075131446) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602263833815416992) (lf 7305631310497920057364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 123710025113761) (lf 3490133))) (node (node (node (lf 4630618117) (lf 136348770959400) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 8486511200076538052698) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 936856486981271620) (lf 58829979623499) (lf 58829979623499)) (lf 15906726061)) (node (node (lf 7527046286980775231620) (lf 12482723864) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 7453178234893030866952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16040845519) (lf 2105583)) (node (node (lf 10182728842672787832836) (lf 954863182198259752) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1414197357163462698) (lf 7674512144379207122956) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 12765696388194831515674) (lf 3162411)) (node (node (lf 2214846491) (lf 136352327729216) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 828750302432985110) (lf 46734412161093) (lf 46734412161093)) (lf 15504007331) (lf 3514795))) (node (node (node (lf 188423) (lf 15033524320) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 792721503602212896) (lf 3288670245) (lf 3288670245)) (lf 8634058123378647646346) (lf 909361)) (node (node (lf 1302667) (lf 1117004865827602456) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 7674584199774221926408) (lf 16040452263) (lf 16040452263)) (lf 8265082710607389065360) (lf 3416479)) (node (node (lf 12282224791) (lf 1117009263874179112) (lf 12282224791) (lf 12282224791)) (node (lf 864795044787617948) (lf 828750301761896460) (lf 864795044787617948) (lf 864795044787617948)) (lf 15101305037) (lf 3408193)) (node (node (lf 1318945) (lf 128657088397396) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 7674566195271317061658) (lf 125907571875973) (lf 125907571875973)) (lf 7449927719) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 102263641554968) (lf 286731) (lf 286731)) (node (lf 1008911880453079184) (lf 8634058113476532584506) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503794375) (lf 8191102056431446442020) (lf 15503794375) (lf 15503794375)) (lf 6912811049)) (node (node (lf 106507) (lf 1008926172627337306) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 5903588682303826657288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 130306155323533) (lf 958565)) (node (node (lf 5436219409) (lf 128653330300956) (lf 5436219409) (lf 5436219409)) (node (lf 105564995944592) (lf 7674638242969750470664) (lf 105564995944592) (lf 105564995944592)) (lf 14832804037) (lf 3326223)) (node (node (lf 8043492070650799079562) (lf 9150593961442522431532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559217) (lf 6051225691885624573972) (lf 12953559217) (lf 12953559217)) (lf 14967070927) (lf 3375437))) (node (node (node (lf 1597579) (lf 1138728) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 8486484168583169130568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 1071957877524906022) (lf 13490512069) (lf 13490512069)) (lf 130307900137643)) (node (node (lf 112709673787525) (lf 1116978477548142616) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125901) (lf 7674512142180183867400) (lf 130303739125901) (lf 130303739125901)) (lf 6375989319) (lf 2105589)) (node (node (lf 10134659219) (lf 12214255656) (lf 10134659219) (lf 10134659219)) (node (lf 12282388631) (lf 8191291192222633558024) (lf 12282388631) (lf 12282388631)) (lf 1843401) (lf 3522845)) (node (node (lf 88521223348365) (lf 112162668904506) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 6125057704176870785044) (lf 5033746499) (lf 5033746499)) (lf 15101206689) (lf 3473755))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 9150639022727563657306) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 936859785516154954) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1067481769849749676)) (node (node (lf 253963) (lf 14227767320) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 6493974564656153624584) (lf 7449485359) (lf 7449485359)) (lf 5436448841) (lf 2105593)) (node (node (lf 85771907383428) (lf 1026926274868150312) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107355) (lf 7453160222693544607756) (lf 12685107355) (lf 12685107355)) (lf 122610245001371) (lf 3457325)) (node (node (lf 6375596059) (lf 123158724870216) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 6494001593950499291158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1876069) (lf 3506539))) (node (node (node (lf 1237127) (lf 15704612970) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 792723702625468452) (lf 32438747504683) (lf 32438747504683)) (lf 44535388921869) (lf 958563)) (node (node (lf 1433735) (lf 10469310492) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 6494001586253917896712) (lf 35737416622125) (lf 35737416622125)) (lf 1008921229187940496) (lf 3178761)) (node (node (lf 18143619768329) (lf 1117015860944044072) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581231) (lf 7674566187574735667212) (lf 1581231) (lf 1581231)) (lf 14832738461) (lf 3547567)) (node (node (lf 53330676293657) (lf 128657491050586) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 6125057710773940551712) (lf 125908377182341) (lf 125908377182341)) (lf 131407143526599) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 126452897726488) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 9150503900445091135552) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 828759099465662500) (lf 1646665) (lf 1646665)) (lf 8121000009)) (node (node (lf 1155211) (lf 1117015861950873696) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 6493884492663606050824) (lf 1417261) (lf 1417261)) (lf 8707800064226900869260) (lf 2007253)) (node (node (lf 14026940557) (lf 8043681221830785957916) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 936849886690279432) (lf 12282388627) (lf 12282388627)) (lf 1827027) (lf 3227927)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 7453178241490100633620) (lf 17248559289) (lf 17248559289)) (lf 53332689952801) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 109960223064104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 9150593976835685220424) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 8781559997477323096102) (lf 13490512009) (lf 13490512009)) (lf 129207851638955)) (node (node (lf 95118293049477) (lf 119852807553048) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 828744803935240200) (lf 103915728511117) (lf 103915728511117)) (lf 14027448519) (lf 2007277)) (node (node (lf 10403111059) (lf 13690830888) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 6051198665889813790732) (lf 136902151184567) (lf 136902151184567)) (lf 16711950549) (lf 3277089)) (node (node (lf 121506572181645) (lf 125356808634426) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 6494001592850987663380) (lf 15235326147) (lf 15235326147)) (lf 7181475939) (lf 3211615))) (node (node (node (lf 10000375941) (lf 13422878792) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 666609718516678668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 8781560015069509140550) (lf 129206375243971) (lf 129206375243971)) (lf 16040943847)) (node (node (lf 647199) (lf 15435874328) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 7453205256490795139080) (lf 11879702699) (lf 11879702699)) (lf 101553310987325458780586000) (lf 17249018049)) (node (node (lf 954848892909928580) (lf 1026930672914726952) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 6272586616372495335436) (lf 102816351084699) (lf 102816351084699)) (lf 999920078253801626) (lf 3424567)) (node (node (lf 1319071) (lf 136352864600136) (lf 1319071) (lf 1319071)) (node (lf 117111478853827) (lf 7674728322658879438870) (lf 117111478853827) (lf 117111478853827)) (lf 130307497435301) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 1026922978950807610) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884478223274941366282) (lf 792727000757698602) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1495237412451287052) (lf 974931)) (node (node (lf 1695919) (lf 1035913683047612444) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 7453232278088559411208) (lf 35737416605737) (lf 35737416605737)) (lf 14295916739) (lf 3293449)) (node (node (lf 50031738724379) (lf 1117021358502264872) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532087) (lf 7305658327697637818380) (lf 1532087) (lf 1532087)) (lf 12913153249393756454942) (lf 3342661)) (node (node (lf 87046201075363972919787536) (lf 126459138850916) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670170696942895236) (lf 828753601639006240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130857387704518) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 10470088732) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 9150611986836148224064) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 8781415882289246978086) (lf 5436416071) (lf 5436416071)) (lf 991273)) (node (node (lf 1155085) (lf 1117019160754192486) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 7674476113383164837896) (lf 26941055082509) (lf 26941055082509)) (lf 1695823) (lf 2039929)) (node (node (lf 11879587985) (lf 9150593952646429409308) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 7453367386077380771848) (lf 1499191) (lf 1499191)) (lf 1826967) (lf 3162395)) (node (node (lf 18143888187405) (lf 119858981978166) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557105825) (lf 6272613642368306118676) (lf 106115557105825) (lf 106115557105825)) (lf 123710025212065) (lf 3375445))) (node (node (node (lf 2483101701) (lf 125353654517800) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 9150639012831959007304) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399305) (lf 8781541985277836836906) (lf 14027399305) (lf 14027399305)) (lf 1062978719843958954)) (node (node (lf 6346382602072256233604) (lf 11543085080) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 6125012661583527231496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14966972619) (lf 1941693)) (node (node (lf 14161240211) (lf 15301640232) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 828743704692031500) (lf 16644513974) (lf 16644513974)) (lf 52232909840411) (lf 3211559)) (node (node (lf 8117414157133615939724) (lf 116561118134336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161633475) (lf 936849887495585812) (lf 14161633475) (lf 14161633475)) (lf 15369789635) (lf 3342687))) (node (node (node (lf 13221666949) (lf 14228217940) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 936825696159399948) (lf 26940786663433) (lf 26940786663433)) (lf 129207314768067) (lf 16040911055)) (node (node (lf 1187975) (lf 918844280247222296) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 6493992579054663139336) (lf 11745452199) (lf 11745452199)) (lf 114912724066449) (lf 3227907)) (node (node (lf 10256632912558071889926) (lf 1117004865827602472) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685107357) (lf 7674539165976971395084) (lf 12685107357) (lf 12685107357)) (lf 14832853205) (lf 3506491)) (node (node (lf 14966579355) (lf 136353133035596) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 6493974574551758274586) (lf 125908377182403) (lf 125908377182403)) (lf 9003074083391570215076) (lf 3539313))) (node (node (node (lf 79791760605869319544422404) (lf 918844284475113544) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129204361732267) (lf 909823889604427824) (lf 129204361732267) (lf 129204361732267)) (lf 130306155323595) (lf 111830139851395718072385586)) (node (node (lf 2214731789) (lf 100066027552796) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 6494019600652427411464) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1728659) (lf 3244301)) (node (node (lf 85232590957989897410068490) (lf 119858310889516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499295) (lf 909828289194442764) (lf 1499295) (lf 1499295)) (lf 15101321435) (lf 3260743)) (node (node (lf 106113677893777) (lf 136355146301546) (lf 106113677893777) (lf 106113677893777)) (node (lf 56629748359235) (lf 7305793446681575456800) (lf 56629748359235) (lf 56629748359235)) (lf 1071983720075411622) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p26654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a2045c06d0115030604b80c0817f025c05f40c5812e03122ecc6950bb1178634a85e08bbb1a542ee45df8d2a177a28ac6970a29021e03680868d4b1a4c352418f8132063a0c6c0990319064e04c819298fb014c63e4c8380aa320a62ec07118b935d636886c29ae70ba468b4d718c921b0a663c06f198d33860378ce082f70244095819902f535be2e480368e9f1f743a741bb80de07540b441b983761b040dc4ba99752066c0cc8b4497532db40ce8ba8998f013c6634d6d8c9a124a6b5c04f022232126b4c1d90b4608226b3c12109d11e363b1878c9acb014c650471f8fde1c7a6b1c08f02020a7c02280a29ac304a40b5815a9abf0454186470b8132077c6ac40db81b61c2c3ea87bb0ae919fe0368053010d15062a0867e99a70a7c0808cd2810b01b40424d5d8e16036a643c053190d021629780849ab7048c25b80f89ab3048c6abc4b901f133de67b80a69aab0ebc6754d538ef21bba6a8c7210ef5353e0918d4a9a9b1dec3c3c7f10f0d352e04d82d701f1119604e84648e0b019406d87050fde1bbc03e800719a9352608f820888d302742344d4780e20b6407c4d45884e135a6a1c0e501ee0c226a0c03b014d34fe072830c9a67041c2548d329a77128403283af1a7534f60328d3b8842100a69cc107095e17a4699470981b61c24379807c9a6f16bc276470f8e1e036a0aec06502de057269ac6f30f3134ce13584230dc301943704d318e0a036a66accd5049134be032825b007e01e23aac6f30ea933fe0b7810504be0b3437b4cdf80ca0104214807a8e870e0c18646f780ca1bdc3de8743048e004c0038cde8def019437b871b19fd34b607080f306191d363de874c8eeb1f8c3ba4d2b843e0b0a3c1c7630f0534a61c9830c99ef33dc06d4d27843e08ea383c70701b534963d0838a99e708746794d1580ba3452691c06501fa028c03d8d218de61bfa665c071199509d604982749a3f0bdc1c5475b8fee1d6a68dc1151a35347608f830c9a131e743b1870293cf0b64186490f812e04541598d088f431e843b448d991b2279c0a2890e9a370acc1844d1985b2093a3fac6ad0fce1fdc3fa4ccb85b2332a3d6c7f70f591fa617e83848f431fac3f4470d8e1a036a3acc7f70f411bb61c286ed0eb1333e0898cce9a2f12ec07c473d82221cf268ac21d0475344e03781e1065205a23a3c7ef0e8d344639a86f38fc61bca687c06702b934360b781f099f3019c67c4d0b90021d62636c1210b5e083a3f0c05119291bf63f886fc8cff19fc3568c6d0fc1342602c80be8e7f1cfc3a4c7f10e91341e10183a69a0701a46814cf78e0a1fbc37d473d812e013c05f46e5809e01440e046db8e7a1d0c36d86e50dde1e0467b477d8e12036a370c0db0e0a1c2436d86e10dde1df467bccf700f934163f1877c9a07086c1244d01875e102267fc079000a056a041c051010533f604e84b501f133ee67d80da8e2f1f8c38b4cfb8e161c640ad4cf981b61c24370871702c533de0048402999f025c0d78cce8e271fbc3894ce580ce339267ac067007e04140b78cd180f2036c66886ee99e70b94678c071064e093a392c7d50e49336e66d873c99df07340ad4ced8fde1cf2390c7f10e411de63f7877899d7036c38486e10efa1002674c73103e5064604c819099cf03841824ce5825a338e06d87090dc21c5c0ae4ce1825e05a266fc15b00f233763898cdb8fde1bba388c7f10e21090e04d824299b3066c40e4cd78dca1d0a66ac74301b61b94386424385c20a4211ec23d0042090a0cac099026e0652669c2ff01b61d4c668c7ef0e09333e02b80be999b01c41728ccb843a093a044c06d01111f6e03882e5043a0942374c6e90fb533260118035047510ee02a843a8fe71fcc3564cc78232020a662c0990329330e11382290d1532be1b1856f195d3306059849c997f05dc0d04cbd89a616623f2c7e50eb11bae3e286eb0ed60e1a3b2cc8f006d1bb63768764997707bc1c34cb9870e32de3b386e78dce1fd435646a18d1a1a82395c72b0f471fac3d14cb5827a1a2a659c121074d32c63d887c70ebd1eae40087aa8fcb20043f24caf83fe02cc0df4cad86c61b0a655c2e105191f0e2b5864907d2124a277c5990fd21fac3e144e589ca03942774ca98d9e1a92653c01f00660fca652c221043e0d62651c3590136087c170828e8557087c155828c994301b408d80828b570ee42d54c9f813a12f41dc8468993b04bc0a74c9b86ba0d6264cc6d3192f0d843614c9580da04640424c938efe1c663ea8718992303ac0788036991f0884111868a991b01b4090843f0109322e26380f8991304640ea8208990f0464642c06d0105320e08c806d087a02123dac7ef0f690846097815084170844070820a9903169c63fc4b909d931f6036811b010d31ee08f8c7987420c322d8c4d70ef21fbc3ca45ab813a12f423045a58b6216ac361459d8b4a16743614c75813a0ecc63a4c77896e01cc21683b1082910ee036811d0876021263ac47b096a1182639c6ad070a1fd43fb876698e315bc1b286c298df15bc36145438a861ab43d58c6d90021fca635c22505190a861508c698d5a1d3c3ee87fa98cf159c3614c658d52111c2a34c638bea317226dc4db09c603e2630c68d0d361a8227cc4f709f200da62fc6ab06220d1a62ec22505be095a62dc2fb0541316626784d31481) (q (ReplayFast.packedGroup 6 0x19c6714e8180c200da73fc217053a09d273ec6d10d9939ee1658217053209da73cc4b10bca100a3c7c4bd0f1d39de0ee835505c20e0273ac355195539ce294852f07e539c615c830f822a030a183c30f01c60c1a737c56f017a070a736ce6b128a18544fd4e6b8c3e184449f4159826206320a9c159003e054a734c7290f81399e34887f89ccb045c275478f87721052397c72f03490fee3c7847687e30fc401183fa9cc7045c0614e6187660fca72fc7a70ff5397627a85149cb70fa428a4e598ff21f2c3154e5787d2177a72ac2851935394e2de86389ca3158422c85529c9b158c7264e4f8e5a1fea3c7c7bf0f1d39360c385549c97170401b4e498f4e1fb43504e478f461422722c1ef0b35390e0a685149c8317042df80368cf319e43504e3f89ea154a71ec1871c7713ec2aa47a186ba1b0a100c7a1070d07ee10081fb01f138e617486629c6f1f2c3fc4e35850a18ea719c21f051d38c63fa86a0834707b40d14e2f89e2151a716c0690f02341466b877d001e0922715c095095a1e12714c097022603e2713c01f0475389602d80c09c471bf43bd4e21875e108c70fc4031c3b354c03e4e1b83b204846ab4e1980ce1fc464981628fd7010c03380ff1c2a1fac70bc7130df538560cf80a29c271a5411f4e118082041c135842900f9383e2e1863899eb0404238804719e938362b481c29c17010420e840316db354c03d4ad79c162b5c07e8b6c9c17041407f8a9c9c13013c0604e078976198a2c4c5891c0b13ec2a94e0383b604dc0c64e018c9a126a6ffc2db0611371e0518dc703e537f627d855d0afa154a6e0c13103a6069c0c64ccf8c8637021cfc18d032204fc2a942b7873e333c0d7805705720adc10581590d2e16926b7c5cb1add37ee2f7868a873f047c66781af00ae0ae406081590ad61a5c1cf4df98ada1b0a6fbc11b1beb10fc0454df38f06100266dccdb049137c62d784e49bdf35dc1f9439f874a0e7c3614ded896e10526f5c1550ada06fa6c7c2b91b1d37a621b80869bcf048c1864de5894a1e121cec39d0d85378e01d842708e601ec690cd2101493786322863e9bbf196c3664ddd803e3212674c71319d1376e2de85d89bb3078416d839306520e026ebc2dd0609375609184e89ba70e6416d8d1c9ba303dc2734dcf8ad61b0a6acc2db03ca3562645c1e5191537362e1863e9b970eac2004dc980c20fca6b9c1e100de35ca6e3c6fd0e6537166bb83f69b870cbc3454c8b85d2322a6e0c5bd0c7d051e09581469b7f11cc0524dbd887a02226ddc31f070136e601a823e9b6f323c11f448d8226081a0dbc117036e12340604db5872e0d0a6d9c3970d8536c618883491a161fca6d7c3b107e536b60278c8c9b571e146744da98b4213b2652cca50475369e0cb81569b4b0d141c04da38f7615e26d0c6f300f9367e26283b108293676349833c9b371c440a34d998702365e17486cc9b2b0c7c19c4d938756100a6c8c3950671363e24780c29b1b191c15f4d8b839a04b468742c1898a03e215ec2c10d7e0af26c4c7191a1d361e17480f899df1c4c6774d85826a1a2a6c1c34507060e026c0c1170916030a6bfc3b107ed35f632382c29af704841044d798eda0e1a6bbc3b7076a1a2a6b0c1cf0f09356e03c8cdd19dd351636885830d9935063898d0e9a7b046469cc051190934ce3fd8d318f8a1662691c12109cd34063c987fa99ff1d0438c816299ef05bc6774cd3811e334a67ac08f19ed33560348cd49003025469947ff859a34e236dc06b0db51ff60e48cf48fef04246a247f1895634023f7c08f1a451fae0e48d608fc701cc6ad415d839205723eec1c919fd1f5e2518d3c8fab023c6a047cd80ba08ea03ec06500f901e6032807880ff019403f407b80ca01ea040c065010118ae353862a8c531a9c31446278d4e189a2e9c68f0ba5091e0348246814f023c05340ab811e02aa13bc09304ed05f6048817c82ff02440bf440580d61012201c06b0805028e04780a288970254225440180d61002204c06b0811101e0358406849701a4125424980d209220b1c06702c5057e033815e82c3019c0b0415b80ce056a224c0950891113604a844c814b023c05240a9811e02a23e4c4d108e91426348850884f7024c13d444f812a113a1a3c6ab068d151e35485468a8b1aa42a2434b8d560d2a1a4c6ab0691141e348850684f3024c13c408380de020a3abc7eb0ead1f1e3f587c88e531fdc39446df8fc61b7a3c2c7ef1a611dbe3f787848edb1dbc3b647618ede1d823a8c76f0ea11cbe3b7872e8f8b1f1c3e247b18f8e1ec23d3c7c70f4d1e4e3e387928e5b1f1c39647cb8fba1f323c8c7dd0f211efe40087ca8ec71d8c3df479d8ec61e723bbc7630eed1ef63de87d68f771f543dd47378faa1cda36ec7f10db91dce3f887728e771fc439d46ad8ffe1ab23fdc7fd0d591fe63fd86ac8dc71fe435640198dc6006236fc6df00311b7636e801899df04b40338cee82f7071c0bd4d1980e23462655c09b195532a63498ca88557026c1554c8182423202230c09d08c1031e04b80c68187025c06145db8d2a176a631c07118c5093e038824e88c702742314467813a119a12bc07104ad094e038825284a301c4128425580e2095214ac09b05290a3604d828c851f026c147429181360a42635c09b18d50a4e04d8292882b01cc20a416980de) (ReplayFast.packedGroup 6 0xe741a14e959d2a166a7dcc54f031d16b62d485ac85570d341554fb383923eca7dbc23b0bbd3ed618f8e769f67042c6714fb18716166c3e2876a9f5f07247d6c1291a1d3eae0e88d0e9f530a7c0514f9b8ada3e6a7d3c2fb07153e562148f949f4b06c43614fa38afe13b22d6c5ad0d853e860cf80ff01493e7e34285149f3b15ac7cdc4f30a292f8e5f18b1d084a2c925f1c41f17c53e6618f81609f2f0a7c0534f958856314a6d1c5750ec61c721d1cda30efd0e761d1839c9f2709cc62f4f9180e601bc34285269f1f1a242934f8d820e097c1668f8b8f0a338c377800500f13e2610d8cd49cff0b4473f4d0385a2340a54fcb2b08e22a7a7c3c42318952fee5fe842117f52c4e2158b129f0b1dfc68287190efa00346874f838b76176a5f1c41b16412dae20e8c4696b72d6c5f1819d16d52d6e0cf819916b5396e279856b1cb53e0632680bd09393dfe1d7844899cb07346724abd951a2a8c545819b15412a365468a8f033a2af2546c19f03322a327bec0ed01be083c5c44f7b98862c4a70fc017000e387a7b4c35f1ed13de61e887730de12e26037806d1711310e210842718853dde377877908013dd671180a49ee714cc42b4f71866e2d4242bc8571edf18844164f6d847e382e32586c299ff0bf41c54bc78756382a5c4cabb17122aac037806d156f05ac55b4b8980de2aec0368ad095772aec0b7817117112aee5d1816d178d092e67f824a955f2aec0b58aae9ed7009400d81549cdf0d947374f698ac6061c0de4f678252338a5c5c16f02e22e2a7b2c5e9154d3d8e5668261159d3d86131826b17e9207e40f88089ebf158c3614c0d9552098c5db4ae7981a098c5734f5d84be096c60b4f5b99aa3d6600b84089eaf192c2f04f5580e601c47a9c5bb0bf53d4600d8027047d3d3e37a877f08421004004807a9e9b18d431b85f69e9733740b04f49859a335236dc6db049108be3428689045d3d1e16a82489b43135c6d087989e53013c7944dbd80aa36f27a2cc9108293d0e26284149e83170c3204f3f81ea03941074f3d890a3cee1d984609e7304ac0ce817c9e6f0b3c080877c8a9b15346624f359986093a637c35f18dd3cce29f817e9e63019c0e8870c9e5f13f41e0868a9e5b153c2d5415983560562795c56108a21622794c111010d3c9e1f7805d0bbd3c960d681589e47081427085b29e4304c46624f1f898218c41e084629e3b07ec7884f1b8ff21f2c3134f198f961eba78bc8d5121605144f1481f903e051442e4f1589e61a2a64bc6d9192d3c4e02880889e2315a42d94f0f89f6154c3c785269e1b075c7494f0b8b761762730c5db0bb201847304f098b7a09fc31d4f078ff21e4423c4d019a021f22782c6530b72189a781c3650c9a02f41614f0187b20f9c01b4eff80b6031a6e6c09d0136373277ecaf1184a10746134efb983630a43128c2e9df3227c3048846970b16ec20785fa90f3187c417483190623bdc5c2887899b7336c03e4831906221d477bc83b16a31b5c3524b4d9dee2d442368b4c9def11bc2388bd69deb15bc24c48318c3e1a3435586e70fce31844184ef38d561fea778c69b0d5638c25c9cba31726066c59f4b638aba2d8a76ac47308da2dfa718c68d1c612e3604b809b05860af43258ee0970b187c4194b839736066c59b472f8e5e1ab241dc83b067d2d8e04e80990afe155a5abc09b16ae2d8c0cd819d173d2d8e5ab809701362cec0cc8b62907720ec1b183951bd5223e325823e907714b441d485f813a02642af8ef0907720ec429c8211016051442f483b904220ec429488189e2142241dc02b003a053c06e8c851daa039c04b80991dba202c2988209170614cc41d8177154205bc5c6483b9076223c44081eb00ee2a8a5c1cb831662066c5c24deb812e00ac00e80991bd606e2778c4f50ab13bbe30a88469ddb00ec03c4eeb861a0af25eec361012e007404d802d1932384c1624b57812e026c04c8b5717ba067c5c84ee98f9618a2773c2c31dcb03a406e830c9c4312a47104ee38b761a2a770c01d005a08fa71bce370c513b7e3fc86e90cd93b7604e80991d9d3b6e35586e69d8f1aac7634ed98fda318276bc4ed09313b5601580e702d12d7e0cf819916bd391e72386e29cbf397c2834ed38d521b9a768c6c1074d3b3e27d858b0ab53b3616f822504a13b2e16c8ec49d93016c0614ec784e61fcc68583468d5f1abc115c22b045a1a2a762c21d04a13b0e73183650181353625483af081235342274ec1824613aa75fc4ad075e17b42044ebd88c611a42b08e3a9d77025425587849d7307741aa818c9d6f047c75ac1d701f1120e2b384830d853ace08f8eb183b203e2757c4b709d13ab616b82a71d57087c14645d38b6e174a754ce9301f202641ac4ea788de11b45a04e9f9d3e0d02752c7f518c13a8e17d8c729d3f075c74f4b6d96da1002750c6410c8a118274fc531041d3a7626286cc9d3704840898b469d33128c2108e1d9c3a101a1dec51d077a1b342f784149b2b0e546ca4e97807611bc0524e2b8a7e11220bcc05d02a9002e256862505a6040c23780a50df61d1c3b7844b089a002c00b8e2b02f209ea74ac7c50ff53a4e04d82e101f13a4664f85ab1d1f191431d4e8d85ca093a745c13d06a6162c6624e89825204b4599459f8b3e06cc1064e87827a3312742c6dd0de13a0e3b3838699c7))) (q (q (ReplayFast.packedGroup 6 0x7bc1c547f590ca0f041bb89db0fea277c4eb89e913e2427c4ff47f590ca0f041bb89db13de40643fa899d1d4a267a4cec9ef203226744d38ea51331269e27883c7211e3ef422387a71db2269a4cecea513351fd61e0837713de40643fa8c611339276e4ed89cf134227d44f08e4913d5427e2788447211f0f1c266850708ea1e443d24e49878e1a6c7248fbc89df13bc3505087837a070408980c29f2313c46324ee3804200d41f94e3d8d2a3b8a432c865194b162c71e48658c9232941f0856f210e219483a9049012e17642e0909f0d923e42652c56f211e3f9c83a835f1ff6192465285daa11f061c84783c5216e429483589f0a16f0f04858d0a513d1423e0c390750c9217642f085c1047541d62b78649004602e41f690489ff71a1c2e090749f6f0bdc1c24ed7949213c45224cc1812e027406e80eb1dad20467b7881090cf04846604865806a008c2df8fb6878314b41e08ffb07de0f7c1f484f320fa0dac432835f2142427c1bb90b110e521964338865213d3fee2b684f51ff6061c2ac84bf211d42d626884d313910f0629683c0a1671194851c4bf098239621e0d09106ee0f044f7852b09ca428c1b5833d2162277c46d89c709a22a1483350b193de38c434d868d1336265c46290af89a2419a851d0a313e942b62dc86530c5127be35486a713dd0f061bb835f215e0f0485650af9cb6052c29584f30c9215b43e1849b016613b407a8591096e40ba856c6491cae13cc83e8e43047542ae30e860713f942a61af90a7a12e075c0de50a58c3a187c49a50a38c3a273a850c0dd01ce083c6f5509f86be427401b818320e9427618c831b006d426e04c80970381426610781bea087327c23290430a4d425e0de81c10226083a84ac6a90d4e293a824d0490935424e16b828ea123162c7fd508f87d242361d98462a1171344699507d8d2a41f2844c5c10b763d1281bc649206d421e34a864918dd4216647823a87831a141e0508382e6151a835c6a920d542062dd85dca0ff1aa4751507d8632170434550778766119a72cc6cf0d990f062b583e90a2a192472c86870b820f0483a8469026203d425a9077031d41ee2e3868aa0f30fac24e50778ad602747218037076612740d58514a0eb0d64170828ea0e7017c1fa41a38142068a7eacfd513ed41c62af84f520df018402e85149af335e41474cc18ade33026bcc5c11af141b603083f6a0d713c472f5069869e3f9a4d2c6991349392e2f085db07da392a833c1ef1d2941963b68d1ea0c708c42ed50618aa21a2a72fc6911cbd0a9604f82a48d030d7c0c38680a0bf07b40f488d293ab14cc4ea505d8d9a1944313505b80b2031a807c3cd0d221fec371900f0f261f1c23b829d0ba540062b1835f2001416632885f68d03155434086c2a0af01640605055822e0302829c4b508c541461dc84bd08c5413e3288f1aa09b326c0ee818e9e371a9c2db8f1aa09712d4276504988d212d424e504783d63a52721c56b07d6390a822c68d0d1e27ea442cf6f110921ee7b7887aa08703d40b4504185ae0a5281cc0f301ea40e281fc11d010d4016019802302a939660148e588dab1a4c36a86c29a4b34943504e5981e211a2337c6d30d9918ae72c866f0ce218ac78c85469cb31fcc72c87ab200940f61e0903b8766176281cc295006a11a281bc3e11e1540d60ed8137031d40ce09084eca063134c74a502f82d2149a816c037063640ae27f868a82831a140b28140a0530594813c4ff02814096030823ea047008c11f4cb7996e0e22810c0f3041d35e610f85de8f5335e43d4501f8402318280ec3ed203708e42ef50198d1a1a444f4501783a603e272cc6a71cb1405616b830c9cd307bc45341a183da166c73481a0a027089416f8294a023038c070829500620632807c6a70b6e3962806ce030a4d402e0f68e949b4304246d04dc781fe371a7e6c4c11f993ea60858fa89e9f04247a74f37811e3cda74cc1091d3138660e88e189f2f01147cb4f33839e3cca78ac6971e2936fe0818dbe8b3f07642cf4eb785b63ada70ac0431c29378e0818de28fe301ac3f847ef80761fba801c56320053fee2af8ffa9fa312847e84fb983be3ee27d0c0431f413e062b78f809e13191c7844ec3822e3b0a71ec5631c79363e08b8d8e8fab03f43ea4e538c86394a2a6c1df0a990aae17082aa836f015c0db4c6b85be31aa804c46508c613d41d98514a00f17b436d50058cf6151a801c1870aad40060c38fff8aaa1a241ac4ffd85c603e22ccc4d10b313fee0c38fd69ff314742fb4ff7843a093a634cc6905453fd616c82549fe700c400f823e9fe31a1c2fd4fef8b7a190c2ed4ea19d4218ea7f6c68906693a7e1ca8e9e880b0eac2024feb822e03127f4c4c105c618d433146db9c3e1b6a7f3c58b1c753f9602e81568ba70f342e94fdb8c263f6a7f1c6130c0e18745294fe18b7617da7efc6050c3e25627eec11b0619328e1ac82a7194528ee7ed8a3b0c3e255a7edc6210c3a25ca51ec6010c26184451e4a399476181451c454d827e15327ecc43f1e5138260888e089faf13d42aa4fd58d1635dc7e9c5c7006d3f461d6846d08913f3e1ad83589f9b18d475e4fcb826e344a7e4c8ef11f208cc4854fc79a0a10027e2c209192e081a7a3c5ed1e8d3f0e2b781c29f53067c7d44fc18ad614527dfc1a901813ef627885069f77) (ReplayFast.packedGroup 6 0x5bc5c351618b7a18ea7ebc55f1fad457e1b6833ea2bb041c03e515b87c6192c78551598dea01ea8abc5c31c69455631a84629a2304140f88d1100f5454e2b68caca2a30cfc5c4514f80e601bc8a6c4fb0b16149a8a5c07100de3a163438334912f3a1403e483d912e20f2190c3110641225e7b9861f112d38d63238e34a24f17d48764fa980863ea27a7c4a31e9d3ebe0b58fae9c0302f4700501d8c9a407272bc6491cad3e5e0808f968b3f044c2cf4e1581fe38526cbc6cf1b2d433e2b190ce9f0b192c8934cfb80ce33ea24bc0671f09125624b86bd09294526213804100f51d063a086f500f2001c1244b6d82de3d3c210871902ba00540028b6ca28f0244672430186060c0407c513b8da2157489d514583d21caa8a1c051010d161e2c385b2a283048468b513f840a44f2395c4f1028a14243958cbea27b0dc41b780f8a27715fc2d9513980aa022289bc63b18d617fa84cc099012e426289ac097013a126a899c165066944c6255853f1efd44be878902aa1ab026404b80dd01ce4352896c5bf07be17622c4c5630b112ad60b8816b156944ae39086f0a2530d8c1018e0c8b13435c2ac858903be03e2854c56d215200da893c5c1046e176a810c0e3204144960e98cc4a247070c0df813102f12aee0eb81b8956f2aec5688ab7155544861f4849ca23f0f7c27b8514a23b13cc72148498d6a070a403c807105601dc424509981ba039c84c510d813a443288dc0dd01d20c1288cd0f110c9433e0c290cea22f0b5c16e863aa22b09cc1a350bb81c242ea87bc5bd0bb643dc889c0610bb1339e0798ce69b7f011c6df50bf8d0e088485f511183b604dc0b4510f83ba3312713c0311c4d44361d98036a2170b8414a5109a1f6260a1dfc3bf08c1441e1728250a20b130c20a4bfb97f62b42881c5630a06061488187f50ab1440e2b190d70aaa118c0c28c90a20306042aa50a98296060c85450ff92ba25bc266895ea1fb43c434550e3807a01ea7aed0e315c23d7460550fb937609cc4ff4b13883e2c4a87cc517191d43de2de863f1a4e176a878c31521e1360602d8d80a1eb146c34550eb89f6435a871d0eb21c543ce25d84e6a1e30c5c01b50ef8972139a876c2e704a13e360348f8ca1b3436484b50eb84ca096457850e99e02439e27f83170d15439605e8ef4a1c730847ae8b08a1c30c746bb50df80be055286ec5690da936160998d84a1b70ce4352503ba07630841318b08a1b307640de4e018ade380286bc5630aa5435610781b8a1a702c40df50cf8a06155285cc1670a4d40ee130826b15e126564dc8931048a26527ffc3650b7a191c142863b2076061c2b186cb1ffd40ee2de8647050a18ec31f84c1217240ec23050bd938e0bf44a250b986d616f432382850c7e027431d8365017a15bc80e8f0308ae0b1416e8237061a037c08f8037030606fa848c5691ae9423e1b280b106060b0a827c50108c511fe23f86c2a08714a4152500f8c26275a7e9c5b70c4d39362bf8e4c9e33111c752c68f209e35124fcc4e109b203e21e0cf1918c90a9675282a5078227e2752c3771fa61a3435382a507823a927e9c3c1054a403a4ced0b92085102e34585c51fa50a964ce86a908160a94347908e94970f6c28a499d854a32944f5440b854a102c4fa42a58c220dac15286a908161a3c4c189c7133a236a152c2a5081642444f842a5a17a0f041528ca514960ddc865c68d1d4b3a944d150bd854a0f04807c40b13f5141e68484d6854b184415243898d0e17da152c40b1306102c865835f194a0dac84a868f21a627fc278868f219e0bec85e86e70ff2403c3d387670e9e0e240f389df0a12141c0a185d1054a3f0a869cea3143543463b786faa19f18544a950cd8b221b32865c6112195186630c8946a197102c4f44c5b84da316a205d0cb08160f044f9500f8d4e403a865c40b0a66184c4e7500f888e403a4f7c4d11d291f7e4f787de933b0bec4ce50c98dce1d9c7d349ef8eda3e9a205c36b0815278e11988b0933b07bc65b440b8a5a329429983c113de43244f189ef133a274446a84d30815267634889ef133a184c4bd499d85f61b9c3098767133a232a525c6a90d4e292a833c1190385278e4f189cb119e1a3c2699066a19326f430989c49dd31fe42db8ee8858301cc1604cbb8dce1d9c65d4475888e11d2863c119011543160de81bf2187015c0aa50c185ce3cd285fc5d900c208ea85ec6a70ff542ee07a84e686173b0409180f706153fe62dd8ff888171a4483343c389fa102c1e1506583de419435650b9897e119285bc4fd0d153b7e17d8edea13f2734310893a9ff70084018815487830dac1e04e2fa10e27b602d81c087830f041bb89db867232a24eccf010bb1269e1f385dc924f269c4c282fd124d269e17d82f9129925fe17c894490cb13ec34547f5897e118a1e0cca510ca0f043fa9019134e27644f8836b13d625fc4f789c10ff21ba426882fb0c0a19b44ed89ec934f0f0484f89e910ca277c4fa89ef20321fd41af89a706d6271a4d3c9ff088e260c3fd87f30ff21ec43df86e91c5e05cc7fd84d11e0a0bec4fe89a70cd9427e43283c120320dac84f90b713de0ddc2688ea513de265c74a81ef118942de4f78ea506ee266a724c5bb1c91427e4f7908f86ee3a944d050598bee3b66173824e9c93103c2fb49db8b76269e2079058933b)) (q (ReplayFast.packedGroup 6 0x210e00e802d047620944ed884e90672a6c2f48a9290532c2c2f48aee904b025c04d888d104a2a4414c8a96904b0a6c14e8ade90373fdc7c1460f903620a43078824811b112404647d386ba0b0a39fc0e901ce20c41c0461b812e026c59d8b3705322cf2301cb370ba22d02224c0dd003a3212046c61b011a1cfc43686030bca17a4074802d1952094457e83290d962ac42248afa8c37023439f80e9005a095c04e809b1086186c5768af710662bf425483af0bca0b4c32a88990fa6341430984029087210c30dc5e91132227c29988830c362102421c0e9005a095c073802b108605a4558484381d200b412b84490d962bea224c099157e073404e8af7075e12a4017801d0a7e15ec3dc87b71a0a1e1c2008449082e106c23583f515e520ce576862515f920ae0cd81f2811b20fc0468ca91142027404d8b01162a20ac3128b1a9057023404e8b1501322b0c654889d0d96184c443882b1632224a046c73f152a023419b836b10751fc63f88d511e65023604d808d1066026456083390bc60c7c19383290bfa2acc365812d1c322c1a419c83f01d2037400e802d061a0ce41bb823f012e026c15e88330c2a226c425827310ed20ce421916d04e620ca046c0e9005a2b5c678809b013a2c1404c8ac70bc603a406e808d15ee17f4168821b0d962cb40e784af19aa09846948b0c95af027404b8a9d01ce040c56b8b2b072a31b254aceef113920ae04e80991056155a446ca9515ba0a7c57f483f8b8646f2415c0eb01ba00bc00e855d10be158427583f908811cfe04e809b01322c8c5818ac5107e1cfc44e8af50d7a3734450862516521b2c8c9889310be1584415888c95eb39fc3658af49cff0264562809d23e12bd604d8b03013a2c8c59485f70c4a170c450482b911647dc8fa473f9952025c07480dd003a026c016873f1ee208fc5728eeb012e2a6c04d8b03053a446c415826716151cfe2f180e9013600b404c824f0bf61a1c39f8fcf10751cfe074802d049e2bd400e91ed01362c0c12e8e7f0e7e340a73fc09b1606025c54d80e901ce369473f483fa3de1804304883e8c0722743018846a3ef00bc00e888b07f2111c42f8892a3eb0f3458e51f389f6156a8f8c5572326224a8f7c84101d20074016825115ea09748f6c23f15c9392e3248e4aa3d71e3c6f68498a3d300d4019831ca3cf19242ec51e58b7646fa7cfc56b07d23e7c72b4e358b7a00cc142831b1c6a333c64d84c1031611828f1c09b013a333a80dc64b07de406a8f0c2c523bf045406051dd8b8208dc72b51db8d4e38c28ecc58b0d99475e47584d111cd47564f483cd13bd472e0cb91caa3a70b7c2fc415f8252057a4c0c93d13e608cc4c04db980c236e41fb4d539aa6459a8e8c481022e12d427451cf8dde01e203fcd5300fd16c625185b122cd47362458e24a397040c8b3846f1ee9472608f82c6a29304248a451c78a4e14ac7a1434b84e60d2a8e2d03d08c5470e2e191c18cae18ea6fcc69706ca37e2806d00d0ab546fe16f85fe98ab188c223846718a946f632b85f6a25f192c6644ff98c96176a6dac119041130d67fc8e58986744bc01b4c238cae39625bbc6570bf10efe27d83be86430914190400b986630d4611800b16ed1a8e3518db4924b0bf449241f58b2e07d28ddc065020e0b2c6ae51b98a363cd23aad18d04ca1d528d8c6970abe1b0a6accd591cb1418635e86c10585398e02c8e6296b341841ac48cf8d22233a529d1b114a62d628dbc6490bc146d609881350aa946ce2b68514a363067c5ac4b55833e06645aa50078962401a7bcc041075a11c47bc8c5781fa01f261bc2e305291bb63768c5e986330c4133825d184130c660b8261181518ae353862a974f1a443734b95972a30c42f28c36972b17a42f38c5696cf2d0c5d3819b17292d665b3819916b1294e0ce8be092eb46b44b9ca5312e618044ba51af846627ea8d6c61f0c2218144b84a538c2a1824529518d807e46328d5c26b010146a601f807aa34f389c0a751a584be1d028d1ccc304a14686018814ea33f00ec051519d9b0a053a32cc12d02f90a1e32c82870c75466e1b181bea33308ac1465197897e153c79d519583ba0d541cf4b198a7e2c628c9cb270a7e2c8a8c8c53d097e3cea8c7c53d031d1d563aa82fea31b099403c518b807601ea8c4c0e101ea13a2846c4b52119461e0c6801f230d2e1e1888348956b2e1c55a8aa8a30f00cc1fa50e1806a00cc8704df5823a37d28c2c053047e08ec8c1c64b0bb10b7e11282df049d279e08d89e6a303425c0ea81bca2ff01440aa517d9c5a100c8bdc011002e33523fac3b30fe945863219160a2f315742bf8554a2ef0b9c12a51758abe3f9a2e2c5c5082217ea8b9c4bf08c145c62ba817d0e421eda823c45f0aa53e96030910c9ccb12047324cb18b1643aa2a2ccb10a893ba63478ee885131aac823427d851209f4152478b83a6063213cc1b31f49002e31282cf095a11bc005829b0012001c22582770e9a1e2a005c46f05361894167810f095a002c05386fb0e8e1dbc13c8177089900661d6804d003145be0d5818e8e130194384516d8136025c15e882aa2d700f40958199020a05f4895807aa2d307447d64d57823a01b40f28d56a2cf12a41d784009f7304dc7dc516587360e4436150ef887e04742d090eea2c7045c25a84810182008c2304b8782e2) (ReplayFast.packedGroup 6 0x11ec231452582462d1c29284a3094e2d0c2fa8b4a8a4b048c5a3803f0bc6149474c8b428a4b047c59a80fb00ca024c2fa8b4b05a61ff43c28b310396149247cc11b1516047c59a8123168e038c5ad8b3916ba23e41284b5d82362a2c0918b47023e2cd45ad8b3901c62d845a18b5d04a12d8608f8b3502362a2c0918b4701f62db25aec11b1516048c5a3811f166a2d6c1138b3891f3296425184a5168623e45a44b5b81260b4412d87fd16af12942538a9b95362d22596c16f02d22cc23aac2cb05321d546c1827496531de456d8c6318ba2d0c2f18423080d2c6e2198b46963317cc3454b15967e33cc59b42498c460a52009c01304912c3e036811b01f12c3616682d1167a353c59d4b0b967e0cac59c4b079aee3a02582cb490cd22a6a3a1c74303ed2c0e20c8b4100aa105c0444b0182323a6c5458aed04ca00fc5794aff84d200fc71049e7844a087415e89e715ef0e4c59f49e7844a08744f382bc844f2964114822712f92b062578ac1169101361d58aed094610040268af695df09a41338a8b15de2cf257bc7830df22bb45798a8b15de2bd63358b3c95e7042403e4aef967e2bbc16e811918f12bbe3328b4a95db108420c8a8b15d7320c5a04ae186562cfa56fcff7166d2b7616f8adb864e2cfa56bc43110492b360498f88958f2cec73b8b32821f043c16a825f0842401a561cb4108f64232560c4a909462d145a3809d1aad2afe2a78c9e8e0b179c55f87048a4b14945a44abf8006003c66d4aa183762cfa54bc265166d06ee5508b35037604dc54b8b33167a073c5a48e9f15671b2c74d8ab18cd22d2a550c1c722222cca54dc6cb16952a5e8888b33038e2cd408f8e9e952b17b41d584b108112a4e1598d8095230d9405881c291671a9c4594a8d89e6471a507ca53172525f628c868a91f3148c66148f3820a3432478c8bf11f205144be48b98ac64402459c6a90d56283a456cea71785227e44f8bc508e22d1a44fc47308da2d1244dc3ab1cf1226602b8156912b017c0ab470585aa098c382488d99c6125c43ec015080121e643c826304ba2b8243ccc0b04d22bc2414d1e90d151fae3e9886f1052098c1358bcf0fd62dca414c82904c22ac43f58a9290532ad44148a97033e22b2437cf611ec5213612e826315d520ce426883290db216c431cbef04c62b2a42dc26904ba2b3242ac68b06a218fa426c84d03de07ac478484d929a07a44794833917222cc0f688a28fa71f4c606482f827a06323e9c7d304c22a9a40ec833103a20bc419881d15bd20ee08e91429067099c134825d15dd20be1308ada904f046c412c055010d208e08d808a90430c44763400b90f2002a30dc6490c35142627881450a11202e63087e518bd201e2238be4900b218c410885b10de111c04e809701322ea44028be5033e2d72402c09d012e02645d48b968c3715ac1f4913486b7111c61d40e9812e026c6be400b90ea002c017802b003a00b407485331e8903a640580dd01d20074073835b041e025c04c81b9005614b40aa40e98a5a0074015815106b6039c06e880b041a21340748097013600b44298805100e1a9435886b5061a20cc30d480786b60374074830d06b60ce4405801d005605444298805109a0374073820d001600b430d823f0a320c8c71e47d384c609ac5db461b803a0374043809701360af43e98807108e186a402c0e701ba083404d8b57173e201441181ef104d1f4e04d8097057a02645508aa3104a3364545435b909a03a406e802b003a00b47b88b5106b6021c127883b0a5a0e541c981551bd61f4c429823b105e2074552826715512136207800a908f0a7414d8bb2901714c440548438d1e3c6a420c64d18e1202e77c800b081e221c31088468c1f027404d8f4086b70d6c41842b188463e52005c00b01d2037443a88410562183c1868b8c8c1f20bc426884101ba03a4182826904d60074016823b0c1e210a158c82f109a210435a86a510da09ac07380dd012e00ac00e809906ca053c103887d05622154405882103d22e845b2819d17bd21f607380dd040e21f442a488397062e3a43ec01d0056053c13480970132202c41081e910ef2d845ed819d173521b61938842909f08fc15e484d9952210419c484381d2037400e802d060a08ec40e48419ee20dac77b481d84c609ac1348c088fa7025c00e809b005a0af43e9823e8c1f0c9c60b45398d5607b465b44498dfe023668291668017213c01680e904a221b4421808d23c603ac04b802b003a02643318ef90892207429c853702aa210400585af037221dc307484190821884441481d88923dc407580e923c6198c016825101ce037404b802b003a026c43e888920c215bc2b5820d0476055c412881d10992226324889890fb00b4074825101d60374275800b108221f444a888905fa1344587400b8016223457e489999820f8489a400b8136226404e8b95012e02642f385e500162faa44cc8990bce179460e4899987e17a460f488d8bd22ca2436c84f10da210a43bc09701322a347b2884a90db03a406e830d1ee23be2427c843011a16ec2fd8875064e32a2419c2c30475207604b809b013220cc42785e916062b9440e8aac909f025c04d809915da2b6c553881d853a2a3440e484390860dac41848439dca1124421484b96b62d9a421c08d0e7e1f4c1b588428fa7025c04d864b0fa5)))) (q (q (q (ReplayFast.packedGroup 6 0xc45a2844f052a0d147998b0d8a3e2d22227cb451696127c04880d100d21c3c3c6877d1a0a188c729844f0a7e2d2426184b916862d1c2f683af0806133c225444f893e00cc00f844f089a0ebc1d6846b16862d0421783f48493127c0938031098a131c2608b4316922d1429f8f33075e0922581c16104c2098c59e8b0f15152a8623484630ac21552393c6310d1515de012802b02c203ec5cf80f909762d1a1a6cae10699092622783450491085652c8215169612c42f1809108462a8437040d181a22b6c06882c9069b00c4127428f88422c0c54542158be21a2a068c0cb0592049c019801f004a00ac0b08b3905aa0b341688b4b167a2cec5868b4701a23adc5878b35151608541a2909d06aa0d34599828f19462cdc3658663007e096c5a485970aee04ec2818b3108d205bc5a28d2f22563cca2bbc5e301b2032c52c868b1bf62d0c2108e211b422d142358f1e851f2ce41688b3b042a00cc0158025003e0b545a5803114b218cc816421596720b3459e816100560b24068802501f20b4459d82d5169600c452c8295195618cc18190e70701034659c82d5169613045a284c516860ebc2638b49004a2c345a382d116760b3459e80d901aa034c06882c9024e00c432d828f052a0a9c1a28355166e2ccc10a853f1e661c8c39386df0ec600fc2bb8a8b0b2e2e52586c2d51696058425d8b0c987f18cc3454c1d894a15cc52c8fcb1a262ccc09c84ff0a422d0c3458421183a2d1429f91670efe307e3dd857a983b344c01983291f96307459e8393183e39641a04c1f898218c475e4c1d859e0b2c5a58fcd167506ee19481ba894f129c25884ad168e2d0c5a2809d0fc53036215807a9813097c8ae4be589ae11ac5e785aa97bf13140b082dd00162c3a5e7c53d0ae92d9616e8d16892f2cf41d1c6671695089e24b840082c30e8c0b0822708562d1a47cc51d168505860b083a395160e8c5a1843716c905861138b47173e058459c826311f12e7e084810d173d2e560268b3487470e8c5ca4bc38b2e15e25b9c4191b950e8e1138b4703ae2cd408684a302c22ce403481c501c22db454581dd166602445b983a30efa3414203841701150e8e5b98227168e075c59a81e51692165c2518161167207141668b3d1786105c1d184069787089c5a381d7166a128c0868b6d10462a2a5b9c1610bd22ce2113cb73167a089c6fb8a8a96e7089c545804d166a058459c81c504c20b340858b73082e10d45a185e9179e45f25b9c22715162d96070808a8ddb1c640ae42278dda041411346ed82c22ce413186ed1686108c47cc8f916ca337404046ed8dda23e60eb81e1166a05bc59846ed88662f7c5a2809502c22ce413181e516922f0c0e280ed01ce296447c8b4b0dda337c697807916822cdc01c8007076231dc28c85e30bde1a2c66a8f49213a0b4459e8ead16751bb60b08b3900d2071407a80e10dde1bd4389871f1d761cdc16882cd03ae07840ee8b73166a2cc459984ed1d1214fc2ca817f0dda07da5efc43317bd1c1613182d50e092f7e1dc81611672098c0f280f501e629643c785e317be2d04020842900fa1bbc6768d0316762f9464f8ebd09f606245f5c22b05292f962e186350bf12f7e07a80e117b52f0e0b08b3904c603d407081e5169212ac5a28bc3082e10a45a08bdb88f613a25e1c0cd03ca2d242578b4317861bbc2558b45077201f401c804108662d0423d8e7321752f3e25781e516912f0e38981d703c2077459a8b311d1205725d4c10b020e2e7e59a804d15152d960e281e103ba2d945984b83820e46325b9c1d703c2077459a8b73166105860b080f314b22e7c59f416181e6058445dcadb049d180e6fa87fc82c303840108c85044e0584598422783ae2cd20b0ca8b117604140b782271696058410e8b37007e01e43778713038a180a5b2ce891a1d089e545816f020a07145c982271706000c002803f19f62cdc16782d3167a2d9459d4b83970622ec08282271ab6077459948bb95b60384079824f004208746428b971515180e68781dd1d110c261848b3c82c303cc12891271686093c18f85e3038a03843018a8b084607945a484af15c22cc40b084068c0732146de80532102180c45d4b9784d22cda5c1cb9717062cd25cfc32b23712e5e0b78b9583c22cc25c1c1d517062cc25c9c4b109662d0c5c7c51d16912e362908b42970705bc59a8b3f01c203cc3338c791679089e18f80f3049e08a412a8651044e17da5b9ccf716652d9e153830896cb332c1ba8eac91f3019416a85e719aa1e1400391ce846b0b4c5a582cb167a08d447c4aff95fe178c8bb4aff81962d9459e8ccb15fe2cda5b2c2cb16c12b760058b6515ba2cea5b2c2cb05a62cf45a581230976351a5b0c2df167505863bf871902c12bbe17384c50cc501360268c87166e2bbc5aecdf5168d2d6e3328b4695d7199c59e44058e8a1e0c20247fd8cd62d1a026c1191bea022c6438b47086e2cdc5a1804d15d5092e20b8429082a0ec45a0400f801a003c125473b969603dc07184a7096212cc2568b4716862d245a28411081e1cec2e18fa31d411cee2078c9f0afa31fa199c333166108d607280e101c6037411a8a8b023a2c3c292caf5168d08d610b82310bea2d0c2f180fb01ca00fc211826900fa388437786f1168a1d1c292873b167a0a6473d82350c46180c33583b3168e) (ReplayFast.packedGroup 6 0x2d0c03380d1167a2ea4227870f0f06003c26084bb168a2d1c10dc3af051e1002007cb3d175201a459881cd01a20244033844f0e1e1d8c3838749001e2cfc18f825704922d2c3658b49092e2cec10a8b39043601a4598824916960734068803302c22964363857b0af214f429f8b4508d21184311862d04f60d141c08395071a2cd4361859708fa2d1a24bc069166209245a58b3d0d962d245d481cd01a20244033844f0e1e1d8c019857b0a7a14fc5a2863508d1113e1248b4b000e2d0c1a6c4af06571b2c5a4400f967a095c10a8b39000e2d0c0348b31004a00ac0b0800f093e128c56080f91d362a2c3ee8b34801f2cf45d4800e84af04ec124caeb05b6001c5a18215167217b4093802500560584124825701f62e7c5d480f9168e2cf425c84b5167e2d245a283931b4a1fc212bc007168612c410a8b390bda01a459881cd0122019c068870d0e1e335c3c18257167a0984227425780d22cc410a8b39167e001c5a184b1039a034404880670e1e1e0c38687bd0e0e1c8412485ed024e00cc0b0839307020d1432a817f0c4614f47ee8a8b061a379c0728b4708d234ec5a24249800e2d0c2588215167217b40348b31039a02440688127063e33e40038b4300d22cc409380250056058407d8b9f01f22d1c25c84b5169238645a2421580620b9445d400f80d22cc404881cd024e034467c400780d22cc41a6832b167209245458263006600ac012801f00d2001c068800f0bc608541248a8b092e0c7c0b08b3f04ae2cf41c98381213a1f8c5a38b9f159a2cec73b902684af01a45988b3f04922a2c00785e301a2049c5d4825f04ae0e5459a816f1b121d0212bc00f074617bc06882150bc609245458007092e0c7c019801f004a00ac018816114b2095a24bc2db05c22cf459d8ba904be2b32195c00f000e0c7c01885f51a32125a124c00f081e007c0444215842a2a2c24f800f004a00ac0b0824901f23a4c174873a8493047428e8b47094a2d2210ac00f000e0c7c0348b310066007c012802b0062058452c8249042a05bc5c98b3f166a2d2c2f782e9072a095e81683808493127c003831f005600c40b0824901c609ac1318b3d1a8e2ce2124c24f04c62ce210ac0cd01ae003c2f18069166203440938d0f0e321d0459c81638bea2e4c5a5400f8066003c20a8b1b171e2e7c019800f082a01a459881d1094a058c21b8a8a82c700cc0078415082e01a459880d1024e058c6878ce30e32000c8ac4163800e01a4598816f167e365459a400f800e0c7c0348b3101a2049c00f803101ee039424f84c3097a12dc262825716922d145a38b4b1672074404a8b9f167e338c00780871d3e2a2c0b78b34801f105c21b87051515001e0348b3101a2049c003849f098612f425b8b49168a2d1c0e88095173e33e2003c01f000e003c5a38163207e2a2a0b1c215167a003c5a38033000e13fc20a80691662049c28e8b4903a2058c38c824902de2cd474d8d3684932ea42f180691662034452c91a516722c642fa813d16962ccc2599146842b003c5a38033000e1054012802b02c2092409187e316ca352c39d400f971e2e7c0198007082a178c27f8069166203440938a5903a2129467c8091001e2ccc59c813d1631001e19587190dea10dc54580071672085459e842f1c222d0210ac03102c2092416c8214800f10dc545832b0e321bd438d8cd7082e03441238007167a03341244007882e0344131800700f9091e12f8c09000f001c123432b80d22cc4195834d83a22e3a195c0691662049c0b1424985b601a459880d1024e0094015816101f21f8c58780fb023e2d1c5458b3502de07240ad8cfb0e32000c37a8c0c842b129c5a585f504a101a6124806902770ba45a54069849201a416d8b3c80d304ec09c803114b201a459c821516862c640b28252842b01a459c8ba9069a2a2c1358b3f026e2ccc09c813b01a200c4195821504a50d3612480e31bb901a61308ba90a3e2d24259834d00d204dc599809101a21df4682870d19ae14845a185ed089f3d647a3434d826e2ccc0e78b0c84932e342278b4b0ab600ac0128161049203e407d834d167204dc599809101a217b4258896b166a071c7168f5a92d703ec0268e9b15da401c545444f805600940b0824901f203ec1a68b3900d204dc5998091027604e4068803314b21b2c3458b49039e113c5a284ab0a7e307c6ae455b805609241a68b031671113e3188aa084930d3459c8137027203943c68249089e098459e8b3f1bb20e4c64d8304889f0d3459c878d04922cec09b8b3302762bdc5a184c3097a13145a4855b168a2d2c0e7853f0c4a113c4b54af795ee2d1c1a68b390f1a092459d849f00d204dc599809101a22e545a584c709822d245a281cf051e35525cac21b093e04dc59980d1003e3d1c2f68745159a1e0c0e78c5f16920ebc25f8b4495ef1e341248b3b093e03941a68b39026e2ccc068802b096e35cc25c8b4316962d242f681cf15991e360b08b9f168e1e345458107020a2cf459a839918d91e365cf8b5c849309240dd8b3e8493127c072834d167201a409b8b330122034400f8d5d0e1a1df4387872519ae34143c6824916962e5425e84b516862d1c2f68c5f002e3d1c1308b3d15ee0c3262fc49f01ca100c3eb8417010e2a2a5cac13716660244068849f069a2ce40348d5d0e4a1c3c3c68249024e)) (q (ReplayFast.packedGroup 6 0x6ec07d804d151601e42bb80030a49100e1ca8b3e8493100c59e832b080a14940dd821b1662072459a82491d3515de0dd821b1662072459a8e9b03a22d2407d804d1516020457688f88a4b100c59e821b166201347c68a8a880b086c59881bb01f6013454580930122033c59d8b331f6a1bda201c32b04362cc40dd80fb009a2a2c08f8b3503921bdc59f831f07260ccc0498091158d0cce10d8b310376047c59a81c901f6013454580651f150cae0dd80e501c603745814309843a06ec071824e855701345458041037603ec0268a8b000e05841d080791d360aaa125c5330685091e15383068437091c52c821b1672146c6618d191616086e0268a8b04c606ec123811f166a048c5a3804d1516148428f8b431692128c0e5821b183a2cfa123cb8d048e1bbc59e830916720b342f4851f04962d22123c00702c205a459e830916720c7c58682cd009a2a2c12f81bb095e086c0e58b351d362bb41608247001237cc3a2421b837603ec10d4309800e05845708168849712bc3bc81bb01f601345458065080e102421080111d3615e43c241bb83760ccc5a3824b06122cc4124c1d1160906ee0dd8b3b01360ccc5a38249168601cc1258161065603e41718ab08657092c1248b4306662d1c2628ab083770ccc5a3832b04922d0c12581bb16720b340268a8b04be2ea40328093159a1df42f186f307422d041d884031e862ac2201c04d1516092c0dd8b3904be0ccc5a386f307422d04124842f16850e86020842715e50cce1998249168601cc25b81610016361a1a6c1c916690cae1248b4300e605845c98b4b06562d2425284ab168e2d141748cfc8657092447c4309971a092618480d704910c260268a8b04962ea40dd8b39059a097c2f48308843717a410d4249849606ec59c82cd009a2a2c12f8ba90656178c1248b4b069a0c22124c24b03762ce41668ba904910cae12581bb16720b345d4832b1696092625882488657092c0dd8b39009a2a2c2f4886b0ffe0caa0ddc1bb05ce0cce5a58667049506ee038816106662d1c67e8b45074206ec5a143a186662d1c0388161096e0e820ddc333168e01c40b081bb169212e41d0c00b01f106ee1998b4700e2092c0268a8b02c2002c07c84bb16961794167880103762cfa199c24b05d62bd2125c24b167906ee0dd81d116610b062108af285572cb459a424b8496178c202824b001605842f385e916962d0c147c2dd0581092e59f824b01de34a2125c04d1516092c1318269162a2ce2125c2ab1696002c0b0824b1672100c16d80f88497092c155800b009a2a2c0b08d47093e104c5a183890a4a2d1c25a84b915ba2d145a4833319962cdc14783a086670134545809508460ccc14786e08a4b013454584230016001c52c8b9f07422cdc10e8b07168215ec02087830df22bca125c24b080b15dc59c43a1809a2a2c211803f093e3872125c2ab16960134545816105aa100c6a58b3b0742340c67686ef04962d0c258830884970134545824b009a2a2c03e804116820ec4217841488070b54005804d1516058407b849f0f1a0c245a187e316b50c2621186da8557002c0268a8b02c2003c16e8b4701f22e7c26284c116862d1469d878119ae197c1848e21007e2cdc7658b391a062cec32d8ead05560d541a88ca286130134545826304d22ce47658b36809b0c242f185250c06013459e43098a4a1c345a18309167217a43858b4b001601b40b0804d167a19ac1308b47097610ec07c8b4105c6106c59d84051a0501363868b430e162d2c005804d166a01b40b0800f05ba18945a380f9168a2e7c251841f098e0ebc5a484030b2e34143cc84d71d4e1c3e02a8c8486131c2c5a5800b00da058417390ed0a4a03e425d8b4713ce19ac184452582360474292470d8e162d2c5ef8b3d0e1a04743fe470d8e162d2c262800b00da05846c3470b8cca2d72382c2d716cd1956167877c8c4b130416e8b0e8af7128c20c8d928af3072c59a433383a20cca2bbcadb1fe9156e2de85de889f05a419290f487432a2c147c105166a2ea459e8b9f168e058459f83a118d909ee16c88ba842b191c163413b884639e2087c1cb1d75034600581610fc62baa034c6cb169212bc5a184ab168a2cd4545816f0866139423d8b41085222d2007c12316c9001e52c8033000e2d0c0078b33027a04fc034849f096212bc2548b4b16922d142a7872708d101a60348b4b051e0caa034c28f169204ec227800f1666001c5a180691662007c01280d1167a1c2c5a3810f166a2db46508a8a821f04ec068827b167903460038b43042a2ce42f6828f169204ec227806916620344012802b04c2086c0e48b35009a386c545810f168d04ee10a8b39000e2d0c09d82e9169617b416d82e1167a2cec13086691a062d1c3a287831d7e2a545a28c75168104ee09d800f16660a3c5a4854f168a14f410a8b39000e2d0c2f68d4d0c4a0b8459d44978b2a135a227c0250056058407d8b9f01f212e45a3428f80d2001c2b9800f166604fc293427b98f62cfa12bc635186d09262f68261043738b48bd8408801f003c1248b4b00d22cc4048800716860344012802b02c20b742bb821b01f22c3c08f812315162cd45a3816f0946339210dc249169601a459881cd0122001c5a1806701a2127c26084bb0e1e2d145a387830435003e1248b4b00d22cc40e68091000e) (ReplayFast.packedGroup 6 0xeee1d883bb0a292a5625b8d669517368c7d64a5b8c7218fc2628ffc94b3044c7124a5782263efa3b2c05d0ec920ae07f882a948f0a6c8cf4a3d80de026c10f812f00ba00dc1708cab1c660d441124a39896a2f6a513c03f04d22bca4ffc2e30c6a38ca44dc41b113513767bd8c4a8927159c32484dd07c2124a172c2e504a927560f68fb092d70a943268c6e928707fc1d3469d92d6250c4ff43218d3a0c824a1c94313a928067f08f531f060b9c7fb49e78ace35d24d3c5bb1cad0c2634883088f4319343d049718d2a382a4a1c621128525ae30f894292d303646a24959898235124abc5610c9211541ee849a922f12ec27645898b12117407c88b98b1a22e247cc6571c1e19043238c6a91e704e418e48e18a261d5245dc11f041d224602f8513194e0552435c33505ca468a431cbf717a205bc57843c1888e0f04313485b8d22391a426c64518dd156e321855a9093162c27d8e509003128c5b647ff839207ca3fec17122d51fc62c2865f0d991f761f091b68f7b06340c981df0aa51e36590846f163d1e065a68bd48eab017c80283f68e8f00c401a8ee31c960fda3a2c29f0536304a3a0c90d13ca051446b473b8226031224ac49d0ac211a424a40cd8ef61bc420080cd00f51cbe25a84608e4f12ac715471b8582128c7bb470d837e015c0de470b80ba01640e040e781ba039c10646f784e642b2376c2851c6a3ffc82646e19c9e32fa36dc131031d19de02b90548ceb04c40e9818e8cab044c301c0570181160631f82c50af3130479e45778aee180430389568aef25643098970800f3f8c003454d8b0222e22a4c3550a9914960298088894f39042ee44058c8e0a141ae82c48807213457e826918210fae1f588630806165c5734403981e098c57443eb90b609a412e8afb0b2e2be21d1c3eb1f810d362dd89a685ab0b5430f896885ab0b546a2433383d232e2195c49d09320ecc23442d58d32187430f82d512d21844199861d0d360cac1bf852f14010cce7aa88908657197c330861f0c3a002c34685830656136c4aa432b8da23c7429486770cea14bc4708a27122e0c260a28e4685ab291c2978a2e85a300cc011814e859b051448442ab813a12fc758427b97a62efc0b68b168493074c6da423583be3312112c5c9216d086e0e982088377048c63f41638c96177a0b0c647050a18fa0adc4591bc1049632690e481b30ba475a40d1826245ba067c10b0ca901a60288de8809b1acc424401383ba2aea006c10d1bc9001e51e8a38800b016c8864003800e0c7c0348b3904362cc400181bb000a332c59b823516c10016003831f00d22ce410d8b31009a2a2c0098b3502de000c06c81bb01f62cf409282cf059600145a58b3b1686317457f85e3168a2f1c7a68ac2800f01a459c821b166201345458013166a05bc00181bb01f6001c0b0800d167a0b2c0028b3b1686089421191ab019e1bbc6778b32801b01a459c800304362cc40dd800d167608d459b821d04f500360348b39001a086c598804d1516004c59a816f037603ec0038161044a033c5998d5b007200fc59b82a70475033e1aa8eb91cea33142b18a9080d32cfc00182cd167a0e4c16a8b4b00d21b1c86d833a80d3086c598804d1516004c59a816f037603ec0348b371a5e1bbc389800301aa3e62034c003059a2cf41c982d1048e2cea006c003009a2a2c0068b39059a0b4412d8b3d16762cdc59f8393048d004e00181bb023e2cf41658b3b059e2d2c1668b3901b20134545801316521bba009c1bb023e2cf40028b4300060b3459c8b011629001600182cb16760b3c5a582cd16722b6c63140038376000c1248b43002600141848e9a80270cac59e804d1516097c0ad8b38800b000c026832b037604940b18b45166a09245a1821b1662038c54580cf16720014377871319da004c27180d100d22d2a009c78f0bc6004c0ae4163895a12ac54d4005966a033c59c821b16620134545816f065606ec0928b3d02c6000c1248b4301f601e41558005168231dc2f186ed2349033e0b181bb01c62b7c10d8b31009a2a2c0b7832b167a058c0dd80fb01c605848c686ef0e8e0ccc0678b3a86670cac59e8163000609245a18c630745056e1958b3d00060134545815b152d0cae00181bb02462d5c5a3416380060c7c0b18b3916ae086c59881bb009a2a2c5a38e9b02462cd43ee8b3c82c70c7c06b821b166206ec07d804d1516058c59b8b57168e3a6c0918b35167a05bc7a5918c861312945c741638376038c1248b43043a058c1284249896212bc54d415b843a06ec071804d151609440ad826b1679056e0dd80e302c2048c2538b471696128c2fa8b428007092459c8003001b2b6c0268a8b199a2e5a001c2491672086c598804d1516000c0b78b3f166a0c9c6c8400384362cc4006834d001a086c59881d11692092459c800306662cf455981ba819f085c3aa400d84922ce4001821b166206ec07d804d151601946688005007e33ec59b831f0611000e10d8b31037603ec071804d1516001c0b08a590126025404880cf0006003459d8b45166601e411283551d721bbc73a9013198a1c4c323854902b62a448b28dba849306ec10d8b31009a2a2c124816f166a3a6c08f8af48493086c59881bb01f60134545806514ae296c124838306561bbc37a84030e6e2cd40e488f30f0a0244397432b8656))) (q (q (ReplayFast.packedGroup 6 0x2326001819916dd231e704873d0ace35b2462c099202d21de43b819f03322d4a2a2c5451fb628ec30a895c91530fdc1f986491f05229e3378380911b17c429242278c960b0a008c88d0022089a434c4a108de135c68480a690a713e428a43cd879a3c1a3c0d0b71865140e2818501006d17ce5a6878110d22d3a2f8c053190a038c762843d043a17cc2f891848be717cc0298c8501c6214c762486988e62f622f9c053190a038c762843d043a17cc8c24853843a3f8411f4847925a0bec4a948059bce03dc1c347e589a219b43288e590b3315cc2cc47a99fca22542ef47a3892238923cfc6470b960a0c31d476986ba0a146be475b89824552395c0911ac10d4e0ee8353105d1ca607080f509d9183634b8dce8a73211c001438b8372070c2b1910e80f300f4082817100f101fe20e807e8127024c165877c870f048c276407f9b96010403f42cd850a4582100c3c520d505061008b0106ca0d741b081410a5a0b344df89c11206270c4d588c903d61caa166c35d06ca0504296820116020d843ad82cd127624c449c88b110661caa166c2fd070e0b3429c4387936a07b4299838713590b3617e81e907161d9c39481e9059a14cc30642cd93d60b3465f460d83d20e1c30689cc8a73231c469852d119e14e23adc36511de0d941008909114e07bc0a08533070e2412339c193032240d409f803301ea1054293432b8d821afc195414186c208040a08b0113e227d41b28911138e07b4741835d13760d9448881770eb60d243398eda8dc3077c0c8461789e21aac723460d939e272c46581ed0e550e1e17e84d31f610a261f08aba828318341008b0106c20504346835d0512231c46888d311921aac0f686e085130d84100836506ba0a244d58b050c2e1da41c3461786ba0a2458089b302821e8c44087e50a5626c2144c60d04022c041b081410d1a1aac14489c313d607a437042898c1a2c041b081410d1a185c4e082890cd614e230bc1eb0d561a34370460d86ca080448483611206050434f820b114e0d0c0f790a5174614ac0a943b78cae383a0a0c00b214a05041b2881f0c1a0edc0a08e6b0f3e24e2306c3b70c2e22c4735860d10a6235a30bc1450c2d0b364f082cd11a51e7e306885313c9185e1b288ef076e39ac306885312190ede3cf861f125d05061008b0106ca1ea43cf81430d3e0d741b086c10a5620140a089990c2e268a0a0c6c106c20d741b28b0104021a7c0a1879f0f52201429583b70c16050458589d08c1707740c8414189e60e8c360851507b614ac42b86bb0c2e21a48788f150c1605047ea4807a1e200dc2e58f14876f1b041b0835d06ca2c04100869f02861e7c3d48805041613cc28a852b11520edc1fa801f00b6064c40388c50c2e2772462c6ab0d1a185c46a90af13e5201e34f836506c224141a18a52876f0d843d486ab04021a7c58083650d82050c295835d0f3e2014454820b09e6145401983b303260edc34e88c5139e273448289c903da05dc40348c58d1a185c46a89f3215e2772454c9bd0c2e27121dbc1430d8213cc28a835d16020d941b082010d3e1e7c3d488050a561afc1d983b70c72195c0034805841614ac42b84f30a2a447c72d83ef118a22a48f18804918b082c29589a11332267c4cd833d11fe265c0f684cd02ee2f845fe90bb032122a627990f11e2a38f47208141032203d40ef84152171214e35d86bf1f0a3c2c2dd90e88fcb0d7430e89ac8f530d743d48611136d1ea6580835d13661aa41b28901040226d41b089ab0d1a402c26884d30c0a26bc4d6903713711e7e1b0835d06ca3bc44d582010f3e244c45481ef203d1e7e1b0835d1de226ac10089b503da407a350c7131f5d19e6015814e8a8b184451d41418d0e0502284cf8513b112360bb84f10a8a2e1a184c5831b310b5607e8eec84030c24294852f0a622c041b2835d06c21b0435a86bf162a42c4100881f161a051442985830d9a234446388cb05d205dc83582d506fe23145c387e518c10b561e283c7119a27e42d9848d0939080610088c7136607a43d485088403165410089f1228a236a100c67905aa234435081e9040119e644081770f3e1e9c68587ed0cf20d2258ac52f0a620d94488861d12090c26580836506c2240c29489c1137e232435484f106112c3646d8911028a27a2585c611201d2c1e551826b17412c0e348893896030d941ae8b031601242e4f9890b03da2712581c4fb0d821aec35a858b23b23f9c57e837d0aa6130470186311606149a580c35d06c21b0435a858b16023f9a582c1ef03d2244a581c5ef0cc52c060ee8d9895ff3c7c2a94afd89f63f9c34581dd105d2bee57b8f0e95f346240c64af78a3e380c71d4af589f6162c8ec91751582380c2938f0f0cae4142579c6830d122faa577c5911d3920ae0e3882a91f3170c47c496b909a25aa3fec1c70ff92bb604991ba95d7041c8d54ab180622ac2574c4a91efd2a562198a94944f10ac5134ae78246245a570c4a316e517d62fa8aee8c4b02743124adf8246375a56ec1d518d9292e2b58a4a95b7170c5bb42878b8e0a1a566c0fd23152b1e01d8c56958712d47324a978ace2a5a3f8c6d10fe12b062af8e3e8cab06bc32a483b887e20ea33ac1a70ce92aee3218dda832b076c0ca4ab3822e4732558c01f22052a862df908895370c5483d46818ac61a0254bc6d91e45) (ReplayFast.packedGroup 6 0xb6601980231992192c52d425184a20b6415f4aa781c603dc2754aa58c3a3f7a2f8c5f10bb927b634a800b0bb21af44f64a9f871a36ca54ec5bb07de13e254cc3271d8232cc2754a35946a2a0e89686950016176434289ec94cf1a542de90e694b7002c41e89550bb1294e82b82c29477216478a4a35801617842ed8a3187de2552516c687145928be29291390bc128b685f85da945713cc29348b989f622e2146c0350519288e03991871fad28568758e0323e527e634b84f50d1513e634b84f9131917c62f8844086eb0df407c437386e60dd407c49f382820b124f6c7650a2927ae098819293cb09342fd49e1881e20fa205c4fd0815277622f863893b30d944e8c0bd0ade06fa3f3c56f0fcd270e115829293831a5c8a949bf8c8a18324dcc52d0a8926d62c58afa936726cc4da846f08da2df24dacc4508e62dfa014c029153e11b42398a9c93672e046278471188d1cfe1b6873f11f103b607681c0936343841fa467d86ca19f2026c04d0027004c6cc49afa2224602429c99b03f603e408b8e0c818b0454062401b8036214a462c01b1189140e00d85028f03006c3c048cf8036233a403c01b100d1d9600d87649343006c52d4509803614224b4c01b12d1162600d8588894f006c25342ab80360aaa3a3c01b0e8d266e00d8f1c8817006c2054999803633f2002c01b0009265e00d8fa4801f006c00740d9803603624c6c01b21f9255600d8e409287006c81649198036356247cc01b2279221600d913e90f7006c8a04873803642a2437c01b2219218600d911890bb006c4fc4859803643c242ac01b2139214600d8e4a907b006c780483780363c3241ac01b1d6520b600d8ea8903f006c75b4815803638a20fdc01b03f5204e00d8c8a81f3006c07c44db8036136a01bc01b006d13e600d84f890230514465480f83da27ba406c57f22f2413c2ab430989f6153418448098a621512401c39f0aad1fb63268c988a47148c8cc47e786ca02f470081c10886420a3c6c5c3226d1bae32291c08d732744340c615126919f632680bd05890c0600d8371227a0c044a14641907e2b6c2d588f88c53170c32b8640891b1a1c365863a860b0fbc7938514859b031c77f80590ab5096600d914115be299a078c6a70d3a0b342c5848d0d260b3412c8c2306ee0dec07886430b7a13ec345885506361e3c817415b8ac211640ad91950aad03c6246830504b20b34367862918462124298867d146a246451181ed09a203c233ec60113a118c600d8503208e00da317c55d0afe1a142a98631070918a680186810c5e40022ffc01b1add1616353869c891b0c1412c8377059a32944eb8999120a407c0f488ca860b0c144de43978cae455a1c2c57f1cf90b3635482cd1466187c4aa42cd8d520c1450a8397059a263417d848d145639642b98585070a1994698876a859b1aa43538a3104b2455c1668a2f0c0228b22c2c3970d520c1450a829705f60c1c54143978d521a9c5188657072d150e2c28dde891b1aa424685311465123636886a90d4e28c43028a2f0b06097a1cbca2f0c122552182c36b04b1098e71d91111e1d097e32b86cc84b7157c57a42598d5626b2125c6470d8503c6375859a81df1b3432883470cfa18a2076d1250385037e354854280e30d540c8406d823e4052014c78d1531006e7b9801a804f0eac1e7401b803620b2012c6d906c6341a00dc01b0c3e221200dc01b04960cfa00dc52f004e1ae435986bd107a03b406f80250036202429581551712082413c856f0ac6092c43980f10052118400d80250a5605545c481e710ba214442c886118c21f9c3f687590f8a3ef476a859a804f14ac12c825b004e01b2037c7191e9d01b6012801b02a201c4036833f103e2aac1318bb8804f009400d815100de265c40f83970726009c077425b849615cc12c852f04b6453c07680df0412097c4018813101e2034246881484bf009400d815122a1096e1b5806e84b301bc12c839500de1b4c038806d004e21e212cc06f06c603b401290c5229e0dac66240278036009c12f823a81df01c403680ef04b62a9c12c8aa884b7096c1328bb684bf01bc1b0801b004e384c7b6424b86da01ba077c07100da2ebc552825f176501ce2af8e5c80df009c00d806f106e01c403680df01de0c1411d881c80df01c4036883701de037c186824b00e620d403782fd10220d0c2ff886f10f62ad22ffc0ed01be083c2ff8206902320dc038806d01de037c1868f511039092e039824b1021215e2518400908b14f4230457d8afa3c3a41bcf6f106e215c299884490af01cc34f8342837b06f476181b89033194c34e481786ca02f432682c68bff0d9432590dc8193032403d407390ae01cc4cd881280e7215c654807300e220644d089af0d361a64406881722961b2c2ff49afa29e20544d5c6a91c612686348807300de265c293880d09f6318440a8ed30fcd267e0e581f290af215c012801b133605542978f7c933714ac42b499780e601c40378fed0a4d257628990de90f714b47b5483590f603bc06f807100da20d4186903a90f7092c43d491383fe434a486c28b06b1240602f89ec91ff1a2c1ab919891a7184c51b43898d0e1a242fd90c10711234632b8c34919b0f848f34253919a094a467c69520fa40b2466c5c1043a176a441c46f0fa921de43b8882919323240ce819b1755)) (q (ReplayFast.packedGroup 6 0x18c25b0cb6120a532ae3698b9e994f195c6a24ca39f221a72650d1e91e5d326e04c809d0aad325e1b18f5e90ff137443f450390de140a645c16510d5321e36886cd1c0e3c42434c10310d1299e8f1855b14ce186a63dc55d15ee15f20b3c16718392cd63428b352365186e1f783df0c3531e62b6801f029a03b2638cd850f51104620580370d1210442934c6b86d2442a2bec55d0af931a6325869519310a461b7829098c70a2c4394c6186ca1a548484c5f87c6420262ec6d31381315e08d82c698ab133c85a89ce983f307c7294c4d9fde24ba622c55d0aa92a2e0e88a8a988737ec6194c379e5e3802619c2b108821ae24c5cde70aa204922c0c2830b01211e4c588469847195c8b04c1fa3c6307252ac37d10b92936474844711cd290e3c78f430c79262e17e898a9443290c526844714a9285e50b8a21088e286a4c8c6151321307632e865b01f10d2e188834a917332c42c588b8982718544af430f80b20c3a606c22b22152bbe42484fb0b164764174866315de1304806498b85f2262a34cc69918192d4e2dc81770781006e5a9801a84a7190c1294c11957624ba607c36f1d55303617e8d24976703b45d98e2e9813194c5a54be38f963f4a5f0c4f101bd2f7e6cb866297b703740434bd9905e1ae25eac4470c552e2e26086cc87eb1a142e483f50a292abe31f86390cba3aaa554caa90c7d22e682888b894232e2c55748e58d561a9c50848df8c7618f42e484608583239446f403f807e0b025d8c539176127765b9809b0bfe277401b48fd83de23f20c2cedd03092ece02d8bb297530d4c8ba4a3f8abe14ac4da415b8afe18bc0ad48fd83d223f2519cba9146607bc48f4a3391ba2ea448a4a25947e28942238a32913f028463445f38b863a3c63585f88053227c014816d0be52f0e0ee835897831e3c6cf863891d723ac4574bb7a222147c7eb4a23a096126a3fad0770fea288c8044bb381da030c0708cc4975f478415f48e398b2238a5d4c1eb03d22872475c8eb03da23725cfc65b2199283635486ab14192e5e22b8de0972b12fc3374b93857a0b1c3238bea90ff027404b89b310fd2e3e2088388933b26740198466965b351425d8b2c971b25f42fd440ba056102c01b48ad8f1e3d0c729489f913e22b45e04b898b863c525bfc03307ed28de25b84ec91c728942688a3691bf237c26888e291cb134c26788e48843108457845e98ad6126a2f2c5e50bce17a462645e5984e17946174b7d897617f2210cc27084230aa5b9c63b0c7a02742ff49ed80be27b22d2c5a51af52dae6058b75053a306a327c5ad10ba193a30bc6910c2d2c4601e803b00051f0e3e1842b084a2c4226ec4dd16e62dac58b496d92be111c4b6480d8aba20325bbc64d1f892dce621841916212db609084ea96cf0b743314a3b989a17a46174335a20e0cd23e1cb170852311a30dc9551475006e7cf861b07d215ac324911f2092016400d91dd017e039408b84690f852d961bf855d06ee15fc1c288030982118c4068b618066063222ac8170cfa0b5c5f5418595f63f9c22a8185006d220604d80971dcd1f9e4408fbd02861f9a5aec09b012e0b125adcf2915e10606368818096af2cf43454b5387d201ca4c2c1eb13092d3e2dd8f1480db205c036867c969b0b1482082c69683022c7948f1320cd2cd60a6814b12a925e67cf8e57029a052c30d8954846724cc1198978902320444824909a0be24221decaef07792c2e5b18b348e7f0dac39f491386c2244a523c0fd148d1d1e016874690a312945a041f5821a07d2400c105100114365258850826b143409a407183ba01c2558c0331561292e2df8b0a89ef13dc5254b4b8d4e38da2c0c5810c752d260328cd0968f14f462a489780ca225a5a2c1cf22e1162627d85888e37108438d4b438d4e3ba23a3c0210e8d00360e5800c9683072c5e141f5839607d200cc09500312cfe32190f6921339a44844b3d8d120d4c8bc4a2381ea288a416c0b31f850de61bd837910592cee2c888f89673080c2b491290262466a3f3c3c50fcd2cde5c28ed91c912cd62bf87f10da239f4330899a861f0acc187492f8d3a187c16c892f0d36476a599c4bb114d2cc629790a4965b38e46a24a09881e3e142dd905917091a0e34d869914110e263418388965310bc29349498d561a9c4a449a58d36269245cc8b909f6433c8174a0580ba00da30cc2d90c322812541c3e915052bfe2ae8afe94a7294c15f4b1f95660b1a589c11305851836326860c960316ec58042b185622f8a417cb131f0e2c5a2c6c4f30abe154c2ac89f90b1a20ba0c0d10f030215fc6cc4b1b82a6000a58cc583152e23e2184c6d1194a0c2257fc6850afe2bfc1c24b1586ca25c2585c3dd23cd2c168b08ccf1553196c23042519d9a09424f6cd8502a10b6673582d90be213cc34a800b0b762a6c87389ec85b30b642f8c61f15510b668528e6b0d2a1a7c00585bb206e103c29790e71fc23d4c41f865f049a20f48408f0b0be21ac435e86bf0c96398c54c84eb05b23454070812108c6448c57d8343031e283c30f88ee953b162c2af8f0e93db27b41ef8a9c93db16ec84085d9225e27b2580c3e923cd2bee2c58e04950715b43248e5b236e052c5414af58ad21b6465645038a06154a56fc64b192d2ad60bc90df0bb904d609a90de955318144a045098c96142252dc5d50f01) (ReplayFast.packedGroup 6 0x29c453a819f1f5238540f981f1148e302c14b82ef183627fc699810f185108b661380a7185e04745788065022e2dd40918c21045a1b2c5cc422d8dde1de43798093183610046e5916707523094614847b0eb5042e08e8af100ca045c5ba803b011e04845fb81231842038406e8a7310c605c41f08bb9025e148428f851b184e2e6461681cb0806042c37786f30ef2024c6e58401183630941d48ce5045a017c01b4403823a2bc40908bf710c605c45dc8521025e257477e410b80ca047409180fb01ba01f47ae876507520bcc67540a7823a2bc408b8b750076048407d8403021630b42568efd014e01ec259c51f10c5029e2568c270962042c616812318420b3c08e8af100ca045c5ba808f02422fdc07d86ef014e1e140e38be8895b042c17bc51d1859042e201812318420b3c328811d15e2019408b8b750076023c0908bf701f612cc0e58f370e0e1e1468286f30dfa1cc42568efd129e2d240858bb9033e385417b81f0821704845fb81cb022e2dd4047811d15e212cc07d812318420b3c2018c2500ca3cdc37986511a0a12b477e894f02160374539805d0a422f4428c8fb3191e049c01b83b9185233d414b8cc8929f047409085ed8a42218a256caf1159a218c29085ed184d029e37886fd0dde100c612812318420b3c08e8af100ca045c5ba803b011e04845fb80fb095a1e140e48bd1026e029c2388c290a9e3ee40ca8197148e137e1aa8c1a814f029c052829b032e3ae460d44ad896212b46138c291e5a2afc26f8adb0f1d1d4e6c287648217023c57880650f0a1d4c38386fd007630847ae8c0b02162d22201c12117ee100c48ac1cb039230b4408c51f17a1100e2018c270962048c61082cf023a2bc4032811716ea00ec047812117ee03ec0708f370de620445a4807910c60f845dc816512b9204608e8af1024609ac61044579f422ee2201c12318420b3c08e8af1022e2dd401d808f02422fdc07d80dd14e60ec428e85210a3230b45e888630966072c5a48fb31eba049c64789a087c32fdc578886302e233845dc43dd8d261b3c4b542d78d2a2452140d069193504fe40889ca824b100c4a7881c80db01b4737836513a204c404c81250cfa292c632412580da39bc1b289d1026204fc04c80bd0d2a049463283dd12ae3804797835720723a1a092c06d1cde0d944e88131027e02645d8881705ae41d44aa816307ba00dc140812485af205c16b836500da27447378131027e2ec434a818713162faa092cd2d198901b6092806d027e1a542de8d84827f04fc2de901d23c631946688036827f0f7422b406d94960d942b780bd038204948f186950b7a01b409f8cb4824b192c6308bb10ade0d9434a88891e7e049448a8a4b08d2143436490ce824b049409083e080db2ec4632806c87c3049470083e109d92ec62b786950fd92a4635986b106ca02c48e48a9094631a54518450b807603f42854727875a11c4285c72721a202921fbc50b07ed14e629c8bb0989300848d04ad595aa108c20f8ad895ab30142158ad48bdb372c2038c490bda30925a2c53f1689341e0ff80f8971f25148d7898296cf00bc5c7840a930f0d8c34a86d31229253e67e8b66925324a44a782f9130d0dd63f8837f06e92f6e00e8bda9a071a2426e83250a4d319611c8237006d2c46588807a90c321840b448f3844223ca622c10501010bfe035809509521df2085c10b053e358c0f482fe97ff185448547af838606fc098917e846726040f78233138916de030805b169911d65ff841b08522b520b0ce550d0e05821e0c5b718ca0f043d787910cca11d25f3c6d90b390a8683182a08b3b1a545f3438782820e1c16342bb80b23b0c73182bb0b3921f607180e10701024e08080928fef128423687f688ff1c4c3bc84af10fa3eaa23ec47d08fd1e2e13f82c4856b0ad418345a38b461e2c6224bff97fe108c5694cfd81ee34fa67dcf2f20a533c60e18cf1038133e645d80f31a392dfe00f8b7e99ef3cfc8194c6781c637425f3c64918cd2f2e5d58ad902da2f2a48ccae712312f7e3598ed09733309c2578c2c92530bf417d892896bf2f7c72c48c991922f9c4648b5f173133ce34a86850b7e322a286cf85006e08e42864c8b90b2322c01b4b138c9608e41f785e094a72c4c529422b991e08aa678c1d3117533be34986cf108133b618b90289873132476f4bbb94aa44ea518c64315e9288e2dc8b4a941713d45054a1b87d246da505c69720e242124d0c061006d0a7614e8c38871712f44d0415594622cd2061c0210062030c0aa838a922b15bc6b843ed87ba0fb442c48dd810e21e230bc8dd122a28645058a1b028a185a4f1ca2309c914e60018539053e2eea45fc9e3117d339628d8dc299bb05dc4f84cdb862e44ca66cc6b10d7e0e9a66bc56d029a24048d9445788ae3802115c22b175d335604d8097058529561bf8a548f031a243c04cd1850619f2665c457006d18c62b190cf0c61330e25b903297170aac5c54cbf8eca2f0e01a9022880b470c16f8ada86f319141ae8285080a02ec05a8b97012e21545e18379183a114c31e4cb78cae17ca659c5c3195b195c8e1840f237d27864978c4d0c22187430286b913c227da64dc14106cd2d5e34b84f515fe2d5a2c3c6d10b0d1bae2e186ea972f17245cb430186c20c021e6c69107992d1e2358b46891b0d4424646319936))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc4610801700e2309c06a852117a2028c32c82d517d1028e01d8065011e1c8c39286f30e02357456382ed01450b5608f8c2102322bc401f885506a612840d387ef02da2ee206ac0b500e2309c61681d10a422f4200bc6db17ee047c08c811116ea02d4616871b01aa0b543958c27002e30a238dc0fb014e30ac42a80b5185a12940888b750db62fdc08c8af1023e30842ba803b0f721edc37986fd158e0be405146db82222dd40538c2b016a30b4252803f10aa03ec07081e70b2e072c36d8bd10e0630942ba87b90ec61c5c39c8faf03e62ee42f688628e0711cc2838dbe822300fc07081110db704e419781688223029c61580b5185a044c5fb8597022203ec5e888630ffe1cd437986da8bdb10f478944a1807e1a1c34480e314e60a5c14d8702816b029c61584a1184a17b405a8af122921bbc3bc8ae10e9517b605a851f094230940538c2b15e214746138ae10ef61bf402083ab0e36039407080e310c620545ba84730bd912860538c2b0942128c3a5c51d184d1c0e47f8c1a8db72bc442a8acd188a2dd408a903a894300fc0538c2b01c2147428f8c2717a21c0c2508af11e9e1c6436d44a18e06309c42a80fb023604646108bf70392004416784a08e0736f401f8af102da2ee4099895c8db7362c7458be88cd336f457842578a3a095c61344a18d9630ba22bc4a11851100e36d8be885d7115c26b403f807e02d608d82ea807f02d4613803f01ca038c06e840317ee20d4175444988921bfa2f6c0dd01ca038c41a8c2105f21f5222bc79908933414570440395e2029c12b8c2a84ef2fa48cb8c2884af147c4008bd0816b147401fc0a7185630b401f859717ee024e08f82ea80e3029c6158c2d09a201c461480e101c603940538c2b0b2e2fdc40a8b75023e30840498297053e0a6c6058c1b13fe229a049c0e101c603940538c2b0b2e2fdc40a8b7502322bc408f8c2110aa1f5437f86f304d501c60538c2b0b2e2fdc08f8c2101c2038c072881516ea046457884a510aa0ebc0388449110501c60538c2b08de21540718297053e0a6c6058c1b1c66188c22587890de60be4563403f814e30ac61684a510aa01c461383a116ea02d45fb8119023e2bc4610803b002e30a4237872b10d20bb46d0401782322bc401d811f184217b40538c2b094a215407d801709ae36843cb8f5d0dfa1f5414b829b0805005e08f8c210232023c03580a71856129442a80fb01ca038406e8a7308d611cc3ad8f1f184a306c1d98f3b0596118c31180170e961d243a686f30e0e3cc401f81cf17a201845f4813710c1005e14d82cb00d609dc73d8213002e302c4cb8fc70126073c0e88be9026e2f4205ac08f00d6029c61584a501f6072c05a877d0cd21d4a05ac5ed014e30ac25288550e062bc408d8c210596306c05a87990f2e341437e825722ce30a212bc0a7185603ec07186350eb63e5c605821f1c66095c14b835508ae02a23adc46b08e61d6c1d98c24816b21540538c2b01f629cc26b846b08de02d461447038396029c61584a510aa03ec07286690f321ee426b846b08de11cc6148c25179e3cea334c07503ce21540538c2b1a0a1bcc566886302e22ee40978ae112ba30922f7c53d1e7517b661780a70cca30aa01fcaf11eba00fc60543a1822a0bae61080a70cd630aa05acf2f0eb501c60538c2b185a12944a7807118520ee41758b75022204545788c21059e0b2c3348c2f18361e643ad86f3016a12144ff8c251eba0e82175cc2d129e01c461480a7185612942f686ff0e061bcc3ce86691842047c08d82eb15e117b6616894f00e230a41dc80dd0bda2bc408d811918422fdc16782cb185e306c3ad863508d6327c7cb8fa10ac2302c5dc91b5043e28122f6c0711852029c61584a50bde308408f85ec8bdf0ee442a82cf059619a46178c1b0f321d6c379846b158e0bb43ea45ed80e230a406a80a71856129442a80fb05d61bbc37c87b50f3a2f9222bc19b17d10bae03a885505d501c60538c2b094a215448a87990f2e1bcc3c386fd00e2308408a811f02362dd457882eb8bda2b32038c855014e30ac53982cf059630bc60d82eb16ea11bc7cb8c0b043e01c4612806104d62bc408c85ef08ae2fda038cfd11b7e14f429f819700e22fa22f7c0e501ba0ec42188037082a17bc6c2426b84d62b1a175cc1b05d621540538c2b14e604440898af117ee40ec5758a2700f2218c6058bb9055a28f248ac855014e30ac07d84d708de24524a7c0a718560b5448acb75022a0ea2334c855014e30ac07d84d708d616ac0538c2b14e619a46178f1f10c90b560538c2b185a129442a80fb011e14845e8806703a20b52395caf10076019461080a71856129442a80fb01c611bc43484d71b420a5c14d87951eba306c3958eab06aa2fa216ac78501b61e5429e84d708d611bc16a48a99842229e3348c2e90ab029c615842b0ea72bc408d83a98cd6308216ac5ab185108b60cf8ce91f5d048607080e301ba215442c88a6821719a461040a78246045c08e8c2116ea2bc408580a704d60b52053c10b014e30bc08e8af102422fdc08b8b750246308426480fb01ba29cc1168417122a0ea45dc84ad0ea610a461247538a2631dc1d8805f0bde22a428c8752895b2bc42118c26880727fc60d422d824604845fb811d021624541168433207622d21d4c6f50e6e1bc437e86ef00ca) (q (ReplayFast.packedGroup 6 0x2fa404881c7010e0434006800115e2019402091491a221bbc37a83830e6e07cc265878505920bd41868c208527000441d8af1020a0a545f48293056e1bbc3b78c7f09ca13b45618c2d096e30a4613846b22610ade0ab8c2510762bc4020800d03ea01ea149c157184a20ec5788041032e0034149429582ae309441d8af10082065c00681ab05272dd414980a50dfe1bcc0fa8acc8527000423584712176319c4cc8c2884d72e646e541f582ae309400081711dfa28dc6154157804e055c86f417f858230aa0abc02716fe055c613800d000229cc8a18d8515e2175443c84231169055e02f802714e635fc1d883f308d6055c5f481f5112a00c40938133025e2f440bf85bb205505fe0e683b1001a1e3c20a91051b3e22b461480f7093e30b46c5853f0e2a1c843c3817f089a0d1414a8efa83eb009c02f83b107e635fc2b78889004e017c6bf83b107e601b40fa8e270002450c018802700be35fc1d883f300da003413585bd0b7621e415282930f1e367c77d88bc84d729cc6c241f5804e017c6bf83b1006e25540138a730e8e08844be4157804e017c6bf83b107e61924006800114e60264098803712aa07d45fb851d00d230b457881cb02ae065c2b781ab035a2dd48f586c30076146420986af0eca2dac2768dc70b2e30aa0fac131034e1ea2013c52b004d057669c8af0804f009c615815d004e30ac2898c2502e21414006800122862bc402091490de21dcc34083d482e3000420c8427184e01a4578415d8a263094006847316ea3ca457884271195009e013852b09c904ee8b38c268173000425a84ea80fb362c5f4402788d61414006883b0a262bc4612804100fa02e46138efd004e1ddc37c8107959a01ec5ba8107056e308205cc433198501f6612883b15e2000403e8bf681270ebc2548f77159901f6082807d012628dc77e4093820a0104006807b0dde1bc43898773004e0f3c61380150a4205745e8407d8082003420b843300f6309c3788773004d00360498c2b001a2fdc00085af00fa075c104407d801a2fdc0498c2b0b5e02e45ba807d15e200ec07e8001032e05c427684e5096e12d425d846b184e30a461780a5075e1bfc682813a82e3024c6158439184a10cc61383ab082e065c0068bf70b5e02e45ba807d15e205c41358dd3184105c605c8b7500fa2bc401d80fd012630ac00086ef0de21de437e8e79014a30bc23584bb09d501f6049807c82b33e6c29d40db9a7a2fda05cc093185600345fb815901b602e40b88c8d15e105c60498c2b01b6123c0068bf702b206bc5dc81b314e605b45e8916515b9036e0b88093185613940068bf702b206bc5dc81f515e205b45e8809318562b741cc8093185600345fb8159035e2ee40fa8af1152a309c21c8c250756105c0b68bd10a3e2e640d48be901b6075401e80910256025c610903b020e225c3848e1f059221ec2f241f581263f646154171801a2fdc04985af185505660498c2b001a2fdc00081590b5e08220acc00d03ae2fda088c52902a503ee7048b770e79036e0e7851f185903566139167080e30a42bc85e481a31994617409381260ea205acaf10076017c26483b3076230a4613842123963272054cee1197d029e2908420814704bc4ae4093801a374c5fb403f8a42309a006c001001a2bc401f8bd102d634e45dc40458002321201fc03f001a2bc4022807d9bea30aa022c10d03b614846de851f184e30946168b9908362b842cb8d050f3219ac26b8c210cca11b46178625185100fe0068af1007e36f46128be91772066428f8c2d008a105c21f843718562e6408685970e0635ac5ba40458002022a01fc00d15e20004041400d83ce01d4431852100ea079c43181e1008a01d40f384b31732309c00681711772218c0978105000229cc28d90f5007e2dd404b805712aa430c4ae852b184a3bf40208dcb0f061be403e8cbf11b900fe5f48b99184e30b40e58105033600ec097809100ca00044ae8017184a372c393877b1a0a00fc61440719fae054a022c07503ce12cc5cc8c2d039605c45dc8863025e041403280010132076c888807116ea023c022819703d640d40c68eb90a7a0dcc60d80db0aea0b4c3dd8c2f0f3635cc2608c2b084230a423784d680e302640ac81ab01a20dcc7958602808b309c097803b008a30a44ae8017184a459c2388f74808b023c0ed812f00ca00044ae8017184a372c3bd8d05007f1bf43be8dbf059226646154017825e257403a85211df9003603a81e710c60784431832f07c1000600083a116e9000605a8c2d01262fdc0538c2b0b2e129442a80fb011e00fc26b87970f2a1e6c37e8737002e07d40528001008a00ec0068c0b15e2359461082ef0151005e0388bb901262fdc00b80e1032e066c201403f814e30ac239803f184901c60538c2b016a30b40498bf70b2e129442a80fb0086067c3818c25007e141c052403f802e029c61580e508d611bc79d8c28802f02d401f8689014e30ac29e801700e22fa42aa86bd0d8215840518b75033606745fb8bb90232047c61080d500ba017c7ae8c0b058e309414f84731245035601f853d002e01c45f480a316ea06745dc8133016a3f5c6d340a3816a00fc29e80711fae2fa400b819702262fdc0cc8bb902662262038c017032e0d4c01f4017814e30ac05a8c2d094a215407d811116ea1b6c5fb8119023e) (ReplayFast.packedGroup 6 0x5c5dc819f0b2e01a2067c09d0002033c26080d8819f30bc6e9810a818300347a78719013a00044008fab17ee30b4155881305b622a205ac0011049029e2648dbd0841020628e8417000230b405388250101029e20b84bd0002029c2d5853d016a28e461540b5802e2ee40068001094a14845e88a8b09aa165c266808f17ee2dd40d48e24814f105c25e800108d611ec2428c2b16ea040c252808f17a22094053408f811e005c5dc800d000204a40e88ce31f5a0b2438a88c50dfa3e845fb408195e2147420b8017177200f40068be9016a11ac23d84851856029c5ba810317a2067404080a4816b1e3c1d985ab1fae38ec1f983f10d7a01847c140a397a201f600b8bb90252067c021800d1f5e366c38a404f896a00040278af1087e13a2027c04f184e005c5dc8075020a01f437786f50ef21cdc0518197033e2dd48b18ab30a9e309477e826a814712d400084eb001a16542d081f3039630b203ec105002e2ee401e84b5001a000403d841709d1013e61381e7002e2ee40068be9025606640e3804f15e200f4082807d0e6a1ccc379872100f605f40518efc80fb079c613804f15e2041400b8bb9007a2fa40e38199096a003400081f30b2a139c20b843900f6309437786f30ef21c4c05a8d8b1b962f440f18b98809f2fa425a8017000210fc87784e7185a16a403e8b75009e06f406040b9802e2ee423584811f422dd205ac001133202d416d8c20816b005c5dc812b038e1c8c0be853d000226641748c2f05c202d461383b90866327c74885c31bd902d60e3809100d612c406740a38a7a31d203ec0171772010c04784af00d61654006812b039e06742d78bf701fe20ac6e38dab0e660a5c164872102fa05ec29e834504de1cbc1468c1a808f45a45e840458a7e3ce2020c00b000219ac3328c21051e30ba01dc4370115009e8a48d350fed005e0138111004e16540068197002e2dd402b81af03562fdc5f481c7007630940208c2b021a07cc39a86f32292011457840418076309400b8b75035e2fdc0d58be9038e06d401381970b2a00340008a7310762bc4020810503e61cd4379807b082e3bf425b84e9091e16b201dc01716ea06bc5fb81ab17d2071c0da8057032e009c000803b0916011c03e808388762bc203ec595001a29cc08281f30e6a1cdc379807d18162e0c6108d8f0b5901f66c0848b14e62a4c15682bb1842306c5cc8aec8077005c5ba81af17ee06ac5f481c70122065c0138595001a30ac08681f30e6a1ce4379879d0076309c03584a31b5617b45788421188a46a403782f318160c3c610403b800200ec56b8af08077005c5ba81af17ee06ac5f481c7004e16540068197185604340f987390f3a1cd43798075007631148d48c0b00de0c3c81d406f88d6121422b84d6807710ac6154017802e309401d8be902622572034c0fd001a2b3405186f5185a1cdc4cf4047885a3aba01dc06917ee011c578803b01fa005c6128027032e1654006882b0e6a1ccc37986fd159a029420b846b112101a60238af10076005c612805f032e009c00681a717d201a45e885af185602d4053807f08d639ca034c00d039a01a42d38c2d1b161c5439086590a7a14fc63a8c2880d304b40e6800d1a8230ac578803b01fa1bec74b80a5185211ac1d98e72808f005c2f68c24802f005c07e80ff01b62bc200bc197004e1654000801717a2011c41d8069228630ac613841709461c0a023c1970b2a00345788de3185616bc5fb87ff0e6a1bcc66f4017804e065c2ca800d0002147c616808315e2378c61585af17ee072c0f987350de6005c5664027820e01bc00684170526065c03e846b004e12045ba8157184a011c03f883b15e101fe56680fd1a4101f603780b9004f055c6128107082e009c0008c2900fa04bc0418af102ba054402b805d00fe2dd20aec157184a000403e808315e201046148107082e00340cb815d16ea2b3407e84711a41057603e851f185a30a403781070866309c254800101062bc40ab8c25001a06dc0d781ab17ee2fa42ab81050a7e2f1c30488b680fb2f4403e8c2880ff302c43c85d11ef101f60ab8c2500de041c20b800d107610cc5788c270952024c8b3807f16ea1dfc81d88790e3201f4487415780de10e4083407d835601f2051c10d001a00ec56686f10dea1bf439b80a51d2e20ac23582768103385c6c5400987fa2bc40068d050de62b3403d808116ea002481d88790fae179416e8d1a80df30ac000806f02ba0a4c00680a3184a452437a873717ee04340cb8de316ea06ac5f481c703e6165c12b8c2c81472fdc0ab80a317a1055e083842f184e10f44008af080df30ac0838417004e00340008157184a017c21e842f15e2309c0b88d6902a20844616812717a201bc7d5417198562bc40848c27001a065c0d781a716ea2fa401d8acd0dde1bc438f86fd014a3a5c2358c2912ba028c0938bd1039a11fc0be91911859055e0ab8d3d15e1055e0138153001a065c0d78294820f00340008157184a450c578817117ee041c61591490dde1de43898ae1184e14845e88d8b17d2069c10d410783ea05c45fb8157184a00048a18af1008228dc61381070dde1de46e58c811731041e006810683eb00048a181f482e305c4149c02702a505c6000914315e2055c612800d032e0a4c6158171052b378c5ba417182e2065c00080570356))) (q (q (ReplayFast.packedGroup 6 0x3eaa027c009003202445ba80151856165c0088c29001a009c5ad4009802a00646158597002230a40068009184e013c6128027086e2bc2027c009085e309a004c417009e0024612404f802230a41d78015003230ac2cb810d095611b426b87991a0a215a004c417003202445ba80151856165c08681cb001a000421e80090e6a1e6402781f2803300540e580111852005c5dc800d00de3094025801900ce105c21f843315e2309c082807b0de60bfa033c06f184a00540088c29002e2ee40338b7508e23e8437f86fd0e2e01d40238c2680cf01bc0338c2700f23f6477e40678032004461480150956072c04a8521008e2f4438c806700d2357203cc019002a072c0088c2900fe023417f40758032004461480150956072c04a806b00fe1c1a034c10516b500660658017177201bc612804b002230a4006806917a200645788521184e3bf40534019887e01a45e880150ae6004400b8bb9003204ac5f481db016a06548758e02803301a45e88075184231f460580d3019601bc612801503960044614801717720034000807918360b4c10b8c2f003235cc57387370132025c2ca8b5503e501e60348bd100ea3084164806f184a004461480171772026c03c8c2f03c21f8c6138fd916ea11c47d08e23113501e60088c29002a12ac00b8bb9001e2b9c0ed859517d206645a2407580020b2c1678c1b185e026c6b9406980de309400b8bb9002a3ebc03a8af100fa2dd47948017177204a40088c290956003420b843500d2309a03ac7190dea1c5c39a80cb0592005c5dc806f184a012c00a81cb001a000403a807b00f23bf420b84b709da165405181f680df00540e580171772003403780b917a23ebc38b87190e6a1bd404182c9019607c41c1843b15e2021403c4083802a02e45e88017177204a40418417002230a425581cb012a00346718fb3020a30844138af08173020c21d803f15e102d604c8001059203e425d8c2f05a6137a01fc423007d028e1c1808585e2379c6104083816a2fa404c808503b6020c0088c29002a005c5dc800d0002019401e810500f61bbc3bc810f059203e425b813a810b005c5dc800d17a20214578803d020a01ec35086ee810b10e4000805501462dd4245808509c902d600a80111852005c5dc853f0ffa020a037c0171772065c0cf8ab316e9013e0cb806f1c490056616851d009e005405c8091016a108205ccc2d009e000425c8da8816b3ca45ba4015802a30b2048c0171772067c040407f81fe04145ad8b74802b147461380111852005c00a8bb8809f147461380111852005c5dc8417002b147c8b380db17a10046008809105ed00460088b7501822fdc00b8bb9033e020400a8c2500960034027846b1bea2bc477e807e812303045fb81cb00222dd400b8bb9033e020425a80ff001a00042198521008e2f4438a822d0dfa165405c84e6802302d42408c2b01822fdc0488c2d0022309c023871d0ec62142048c74b0023005c5dc80c117ee00445f481c70122035c06780b5090230ac2358015184a027400081070592079407c41078832128c1d5806b021a012c3c2877d0ee234141e886010af5004606b80cf016a12046158015184a106425180c117ee043404e800d0002077c07c82c90a3e2f440e4801081af02d42408c2b002a309420c84a301822fdc086846b185a165c17540cf816a12046158015184a106425180c117ee043423580171772003425f8451185a035c0e5859703e6135c0cb81990f2a2fa423f903517a102d60678c2b01822fdc00a8c25002e2ee405a851d0a3e309c5e884a30832372c06dcc931f5d02d60608bf7019e30ac0868015184a003461681cb0b2e035c0f981971c122bc48a480b50ddd035e05a8730819f03045fb804f08664742060c00101822dd406784b5090216bc27540cf819e30aa06ac53d08d1034661582e901a102d600a8c250ef21c4c57080b5184d030600a8c25002e2ee406080d5184e37d46158081020611cc57084a30832065c0ce8d0517d21e6424b824881ab030401dc0010075030604f8015184a003457880fd0182147461680470e321bd466f40c195e200546128017177200346138efd16221bbc3bc87131b96035c5cc8fad102101a67d5871d0f06372a00ac069002a2dd2053cd5300f502066158103002e2ee4021800d014e2bc40408c2908de3a5c03f86ff08421c5c05ac51d008e30b2040c0150101029e6de8081985630940068de315e2029c0408c26814f11246df40818206005c5dc8043001a10dc28e8521185a2f4402381290e2a1bf43888dbf014a0524612846b0a0a01546d74047802e2ee40068521008d01a604e8001090a3b24712805b00d210bc3c7851d0b5641443238631050e1622034c48500b60ecc0068e7300d247440bf4069984e016c24280011c4a3b241d980171772003420b843d087214ac5788c2b07f200f408484a31f0a01ec00286ef024e1de406080d517a2147c8674015813a00340008081082e10bc21e8439184e2bc46158acd09461bbc3bc8401080e00542f280c109822f4428f8c2d00d203645fb4081802e2ee400680a7010214742908c2d17a207447d687190dea2b3433440a7814e30ac25a847b009e359c5fb40a7814e02d457840a78206029c61384a3002e2ee4021800d00f61bbc3bc8401002a03045e8851f185a01a40678bf680d3) (ReplayFast.packedGroup 6 0x41dc32f852f0032009c091811f060e0dac28d895d067e2ecc55b8b0d11da239c8eb88e9088e2f12013c4ff12ba0cfc0138b0d054a2eca013cbb5177a09945554019a03203e447c837b03ae211c0618c730c2d005e4c68f34802b004400480150a6631340088009103a0b94193836d108e2c241348c16802b0c1c16d836d0726095443c40118a661f74626800b1fde00247c281411eae3fe432583c507ce0f8c41e85b50b7627f41288015013e005c15f8baf022a2ac400c8879004e19440088342804f21e41c98124803325dc4af896d0ca60fec3134017813e09b4154881d12ee257c85687cf0f2611dc23c844312da13446fe896e802b192c7c281411ff216ec1288c4d0b6a3fbc1628b4d04da00544b3869112ee30244fe401590f20dac1bb83388013002c0048533068614cc8af8008801b37fc66c40098012003421e85dd21021704883400d9ad600243ee8c4d1fde14cc5c2800d0e1e3d5c00a8c31128900561838d4311f100364fe80e301ca047408d8663186200344af843120a226ca008cb3b0cdd0026004888d170a014c34a8c8501ba038c07289550a1210f455d85d90cc61ac436690f90475002621e8008801b00642f38a3a801322340048cdb157600cc5c280530a6635ac64280e5023a389c325849508c635ac49789fd003226cc4af8245140500266b28d6b157614cc1a1833f006231ac1c682271c4d0006006801500122fdc00084331856002c3328c2f098a0362006c017185a0044612801915e200540048bf7001a000402387190dea452461584b71a6d005e28e801480230064578801500122fdc0088c29002e2ee40008027185612dc01d8bd1007a2dd407e851d152a30b423584ab03a2011c047871517d21c84022403d89163aba01dc01518ee0064578803f002a12dc005801900122fdc00880011ae620dc40f85f91df640ec2e1895a804f00540048bf7004e2f440ea8040804f003400c8af10856005c5dc803d021201ec3778713099200540048bf700023eb46c581d117d230b426180d11189006601d8015802a37d46138af10846005c5dc803d0032065c0088c29184e0ebc0048bf7001a024c0668b750e2206a40a38be8802b005400c800917ee065c0408b75036206cc0d4841708421b9464a4015803200245fb819701022dd46158015008604240134043802230a461391670f061be400c800917ee065c0408b75002a005c5dc800d21c6009e6638af080330054613800917ee00446148017177200340138c2b003232245788421007a04240534019804e30ac0048bf7002a075461380111852000453985950032010c5ba810308de107c2d840439c1203ec24888c68033009c61580111852309c2548af108420062013c00917ee16bc0048bf7002a07540008208803300245fb80111852005c5dc800d007a0424013807b184a1be43ce84d708d611bc52c8b74802b006400a801717722f4409480111852309c1d784a900d600245fb8095009e459c02587150f0e1bf4574844b0a7a188c0248c2d0a7e2fa4032819703522dd402180a5020202ac36e8c21052e084c1389093183501960048bf703a6105c0c7801f192901263658c27002230a41d784a917a20054027840900961c543c3844b0b722ba48b384170032005c5dc812900d602540008a7114ea30bc77d85eb0cfe302c02486dd043201942a08be880cb01ac0088c29012a005c5dc8129075e012436e821309521e1c225862306aa442a025c0111852309c5e88015009e459c20b83af0952006400b8bb9025201ac0048bf7012a00340008a731f5a057c7d58d8b038a0c7c6168be90cfe302c024804b08961e2436f8213042e306c2a48e77106e0b841aa8e7507320e441cd858f03222e4c15782788097000404c8813002229cc311804a809f005c5dc8129002230a41d784a9001a0004539877b0efe1e1c38c844b1f56362c3118c2d17d20264409804b9df615241aa8c0c80332f4461380111852005c5dc800d15e200f4256806522cd005600b8bb917a200446148c270952003400a8c2b003230942388b75009e2bc477e804b1b9601963bf87830e321be40648fac809f00246d68bf680332f4400a8c2b08d600245fb84391be100562358011185200245fb800108de11b45ba8c2500b629647648a57032e2fa400a810919062bc200ac1cd002e2ee40948c2700122fdc0088c29002a1c5438b872105fe05f4164853f185a076440a84c7185e0b3c1698c210552306a00ac1cd002e2ee40068fac801300640488b75001200540328b5a802b005400c8c2b0b2e04340088c290956072c04a801717720034033877d0e0e36ac3a4819703322fa40378019009e3094615810d002230a400a84ab0396025400b8bb9001a0ec40348f6717a101a6000801901222dd40278c2500b602fc14b8097026e380c01b834506aa084c13a8c1a80cf019c5e880690a4201be004801901222dd4613806f1e521082037c01118520ebc682801910ae30aa034c01901222dd40278c2500b6025c00a8c2b0b2e04340e585730022005c5dc800d00021cd40f981f7032e066417a80bf0f462fa461082a9056604dc81a8503045e154a033c2c9003200546158597021a072c006800100ce308403487170e6a1d0a034c0171f5e2ee2033c017177204a400a80191856165c08681cb001a0bd40fb87350e2e)) (q (ReplayFast.packedGroup 6 0x36e47e898511f503665e48ad302da2e9206bca4b1785034e0c1884d0bfe1914363863a81a30d9412540cf9272051447740cd8ad22c52065c3b507ed0326323878a8187171c4f240c18136318a05fc6470b0102e62de83f4816b1b4c18040ab8dc219ca053c561030902967298016814716ec34a864b1f0a01ac4a1840b06262d9a04cd03d1285025662d916081271d643d6803c812302444fa893d0c4214cc4e7404586d60112048c61f1279023e2de864300460fbc80d8b050ab63aac55780f708c1020e84786bd122501f634b8a8d00e347a4112404d973e170c12f86290dd6470c2c583bf08c21adc414402582b2082a00cca4b0a19004667e8dd4801f14a42bf86d1001e097c497804d003201c4298800f070a19842bf86d104be1fc40128b6309f645e40ee80f910ba004489d8815161a01f404185a306ce090c018801f0b3a090429c8982810700942988b63001e0e142bf86d10fe21984026917903ba217489d80f9023215742a98019167a01c41bb834f067a16745318483188501f600c85310da20134586802500e2157403e83770f420cf4531407d809a15742bf84fb0da2003c12f83850cc22d8c8bc81dd10ba1fc489d88150c9a006401280f90022404414082c2809b37f400787f10afe1b4412f880d00322d9401281dd1b320d3c4978e7716ae2bfc59e80710a622d645868d9d14c50066038800f070a19842bf86d104be1fc40128b630aba433c58580191ed20134344855322f215340c0885d065e41447c7404d80e2003c5b187f100323da458580250afe37f403e8a550902013203ecdfd001e2c2c03883850cc215fc368825f0fe22d8c4068cfb03ba1aec42940719bfa003c03886950afe1b4412f8b6300fa2c2c0418a5519f641441968ff08107023c03ec00f00e216ec59e89f902a501c62ae857f236a003c1c2807112ba020c0488b3d029e054c028869709ea01f4621409180e2023e0128308810701c42ae857f236a0094560855702a6061c0c0407d801e0e14330857f0da2097c0128b6322f207746cc885d1c9a023a038c00f070a19845b1837f06ee01c442e807d0afe1b44007825f200a414c6fe407d8afe1b44007825f070a19841bf8b6306ee01c442e87f1101a3c941ba8117002215748da869709ea193c0548b9280e315fc007913b161637040384011823e048c89d400f812201f489d837f16c6004426d8bbb15fe15fc36883770106003c2ae89b50afa214c35d8ce4812315fc2ae852f04c502363298992810712ec1c2400f8afe01f489d855d236a020c048815b001e054c29a8af91fad003e041800f09ea054a007c0910c5e020c59e800f0d261a2a007c55d070a02442bf85530c5a020c03e913b02b619dc5b1837b001e1da432e84db06ee009431791b5011a053c1828016812301f4596913a811f0b44829408380fa44ec2ae857f16c600441c284fb0aa645e42a681ad09b6321c31690910daa1a54003407d96c601f41bb8083003214bc63d408586860cd2041c385098237f203ec07d0106009404280e301ca044c43e85311a8a00943318769002d02160eb802516c615fc6a280d905d213041c09003040d020e0128b6319fa207a03ecdfd1a8a1a545b184c100fa07ec3318b3d0b7a219203ec4c116c6038c4b4402596c602144428025227602141b5857f0da2157404180e1152e023c12f807d1019023e012855d06d6020c89d84e31369020e042873e804b44ec042857f06da1cfc09180250106396419f40839bfa2d8c1b78363010a1b442bf837110a644ec39f84e3152e2bfc1b6836b011a31744fc862d0105023689d857f0aba40141318ca720a502162bf836d06d603dc07a8085166644ea042c0f50afe0dac2ae820312b2200a041d1e908c502061b0824a80930f8c6084047808e2354308804911b5011e04088db0a66011a040cc11189a175c2ea861d125e181416c88cb195a235a03fc2df199a0afa03ecb61073d01ee0b58ab880f3248448e8447123501d652688ec80df01748d3406ba226176a034c8bf11a9019e10281fd06de1fc407c4065961a2c6a022c6d30d2a195c1b7804504bd013e34a8ade8097015c09881ab029d012629986131195011e4658621116101163218c230a461e32021ca0b1cad010637387d90f821f9201fc6850baa145201ec4f10fcd00ee016809b003a027412086470c7d00ce7858f83140201846d740278066009c4b04033948a187c4b040278c4214cc5144017802e0b6419d83070c2224a453e861105b2432a00bc017132224b200bc307108e08f45c78a6f208a3a8c00b4019802207ea00bc9530c2a287a00ac37d1b3100461748384801314cc16c89450032004434a80090446088487a40098016005466d8b850022002411c8cf30a11002600a8009002e40ea00cc015001240ec0058cdb1d0a142400bc36d060d00560058695002e16ec008821d166e002487390371c92103c299883d0a122aec785852f088200546648d150a561ac435e86bf0976398c829837720322a645b68afb156e448c45981930dce283c3b388a3114a3edc45540178fb6004200ac33121e900462998011189a2512008c00b0d2a00547249081069a16ec5c282e707b2005c27d8015170a3e0c1a686950b7614cc3ee8c4d00163924173908107b2005c344840b049a13fc7f780110d7e1af462f8009212a) (ReplayFast.packedGroup 6 0x144c7c040ab808e0d044ce8c4f142e28840f788d280f300942b6852b18d21512017c0250ada14a429581410d2e00bc075885f110e42646f588931142426c8198c690fda41cc62c889d11160f245a340258a5214ac0a080ab0da61834272800509e6050405586d30c1a14ac058825b133a009400f910f0a520cfc4718bed189e02a403c40b186d602aa012c005067e050405586d30c1a14a4295800509e61a5c1b58c0d04b6182c4ce84e5004a075c6a482091b6a044c05890610c961ae44d88515233a0ef426e402591c613941d391df17da313c04b8025170102c60a081d71a92294a055c005068214ac294820b025229ac53489d720620242054ccdd1375025e27288e317f9015669582c6806b00d401f402d805a478c02a403f8c8e172c1418062800b14ac4dc8141007e001428786a312e100167ab80051e2a1754004803f0b7e13cc71e864b0a5a05041a180a9012e01cc0558c6507263352055c369015633b2054c5d50c961a5c2b68b351f76335204bc03f0a5a0d0c2888c68807f14ac0028f150b7e17042798e3d02821a5c4358165007e15942b580971626322a04bc64b003a03740758bdb16ba2a8427385d510fd00fe34b800509e638f443581651e2a192c0a080970a2a00fc5ae861a812f050434b800509e638f478a85c10b7e192c58980971916013c44040978d2e00142798e3d10d6059478a85c10b7e192c0a08b1319162f74096407595f601d462740058d0e00148c1805f8a5a00ee2958544804b066c03c4005862e0c5402f8005012e00dc30d83d7137100162948315062e017c437802506261a1c002814109e614ac29685130a1e070c2c687bd007602a472d84f71dc22162054c315062e017c43783130d0e00940a085130a1e070c2c686970a5614b400284f30f7a00ec05486c3078a02c430d86d3110102c62728313208a0b6405840a9862a223a01dc8b3078a2d34326864b020a2784822803a80bf0f140128317062a0c4c3438005028213cc80d85290152017c03083e500b616dc35e852d020a070c82287f513c216343de80b191ca00ee47188c91236247c03c8d00804b0c541898005007614a4012806100b6442c0eb82bd073222ea012c03b0a5200940a6836d04150096296852b0a520db401240a9828213cc32680bb074601745a6403b8a520db4810803b06da002c79f800509e61a5c0548317062a1a1c36686631b861042054c0a90c960c54189800515e60db40058f3f03b2205441a884e81530db401d8df90415015635e823f16b900ee29486b10282015442c8cd5074a00ea02ac6970d661ac464c86b1062600140a0820b015206bc0eb805481531acc10586b1062600140a084f309ee0eec0ac81d714ae015610788bb01c6046a01dd0a101cd001634b8647026e1a1c18a8317000a00ec02a80a9013a21bc01b85290772116c0a7852b0ada14b405887e11a4632641a1856d09ba28d435c40b1826e1a1c323814909e602a401d8315062e027401b83b908be055c002814f028215b40df82ad0c7602c40b381370d0e191c0a484f3015200ec18a8317013a00dc1dc845f02ae00140a781410ada06fc156863b1bf21b1429340a9800a144c01d8137062a0c5c32386870c7e026c01b83c30a52001402a814109e61a5c0a7856d0a5a139464c81470d7202a404383430f85051e34386470bb102a618b86970151015632380550c7e026c01b82d107b6380202ac09d199500ee002864700be017402b8529007614ac2b585e9093a114c1c3403b8a5a14ac09b800500be017432386871e4e05345d489e100a2008c4eb803b0b56051a01dc647076e25ca002c137062e0c5418986870c8e00ec064805502b616340399071000a14744f98eb91fad056e02a8647026e1a1c279803b074616ac31c84c50626008c29586410829015609b803b0d0e406c27983a30a52015403080530a561ae427282b080ab191c09b86870076008c27983a302b614b418980c90a52278402a80ad1c12016c29589d7028e18e4879832309b9051e8b9872f1a05018e554863a80ab00ec3238141058e0154287852b1046018a02ac4f300760e8c09b831301922784296852902821a5c295851513ae01540ae820b028d057632382c7073a13944174147807613cc28a80550a520e8c09b831301922784296815b0a56275c34380230c8e0504094815d0c72051c56a415da2e61cbc7c7832517f5056e09b8313007603242af8af72299032600e8647028237e405b8c7920e22a44064858882b3436485c909682af0c5c18982352172331201dc03b029314ac53389b8828f2b9c58f40879e52315c043403b826e1a1c0a391e30075051e09b86870c8e051c2ec814882a32adc0234149862a08fa0a3c137062a0c5c30d823e82772e240978f14826f3c545c4852b0a5a04be2de8006825b00dc850814e82570244023890903d6240a042ce3d0063059418b8031010904a651988ea824f1a541f68a5a824b162c50a914c823b443c658818c82372bcc16140098a660db400441198d661ad4385400986860022088ccab11f1043e0d98bde821b260403481eb1f91042e0a981791082389a084c1392055041e7f98178820b122427241038d1e24fa080c1d70b0d03fe47a860111ed03ee0eb8c6c81b7036c07d40fd81fa09741338bf481fb2fc41308bee81f7229446081ed1185)))) (q (q (q (ReplayFast.packedGroup 6 0x134626869f05b21b4c022836100920cfc1d34049809a011411b83610c9633541b8836f06d631a436983950092043c0ff80b520c22e2c60f910a8093013402283610c960b6403f8c6900e630444978adb0baa2a9409080490ae101164978125009a16f40228120824b01cc1b5804d189a303c6648b05125d04864668aa4823706fc79081c2809b0b64497836b0da646b432b85c323a60132089ccb70c8104463f884e111f101ce2c586d3125e01cc12f91ac80e71a543698073130e325c321811a80e731340398695001e1a7c29d836d06d6162c27d811315fa1af4088411386d61b4c2dd8aef02261b4c1b891d906d63c7c7678e270239044e369836f09f6162c8ec836b06da1a54325803f141204442de8f1f0cc6103409241118d2a176434588f3165101ce626836b0da6044c03985d713820442089c5131576044c4c3811b86da22e2089d0710abe31a48d3411187c60fa412d407b808e01ec49a4105820a0444299894b0c42284a088c2d9143104262988026820b276c50c861f129501ee0178ad50856107c03d8aac81d301ac69340e78a4a44e42ef40e184723132064c649224102fe80c8ea281771a54638409589a23b7c3fc8fef0ca21d3c118809481730bec15040ad815a02c64f8861f127502b629989cc815707b486440a785360a7c60a40978a42312a047c521180900b61c783710da602043238303005a23e460e8b950c79021e84a85051cbe399c0438ed70f221f22043c6d1212a397c733906b0cf61f2c527858320b901f64ef89110142260a03cc395041501d60a98697233901c634786ac80c71aac6d84055801e42ca029c145008d012e34f8016803b007433c403f8ac21fb2017ca11179500ae295800502821a5c294802f0c8e01d4038802b0ada3174029803f2222012c67880c9017a0aa405c91c3153a018a025c03f028200ac294856d005e191c62e90990d2e001403a807109e605340a5804b025a1d9414189f2807f050401585290ada00bc3238c5d21321a5c002807500e213cc66b917500aa052c096876519a200fa02ac56d0a52429a029c141005614a42b6802f0c8e317484c8697000a01d403884f300a6015466b9175006a00dc0a590a680ab00bc323802b18ba1a5c002807500e214a40a084f300aa01e48d94055829a052c0258055025901e60298141005614a42b6802f0c8e317484c8697000a01d4038852b019202e44d88f15027a0c7463282831b19014e015869709e6205c0368e431b6d00ae34b8005005e01d40388647028201e401580e900fa195c5c48e0f0f3e00dc09e813322ea20fc2d58f9d005e01f45c48079000a14ac296869700ea01c40298141005603a42e186570f3e00dc084813d22ea20fc3238e0f026616ac28e81210a52082c1a08485058e19fc0a8407d80ea28fc0a0802f005603a403c80050d2e014c038852d0a5214ac1a0820b025e3c548ce807d006e04e4044815080fb1a5c002802f00ea01c40a084f3007e023c7ce402b800a01d4017869700a614b4323852b028213cc03e8087147e023c1a0850f0d8604bc78a831d005600bc32385290a563c5488b8bc102723e3c2c985910d8a06ec587863b17b20a9c7f7408f991e172c05f408780f2014c34b8005005e01d4038852d0c8e14a429581410cae470c30785c30f3e0a9c01b81091b0a0d04105808e80fb01e40028075005e1a5c02980710a5a191c294852b028201f478a80970cae470c307879f054e0aa401b8087021204f46c2834104162adc50789e1115d025e002852b0a5200bc29680750d2e01c4029807d1e2a01e4323814109e628fc1a0820b233a3e741158063063a0a9c09c808f810e054203ec5bd0b86001a03cc52b0a5a00bc00280750042007c18e813a80a71a5c002802f00ea14b4323852b02821b4c64c89bf236200b408880e1060601e4056808f058e1ae40308053067e0e9c2d287c280f31a5c002802f00ea01c4655852b0c8e050436991b1137e11841db8415193200b408883030a5201e427282c3160a382435c89b1056101e601781410d2e191c64c802d02221b4c4df91b1006a32ac03a852b000a13cc2308037076e105403c84f30d2e1b2c61f813900f901e6323830301c6394c35c89b1047e2e4c0438117056100b600e802c80eb0dac0178285072e191c294852b000a0504279869700ea15ac4df884906f22e5c647906f1486330443986c900f228aa03ac02f00ea14ac29683971ffe001a03ac02f072e14b4295800500ea025c1a986ed000d025e002802f0a560e5c03a80790c8e39540b085ab091a28aa03cd0351caa0c6c1bd816880eb2edc54e402f8a5a0096497800509e61a5c012802f117232947218455191e029a017c0250ada065c294852b000a05042798079068200bc79f8cf7012e238c4ce8075189e289405591b3188e19d432a87e1075a2fb45c089b3162e1374285851d18a102ae289856d135e320c13d40978c9a02f477a8f8107b611a2017c02f004a14a4295809709ca02ec03680aa812f00940028079068215b4294852b09e602c4471899d012e01d46278a1703de29445248447148102ee294852b09e61a5c39484e51cde2764781881702961d9466283db06ae30da055c0250ada14a429580ab09ca048c32680bd1cde144c4f140ab804a01e4294852b000a13cc05888e3068202ac5fe40b19cde) (ReplayFast.packedGroup 6 0x25d205fc01b052e32da021c2f90319006e14b819b0d561a740778653037602fc1b681990622445468587f3208a40644c385bb0086006a05fc19b0d5602440ce80bf033a0bec14b81b503361aac12181d3015603140c740ef852e06d434e819b0d5603bc0ce8b4303b206fc80c864903ad03be35580910da62d0c0df81d920321fcc3fd8a231a161efc3e281bb01de40dc2b98cbd002507665a181bf0a56004c58090aa83af0bec5a585b505410756268819e83a70c1c53b41d18c120632062c52b00262a0c7ed402d99ce063c03e819d03da0314016830b16dd073e03e8a5e827b110c78281ba814f04f40538b7905322dea053c0a70539073623a8012839703b418e41c98332066c4108192838f162c02c413d982a2dc414d8c18824b193409e407182820492000c00100e1006e000801a838b000460941bf800227ea022c001008901f6000807c810f0004043408d80020232094c001025101960008064837b00044fa41bb800227f20dbc00121fd06d60009108836700048ea41b18002238a0d7c001161906b600090bc8357000443a41a9800221c20d3c0011439067e00089de833b00044e3419b800226ea0ccc0011351065e00089e8832b00044c741938002260a0c7c001122106360008944830b00044a9418382ba118a0c0c4f500b105fe17c82fd13110006852852b000105f68f9805882f715ac83c415982b201620bcc55300b105c67eb805882371fc41be837f001e15a41ba81fb10ba046a0b6c14d236502a61e3801280e323944c191091222277c4bf889e803724444dd898321f6161434e8059052202a41a5862b0ec2111c03886ad13be27ec80c8a6513d6006a0b4c569009e14bc40441678706005a08dc0b30656046a0b2c5732115033e06788b082c3003c02c4033806642120afc033171901fe019807e809300cc024415d8066328201fc033007d042e019810a810300cc040415b806611f20acc033192d055e0198c0c82a300cc7974149806642420a3c033153d05160198af4827f00cc4e1413d8066279a09dc0330fd904e6019896a826f00cc227412f806625f2096c033131904960198d74824300cc4a1411f8066210208cc0331b89044e01990e6821f00cc6f740f780663612079c033153503c60198c6e81db00cc64740e980661b0a070c0330d15034e01986850f0101be015806e81a3158402c40b5802618840098607128102c68558012815b184c009409987be0fbc42c405980b2427a039c6070025016629980b080ab133c009404d8796004a025c5330083188400940038176000a01ec5e312e900ce34a86931cd900b608f820c80271ae402089d3002600b42dd8693195200cc1938b8c80670c8c654402d8026276c01e80130d721b3c0168f0b140230d446886a51b7a17d4019403d8082274a019c0130d7214b449a802d0d2600cc78585bb130e27b409f803c8083182449a403d87261f4a016c04b0d7e1af435880130d7225c4324802d0ca2194c61a89d2805b01644de897b05f6188c020803d054a00b404889050cda07b43ef4041809a1ae400986490c86016412189bd135a25ec34e89c904e60bec0208055001e02b4183835a80b30164025c04b0d39016602c83450c461af400986b918d2090c3248935139225ec13982f90a62010600980f109ca024462a8a7b008101661b589ac809b192c35c404b8c861ae201ec531002500b685a8090802724d430f89d6800324bc598802d0026000401e8611127e242c4e2869913ed000616c869f005a00f4025833b04a600044ca86ab007a2694718404b80960a2c8b0865b199e41f401e83bf0b7a0482025c5bd0c86478c34a804b199e01ac04c404b850a190c2de80e91fdd00f616c892f007a190c202403d85b200b400986111662242c4d1901f138900d62b780b310ce06fa00ac3191219004e0098015125e00b434f80170c86478c2de869506be2aec7f7806b145a2cfc7138d2716e60d645ac865b01a63cea00ac92f1ffe0e5c8d64013806a0d9416c892f0c8e005401e8611005a004c025804d238646b2026c647219e158c31a827f050627741c081dd03ae1c32025c92f0c8e435c342863f04da013201ec58b002900d60398013802a24bc2de8643006a004c22c8aaf1fdd004e00a82d9125e16f43218035189a2abc22e802d0d2a004c1df8c8e8027389c3e6823b063a0164345854b0aa204640094035925e038462682370b1618c200ac03d05b224bc025806d006a00541278adb0be100f602582d90c2224bc3468a0d0fe61fec71887ab0f4e1a6c3418619140e00f4320404b925e044c2f84015925e197400a82e122c10056016892f0cba005402580f70c8e1e7c13f8f0911be3e04812867c802b24bc32e80f701e6038c598802d154e13b42b780150d6a02d405e9021023502d620b80ad0ade24bc59885f3016a45847298c4d043e2b0c3e68e2701d902d616c86110d0626aa00ac0e3166203dc2768417015a0b644978aa70c8a132432e80f3005a1844346801519660b842b991610c7a1a0c22184ef17c2009a03fc85d13363c4426082791de901ce016804a800f329c2978006809b268c40589b6809315a4068404593061a7440c85b916960dac87d402d809a01144f08237005a0db47468adb125d00b6552852f009a011434a8049060601cc382802d125d01ce626804c8093)) (q (ReplayFast.packedGroup 6 0x6c434e86a7033a02440da81ef027e29ec4f740a18012017a04dc1df1d29016674a8059032902560d884e5170101fe36986cd0cbe23e2021c043032500de2e781668037173c0c983450356006c01b819d12ea1fc458c403783260d1400d868f006d01960c9834500361b442b386ab0356192404d8573012a4064366865105d201940a2807f033a30e4080409b83260d1400d852903260d1400d80a103761924368859d02c21aac0d590190182026c22183b70d3a06d412180a506ce046c35681990ec23e4a052c5bb0c9205842b38345035604444c3800d0202063c05d819102ee2e42050c193068a006c04a81610182406404d8443092601ca04dc0df02c102560c983450a52006a00bd0190d5a1db404a4015802a005a04ac7e9031901ae038802b2031019e0ea809080b33e9c0d3403d97e62b8c0b78bcc802f003c1b58016802b190c00a403583f2341a00ac05906d6003c1af8149054a00f413680350886005435480bf03764064033863312ea01ac05c819280cf019c0dd406b8c12061201ec0350886003c05f81bb06be05241528ccf007900d601a800f002a030435480bf06be052480c82a50ff61ec41b5854702e60d64343863b0d8e03c40c98091033a067c04a8974806b003c1af8149054a0dac01a85c900d633242ed406b801e005a033ce53007900d61af8149002a003c06086a920321fec3d8854702e6037c2b9803506d60a94145809b017e019c35986cd0c6625d4035812080cf03a436380a4806b02fc007835f02920a94145827d01363fa431b86cd06f60d4435980e102a200d442280670142032438586e51202156c619403588a603e401a80b3026a0702064cc9101ee421a060c4f1032d02fe007836b002e003c1af8149054a470c13e837710362b6a00ac377001e0d7c0a482a518ba005405f91c30b860edc32b803b23ca02841dc80c1223a211200ac35f214215b407781810316005466b812510e502fe0dd852b00e5016607780bd00b102be26081d8814303d407280eb0715013e0b48071031e013c80c400d8a52003429881ae801b050c894853106da0d8c10185690db20cfc006405580aa067a043c4bf03b100361d380e9022a0ae4006404f82c214dc2b2813b009d020655e81f11095019e25a884480cb00b40ce806500ce13640d58b1880cf00b40ce80710102067a032c02d033a1b64038808700ca159c2d9839117ce06fc0d5860100ce06ea032c52900fa067c0cb80650a5e02a2032c065035e054c77f873b1749021e038802d033a079c36c81ab0102067c2b385b309b22c62040c36d0332064c0c780a101020dac0cd408182c2063c0bb8b870ebe1cb40d28529035d00b60388193005a00de83f8160805b02440c7802d00e207b4040819b010e00dc0558192806f0e0c0c981ab0d521a9c068869d027a0624322811d030e05e417d86850192378431c82e30516307412c8037015e1262043c18f012207b40388193033e068c396876b017d00b6048838300e2064c0b980870d521a9c34e82fb027a067c03e84d1005a2a047f58a5c827b03440c481d0810f01c40c9818f012207b43738767017d02060c7807103263b6c3b3809103da3e9a038c18f001e066c038819d0d560ccc023407180c6067c007819b0d561b4c038816101221b8c3fc8edb0d5a1f1c3ab87cb0dd21f043b080870302028c040869d0b320db40bc813d0cde05e432f8182810f067c0b0809109a20e0c007819b0d56063c0d48197038e19bc1b68651033219b41888b87068e0b2c0b98175010e1a74062865f02ba06fc1e685d3108618542228cd282bb192c8e2817c810f0db40cc86d304be06ec00781b3033501c6031819f001e066c0c7817700e2013c35e8565032e021c34e836d02ba06ec1b68199001e066c5c3875d0eae06ce190818c82bb1fc41db815d1089021e007819b1f221ecc3b0836d170e0662027c00f033605dc3698081009e1a740df802b033e065c0d984f1078101c6007819b031e05dc3698063033e1aac3f987ab0056076c0cb80811945018e007819b031e01c409d80d102ee0db4031819880e3003c0cd8071031e3b6c3b38091033a07b404340598126071c02c40718c9a159c038401387fe004a0fbc41f002507d620e801283e710ac00941f18846004a03bc07700250796212801283c7106c00941e18852004a0efc4d30025076e29e857083b314f423241d78a7a119a0c8c53d0321074e29e8cc480b3155402c41d18aae01620c5c55900b1062622c8058830f062402c412588be016208ec18b00b103be0c380588193140402c40bd8ac60162051c55f00b1024e27d805880db077408e403f8ad60322012c53107b9003e1ae80ef0b0a003c0928091004a00fc015819d032e01b40c781ed174e1d9c043ccff031901b6652802580b207440cb84f101de161401281af10b5009602c81d1032e0d740078125012203bc2b7813b033a00941008e00804b016434e806d037e024c3e080bd0ade193422180251c8a011a012c4c9093a0f147de87a50cca2f8a007c0ef014606fc0078025033e1a7402c8447032e06cc043400f86d606740078091014641140cf80ef0b0a203c652818e801f067c077869d001e016422380a31d4a06fa051c18d0356028a0e8c02501df0e5c062c1d10375028e30480a3037502fe68f818c803702fc058801b0512) (ReplayFast.packedGroup 6 0x14c400480030a66054c08281e9004e082c0ef8a6103422eac4ea80ab02e613944928ced003100c60238009020a07a418f80110416054c19c80cf174500be0018109001204140f6868f1972000c36786a90d4e1a7430a81c704be18044b2402d8c2a3c5a00bcca90005001600b81f70009005e5938b230a7e2b12008c5310005002600185310a6602440ef80031ee20024290851b0a6602d41c48e3d0059002600180310a66002402080328013000c29880910012079c01885330b361f043ac87c50082000c29880010a661b5c58189391f7a00b40ac80bd162a190c1528ef3126100260018031008e14cc0008035002e00bc00480b50b7603dc55a400980063dc40188047006a005c01780371d1a14c40488533000223840838011001214741f58032802f000c1b185330a621b5c01c84e50272005c657815b026201b201cc0031ee214cc298803900763a341728229122e17da01dc003007214cc29880b516fa13b201cc0030a6614c451b403780023fea01ac00306c614cc6b58f13168202240dc81dd017a007c1b581d28067000c000893906c61b5c02680a9127e0b5c49b4031800614c401880790006011c2988091006200040a98533006600bc01b803503d600e402080ce80732a8c0f080d8806f000c299853109ca122424381468067000c19b85310122011c29988230a4a37d4044808b0042038c127803303d600d602088ee806700040a980fd019e2eaa018cb51000500b60568041127d00ae299800280530184019401d9232000a00dc6a90082040c00d810d0136260200dc877015a23d2009c03d03c2078c5724011801a0024007c1e103c62c92006c1f303ca07dc58e400996422f5c600816f008d00160028ac8800f012c001c001000e000c0048065003606fa003c007000604ec80c856f00c5000e00880012032067c001800f0d5605940009019001e1aac3f98d0b00e206ac006836d03320c441a480c5068e05cc03f826d01050046000901900061654006800f0d56019c3fc86e9002219bc32880430cd900460cf8001001e1aac001901902c900360008007801e1aac0094003801a001c00680030d3a02440b08011037e3c640e24011833e1b4406681610d3a111c00e81bb0fe207640389019035a456c53f805500222a2200ec161088e003c35586531e0a1f2c3fc818f0ce22d4a006c003001a06f40ce81610d3a067c223800f068a06d40c986d10d56090c7518a79015e021c366400d80060244007869d02c2064c139819f001a063c0bb8bd4801b1a74007827302c20d142b4820306e2063417c800d0fa21d44151809f003900360b0869d033e111c0078273068a1bdc0dd87f10486076461e83931875000e04886d1000601240354007809e0242001c0290122001c0068a3100fa00040014029801e0d14048819d006e06fc32185bd02c21b447f78abb155e150c2f740038b7a190c1668002801f003c004c009033500768cd8b3903a5003e007819a802f039407180dd06c600d44164015975a199c5d0400986d6002400a869d0d4e0004009c017033900261b58001031e064c80c819d005a160c0e380910d5202aa000c52d007614b4000833f0a5a011c29580090a52396c0d884e5002609ec58b81f1012d004e29590c70a5614b402380090a52396c0d884e5177e2a14543800117fa05ac5e991110a3e14845f6817118a2312c048819f0a7e078c68040098a5a004c295802b003a052c289852900162aec0aa82a5001202c200ec06f0027286c294801d002614ac296800109ca06c41a0820b02522ff200ec5290a5614b427984e5036200a454285130ab6007471e81bb0056011200ec52d0a5600a4289801318920074168800109e61a1c099831d119e058c02b807d012900a62968001067d004e00985130ab5004e4bc852d0a5600ac000869d002614a4014834109ca25e40d88a85039100a60a5814d002600044188513094d004e0159042801300042798b4f01ee072a002cb2b0a7e2cba000c52d00be13cc000800507be0f8c05885bb01e606ac27c40058012000402f84f3000a1af4295851500ea16ec05a400580be13cc002800100661782004c00509e60004019805f09e646cc0a5800b094d000602f84f307de05b402f800900be0fbc0098abb0001004e1b480128003017c1f7802900ba46dc294800500ae13940d881cf000100a6002852900be0fbc011804709e6396c28a84e50d7a028c0eb80b50b762d3c2ef819f20b626cc19280e70051004e02f8005006214a4023808500a2017402b814d041604a40508013099200fc1a181b700ee2b42009c12904160fbc2ad869d0d4e00e401185cf0a0a0164235856b0c9205ec4d391eb0936278c0dd84b501c6048c6bc8663011e004c04683d303ea1dd45678a8f15961bfc7cb408d97f2300c5b487450119023e60380a70119016627281cf0d5a1db402c40858062017c1f7852909e614ac72d91b3041604a404281b1068637d45fe408580be00c41f784f30a5246cc094820b1cb614ac02384e50362300456c802f03ea023a018c05f09e600c429480a52366435404c80850c35029602f80311cb614a40508005041604a406384e5036229b40e7819f13de0242018c05f09e602940998e3d0062029602f814f1506017c00280a523c6299c6648806814b0ddc2948005008e0284279819f09ca))) (q (q (ReplayFast.packedGroup 5 0x74c2e681b900a2085400d4009802e00c40158007001a149400c8089003e022c07288231e26431c6b5837f00220ddc191832703a603840af81b90a2e014400d821500ad001e00b802b00860ef4191812e80070014001801d003200ac000801100921394276811723ce035c32482230b76015c1bb81c722161aa406a849b20c215bc0038008800b00641bf802b0022010c2ea85d702262574018837703a6001403684e50916121c0dc805101d1001600b80190baa00c40018061004e044c4ae837f026e175c00e802b0a4a010c0e9800b000a03b4014815700ea0504293897105860114020807a800b00ac039800b0a4a13f428c851701a631940028053018607c40198c408063005c0498070804f027402583b301aa024c09640038056000c05a401d803200ac000803900de009c02f82391f0a034c0078031003a2aec2de863f024e3982018c5c50b7604b200ec01700723e1400c823900de00ac008801d00ba149400080570a3a0c8c0068127021d00667f7801900720b6c03181410c963e141bb8b4c80333fbc00c81410c963e1415f83772215006600b8fef005600040088377064e00644a480088033207400390c7007628ba004c01100022c0c00c8035001231ca016c011007a054c0168031154609a45cd402f802e00440218327103a00e4032802f009e21b201fc01100ca0b6c03181b8807735ac35e86bf0f5d001e01e8153000e019c4788ba10076099c5cd403b960e2e844468261173900c6008803080332c0c0238585197600ea007c327002d001e0088007001e054c17d8297007200f40358ba0800f001c01d400f807e011c03c807711b21a9c06780190022003a03cc7410c12033a03bc0cf00ee3fbc0164077852e000c11e400fa0ca0242006c00d001d00960ee81d3004a463a024c5910976012203ac001076201846e4812720d9014e0f98004809f1854027403f80ee014c01f403380ea24ac17d803280331a4400c4015809a033c00a407186460382007c00f164207c4629406980e201a2004c009124d01de004890280eb00240bf4071801208ca037c0091dc901b600480fa80d7002409540678012036a001c8d100050096012800280cb002467c40638012357a02fc009056901760048cfc80b333bc001405796be000a02ac009100901460048c9a809f0024485404d801220ca025d0a30005012672c8002808b00242cf40438d9e000a01fc009020900f6004820a80770024499403980120c1a01bc009067100d6004894c806700244a8403180122ffc419402f86ca047c0e180e9016e39c2013c009048d00664838007000600c401789631072251c5818047019e) (ReplayFast.packedGroup 3 0x242b7802f0aed0026000802b000600146dc87551b7a001c008803d005a020407f4003802e001c1bf802b00020044021831f001237d4024806d09ca01542768117000607340078113026e00c4012800d0d120c9c0af800b021608f40dc82970fd60132007c685001b005c003800f0012000c0088049005613b408b805509ca01b40218df500020c7c19485270d9617f4005810b047a0a5c02c87eb0029002e003802b008600246fa806d039a000c008805509ca2074023804d0026047c0344009802e001c1bf802b002200346b590c71e26208c04485250042007c011801900121a1400783770652149c36581c70bfa)) (q (ReplayFast.packedGroup 2 0x1a1c08c805b0d9617f400540098002000c015800507e22dfc003800d0a4e071c0128db90eaa36f400885fb001e00f40168009091601ea007c0070bf60004001802b000a0fc45bf81c7004a36e43aa8dbd007e20742bb400d80060004015800516fe36e43aa83f11b7a1a1434480930196057c012805b0017) (ReplayFast.packedGroup 1 0x2e00dc00b8003064e0002001c329002d00060068003000200ac0028b7f1b721d541f88dbd000e149c0e380250012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26654 : (runProg 6 (evenMask 217) (s26654,get4 s26654 0) p26654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h52 h54 h56 h64 h76 h84 h90 h95 h107 h108 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,Z5446,Z799,Z799⟩,⟨(R Z1787 u43 43),Z7463,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u56 (R u52 Z2667 52) 56)⟩,⟨⟨Z166,Z4484,Z166,Z166⟩,⟨Z1054,Z6515,Z1054,Z1054⟩,Z1954,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4938 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z6819 u28 28),Z1210,Z1210⟩,(R u121 Z2126 121),Z3376⟩,⟨⟨Z629,(R (R Z5201 u26 26) u90 90),Z629,Z629⟩,⟨(R u95 Z1600 95),(R Z6996 u28 28),(R u95 Z1600 95),(R u95 Z1600 95)⟩,Z2431,Z3649⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4060 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z5648,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z7578 u28 28),Z1825,Z1825⟩,(R u56 (R u52 Z2685 52) 56)⟩,⟨⟨Z267,Z4716,Z267,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),Z6732,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u7 Z1981 7),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z369 71),Z5052,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6858,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u108 (R u107 Z2224 107) 108),Z3443⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5320 u26 26) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1649,Z7071,Z1649,Z1649⟩,(R u108 Z2485 108),Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4172 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),Z5736,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1867 u116 116),Z7713,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2771 u125 125)⟩,⟨⟨Z295,(R Z4771 u76 76),Z295,Z295⟩,⟨Z1125,Z6767,Z1125,Z1125⟩,(R u71 Z2019 71),(R u126 Z3209 126)⟩,⟨⟨Z436,(R (R (R Z5083 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),Z6893,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2313,Z3503⟩,⟨⟨Z703,(R (R Z5344 u26 26) u90 90),Z703,Z703⟩,⟨(R u65 Z1704 65),Z7146,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2542 121),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4282 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z977 52),Z6111,(R u52 Z977 52),(R u52 Z977 52)⟩,Z1919,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z320 71),(R Z4841 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z6796 u28 28),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,Z2071,Z3322⟩,⟨⟨(R Z518 u43 43),(R Z5150 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 Z1541 126),Z6932,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2382 126),Z3596⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5375 u26 26) u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1750,(R Z7297 u28 28),Z1750,Z1750⟩,(R Z2612 u116 116),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z806 u76 76),Z5494,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1791 u43 43),Z7490,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u56 (R u52 Z2673 52) 56)⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4536,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1064,Z6653,Z1064,Z1064⟩,Z1962,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z4945 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6829 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R Z2159 u44 44) u46 46),Z3385⟩,⟨⟨Z641,Z5242,Z641,Z641⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z7043 u28 28),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,(R u107 Z2438 107),Z3665⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z5665,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1834 52),(R Z7591 u28 28),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z2741 u54 54)⟩,⟨⟨Z271,(R Z4737 u76 76),Z271,Z271⟩,⟨Z1105,Z6737,Z1105,Z1105⟩,(R u7 Z1990 7),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u1 Z389 1),(R Z5067 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1373 95),Z6868,(R u95 Z1373 95),(R u95 Z1373 95)⟩,(R u108 (R u107 Z2269 107) 108),Z3452⟩,⟨⟨Z680,(R (R Z5325 u26 26) u90 90),Z680,Z680⟩,⟨Z1659,Z7076,Z1659,Z1659⟩,(R u108 Z2491 108),Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4208,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,Z5821,Z940,Z940⟩,⟨Z1893,(R Z7747 u28 28),Z1893,Z1893⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z6774,Z1129,Z1129⟩,Z2030,(R u127 (R u95 Z3247 95) 127)⟩,⟨⟨Z462,(R Z5111 u84 84),Z462,Z462⟩,⟨(R (R Z1470 u30 30) u31 31),Z6898,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,Z2330,Z3519⟩,⟨⟨(R u7 Z710 7),(R (R Z5352 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z7194,Z1724,Z1724⟩,(R u121 Z2550 121),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4292 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z986 52),(R Z6309 u28 28),(R u52 Z986 52),(R u52 Z986 52)⟩,Z1923,(R u56 Z2888 56)⟩,⟨⟨(R u71 Z325 71),(R Z4881 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6803,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,(R Z2079 u120 120),Z3335⟩,⟨⟨(R Z540 u76 76),(R Z5165 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1580 95),Z6938,(R u95 Z1580 95),(R u95 Z1580 95)⟩,(R u126 Z2390 126),Z3616⟩,⟨⟨Z770,(R (R Z5380 u26 26) u90 90),Z770,Z770⟩,⟨Z1755,(R Z7322 u28 28),Z1755,Z1755⟩,(R u52 Z2623 52),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4002 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z810 u76 76),Z5582,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u107 Z1805 107),Z7500,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u56 (R u52 Z2677 52) 56)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4626,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,Z6717,Z1073,Z1073⟩,Z1968,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z361 71),(R (R Z4950 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R Z6840 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u108 Z2175 108),Z3413⟩,⟨⟨Z649,Z5301,Z649,Z649⟩,⟨(R u95 Z1635 95),Z7056,(R u95 Z1635 95),(R u95 Z1635 95)⟩,(R u127 (R u107 Z2444 107) 127),Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4132 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5683,Z864,Z864⟩,⟨Z1848,Z7612,Z1848,Z1848⟩,Z2757⟩,⟨⟨Z287,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z287,Z287⟩,⟨Z1113,Z6751,Z1113,Z1113⟩,(R u7 Z1996 7),(R u126 Z3201 126)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,Z6884,Z1381,Z1381⟩,(R u108 (R u107 Z2274 107) 108),Z3469⟩,⟨⟨Z692,(R (R Z5330 u26 26) u90 90),Z692,Z692⟩,⟨(R u65 Z1689 65),Z7083,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2500,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4254 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z5848,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R Z7760 u28 28),Z1899,Z1899⟩,Z2825⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z6783 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u56 Z2044 56),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z488 u76 76),(R Z5122 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1484 95),Z6912,(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z2339,Z3534⟩,⟨⟨(R u7 Z723 7),(R (R Z5357 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R Z7217 u28 28),Z1735,Z1735⟩,(R u52 Z2576 52),Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4305 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,(R Z6409 u28 28),Z1030,Z1030⟩,Z1931,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z329 71),(R Z4908 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1187,(R Z6808 u28 28),Z1187,Z1187⟩,(R u57 Z2089 57),Z3352⟩,⟨⟨Z557,(R Z5178 u84 84),Z557,Z557⟩,⟨(R u127 (R u95 Z1589 95) 127),Z6952,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,Z2396,Z3632⟩,⟨⟨Z779,(R (R Z5395 u26 26) u90 90),Z779,Z779⟩,⟨Z1759,Z7400,Z1759,Z1759⟩,Z2652,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4042 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z819 1),Z5615,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1819,Z7515,Z1819,Z1819⟩,(R u52 Z2681 52)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4676,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z6723,Z1077,Z1077⟩,Z1974,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z365 71),Z4997,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z6845 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 (R u107 Z2217 107) 108),Z3427⟩,⟨⟨Z653,(R (R Z5315 u26 26) u90 90),Z653,Z653⟩,⟨(R u95 Z1640 95),Z7063,(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3691⟩⟩,⟨⟨⟨Z35,(R Z4152 u84 84),Z35,Z35⟩,⟨Z909,Z5693,Z909,Z909⟩,⟨(R u108 Z1855 108),Z7636,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2766 u125 125)⟩,⟨⟨Z291,(R (R Z4761 u76 76) u84 84),Z291,Z291⟩,⟨Z1118,Z6757,Z1118,Z1118⟩,(R u71 Z2012 71),(R u126 Z3205 126)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6888,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u108 Z2285 108),Z3475⟩,⟨⟨Z699,(R (R Z5335 u26 26) u90 90),Z699,Z699⟩,⟨(R u65 Z1698 65),(R Z7097 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2518 57),Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4270 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,Z6030,Z971,Z971⟩,Z1905,Z2864⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z6788,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2058,(R u126 Z3306 126)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5133 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1498 u125 125),(R Z6922 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2346 u125 125),Z3589⟩,⟨⟨(R u71 Z740 71),(R (R Z5365 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,Z7278,Z1741,Z1741⟩,(R Z2607 u116 116),Z3827⟩⟩,⟨⟨⟨Z162,Z4416,Z162,Z162⟩,⟨Z1047,Z6469,Z1047,Z1047⟩,(R (R Z1950 u46 46) u54 54),(R u57 Z2941 57)⟩,⟨⟨(R u71 Z333 71),(R (R Z4921 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1195 56),Z6813,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u121 Z2119 121),Z3359⟩,⟨⟨Z615,(R (R Z5195 u26 26) u90 90),Z615,Z615⟩,⟨(R u127 (R u95 Z1594 95) 127),Z6975,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,(R (R Z2426 u43 43) u63 63),Z3642⟩,⟨⟨Z787,(R (R Z5404 u26 26) u90 90),Z787,Z787⟩,⟨Z1763,Z7436,Z1763,Z1763⟩,(R (R Z2661 u116 116) u123 123),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3974 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,Z5462,Z800,Z800⟩,⟨Z1788,Z7467,Z1788,Z1788⟩,(R u52 Z2670 52)⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4496,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1056,Z6531,Z1056,Z1056⟩,Z1956,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4939 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,Z6822,Z1222,Z1222⟩,(R u121 Z2128 121),Z3380⟩,⟨⟨Z631,(R (R Z5206 u26 26) u90 90),Z631,Z631⟩,⟨Z1606,Z7037,Z1606,Z1606⟩,(R u127 (R u107 Z2433 107) 127),Z3651⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z5658,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1828 52),Z7581,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2719⟩,⟨⟨Z268,(R (R Z4733 u76 76) u84 84),Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),Z6733,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u7 Z1984 7),(R u108 Z3116 108)⟩,⟨⟨(R u71 Z370 71),(R Z5062 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 Z1368 95),Z6863,(R u95 Z1368 95),(R u95 Z1368 95)⟩,(R u107 Z2226 107),Z3445⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5321 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1650,(R Z7072 u28 28),Z1650,Z1650⟩,(R u108 Z2487 108),Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5741,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R Z7741 u28 28),Z1871,Z1871⟩,(R u126 Z2803 126)⟩,⟨⟨Z296,(R Z4777 u76 76),Z296,Z296⟩,⟨Z1126,(R Z6769 u28 28),Z1126,Z1126⟩,(R u71 Z2021 71),(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z440,(R (R (R Z5084 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6894,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2316 u46 46),Z3505⟩,⟨⟨Z704,(R (R Z5345 u26 26) u90 90),Z704,Z704⟩,⟨Z1706,Z7147,Z1706,Z1706⟩,(R u121 Z2544 121),Z3760⟩⟩,⟨⟨⟨Z87,(R (R Z4284 u26 26) u90 90),Z87,Z87⟩,⟨(R u52 Z980 52),(R Z6130 u28 28),(R u52 Z980 52),(R u52 Z980 52)⟩,Z1920,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z321 71),(R Z4842 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z6798,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2074,Z3323⟩,⟨⟨(R Z519 u43 43),(R Z5151 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1542 126),Z6934,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2384 126),Z3613⟩,⟨⟨(R u71 Z749 71),(R (R Z5376 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z7300,Z1752,Z1752⟩,Z2613,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z807 u76 76),Z5519,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u107 Z1793 107),(R Z7491 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u52 Z2674 52)⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4548,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1067,Z6713,Z1067,Z1067⟩,Z1963,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u7 Z342 7),(R (R Z4946 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),Z6832,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u108 Z2164 108),Z3386⟩,⟨⟨Z644,Z5245,Z644,Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7048,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u127 (R u107 Z2439 107) 127),Z3668⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4124 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z5680,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1837 52),(R Z7592 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2744 u54 54)⟩,⟨⟨Z272,(R Z4738 u76 76),Z272,Z272⟩,⟨Z1107,(R Z6738 u28 28),Z1107,Z1107⟩,(R u7 Z1992 7),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u1 Z392 1),(R Z5068 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z6869,Z1375,Z1375⟩,(R u108 (R u107 Z2270 107) 108),Z3454⟩,⟨⟨Z683,(R (R Z5327 u26 26) u90 90),Z683,Z683⟩,⟨(R u1 Z1663 1),Z7077,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2495,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,Z5824,Z943,Z943⟩,⟨Z1894,(R Z7749 u28 28),Z1894,Z1894⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z6779,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u56 Z2038 56),(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z473,(R Z5117 u84 84),Z473,Z473⟩,⟨(R Z1472 u30 30),Z6900,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2332,Z3521⟩,⟨⟨(R u7 Z714 7),(R (R Z5353 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z7197,Z1726,Z1726⟩,(R u121 Z2551 121),Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4295 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z989 52),(R Z6311 u28 28),(R u52 Z989 52),(R u52 Z989 52)⟩,Z1924,(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨(R u71 Z326 71),(R Z4887 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z6805,Z1182,Z1182⟩,(R Z2080 u120 120),Z3337⟩,⟨⟨Z547,(R Z5168 u84 84),Z547,Z547⟩,⟨(R u127 (R u95 Z1583 95) 127),Z6939,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,(R u126 Z2391 126),Z3618⟩,⟨⟨Z771,(R (R Z5390 u26 26) u90 90),Z771,Z771⟩,⟨Z1756,Z7325,Z1756,Z1756⟩,Z2630,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z5588,Z811,Z811⟩,⟨(R u107 Z1808 107),Z7504,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u56 (R u52 Z2678 52) 56)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4644,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,Z6718,Z1074,Z1074⟩,Z1971,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z362 71),Z4972,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),(R Z6841 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 Z2177 108),Z3422⟩,⟨⟨Z650,Z5308,Z650,Z650⟩,⟨(R u95 Z1637 95),(R Z7058 u28 28),(R u95 Z1637 95),(R u95 Z1637 95)⟩,(R u127 (R u107 Z2446 107) 127),Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4136 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,Z5685,Z877,Z877⟩,⟨(R u108 Z1849 108),Z7613,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2758⟩,⟨⟨Z288,(R (R Z4755 u76 76) u84 84),Z288,Z288⟩,⟨Z1114,Z6752,Z1114,Z1114⟩,(R u7 Z1997 7),(R u126 Z3202 126)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1384 95),Z6885,(R u95 Z1384 95),(R u95 Z1384 95)⟩,(R u108 (R u107 Z2276 107) 108),Z3470⟩,⟨⟨Z693,(R (R Z5332 u26 26) u90 90),Z693,Z693⟩,⟨(R u65 Z1692 65),Z7084,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2504,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4260 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),Z5855,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,Z7798,Z1900,Z1900⟩,(R u56 Z2826 56)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),Z6785,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u56 Z2047 56),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5125 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u95 Z1485 95),Z6918,(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R Z2342 u125 125),Z3545⟩,⟨⟨(R u71 Z733 71),(R (R Z5358 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1737,(R Z7252 u28 28),Z1737,Z1737⟩,(R Z2585 u54 54),Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4306 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z6410 u28 28),Z1032,Z1032⟩,Z1937,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z330 71),(R Z4914 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1189 56),Z6810,(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R u121 (R u107 Z2112 107) 121),Z3353⟩,⟨⟨Z599,(R Z5181 u84 84),Z599,Z599⟩,⟨(R u95 Z1590 95),Z6960,(R u95 Z1590 95),(R u95 Z1590 95)⟩,Z2401,Z3633⟩,⟨⟨Z780,(R (R Z5397 u26 26) u90 90),Z780,Z780⟩,⟨Z1760,Z7403,Z1760,Z1760⟩,Z2655,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5630,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1821 52),(R Z7568 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u52 Z2682 52)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4680,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z6724,Z1079,Z1079⟩,Z1975,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z366 71),Z5010,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z6847 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 (R u107 Z2219 107) 108),Z3428⟩,⟨⟨Z654,(R (R Z5316 u26 26) u90 90),Z654,Z654⟩,⟨(R u95 Z1642 95),Z7068,(R u95 Z1642 95),(R u95 Z1642 95)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3692⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4160 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5696,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1857,Z7637,Z1857,Z1857⟩,(R Z2767 u125 125)⟩,⟨⟨Z292,(R (R Z4762 u76 76) u84 84),Z292,Z292⟩,⟨Z1121,Z6759,Z1121,Z1121⟩,(R u71 Z2013 71),(R u126 Z3206 126)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6889,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u108 (R Z2294 u76 76) 108),Z3489⟩,⟨⟨Z700,(R (R Z5338 u26 26) u90 90),Z700,Z700⟩,⟨(R u65 Z1700 65),Z7107,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2535 121),Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4272 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,Z6031,Z973,Z973⟩,Z1909,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z6793,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,Z2061,Z3318⟩,⟨⟨Z514,(R Z5134 u84 84),Z514,Z514⟩,⟨(R u126 Z1530 126),Z6925,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2347 u125 125),Z3591⟩,⟨⟨(R u71 Z742 71),(R (R Z5366 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z7293,Z1743,Z1743⟩,(R Z2608 u116 116),Z3829⟩⟩,⟨⟨⟨Z163,Z4422,Z163,Z163⟩,⟨Z1049,Z6473,Z1049,Z1049⟩,Z1951,(R u57 Z2945 57)⟩,⟨⟨Z334,Z4924,Z334,Z334⟩,⟨(R u56 Z1197 56),Z6815,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u121 (R u107 Z2121 107) 121),Z3372⟩,⟨⟨Z620,(R (R Z5196 u26 26) u90 90),Z620,Z620⟩,⟨(R u127 (R u95 Z1595 95) 127),Z6985,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,(R (R Z2427 u43 43) u63 63),Z3644⟩,⟨⟨Z788,(R (R Z5406 u26 26) u90 90),Z788,Z788⟩,⟨Z1764,(R Z7446 u28 28),Z1764,Z1764⟩,(R (R Z2663 u116 116) u123 123),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3976 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z804,Z5467,Z804,Z804⟩,⟨(R Z1789 u43 43),Z7469,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u56 (R u52 Z2671 52) 56)⟩,⟨⟨(R Z189 u76 76),Z4506,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1058,(R Z6549 u28 28),Z1058,Z1058⟩,Z1957,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4940 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z6823,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2136,Z3382⟩,⟨⟨Z632,Z5240,Z632,Z632⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z7038,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R u127 Z2435 127),Z3661⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z5661,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1830 52),(R Z7589 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2735⟩,⟨⟨Z269,(R Z4734 u76 76),Z269,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),Z6734,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u7 Z1986 7),(R (R Z3119 u116 116) u123 123)⟩,⟨⟨Z386,(R Z5063 u84 84),Z386,Z386⟩,⟨Z1370,Z6864,Z1370,Z1370⟩,(R u107 Z2233 107),Z3446⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5322 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1652,Z7074,Z1652,Z1652⟩,Z2488,Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4182 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z5772,Z926,Z926⟩,⟨Z1874,(R Z7742 u28 28),Z1874,Z1874⟩,(R u126 Z2806 126)⟩,⟨⟨Z297,(R (R (R Z4784 u26 26) u76 76) u90 90),Z297,Z297⟩,⟨Z1127,Z6772,Z1127,Z1127⟩,(R u71 Z2022 71),(R u127 Z3245 127)⟩,⟨⟨Z453,(R (R (R Z5086 u26 26) u84 84) u90 90),Z453,Z453⟩,⟨Z1447,Z6895,Z1447,Z1447⟩,(R Z2318 u46 46),Z3506⟩,⟨⟨Z705,(R (R Z5346 u26 26) u90 90),Z705,Z705⟩,⟨Z1712,Z7158,Z1712,Z1712⟩,(R u121 Z2547 121),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4286 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z6245,Z982,Z982⟩,Z1921,(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨(R u71 Z322 71),(R Z4852 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z6799,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R Z2077 u120 120),Z3326⟩,⟨⟨(R u107 Z535 107),(R Z5152 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1546 126),Z6935,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2386 126),Z3614⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5377 u26 26) u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1753,Z7301,Z1753,Z1753⟩,(R u52 Z2619 52),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3990 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,Z5560,Z808,Z808⟩,⟨(R u107 Z1796 107),Z7496,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u52 Z2675 52)⟩,⟨⟨Z194,Z4584,Z194,Z194⟩,⟨Z1070,Z6715,Z1070,Z1070⟩,Z1965,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z343 7),(R (R Z4947 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6833,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2171,Z3388⟩,⟨⟨Z646,Z5250,Z646,Z646⟩,⟨(R u95 Z1633 95),Z7053,(R u95 Z1633 95),(R u95 Z1633 95)⟩,(R u107 Z2440 107),Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z5681,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,(R Z7594 u28 28),Z1845,Z1845⟩,Z2748⟩,⟨⟨Z285,(R Z4746 u76 76),Z285,Z285⟩,⟨Z1108,Z6741,Z1108,Z1108⟩,(R u7 Z1993 7),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z5071 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1378 95),Z6871,(R u95 Z1378 95),(R u95 Z1378 95)⟩,(R u108 (R u107 Z2271 107) 108),Z3456⟩,⟨⟨Z684,(R (R Z5328 u26 26) u90 90),Z684,Z684⟩,⟨(R u1 Z1666 1),Z7081,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u108 Z2497 108),Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,Z5826,Z958,Z958⟩,⟨Z1895,(R Z7753 u28 28),Z1895,Z1895⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z6780,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2041,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z484,(R Z5120 u84 84),Z484,Z484⟩,⟨(R u95 Z1475 95),Z6909,(R u95 Z1475 95),(R u95 Z1475 95)⟩,Z2334,Z3524⟩,⟨⟨(R u7 Z716 7),(R (R Z5355 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z7207,Z1729,Z1729⟩,Z2556,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4296 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z6331,Z1023,Z1023⟩,Z1925,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4899 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1183,Z6806,Z1183,Z1183⟩,(R Z2081 u120 120),Z3341⟩,⟨⟨Z548,(R Z5170 u84 84),Z548,Z548⟩,⟨(R u127 (R u95 Z1586 95) 127),Z6940,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,(R u126 Z2393 126),Z3619⟩,⟨⟨Z774,(R (R Z5392 u26 26) u90 90),Z774,Z774⟩,⟨Z1757,(R Z7357 u28 28),Z1757,Z1757⟩,Z2632,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4018 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5590,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z7505,Z1814,Z1814⟩,(R u56 (R u52 Z2679 52) 56)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4656,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,Z6719,Z1075,Z1075⟩,Z1972,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z363 71),Z4989,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z6842 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2187,Z3424⟩,⟨⟨Z651,(R (R Z5313 u26 26) u90 90),Z651,Z651⟩,⟨(R u95 Z1638 95),Z7061,(R u95 Z1638 95),(R u95 Z1638 95)⟩,Z2454,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4138 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,Z5688,Z887,Z887⟩,⟨Z1851,Z7617,Z1851,Z1851⟩,Z2761⟩,⟨⟨Z289,(R (R Z4756 u76 76) u84 84),Z289,Z289⟩,⟨Z1115,Z6753,Z1115,Z1115⟩,(R u71 Z2007 71),(R u126 Z3203 126)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u123 123),Z6886,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u108 Z2279 108),Z3471⟩,⟨⟨Z695,(R (R Z5333 u26 26) u90 90),Z695,Z695⟩,⟨(R u65 Z1694 65),(R Z7085 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2507,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4264 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),Z5858,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1902,Z7803,Z1902,Z1902⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z6786,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2048,(R u126 Z3302 126)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5130 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1487 95),Z6919,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R Z2344 u125 125),Z3547⟩,⟨⟨(R u71 Z736 71),(R (R Z5359 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1738,Z7266,Z1738,Z1738⟩,Z2596,Z3823⟩⟩,⟨⟨⟨Z141,(R (R Z4308 u26 26) u90 90),Z141,Z141⟩,⟨Z1044,(R Z6411 u28 28),Z1044,Z1044⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z2938 57)⟩,⟨⟨(R u71 Z331 71),(R Z4915 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1191 56),Z6811,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u121 Z2115 121),Z3355⟩,⟨⟨Z602,(R Z5185 u84 84),Z602,Z602⟩,⟨(R u95 Z1591 95),(R Z6961 u28 28),(R u95 Z1591 95),(R u95 Z1591 95)⟩,(R Z2423 u43 43),Z3635⟩,⟨⟨Z782,(R (R Z5401 u26 26) u90 90),Z782,Z782⟩,⟨Z1761,Z7412,Z1761,Z1761⟩,Z2658,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z5636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z7571,Z1822,Z1822⟩,(R u56 (R u52 Z2683 52) 56)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4688,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z6725,Z1082,Z1082⟩,Z1976,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z367 71),Z5034,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1282 u90 90),Z6856,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u108 (R u107 Z2220 107) 108),Z3430⟩,⟨⟨Z657,(R (R Z5317 u26 26) u90 90),Z657,Z657⟩,⟨Z1643,Z7069,Z1643,Z1643⟩,Z2482,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4162 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5700,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z1859 108),(R Z7646 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2769 u125 125)⟩,⟨⟨Z293,(R (R Z4764 u76 76) u84 84),Z293,Z293⟩,⟨Z1123,Z6764,Z1123,Z1123⟩,(R u71 Z2016 71),(R u126 Z3207 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6890,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2295,Z3498⟩,⟨⟨Z701,(R (R Z5340 u26 26) u90 90),Z701,Z701⟩,⟨(R u65 Z1701 65),(R Z7118 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2538 121),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4274 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 Z974 52),Z6059,(R u52 Z974 52),(R u52 Z974 52)⟩,Z1911,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z318 71),(R Z4836 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z6794,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2067,Z3319⟩,⟨⟨(R Z515 u43 43),(R Z5136 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1535 126),Z6926,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2377 126),Z3593⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5367 u26 26) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1744,Z7295,Z1744,Z1744⟩,(R Z2610 u116 116),Z3830⟩⟩,⟨⟨⟨Z164,Z4452,Z164,Z164⟩,⟨Z1051,(R Z6495 u28 28),Z1051,Z1051⟩,Z1952,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z335 7),Z4930,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1200 56),Z6817,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u121 (R u107 Z2123 107) 121),Z3373⟩,⟨⟨Z621,(R (R Z5198 u26 26) u90 90),Z621,Z621⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z6993 u28 28),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,(R u107 Z2428 107),Z3645⟩,⟨⟨Z794,(R (R Z5410 u26 26) u90 90),Z794,Z794⟩,⟨Z1765,(R Z7448 u28 28),Z1765,Z1765⟩,(R (R Z2664 u116 116) u123 123),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3984 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u76 76),Z5482,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1790 u43 43),Z7473,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u56 (R u52 Z2672 52) 56)⟩,⟨⟨(R Z190 u84 84),Z4508,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1062,(R Z6551 u28 28),Z1062,Z1062⟩,Z1961,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4942 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6826,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2157 u44 44) u46 46),Z3384⟩,⟨⟨Z635,Z5241,Z635,Z635⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z7042,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R u127 Z2437 127),Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z5664,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z7590 u28 28),Z1831,Z1831⟩,(R Z2740 u54 54)⟩,⟨⟨Z270,(R (R (R Z4735 u26 26) u76 76) u90 90),Z270,Z270⟩,⟨Z1103,Z6735,Z1103,Z1103⟩,(R u7 Z1987 7),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z387,(R Z5066 u84 84),Z387,Z387⟩,⟨(R u95 Z1372 95),Z6866,(R u95 Z1372 95),(R u95 Z1372 95)⟩,(R (R u107 Z2241 107) u123 123),Z3449⟩,⟨⟨Z679,(R (R Z5323 u26 26) u90 90),Z679,Z679⟩,⟨Z1658,Z7075,Z1658,Z1658⟩,Z2489,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,Z5818,Z938,Z938⟩,⟨Z1879,(R Z7743 u28 28),Z1879,Z1879⟩,(R u126 Z2807 126)⟩,⟨⟨Z298,(R (R (R Z4785 u26 26) u76 76) u90 90),Z298,Z298⟩,⟨Z1128,Z6773,Z1128,Z1128⟩,(R u71 Z2023 71),(R u127 (R u95 Z3246 95) 127)⟩,⟨⟨(R Z461 u26 26),(R Z5092 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6896,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,(R Z2320 u46 46),Z3517⟩,⟨⟨(R u7 Z707 7),(R (R Z5350 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R Z7192 u28 28),Z1723,Z1723⟩,(R u121 Z2548 121),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4288 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z983 52),Z6307,(R u52 Z983 52),(R u52 Z983 52)⟩,Z1922,(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨(R u71 Z324 71),(R Z4857 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z6801,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2078,Z3331⟩,⟨⟨(R u107 Z538 107),(R Z5155 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1547 u90 90),(R Z6936 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u126 Z2388 126),Z3615⟩,⟨⟨Z758,(R (R Z5378 u26 26) u90 90),Z758,Z758⟩,⟨Z1754,Z7302,Z1754,Z1754⟩,(R u52 Z2620 52),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3994 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z809 u76 76),Z5562,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u107 Z1799 107),Z7498,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u52 Z2676 52)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4624,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,Z6716,Z1072,Z1072⟩,Z1966,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z344 7),(R (R Z4948 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6834,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u108 Z2173 108),Z3390⟩,⟨⟨Z647,Z5296,Z647,Z647⟩,⟨(R u95 Z1634 95),Z7054,(R u95 Z1634 95),(R u95 Z1634 95)⟩,(R u127 Z2441 127),Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,Z5682,Z859,Z859⟩,⟨(R u108 Z1846 108),(R Z7596 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2755⟩,⟨⟨Z286,(R Z4749 u76 76),Z286,Z286⟩,⟨Z1112,Z6743,Z1112,Z1112⟩,(R u7 Z1995 7),(R u126 Z3200 126)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1379 95),Z6875,(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R u108 (R u107 Z2273 107) 108),Z3458⟩,⟨⟨Z689,(R (R Z5329 u26 26) u90 90),Z689,Z689⟩,⟨(R u1 Z1672 1),Z7082,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u108 Z2498 108),Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),Z5833,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R Z7754 u28 28),Z1897,Z1897⟩,(R Z2821 u120 120)⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z6782,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u56 Z2042 56),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5121 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1476 95),Z6911,(R u95 Z1476 95),(R u95 Z1476 95)⟩,Z2336,Z3531⟩,⟨⟨(R u7 Z720 7),(R (R Z5356 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z7216,Z1734,Z1734⟩,Z2560,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4300 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z6359,Z1025,Z1025⟩,Z1928,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,Z6807,Z1184,Z1184⟩,(R Z2082 u120 120),Z3351⟩,⟨⟨Z551,(R Z5176 u84 84),Z551,Z551⟩,⟨(R u127 (R u95 Z1588 95) 127),Z6941,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,(R u126 Z2394 126),Z3620⟩,⟨⟨Z777,(R (R Z5393 u26 26) u90 90),Z777,Z777⟩,⟨Z1758,Z7398,Z1758,Z1758⟩,Z2651,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4030 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z5606,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R Z7512 u28 28),Z1818,Z1818⟩,(R u52 Z2680 52)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4666,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z6720,Z1076,Z1076⟩,Z1973,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z364 71),Z4994,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z6843 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 (R u107 Z2216 107) 108),Z3425⟩,⟨⟨Z652,(R (R Z5314 u26 26) u90 90),Z652,Z652⟩,⟨(R u95 Z1639 95),Z7062,(R u95 Z1639 95),(R u95 Z1639 95)⟩,Z2463,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4142 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,Z5691,Z897,Z897⟩,⟨(R u108 Z1853 108),Z7622,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2764⟩,⟨⟨Z290,(R (R Z4760 u76 76) u84 84),Z290,Z290⟩,⟨Z1116,(R Z6754 u28 28),Z1116,Z1116⟩,(R u71 Z2010 71),(R u126 Z3204 126)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,Z6887,Z1427,Z1427⟩,(R u108 Z2280 108),Z3472⟩,⟨⟨Z696,(R (R Z5334 u26 26) u90 90),Z696,Z696⟩,⟨(R u65 Z1695 65),Z7096,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2512 57),Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4266 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,Z6029,Z969,Z969⟩,⟨Z1903,Z7822,Z1903,Z1903⟩,(R u127 Z2862 127)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z6787,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2052,(R u126 Z3303 126)⟩,⟨⟨(R Z491 u90 90),(R Z5132 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1490,Z6920,Z1490,Z1490⟩,(R Z2345 u125 125),Z3575⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5361 u26 26) u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1740,Z7267,Z1740,Z1740⟩,Z2605,Z3824⟩⟩,⟨⟨⟨Z161,Z4400,Z161,Z161⟩,⟨Z1046,Z6449,Z1046,Z1046⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z2940 57)⟩,⟨⟨(R u71 Z332 71),(R Z4916 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,Z6812,Z1193,Z1193⟩,(R u121 Z2117 121),Z3357⟩,⟨⟨Z609,(R Z5188 u84 84),Z609,Z609⟩,⟨(R u127 (R u95 Z1592 95) 127),Z6964,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,(R Z2425 u63 63),Z3641⟩,⟨⟨Z783,(R (R Z5403 u26 26) u90 90),Z783,Z783⟩,⟨Z1762,(R Z7413 u28 28),Z1762,Z1762⟩,(R (R Z2660 u116 116) u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4058 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z5641,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1824 52),Z7577,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u56 (R u52 Z2684 52) 56)⟩,⟨⟨Z247,Z4704,Z247,Z247⟩,⟨Z1088,Z6726,Z1088,Z1088⟩,Z1977,Z3071⟩,⟨⟨(R u71 Z368 71),Z5040,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,Z6857,Z1341,Z1341⟩,(R u108 (R u107 Z2222 107) 108),Z3441⟩,⟨⟨Z663,(R (R Z5319 u26 26) u90 90),Z663,Z663⟩,⟨Z1646,Z7070,Z1646,Z1646⟩,Z2484,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4168 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5703,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z1862 108),Z7672,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z2770 u125 125)⟩,⟨⟨Z294,(R (R (R Z4768 u26 26) u76 76) u90 90),Z294,Z294⟩,⟨Z1124,Z6766,Z1124,Z1124⟩,(R u71 Z2018 71),(R u126 Z3208 126)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6891 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2310,Z3500⟩,⟨⟨Z702,(R (R Z5342 u26 26) u90 90),Z702,Z702⟩,⟨(R u65 Z1703 65),(R Z7132 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2541 121),Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4276 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z6081,Z976,Z976⟩,Z1914,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z319 71),(R Z4838 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z6795,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2069,Z3321⟩,⟨⟨(R Z517 u43 43),(R Z5146 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 Z1536 126),Z6927,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2380 126),Z3595⟩,⟨⟨(R u71 Z746 71),(R (R Z5371 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z7296,Z1746,Z1746⟩,Z2611,Z3832⟩⟩,⟨⟨⟨Z165,Z4472,Z165,Z165⟩,⟨Z1053,Z6509,Z1053,Z1053⟩,Z1953,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4937 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,Z6818,Z1203,Z1203⟩,(R u121 (R u107 Z2125 107) 121),Z3375⟩,⟨⟨Z625,(R (R Z5200 u26 26) u90 90),Z625,Z625⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z6995 u28 28),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,(R u127 Z2430 127),Z3647⟩,⟨⟨Z798,(R (R Z5413 u26 26) u90 90),Z798,Z798⟩,⟨Z1768,Z7461,Z1768,Z1768⟩,(R Z2665 u123 123),Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26654 ok26654)
