import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s20499 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 1035926878798266420) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 1117024657439916144) (lf 1466419) (lf 1466419)) (lf 13208400242012188368994) (lf 810731504266543128)) (node (node (lf 86321931657349) (lf 8456241210) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819284126) (lf 8560027917512914272268) (lf 12819284126) (lf 12819284126)) (lf 1657386792661942320) (lf 8855247889082935050268)) (node (node (lf 990879889489035404) (lf 981902372551442496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14027448523) (lf 8781532989073698357310) (lf 14027448523) (lf 14027448523)) (lf 2056411) (lf 1080949680932519964)) (node (node (lf 11208532105) (lf 9150611997831264501844) (lf 11208532105) (lf 11208532105)) (lf 1558297154224275482) (lf 3457383) (lf 7822239241346715402292))) (node (node (node (lf 13221798021) (lf 963870381587300406) (lf 13221798021) (lf 13221798021)) (node (lf 1098979476296319140) (lf 1130514566540247052) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 132506789404901) (lf 954846689523925016)) (node (node (lf 118208171532435) (lf 1117009263874179130) (lf 118208171532435) (lf 118208171532435)) (node (lf 15369543875) (lf 101166076837924) (lf 15369543875) (lf 15369543875)) (lf 811059) (lf 963856087936090140)) (node (node (lf 53330676293657) (lf 123152416636992) (lf 53330676293657) (lf 53330676293657)) (lf 132506252353741) (lf 17248952545) (lf 819749697295401004)) (node (node (lf 1044936279761125512) (lf 8412724221582542372950) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 53332690034775) (lf 3449251) (lf 1035926877187293236))) (node (node (node (lf 1695889) (lf 8412679167994082541622) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 2007206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2040041) (lf 8486511163792654336024)) (node (node (lf 101715631349911) (lf 123153758814266) (lf 101715631349911) (lf 101715631349911)) (node (lf 1908933) (lf 1071957877122252832) (lf 1908933) (lf 1908933)) (lf 1728691) (lf 1080949679992602652)) (node (node (lf 12013887651) (lf 1117024657037197376) (lf 12013887651) (lf 12013887651)) (lf 14698569875) (lf 3391797) (lf 963864884029161516)) (node (node (lf 24741897609229) (lf 8855446081551400173658) (lf 24741897609229) (lf 24741897609229)) (lf 193520556818464) (lf 524346) (lf 7822338320538517733428))) (node (node (node (lf 10403111059) (lf 8855473083357955145782) (lf 10403111059) (lf 10403111059)) (node (lf 483373) (lf 134704134553680) (lf 483373) (lf 483373)) (lf 69826438324327) (lf 7895981168451274506268)) (node (node (lf 119857371898002) (lf 954875276826345536) (lf 119857371898002) (lf 119857371898002)) (node (lf 119860593516738) (lf 855785095679164458) (lf 119860593516738) (lf 119860593516738)) (lf 7986667575) (lf 8855401011470265925660)) (node (node (lf 12148056197) (lf 1035940072937799756) (lf 12148056197) (lf 12148056197)) (lf 1761493) (lf 3359063) (lf 9150548925446248644652)) (node (node (lf 16040452267) (lf 1117015861346893920) (lf 16040452267) (lf 16040452267)) (lf 15369789603) (lf 8855139800492854706200) (lf 8855401024664405458996)))) (node (node (node (node (lf 1597587) (lf 918834384642457654) (lf 1597587) (lf 1597587)) (node (lf 12148170915) (lf 16443031688) (lf 12148170915) (lf 12148170915)) (lf 1108016365787996386) (lf 8264961083723387158552)) (node (node (lf 99516339626117) (lf 1026932871938015290) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362477601) (lf 8781505939988143390732) (lf 4362477601) (lf 4362477601)) (lf 141303419363537) (lf 7527091322972686172188)) (node (node (lf 14966595743) (lf 117654858416192) (lf 14966595743) (lf 14966595743)) (node (lf 16040714443) (lf 130854635290686) (lf 16040714443) (lf 16040714443)) (lf 2105581) (lf 810742495222071340)) (node (node (lf 12416508041) (lf 1035944470984310868) (lf 12416508041) (lf 12416508041)) (lf 9224371956933029609626) (lf 3457387) (lf 8412535051706494795828))) (node (node (node (lf 1187977) (lf 100062672191542) (lf 1187977) (lf 1187977)) (node (lf 1098979476296204436) (lf 16442884116) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16175145191) (lf 1035911484024553496)) (node (node (lf 963857191877664914) (lf 1026938369496236090) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 15369609413) (lf 127555698081896) (lf 15369609413) (lf 15369609413)) (lf 2007267) (lf 85769020981276)) (node (node (lf 123705863938201) (lf 1035953265466703936) (lf 123705863938201) (lf 123705863938201)) (lf 1728595) (lf 3514795) (lf 954857684640153644)) (node (node (lf 58827831877675) (lf 9150593984532266614870) (lf 58827831877675) (lf 58827831877675)) (lf 123710025195727) (lf 3187075) (lf 98964502691892))) (node (node (node (lf 113261375897744) (lf 9150548930943806783542) (lf 113261375897744) (lf 113261375897744)) (node (lf 136901614297269) (lf 138001058709546) (lf 136901614297269) (lf 136901614297269)) (lf 1630361895557480490) (lf 8486529178191163850776)) (node (node (lf 10805780629) (lf 1117018059967332410) (lf 10805780629) (lf 10805780629)) (node (lf 15638077577) (lf 8781505950983259668512) (lf 15638077577) (lf 15638077577)) (lf 2007253) (lf 8412634117704157593628)) (node (node (lf 55528894341157) (lf 8486457149184428113996) (lf 55528894341157) (lf 55528894341157)) (lf 186922681647124) (lf 3522871) (lf 94565114052652)) (node (node (lf 97318390243469) (lf 8855473103149164445786) (lf 97318390243469) (lf 97318390243469)) (lf 123710025113761) (lf 868416) (lf 8855355988668131672116))) (node (node (node (lf 14161240211) (lf 100064014712886) (lf 14161240211) (lf 14161240211)) (node (lf 532509) (lf 138004682702958) (lf 532509) (lf 532509)) (lf 131957436235950) (lf 8855211860285916020764)) (node (node (lf 88521223397525) (lf 1035940071326974016) (lf 88521223397525) (lf 88521223397525)) (node (lf 121509793849485) (lf 8781505959779352690736) (lf 121509793849485) (lf 121509793849485)) (lf 16577781943) (lf 8486511165991677591580)) (node (node (lf 125906229502117) (lf 1080976069211586636) (lf 125906229502117) (lf 125906229502117)) (lf 2040023) (lf 3440987) (lf 1008900882987483180)) (node (node (lf 8781505959783715651750) (lf 1080989262411546724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57731139018789) (lf 8412490000317058220056) (lf 8855419039062914973748)))) (node (node (node (node (lf 10000343173) (lf 1008906378532044854) (lf 10000343173) (lf 10000343173)) (node (lf 819754100241744018) (lf 16845832328) (lf 819754100241744018) (lf 819754100241744018)) (lf 1108016365787996326) (lf 1008889885857628184)) (node (node (lf 7822122132367603810436) (lf 1117004865827602490) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15235326147) (lf 7674566191972782178324) (lf 15235326147) (lf 15235326147)) (lf 8892402629997261095088) (lf 8412535038512355262492)) (node (node (lf 12819095703) (lf 1008926169741606976) (lf 12819095703) (lf 12819095703)) (lf 62128917192781) (lf 1941725) (lf 8264952087519248678956)) (node (node (lf 12416491657) (lf 9150666041026793046100) (lf 12416491657) (lf 12416491657)) (lf 14832853149) (lf 3457393) (lf 819754096684089396))) (node (node (node (lf 95118293049477) (lf 7822338321638029361206) (lf 95118293049477) (lf 95118293049477)) (node (lf 170432221601842) (lf 2007190) (lf 170432221601842) (lf 170432221601842)) (lf 136905372803301) (lf 7822338305145354944536)) (node (node (lf 1253401) (lf 117656200593466) (lf 1253401) (lf 1253401)) (node (lf 15369543813) (lf 828752502127362080) (lf 15369543813) (lf 15369543813)) (lf 2023651) (lf 918820090991345692)) (node (node (lf 1008894837687255184) (lf 125352782102592) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 14430150867) (lf 3424537) (lf 1026915279751823404)) (node (node (lf 11678351531) (lf 1026938371241181270) (lf 11678351531) (lf 11678351531)) (lf 1008928926708973774) (lf 3383707) (lf 981883680853590068))) (node (node (node (lf 14026940557) (lf 1008906379203444790) (lf 14026940557) (lf 14026940557)) (node (lf 16711622837) (lf 1130514568956166192) (lf 16711622837) (lf 16711622837)) (lf 15906676941) (lf 8855473066865280729112)) (node (node (lf 6789122479188201341064) (lf 1117019159478976570) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 58829979623499) (lf 855785095276511268) (lf 58829979623499) (lf 58829979623499)) (lf 8121147495) (lf 8486457122796149047324)) (node (node (lf 12148056227) (lf 981896877409255500) (lf 12148056227) (lf 12148056227)) (lf 14832803989) (lf 3522881) (lf 7896161321232462676012)) (node (node (lf 1062944631225090188) (lf 1117012562812010586) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 17248821409) (lf 6715317487938654404632) (lf 8486457135990288580660))) (node (node (node (lf 46731190542357) (lf 117653516058682) (lf 46731190542357) (lf 46731190542357)) (node (lf 11658630516849915559964) (lf 12349259912) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 131407076245678) (lf 810733699129049116)) (node (node (lf 88521223348365) (lf 963886874261880896) (lf 88521223348365) (lf 88521223348365)) (node (lf 130306155323533) (lf 13960151120) (lf 130306155323533) (lf 130306155323533)) (lf 206716307161192) (lf 8486529180390187106332)) (node (node (lf 12282290339) (lf 8486466160781729382484) (lf 12282290339) (lf 12282290339)) (lf 1745049) (lf 3408225) (lf 1035922479409578028)) (node (node (lf 11879702701) (lf 1117018060370149476) (lf 11879702701) (lf 11879702701)) (lf 1603336999258325028) (lf 810731499703140376) (lf 8855446060660679245876)))) (node (node (node (node (lf 11074117765) (lf 1080963973643714614) (lf 11074117765) (lf 11074117765)) (node (lf 1387137825643986964) (lf 138002266390602) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66527500755045) (lf 1080947480969297944)) (node (node (lf 87421443301523) (lf 1026937269984591930) (lf 87421443301523) (lf 87421443301523)) (node (lf 1613893) (lf 8191210134026410508308) (lf 1613893) (lf 1613893)) (lf 974947) (lf 819740902544556060)) (node (node (lf 1318945) (lf 1080983764853276736) (lf 1318945) (lf 1318945)) (lf 16174948559) (lf 1720444884563640382) (lf 810742499382820908)) (node (node (lf 15637880969) (lf 981902373625217110) (lf 15637880969) (lf 15637880969)) (lf 14832804045) (lf 3506547) (lf 963869282075623476))) (node (node (node (lf 918820095555379332) (lf 954863183674900534) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7010591510958326464662) (lf 1130500274231050272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1908965) (lf 8855392002071987912728)) (node (node (lf 153933775577108) (lf 1026943867054456890) (lf 153933775577108) (lf 153933775577108)) (node (lf 125908377182341) (lf 828759099197227040) (lf 125908377182341) (lf 125908377182341)) (lf 2056403) (lf 1008892084880932892)) (node (node (lf 15235063971) (lf 126452293746752) (lf 15235063971) (lf 15235063971)) (lf 14698602707) (lf 3326245) (lf 1116987273641410604)) (node (node (lf 26941055131685) (lf 1080981566769725526) (lf 26941055131685) (lf 26941055131685)) (lf 1004422578034032798) (lf 3506559) (lf 98963160563764))) (node (node (node (lf 14027202705) (lf 1026920777712959542) (lf 14027202705) (lf 14027202705)) (node (lf 3959775259) (lf 138001461477438) (lf 3959775259) (lf 3959775259)) (lf 1957999) (lf 6641602571436743295004)) (node (node (lf 120407060603027) (lf 8456585274) (lf 120407060603027) (lf 120407060603027)) (node (lf 120410416439491) (lf 882809991709884478) (lf 120410416439491) (lf 120410416439491)) (lf 8523800663) (lf 8265105201110486532124)) (node (node (lf 125906229436579) (lf 9150611993433217990732) (lf 125906229436579) (lf 125906229436579)) (lf 188024407908434) (lf 3391829) (lf 8265105209906579554348)) (node (node (lf 12819243183) (lf 1035951068054077536) (lf 12819243183) (lf 12819243183)) (lf 7181475939) (lf 8264843990133075312664) (lf 8043744285419708792884))) (node (node (node (lf 99516071190675) (lf 126450682822714) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956087) (lf 127555697967208) (lf 69823350956087) (lf 69823350956087)) (lf 62129856716849) (lf 8264952078723155656732)) (node (node (lf 720662262378037388) (lf 116555346772032) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8707800064226900869260) (lf 1071978769453793374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17249018103) (lf 8855473069064303984668)) (node (node (lf 15503646887) (lf 8486511196778003169364) (lf 15503646887) (lf 15503646887)) (lf 1117015867253227672) (lf 3391845) (lf 1116987274044571692)) (node (node (lf 16174686381) (lf 1080990362862747750) (lf 16174686381) (lf 16174686381)) (lf 9003056068993060733092) (lf 8412526029114077249560) (lf 9150611980239078457396))))) (node (node (node (node (node (lf 1335429) (lf 9150666023434607001652) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 137999045165082) (lf 3691421747) (lf 3691421747)) (lf 131407277777063) (lf 819738698957897752)) (node (node (lf 99516339658901) (lf 954875276826345530) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819218590) (lf 8560054939110678544396) (lf 12819218590) (lf 12819218590)) (lf 1657386792259289136) (lf 810733703289798684)) (node (node (lf 10805829787) (lf 1008923970718318656) (lf 10805829787) (lf 10805829787)) (node (lf 14966989007) (lf 114361960628286) (lf 14966989007) (lf 14966989007)) (lf 2105595) (lf 1116978477951549468)) (node (node (lf 15637733541) (lf 1035944469642133588) (lf 15637733541) (lf 15637733541)) (lf 122610245001371) (lf 3342697) (lf 7896026217641687826484))) (node (node (node (lf 7231862348606289805445) (lf 1008906378532094006) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1098979476296319124) (lf 134701315686420) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 136904835916005) (lf 963853888912883736)) (node (node (lf 118209782145171) (lf 116556688949306) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311491) (lf 104465953898558) (lf 125907840311491) (lf 125907840311491)) (lf 679987) (lf 981870486714007580)) (node (node (lf 88521357631641) (lf 1080987063388209216) (lf 88521357631641) (lf 88521357631641)) (lf 16175079633) (lf 141303889133792) (lf 819749698637578284)) (node (node (lf 1044936280432230536) (lf 8486511197877514797142) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 69825498701915) (lf 3473785) (lf 98963160514612))) (node (node (node (lf 1433759) (lf 8486466144289054965814) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 2056358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61030076604459) (lf 1008889886529028120)) (node (node (lf 10805780631) (lf 1035953265466703930) (lf 10805780631) (lf 10805780631)) (node (lf 1613961) (lf 7231979448788838760480) (lf 1613961) (lf 1613961)) (lf 9224480056518695862450) (lf 1116978477548437532)) (node (node (lf 15235113123) (lf 131949851967552) (lf 15235113123) (lf 15235113123)) (lf 1744981) (lf 3359031) (lf 1008900880973955116)) (node (node (lf 3020251149) (lf 9150593986731289870426) (lf 3020251149) (lf 3020251149)) (lf 193520556703776) (lf 14227767360) (lf 7896125296833490157620))) (node (node (node (lf 12013723795) (lf 1035927978309894198) (lf 12013723795) (lf 12013723795)) (node (lf 483357) (lf 138002669437008) (lf 483357) (lf 483357)) (lf 132507192058063) (lf 8412490002516081475612)) (node (node (lf 1286173) (lf 963882476215304256) (lf 1286173) (lf 1286173)) (node (lf 44535388921925) (lf 1044936280029069354) (lf 44535388921925) (lf 44535388921925)) (lf 16712130791) (lf 963856090620674076)) (node (node (lf 15369412773) (lf 1080976068272013388) (lf 15369412773) (lf 15369412773)) (lf 14430150809) (lf 3490135) (lf 8486484153190006341676)) (node (node (lf 12819226791) (lf 1035953265735155812) (lf 12819226791) (lf 12819226791)) (lf 15504007363) (lf 702645113209454616) (lf 963869284760207412)))) (node (node (node (node (lf 1597603) (lf 954863182198292534) (lf 1597603) (lf 1597603)) (node (lf 12148170899) (lf 138000118906922) (lf 12148170899) (lf 12148170899)) (lf 9076870068535266394278) (lf 8855256894083166552088)) (node (node (lf 117108525670533) (lf 1035940071326974010) (lf 117108525670533) (lf 117108525670533)) (node (lf 1441187619047604256) (lf 855766402505097236) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 132507191877809) (lf 7822239228152575868956)) (node (node (lf 10671579287) (lf 1080981565829988416) (lf 10671579287) (lf 10671579287)) (node (lf 16040845519) (lf 8191264200311683235902) (lf 16040845519) (lf 16040845519)) (lf 2105565) (lf 7822230229749414133804)) (node (node (lf 15637733513) (lf 1080980466318524500) (lf 15637733513) (lf 15637733513)) (lf 9224362949183415074970) (lf 3285391) (lf 8486322028001467220020))) (node (node (node (lf 1253513) (lf 1080963973643763766) (lf 1253513) (lf 1253513)) (node (lf 170428463505458) (lf 1103509461987557396) (lf 170428463505458) (lf 170428463505458)) (lf 16175145191) (lf 83569997774872)) (node (node (lf 963870386017198226) (lf 117654858416186) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 13758931077) (lf 936853186164686910) (lf 13758931077) (lf 13758931077)) (lf 2007251) (lf 1080949679992553500)) (node (node (lf 123705863938193) (lf 125351439925312) (lf 123705863938193) (lf 123705863938193)) (lf 5839167571) (lf 3547567) (lf 963864884029112364)) (node (node (lf 163831125213227) (lf 1008923972731666518) (lf 163831125213227) (lf 163831125213227)) (lf 123710025195679) (lf 3219847) (lf 918833285130879028))) (node (node (node (lf 9731940489) (lf 963870384271835190) (lf 9731940489) (lf 9731940489)) (node (lf 12416639129) (lf 1130514568553513002) (lf 12416639129) (lf 12416639129)) (lf 16175177957) (lf 8855464059666025971736)) (node (node (lf 101715631349897) (lf 125352782102586) (lf 101715631349897) (lf 101715631349897)) (node (lf 1908873) (lf 855775199671861284) (lf 1908873) (lf 1908873)) (lf 2007221) (lf 8486421093999130017820)) (node (node (lf 160532187676709) (lf 8486466156383682871372) (lf 160532187676709) (lf 160532187676709)) (lf 1531270608053633044) (lf 3277117) (lf 1080958476085624876)) (node (node (lf 792728653582860428) (lf 1035947769519194202) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101305041) (lf 1032256) (lf 918833288486420532))) (node (node (node (lf 7748434236364146507923) (lf 1116992771602710582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434221) (lf 1130534361105285182) (lf 434221) (lf 434221)) (lf 1080995317645164718) (lf 9150359765465805717532)) (node (node (lf 88521223397517) (lf 112157300195392) (lf 88521223397517) (lf 88521223397517)) (node (lf 130305886871693) (lf 999903583229689918) (lf 130305886871693) (lf 130305886871693)) (lf 16577650871) (lf 1008892085552283676)) (node (node (lf 125905692565637) (lf 8043744303011894837332) (lf 125905692565637) (lf 125905692565637)) (lf 1761433) (lf 3473755) (lf 8486529189186280128556)) (node (node (lf 1450033) (lf 1117018059967381604) (lf 1450033) (lf 1450033)) (lf 1603338648727339076) (lf 8486276976612030644248) (lf 981883683269722164)))) (node (node (node (node (lf 11074084997) (lf 1026920777309962294) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 138001461084222) (lf 1482805) (lf 1482805)) (lf 1108016365720846502) (lf 1026904284635545624)) (node (node (lf 7822230220957885309074) (lf 112158642372666) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 14161633475) (lf 936849887495585812) (lf 14161633475) (lf 14161633475)) (lf 9445818464107209818288) (lf 8486322014807327686684)) (node (node (lf 14966579351) (lf 1026940568519524416) (lf 14966579351) (lf 14966579351)) (lf 14027448525) (lf 1153058959936815324) (lf 8486313016404165951532)) (node (node (lf 15637717129) (lf 1080980467258097748) (lf 15637717129) (lf 15637717129)) (lf 15101305045) (lf 3482023) (lf 98960341942324))) (node (node (node (lf 112711552835717) (lf 918834386655871030) (lf 112711552835717) (lf 112711552835717)) (node (lf 170432221659191) (lf 2056342) (lf 170432221659191) (lf 170432221659191)) (lf 16175145189) (lf 8412670144302153367576)) (node (node (lf 153933775577108) (lf 1008926169741606970) (lf 153933775577108) (lf 153933775577108)) (node (lf 125908377247941) (lf 7010501426313609642016) (lf 125908377247941) (lf 125908377247941)) (lf 2023635) (lf 954848888547180572)) (node (node (lf 11208532131) (lf 126450951569472) (lf 11208532131) (lf 11208532131)) (lf 14698586323) (lf 3490073) (lf 1035922479140782124)) (node (node (lf 11544125602) (lf 8855473100950141190230) (lf 11544125602) (lf 11544125602)) (lf 1008928926708973726) (lf 3408255) (lf 1008905279020466228))) (node (node (node (lf 10805715081) (lf 9150593966940080570422) (lf 10805715081) (lf 10805715081)) (node (lf 16711622809) (lf 1130517867491098672) (lf 16711622809) (lf 16711622809)) (lf 15906676909) (lf 1116976278525526040)) (node (node (lf 1269787) (lf 126452293746746) (lf 1269787) (lf 1269787)) (node (lf 113813212455107) (lf 8781505953182282924068) (lf 113813212455107) (lf 113813212455107)) (lf 8121147479) (lf 954848890023739420)) (node (node (lf 15369281699) (lf 1008918475173527628) (lf 15369281699) (lf 15369281699)) (lf 14295802005) (lf 3547567) (lf 954857686116761644)) (node (node (lf 1062946280693858444) (lf 8486529217773582450784) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 9445746397716005126304) (lf 702645108646051864) (lf 954862084163272756))) (node (node (node (lf 46732801155093) (lf 119852807749690) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 1228936) (lf 1564735) (lf 1564735)) (lf 1974385) (lf 7527082315773431414812)) (node (node (lf 121506840682645) (lf 1008922871206674496) (lf 121506840682645) (lf 121506840682645)) (node (lf 130305886822541) (lf 14899675230) (lf 130305886822541) (lf 130305886822541)) (lf 206716307161192) (lf 1026906484061798428)) (node (node (lf 15503515811) (lf 963886875604074580) (lf 15503515811) (lf 15503515811)) (lf 2040033) (lf 3440993) (lf 8855473077860397006892)) (node (node (lf 132503030849709) (lf 1117019159479009382) (lf 132503030849709) (lf 132503030849709)) (lf 1603338648727093284) (lf 810731500105793560) (lf 1008905281033994292)))) (node (node (node (node (lf 13221601413) (lf 1116992771199549494) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740181) (lf 138002669043792) (lf 101716973740181) (lf 101716973740181)) (lf 66528037642343) (lf 1116976278525132824)) (node (node (lf 100615582834835) (lf 1035944469373550650) (lf 100615582834835) (lf 100615582834835)) (node (lf 55531042086981) (lf 8781587009179482718228) (lf 55531042086981) (lf 55531042086981)) (lf 974931) (lf 85766202408988)) (node (node (lf 35736342732825) (lf 1117012562409111616) (lf 35736342732825) (lf 35736342732825)) (lf 15101206733) (lf 1720444884563509310) (lf 819749694074175532)) (node (node (lf 828759099600830600) (lf 8855419057754612645974) (lf 828759099600830600) (lf 828759099600830600)) (lf 14832803997) (lf 3375481) (lf 981883680853540916))) (node (node (node (lf 918828891648401540) (lf 8855392018564662329398) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653869361651925158) (lf 1130507970812559392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16712081641) (lf 954846692342661144)) (node (node (lf 84122774184073) (lf 1035951066443415610) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670172895966150788) (lf 855785095008075808) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056371) (lf 1026906483658850332)) (node (node (lf 11476983971) (lf 131948912394304) (lf 11476983971) (lf 11476983971)) (lf 14430134467) (lf 3162411) (lf 94566456180780)) (node (node (lf 3288703019) (lf 1117010363788755030) (lf 3288703019) (lf 3288703019)) (lf 1843297) (lf 12080119860) (lf 1080962874132135988))) (node (node (node (lf 10134659219) (lf 8855464076158700388406) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 2007224) (lf 34638576050203) (lf 34638576050203)) (lf 62129856929895) (lf 6715389547731715719196)) (node (node (lf 120407194820755) (lf 1117024657037197370) (lf 120407194820755) (lf 120407194820755)) (node (lf 113263389532354) (lf 13557350474) (lf 113263389532354) (lf 113263389532354)) (lf 8523800631) (lf 8412679153700431380508)) (node (node (lf 12148121765) (lf 1035940071595622476) (lf 12148121765) (lf 12148121765)) (lf 14430134423) (lf 3424597) (lf 8412679162496524402732)) (node (node (lf 16040468655) (lf 1117015860944126048) (lf 16040468655) (lf 16040468655)) (lf 7181492323) (lf 8412417942723020161048) (lf 8265105214304626065460))) (node (node (node (lf 99516339626131) (lf 7114063930) (lf 99516339626131) (lf 99516339626131)) (node (lf 69823216705591) (lf 936853185225162814) (lf 69823216705591) (lf 69823216705591)) (lf 62129454063665) (lf 8412526031313100505116)) (node (node (lf 990879889489084564) (lf 1080980466318344256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8707854109071898132620) (lf 1071984267011932264) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16712130745) (lf 1035913684658733084)) (node (node (lf 1035927981531652258) (lf 1008922873220038740) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1794139) (lf 3424613) (lf 819754092120686644)) (node (node (lf 132503030833297) (lf 1117019159881777254) (lf 132503030833297) (lf 132503030833297)) (lf 9003074083391570215076) (lf 8486313005409049673752) (lf 1026919679543509044))))) (node (node (node (node (node (lf 1597573) (lf 1080962875072053300) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 137999447818272) (lf 3959873587) (lf 3959873587)) (lf 131407143526567) (lf 819738699360550936)) (node (node (lf 99516071190661) (lf 963882476215304250) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015575691422) (lf 8560081960708442816524) (lf 105015575691422) (lf 105015575691422)) (lf 132507192074449) (lf 819740897981153308)) (node (node (lf 10805829783) (lf 1026938369496236096) (lf 10805829783) (lf 10805829783)) (node (lf 16040730831) (lf 122058542137406) (lf 16040730831) (lf 16040730831)) (lf 2056429) (lf 6715425585324827770924)) (node (node (lf 12416589991) (lf 8855473099850629562452) (lf 12416589991) (lf 12416589991)) (lf 9224371956933029675210) (lf 3391851) (lf 8043600170231632674868))) (node (node (node (lf 1122437) (lf 1026920777310011446) (lf 1122437) (lf 1122437)) (node (lf 9002839869819446395028) (lf 134702523645972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15638257893) (lf 1008889885857677336)) (node (node (lf 118209782210711) (lf 981902372551442490) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377182403) (lf 107764488781892) (lf 125908377182403) (lf 125908377182403)) (lf 1666396739890462770) (lf 1008892084880883740)) (node (node (lf 123705863954589) (lf 1117015860944044096) (lf 123705863954589) (lf 123705863954589)) (lf 16174948497) (lf 3449251) (lf 94562295431212)) (node (node (lf 1044936280432214152) (lf 1008923971389489238) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 69825498701911) (lf 3506553) (lf 1080962874132086836))) (node (node (node (lf 1695903) (lf 963870382929657910) (lf 1695903) (lf 1695903)) (node (lf 12416639157) (lf 134705745018984) (lf 12416639157) (lf 12416639157)) (lf 1630363545429098570) (lf 8855446045267516456984)) (node (node (lf 10268893321) (lf 125351439925306) (lf 10268893321) (lf 10268893321)) (node (lf 1908945) (lf 7674701306558673305632) (lf 1908945) (lf 1908945)) (lf 2040053) (lf 85770363207708)) (node (node (lf 8338730055520019054755) (lf 136347898544192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734814781461) (lf 3408183) (lf 1026915279751872556)) (node (node (lf 3288703013) (lf 1008926171754922074) (lf 3288703013) (lf 3288703013)) (lf 17248821471) (lf 14630469696) (lf 8265060178308352278580))) (node (node (node (lf 14161207443) (lf 1080963973644107830) (lf 14161207443) (lf 14161207443)) (node (lf 532533) (lf 138003608961118) (lf 532533) (lf 532533)) (lf 132507192058031) (lf 8486276978811053899804)) (node (node (lf 2214830101) (lf 1008918473160097856) (lf 2214830101) (lf 2214830101)) (node (lf 1495239061920104460) (lf 7674701312056231444522) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16712130743) (lf 8486484144393913319452)) (node (node (lf 15369281669) (lf 112158642618444) (lf 15369281669) (lf 15369281669)) (lf 1843415) (lf 3359067) (lf 9150566939844758159404)) (node (node (lf 16040452263) (lf 9150621013826612281444) (lf 16040452263) (lf 16040452263)) (lf 15504007331) (lf 774702703086764056) (lf 8265123228703135580212)))) (node (node (node (node (lf 106663500726404) (lf 963870381587251254) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388643) (lf 138000521560112) (lf 12282388643) (lf 12282388643)) (lf 1071984270166999206) (lf 819738703521300504)) (node (node (lf 117110136348821) (lf 112157300195386) (lf 117110136348821) (lf 117110136348821)) (node (lf 13624713411) (lf 828750302298767380) (lf 13624713411) (lf 13624713411)) (lf 9445818464107210014928) (lf 7896026204447548293148)) (node (node (lf 12819095707) (lf 1117010363385823296) (lf 12819095707) (lf 12819095707)) (node (lf 1071978771065200842) (lf 8191291221909447508030) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2007277) (lf 7896017206044386557996)) (node (node (lf 12416589989) (lf 1117009263874359380) (lf 12416589989) (lf 12416589989)) (lf 14832853205) (lf 3375473) (lf 819754095341912116))) (node (node (node (lf 1155085) (lf 1116992771199598646) (lf 1155085) (lf 1155085)) (node (lf 1396180759832092722) (lf 1130531059751780372) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 16712016103) (lf 1080947480969347096)) (node (node (lf 963870386419859607) (lf 1080981565829988410) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 15369674949) (lf 1044939577221775422) (lf 15369674949) (lf 15369674949)) (lf 2007219) (lf 1116978477548388380)) (node (node (lf 1008894837821505688) (lf 1080989262411497536) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6107603027) (lf 3383707) (lf 981879282807029804)) (node (node (lf 96218878664867) (lf 8486529212276024311894) (lf 96218878664867) (lf 96218878664867)) (lf 122610245099727) (lf 3416479) (lf 954862082686713908))) (node (node (node (lf 10805715085) (lf 9150566945342316298294) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 134702523875376) (lf 16711622839) (lf 16711622839)) (lf 16175177933) (lf 9150611964845915668504)) (node (node (lf 12416458905) (lf 126450951569466) (lf 12416458905) (lf 12416458905)) (node (lf 127557309071496) (lf 8560054952304818077732) (lf 127557309071496) (lf 127557309071496)) (lf 2023543) (lf 8855355975473992138780)) (node (node (lf 1315106070263595045) (lf 8855401037858544992332) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 1531270608053633044) (lf 3350935) (lf 1116987273641459756)) (node (node (lf 1062946280693907620) (lf 1117012562409242714) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 17248821457) (lf 125358016593996) (lf 8265096207105371308084))) (node (node (node (lf 1220629) (lf 112155286831162) (lf 1220629) (lf 1220629)) (node (lf 434205) (lf 1130525565817438282) (lf 434205) (lf 434205)) (lf 131957436039342) (lf 6715425576528734748700)) (node (node (lf 86322065875085) (lf 1080976068271767616) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912724033677) (lf 1044939579503476798) (lf 114912724033677) (lf 114912724033677)) (lf 1117028512710705334) (lf 8855446047466539712540)) (node (node (lf 125906229436549) (lf 8265105231896812109908) (lf 125906229436549) (lf 125906229436549)) (lf 1843413) (lf 3490139) (lf 9150611975841031946284)) (node (node (lf 62126769446957) (lf 125352782151780) (lf 62126769446957) (lf 62126769446957)) (lf 1603338648727339044) (lf 9150359763266782461976) (lf 8412724202890844700724)))) (node (node (node (node (lf 13221568645) (lf 1035927976698921014) (lf 13221568645) (lf 13221568645)) (node (lf 3557187621) (lf 2007176) (lf 3557187621) (lf 3557187621)) (lf 1908841) (lf 1035911484024504344)) (node (node (lf 7822230218758660702340) (lf 963886874261880890) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15235375299) (lf 999900282278887444) (lf 15235375299) (lf 15235375299)) (lf 9445818464106941382832) (lf 819740901202378780)) (node (node (lf 14966841503) (lf 1035947767908483136) (lf 14966841503) (lf 14966841503)) (lf 132505178595533) (lf 69826438225983) (lf 8855247897879028072492)) (node (node (lf 12416589961) (lf 8412697199984778100822) (lf 12416589961) (lf 12416589961)) (lf 15101305037) (lf 3359091) (lf 918833285130829876))) (node (node (node (lf 112711552966797) (lf 8412670160794827784246) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 138004682424430) (lf 105015777091751) (lf 105015777091751)) (lf 16175145189) (lf 8486457120597125791768)) (node (node (lf 18790686740) (lf 1080983764853276730) (lf 18790686740) (lf 18790686740)) (node (lf 117111747289221) (lf 828755800662294560) (lf 117111747289221) (lf 117111747289221)) (lf 2023603) (lf 963856087936139292)) (node (node (lf 11476967587) (lf 1080990361923141696) (lf 11476967587) (lf 11476967587)) (lf 14295916739) (lf 3178789) (lf 94565114003500)) (node (node (lf 11678343330) (lf 1035945570495938646) (lf 11678343330) (lf 11678343330)) (lf 1008928926708908190) (lf 3441023) (lf 1026919677798383668))) (node (node (node (lf 14026940553) (lf 1008906380545622070) (lf 14026940553) (lf 14026940553)) (node (lf 1116994424628740248) (lf 1130531061630828592) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 15906480301) (lf 9150666008041444212760)) (node (node (lf 87421711769747) (lf 131948912394298) (lf 87421711769747) (lf 87421711769747)) (node (lf 120410416455883) (lf 104465954029630) (lf 120410416455883) (lf 120410416455883)) (lf 8121147447) (lf 8855392004271011168284)) (node (node (lf 99517413499043) (lf 8486529206778466173004) (lf 99517413499043) (lf 99517413499043)) (lf 9003002017000365523092) (lf 3391821) (lf 9150539918246993887276)) (node (node (lf 11879702699) (lf 8855464099248444571744) (lf 11879702699) (lf 11879702699)) (lf 1859683) (lf 702645109048705048) (lf 8855392017465150701620))) (node (node (node (lf 46732801187861) (lf 123151745286202) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 101165808287776) (lf 35738356244535) (lf 35738356244535)) (lf 62129856913489) (lf 7822230220953321111580)) (node (node (lf 121506840682637) (lf 1026937269984591936) (lf 121506840682637) (lf 121506840682637)) (node (lf 8707854109071898132676) (lf 15570763880) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 25233924214) (lf 8855464061865049227292)) (node (node (lf 12282355879) (lf 8855401042256591503444) (lf 12282355879) (lf 12282355879)) (lf 1843353) (lf 3490145) (lf 1035922480751755308)) (node (node (lf 16174686383) (lf 126452293779558) (lf 16174686383) (lf 16174686383)) (lf 9003074085041039229124) (lf 7527082313574408159256) (lf 8486529193584326639668)))) (node (node (node (node (lf 11074183301) (lf 918834384642506806) (lf 11074183301) (lf 11074183301)) (node (lf 99517816152213) (lf 138003608567902) (lf 99517816152213) (lf 99517816152213)) (lf 66528037642341) (lf 83571339903000)) (node (node (lf 100615985504407) (lf 116555346772026) (lf 100615985504407) (lf 100615985504407)) (node (lf 13758931139) (lf 101165808402464) (lf 13758931139) (lf 13758931139)) (lf 974899) (lf 918820090991296540)) (node (node (lf 53328528777241) (lf 1026943867054456896) (lf 53328528777241) (lf 53328528777241)) (lf 16174948557) (lf 17249018097) (lf 819749694476828716)) (node (node (lf 1044936280432230564) (lf 9150566962934502342742) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14832738461) (lf 3408249) (lf 1008905279020417076))) (node (node (node (lf 1302673) (lf 9150539923744552026166) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 1130514567882424352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16712081641) (lf 8265105198911463276568)) (node (node (lf 10268893333) (lf 123152416636986) (lf 10268893333) (lf 10268893333)) (node (lf 1712325) (lf 882806692772347936) (lf 1712325) (lf 1712325)) (lf 1859795) (lf 1035913683047809052)) (node (node (lf 12013854883) (lf 136347495776320) (lf 12013854883) (lf 12013854883)) (lf 14430134419) (lf 3195179) (lf 918828887084367916)) (node (node (lf 26941055131661) (lf 8412724223781565628506) (lf 26941055131661) (lf 26941055131661)) (lf 53332689952801) (lf 112162266251316) (lf 1116991671687970868))) (node (node (node (lf 12013707411) (lf 1026920779055136822) (lf 12013707411) (lf 12013707411)) (node (lf 532539) (lf 2056376) (lf 532539) (lf 532539)) (lf 69826572574827) (lf 774704901707366428)) (node (node (lf 86871888846994) (lf 131949851967546) (lf 86871888846994) (lf 86871888846994)) (node (lf 119860593524939) (lf 15570616424) (lf 119860593524939) (lf 119860593524939)) (lf 7986798679) (lf 8486466129995403804700)) (node (node (lf 11611185285) (lf 8855473095452583051340) (lf 11611185285) (lf 11611185285)) (lf 14967038103) (lf 3473749) (lf 8486466138791496826924)) (node (node (lf 11745452199) (lf 123153758896224) (lf 11745452199) (lf 11745452199)) (lf 15504023779) (lf 8486204919017992585240) (lf 8412679166894570913844))) (node (node (node (lf 117108525670547) (lf 131948912050234) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015575691422) (lf 1044939576282251326) (lf 105015575691422) (lf 105015575691422)) (lf 1657386792662138960) (lf 8486313007608072929308)) (node (node (lf 990879889489084556) (lf 1117009263874179136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8707854107422429315212) (lf 107764890763326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17249018041) (lf 1116978477548781596)) (node (node (lf 11879637157) (lf 8486529211176512684116) (lf 11879637157) (lf 11879637157)) (lf 52232909840411) (lf 3457381) (lf 819754092523339828)) (node (node (lf 16174686353) (lf 1117024657037197418) (lf 16174686353) (lf 16174686353)) (lf 9003074085041038983332) (lf 810731502924365848) (lf 8855473082258443518004))))) (node (node (node (node (node (lf 1335443) (lf 100059853570102) (lf 1335443) (lf 1335443)) (node (lf 12282405043) (lf 137999716253732) (lf 12282405043) (lf 12282405043)) (lf 135805726941351) (lf 7527091320773662916632)) (node (node (lf 117110136316053) (lf 1008918473160097850) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738356162593) (lf 1044936278015803404) (lf 35738356162593) (lf 35738356162593)) (lf 132507192074417) (lf 819740898383806492)) (node (node (lf 12819112095) (lf 1035945568885194816) (lf 12819112095) (lf 12819112095)) (node (lf 14966972619) (lf 127556100358206) (lf 14966972619) (lf 14966972619)) (lf 2105589) (lf 810742494819418156)) (node (node (lf 11879637129) (lf 9150621005030519259220) (lf 11879637129) (lf 11879637129)) (lf 9224371956933029675162) (lf 3441003) (lf 8264961099116549947444))) (node (node (node (lf 10268844169) (lf 1035927976698970166) (lf 10268844169) (lf 10268844169)) (node (lf 1098977826827436180) (lf 138001058529300) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15638257893) (lf 1026904284635594776)) (node (node (lf 819742003801809042) (lf 1008923970718318650) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 14295867589) (lf 122058139943006) (lf 14295867589) (lf 14295867589)) (lf 2023669) (lf 1026906483658801180)) (node (node (lf 88521223381137) (lf 123153758814272) (lf 88521223381137) (lf 88521223381137)) (lf 8855446076609906966672) (lf 3482023) (lf 918828887084318764)) (node (node (lf 1400875) (lf 8855446079352376918102) (lf 1400875) (lf 1400875)) (lf 69825364451415) (lf 3539321) (lf 1116991671687921716))) (node (node (node (lf 1695919) (lf 8855401025763917086774) (lf 1695919) (lf 1695919)) (node (lf 101717107974297) (lf 1130500274902138922) (lf 101717107974297) (lf 101717107974297)) (lf 1630363545429098538) (lf 1008889887871205400)) (node (node (lf 12416393367) (lf 1080989262411497530) (lf 12416393367) (lf 12416393367)) (node (lf 1712265) (lf 8560145022098342395936) (lf 1712265) (lf 1712265)) (lf 2007269) (lf 7896125283639350624284)) (node (node (lf 1351717) (lf 7896161338824648720460) (lf 1351717) (lf 1351717)) (lf 186922681647172) (lf 3424567) (lf 1035922479140831276)) (node (node (lf 26941055082509) (lf 1026940570264436826) (lf 26941055082509) (lf 26941055082509)) (lf 15101321377) (lf 15435874368) (lf 8486421107193269551156))) (node (node (node (lf 12013756563) (lf 1116992771199942710) (lf 12013756563) (lf 12013756563)) (node (lf 532525) (lf 134705745166440) (lf 532525) (lf 532525)) (lf 131957436235982) (lf 774704904928591900)) (node (node (lf 2214830093) (lf 1026932871938015296) (lf 2214830093) (lf 2214830093)) (node (lf 114912724082829) (lf 8781505956480817807402) (lf 114912724082829) (lf 114912724082829)) (lf 16577781975) (lf 8412724189696705167388)) (node (node (lf 99517413499013) (lf 9150666036628746534988) (lf 99517413499013) (lf 99517413499013)) (lf 16711950551) (lf 3391835) (lf 8486511174787770613804)) (node (node (lf 16040583343) (lf 1035953267077333092) (lf 16040583343) (lf 16040583343)) (lf 1035953273856082082) (lf 7822194189957278826520) (lf 8486484157588052852788)))) (node (node (node (node (lf 9463472261) (lf 981884780365168694) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 16443179144) (lf 12282388627) (lf 12282388627)) (lf 1108013067185963174) (lf 83567179153432)) (node (node (lf 117110136283269) (lf 1080976068271767610) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161584323) (lf 7010483405318030360596) (lf 14161584323) (lf 14161584323)) (lf 9445818464107210014896) (lf 8264961085922410414108)) (node (node (lf 14966579355) (lf 117656200593472) (lf 14966579355) (lf 14966579355)) (node (lf 1712209) (lf 8781695118660283990078) (lf 1712209) (lf 1712209)) (lf 2007261) (lf 8043591158634331406380)) (node (node (lf 11879620745) (lf 116556689129556) (lf 11879620745) (lf 11879620745)) (lf 14832853197) (lf 3408241) (lf 8855256909476329340980))) (node (node (node (lf 95118293082253) (lf 100064014368822) (lf 95118293082253) (lf 95118293082253)) (node (lf 1396180759832092722) (lf 16845832342) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 1908967) (lf 83571339952152)) (node (node (lf 963870386419851410) (lf 1117010363385823290) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 14295801989) (lf 127553684439066) (lf 14295801989) (lf 14295801989)) (lf 2056439) (lf 85770363158556)) (node (node (lf 1008894837821472912) (lf 1117018059967332416) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 6107619411) (lf 3408153) (lf 1008900880973905964)) (node (node (lf 95669055742114) (lf 8855464093750886432854) (lf 95669055742114) (lf 95669055742114)) (lf 122610245099679) (lf 3359103) (lf 963869282075672628))) (node (node (node (lf 11879456909) (lf 8412724203990356328502) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 138001058758704) (lf 12416622745) (lf 12416622745)) (lf 16175177901) (lf 1026904286380720152)) (node (node (lf 12416393353) (lf 1080990361923141690) (lf 12416393353) (lf 12416393353)) (node (lf 1663051) (lf 8560081973902582349860) (lf 1663051) (lf 1663051)) (lf 8523817079) (lf 8412670146501176623132)) (node (node (lf 11611185315) (lf 9150548943038434689100) (lf 11611185315) (lf 11611185315)) (lf 186922681532436) (lf 3506497) (lf 94566456229932)) (node (node (lf 1062946280693907596) (lf 1080983765792981082) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101206689) (lf 6641530511643681980440) (lf 8412670159695316156468))) (node (node (node (lf 29139004497941) (lf 116553870213178) (lf 29139004497941) (lf 29139004497941)) (node (lf 368669) (lf 1130534361910591562) (lf 368669) (lf 368669)) (lf 1080995317645164718) (lf 810733698726395932)) (node (node (lf 121506572230797) (lf 112158642372672) (lf 121506572230797) (lf 121506572230797)) (node (lf 121510062301325) (lf 1071961177267748926) (lf 121510062301325) (lf 121510062301325)) (lf 2039929) (lf 1008892086894460956)) (node (node (lf 8412526040113556504708) (lf 8412679184486756958292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 2040021) (lf 3375457) (lf 1026915281496997932)) (node (node (lf 167130062790700) (lf 1080989263351119972) (lf 167130062790700) (lf 167130062790700)) (lf 13134550210374361710628) (lf 6715425574329711493144) (lf 8486511179185817124916)))) (node (node (node (node (lf 10000375941) (lf 100062672142390) (lf 10000375941) (lf 10000375941)) (node (lf 3557072917) (lf 2056328) (lf 3557072917) (lf 3557072917)) (lf 62129454243941) (lf 83569997725720)) (node (node (lf 7822230220957885309060) (lf 1008922871206674490) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1017928978064244931) (lf 1044936278552674324) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 9445818463007429755056) (lf 8855256896282189807644)) (node (node (lf 8191210140627843104918) (lf 119853881704512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15101206735) (lf 1720444884563640414) (lf 9150395803058917769260)) (node (node (lf 15637881009) (lf 8486484176279750525014) (lf 15637881009) (lf 15637881009)) (lf 15101304989) (lf 3391859) (lf 954862082686664756))) (node (node (node (lf 774704907479523460) (lf 8486457137089800208438) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 105015777091735) (lf 138001058578458) (lf 105015777091735) (lf 105015777091735)) (lf 16712016101) (lf 954846691000483864)) (node (node (lf 18790744089) (lf 119855223881786) (lf 18790744089) (lf 18790744089)) (node (lf 125907840311429) (lf 7010528447911373914144) (lf 125907840311429) (lf 125907840311429)) (lf 2056419) (lf 981870486714056732)) (node (node (lf 12013838499) (lf 1117019159478976576) (lf 12013838499) (lf 12013838499)) (lf 14295916691) (lf 3260709) (lf 1080958476085575724)) (node (node (lf 1417261) (lf 1117010363385987158) (lf 1417261) (lf 1417261)) (lf 1008928926440472734) (lf 3473791) (lf 1035926877187342388))) (node (node (node (lf 14027071633) (lf 8486529194683838267446) (lf 14027071633) (lf 14027071633)) (node (lf 4228341803) (lf 1130534360165761072) (lf 4228341803) (lf 4228341803)) (lf 1080994217999302828) (lf 1116976278928293912)) (node (node (lf 120407194837147) (lf 136347495776314) (lf 120407194837147) (lf 120407194837147)) (node (lf 120410282221763) (lf 1507494) (lf 120410282221763) (lf 120410282221763)) (lf 8523800679) (lf 954848891365916700)) (node (node (lf 125905692565667) (lf 8855464088253328293964) (lf 125905692565667) (lf 125905692565667)) (lf 1540295950055694418) (lf 3375445) (lf 8043744281021662281772)) (node (node (lf 11879702695) (lf 1026943868799320160) (lf 11879702695) (lf 11879702695)) (lf 6913040483) (lf 7895909108658213191704) (lf 954862085505450036))) (node (node (node (lf 86321931657363) (lf 125351036977210) (lf 86321931657363) (lf 86321931657363)) (node (lf 69823350956091) (lf 104465953783870) (lf 69823350956091) (lf 69823350956091)) (lf 62129856913457) (lf 7896017197248293535772)) (node (node (lf 121506572181645) (lf 1035944469373550656) (lf 121506572181645) (lf 121506572181645)) (node (lf 8117504253868195217548) (lf 1044946176573243466) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 25233924200) (lf 1035913683316555804)) (node (node (lf 15503581351) (lf 8265123246295321624660) (lf 15503581351) (lf 15503581351)) (lf 2039961) (lf 3514795) (lf 9150666019036560490540)) (node (node (lf 11879686289) (lf 9150666050922397696102) (lf 11879686289) (lf 11879686289)) (lf 9003074085041039229092) (lf 7822230218754297856024) (lf 8855464075059188760628)))) (node (node (node (node (lf 13221666949) (lf 954863182198341686) (lf 13221666949) (lf 13221666949)) (node (lf 101716973625493) (lf 138004682309742) (lf 101716973625493) (lf 101716973625493)) (lf 1621361844068098148) (lf 918817891968090136)) (node (node (lf 100615985488019) (lf 1080980466318344250) (lf 100615985488019) (lf 100615985488019)) (node (lf 14295802051) (lf 1044923084547358752) (lf 14295802051) (lf 14295802051)) (lf 811091) (lf 954848888547131420)) (node (node (lf 53330676293661) (lf 1035951066443415616) (lf 53330676293661) (lf 53330676293661)) (lf 14027432081) (lf 17249018081) (lf 7822239236948668891180)) (node (node (lf 1044931881714614408) (lf 981902374967394390) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1826911) (lf 3424633) (lf 1026919677798334516))) (node (node (node (lf 1433745) (lf 954863185017077814) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 138001058660388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1974505) (lf 8412724187497681911832)) (node (node (lf 88520954929289) (lf 1080987063388209210) (lf 88520954929289) (lf 88520954929289)) (node (lf 14027366537) (lf 1044936279357980704) (lf 14027366537) (lf 14027366537)) (lf 1859763) (lf 85769021030428)) (node (node (lf 15235080355) (lf 8456585280) (lf 15235080355) (lf 15235080355)) (lf 14698569923) (lf 3211569) (lf 954857684640202796)) (node (node (lf 3020251173) (lf 8486511200076538052698) (lf 3020251173) (lf 3020251173)) (lf 193520556818512) (lf 12214337590) (lf 98964502741044))) (node (node (node (lf 14161191059) (lf 1035927976967716918) (lf 14161191059) (lf 14161191059)) (node (lf 483381) (lf 138002266783818) (lf 483381) (lf 483381)) (lf 69826572574823) (lf 774704902110019612)) (node (node (lf 119857371906203) (lf 136347898544186) (lf 119857371906203) (lf 119857371906203)) (node (lf 119860459299010) (lf 8560081977201117233194) (lf 119860459299010) (lf 119860459299010)) (lf 7986798647) (lf 963856089278496796)) (node (node (lf 15369347237) (lf 9150621000632472748108) (lf 15369347237) (lf 15369347237)) (lf 1108007568553951382) (lf 3490133) (lf 963864885371519020)) (node (node (lf 12819226795) (lf 1080987064327864416) (lf 12819226795) (lf 12819226795)) (lf 15369789635) (lf 702645111867277336) (lf 8486466143189543338036))) (node (node (node (lf 117110136283283) (lf 136347495432250) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819284142) (lf 1071961174046523454) (lf 12819284142) (lf 12819284142)) (lf 1657386792662138928) (lf 810733701947621404)) (node (node (lf 990878240020267148) (lf 116556688949312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8707854109071898083468) (lf 7674728344649111994430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9445854497302812360888) (lf 9150666010240467468316)) (node (node (lf 12416508069) (lf 8855464092651374805076) (lf 12416508069) (lf 12416508069)) (lf 1558297154224275530) (lf 3506533) (lf 7527091336166825705524)) (node (node (lf 1080961229026328720) (lf 136347898544234) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1892455) (lf 8855247886883911794712) (lf 9150620987438333214772))))))
set_option maxRecDepth 524288 in
private def p20499 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13d2334c3d9089116c61c7838a8b5b0e5c08045ab801e00e21d6c3ad06720e122d0c45505f9166603380dc8b2b0d7405740df81ba037c03483848b2704140974107820e04ba245c48b03fd162e1ca82f48b13081c11043c9879204ba2c1c091012e017411042ef80a203dc17780388b0301ec0a8800c8afb132c26282548af70c8c24b4577863a125a0b7c00700c6088c0b7424185220a3c2614239847212d41204575962e19a22a3c5a10a8d14c62d085308aab16842bd45538b5a15522a8c5530aa115b62bb85748abf15dc2b6454d8aee157a2a5c5930b1114fe2c985808a7b164c2be44ff8b6213fa28ac54d0b0509c62c58270894b166425244ff8b2a1292138c54b04e10fde26383f6844b132c11242278996089a1c3c501070d0e262808388871714041c543858a020e121fac4c707e90ff626383fc87f3131c1fc43fb898e0fea1aac4c906a9088e26582228453132c11442218996088223cc4c509fd10a622a81cc86fb14fc29e4287874a1d5a12dc31d05e9015602a85911465062e00482ba80ab290c02a8a03031228da02aca43050e015408c8a4303ba14042818505142e10a412d8515031606240c081cd14be0df459884970e5a237428185050a022cc424b84af096e10245348a6308f216aa46eca55148e295c51c847511a91cb60f28b6c86fb096c2808a4f14ca0df439681b9147d1456214825b142e015452181dd0a2a2374502817f1421281650685010a0a281c0e68b8e91bb2ccc59b8b868a2b283450c85010a06141450f85151662124c50d44299486077450581891491015602a8a43050f284c0c48a5880ab140c50b8a4303ba141446e8a1914a228f45258a21050e096c440887b14da0154537845d08c221f4214887880ab003c0ee850503ca0c2c201846d00aa06040e648dd9486285c46e818914b9015602a831d007523760ee8501141628345028b7f04b6237414381e5061621ec439840308da0b4418e886c942f290c0c38a16943b07842384a1b9416286c12d844316e514565058b330a2a28725c7c1b90e592e36130869a91bb287c5058a050886096c46e4a6d8a0221cc4408a6d074e0e8c438836510e928865258a510a0a28825bfc501141628345028b3304b62dfa5c5c68504f21a6a5c4c1f500912e1e1858402948f2944523844314ad2e160fb804896ff0a1c43948b7885e103a201c5030a0a100a28ac50104b6145445b4a6b803600e2529c50105c116ae2d588ce9473140451c8b3114a5100e0f2840308d92376143887a880711c42018496890f0c2c25b84af03b6121a23cc5030a0a0c3c23c849311ba118446a431f863e012211bc23714d51bee22d86fa944328840e781bd16fd121618284b7095e07740f0846d08e212142074b8383c206d25c0c01b006d2dfe143825b0e49165e2d685970949121e238846d090e103a5bec1db08e12dee0ed848c96f309943d1c25d0f452da628287d383a607440ea81b48da7097c31bc26510f5072602781c916d1077609d81dd036917f631b85fd0fa601c433f46378c6e01bc03986d28c6f18dc03a85de96ef0cb45ad45298a52157a5bac4cf09e5159e2d685668b3f16842cf4b6796ca2d9a2b1c5630aee16e22acc5ad0ab12dce23c88d496e313641d2851a81d7040c0754b6f88322caa2c8c10b0b2116be2d885af16a92cce5998a0296db1404281850516620c2c24b846c8b5312dc25785a896d70c2c1da45a988e211b4215840e8a7716a429d4b69803200da517c01b007516ae469845d119908d611a8a4283bf077c0da43cf80ae0f3c097453f8b5614fa214c429091d08d60f18283022228bc11a827e96c7078c11f40eb81d62d8a5b3c505039e074c0ef813503692d9608381d983b20a0a5b1c50101bd2d860838282964b04345924a3580b6029a11bc23714692d7e2d985858b5a16122c8c5010b212d760ef81b08b2301840704285807a00fc14245278a4e1642590cb2109e12c9628080e08a93133c592423784fe08dc53442818636123213fc281008609fa295c1e708e20114141413f8a56152209ec13d027e130a5adc34916b3157c27a85298a521692296c52d0b5d2d5e08e83c096ab133c28d45418b5a15025a9c4cb16a514b6296859b09e92d4e103822296a3011c1db4b4d969a1cc25a7c4c50a3a10f427f4b4d84ba1d125a0cb4107812d2e26784f4826f04dc0064b4982420f025a3c55b06912d1626d851a8a8716c42a1443b887612325a1c3bf168315642d685708ab716842ad45338a5214ca59fc5570acb16c42b245258a4a151c1174b3d8aae15862d885609677130c1f3c00700120f9a59cc4e106ad259e0ee81ae8b1b16bc2d8858c92b30efc2b9c59f0b4215ca4abc4db04f208b24aac32b068d22464488955082e10744af495592ce10644ae489192b2255c20d895482732224448841d111d04de09b813909852cde1bd8b31166504c61ca82fe825b04c401e812c966b11542894b3394320df450e43b38996058c1fe43b1876601141d84b3182120f2418183b4965f0e742894b2d83c206c2595c4f307da2ca62ce85798b5a15e2593c3950a252c962798b238a322c862cd8b1f8b6216ba58ec4d309e92c6e26a84f496332c6412e82690d552c66360826310f92c5e134826f0e9519a636082670cd12c5619a833700192c4e09d81dd02f52c461d0832f06fd) (ReplayFast.packedGroup 6 0x302a0a1c54d0afd04d60a1813507ed323e33e82690f6d323620d8bde99170aa45dd4c8985320fd2643c4a30691321663f8c3c98f70c242364c598b3a13da1a6c29906992f2e63d8c588ad315a45e54c7d89ae117c28b4c3998fa262a33fcc390cfd320e2718408990324ec22f893298ff09b413286c098fb117c4c14c7b84da09943624c7988ba11844c2496b87460e944b54c7780ea01cc2f14c7584da1b125e5c32d17952cfe1968bcb167e0d1a4d1c3a7134531ce19e80a31465276e03a80730ba927364ed83a3139931c6136868698df09a433c4c6186563182527c4c5149d31b629083d296b70cac5ad4c6b96b20d3a634c26510fd1e8e3d187b898cf099443747978f2e09743d64c65808604ba631c3c30ae715cc27b498988b626222d7c5af09e9318603a8b5a98bf109c1fb4c5d88ba15225adc4d316b514b6267852d16e1316e13487ba8b6f152c2db851898b31a0c13487be98af0adc0b583fa98ab0c7421982a90599314e081804898a309b413286b8989f10d41fb45d980e601d42ec4c4d82be0ff22aac55507d9312e2ce84f0986b1a6c61a4a95823a189a549ca93151a0ef454a4c4985860342623c7b504d219ea622c67504da099435946758cea09a43d6467f8cfe09a43dc4c43885e1032620c43507f9173e09085ce987f0b142064c3d8f4a098c3404c3b887e15da34dc26504da097c34d4c3984ca09b435f4c3783c211b261acc330cdf09a412e866e986719c413187928b2b044c2ca458182c216020b7c05b02dd2f8620c8be096e713645b94c1d89a6307224cc45d09310bc602882f0974304245d0457b8a4215ea2bbc44d0aed30360878c0c980b0e746024b33882e2cca5a2c27916892f560418bd485df005c1774c31832a06642484c2f887e0b32616c311077d14a62948b1c9857134c5ac8bf2985313a411f8c27897e103a612c1150769308e12f825d0be51a7e34f825d04c61aca610c25d04c61ad2371c6e304c622c257bc41d0836230a221caf715f6110c5714c1f85362e4260ec32b06b1306e26e84d309b227ea4afc9870536257a2d5c04b0b5530661998386982f130c1208b2187ca00324b3c4cf1642145a09dc13b12cd30361838383076911a61cb8521181904ce099817a88cf119c023846897c313441eb8be109e530561ce8100895712ac253835e98270cb41a3454f8a5a145a1e6c56d0a9d0f2e1e683cb0a25304625e8354981f117c13c8b9a981b113c2894c0b89e213fc2cd4c0987ba0fda208c4cb165d103620884b10819301e2678516980b115401a82fe98070e342894c0188960fd25ffc38f14352ff62298512968f01cc1a7456f968e15ba5fbcbf716712fee1c88512967b0d5c59e834697f30f742074bf78ac215ba5fac32b17e62cf459c4bf380e62cc25f8c041007e11c25f7c33b17db0a542614495803e0d4c15d44918922142424a43ad871e0b541d64beb8d2e09a44154b3589962cd25f2c36517c92fa6184829505b52f9e46e8bd697cb134c485825d11592f8e16784448d9f2f8c5f285db00e61b3a5f2c06f00ea18ca5f1c5f90cf601c43e74be18b3a15e41f54bdf89a213c25eec4eb09852f6e250821897b30f641f54bd7872e0f4a5eac24716a512661d18499093e126c5e9c44516be145a24cc3a309322f2a5e8c49f068a0fc25e7c51101fa03ec00b803a97770f745dd4bcd841601fc1134bcb87460dfa5e4c45b07b611125e3c455006a073a5e2c2a1056200320c5c00103152f0e0f5847e9783056c0e54bbf82b608a25dec07116612eee21283f49773138c23c4bb7894a15341a34bb58a9a12925d9c44b0a252ec61ce82fa965713545954baf84f615225d6c3d907d92eae25f822697530cb41a4422f89c208ba5d3c2d108912e9628880fc8a4b14942da413f845e04fc2d34ba38a9a0d220a0c1410286130a5d0c3c7076d2e7e02c8326973b02141144b9b89ae14625ccc92904ce1daa3bbc94104ce1dda2d7c5af0b352e5e59484f2972b1de413389448ecb1d9448d4b9384ce23f25c8c3d907e11d4e47c82670ea51d961338764971f11fc5c3c5270b451e362ce8559069116e63c68265105112761eb83db10b108ce13285ee845708ac24e82328ad7007404a42f185e200ec22783268abf0084006437d87c613a426141ef83de0df40d540af8216018405744998abe16e42b5854b08ba111424c851696ff0e7401a810096e72cc41d28b6d8aae2d1e58f8516968309943d449518622254259bcb3704ba098c130815b0cbd2cde59b869b04ce056c32e4b3784d209bc0ad87248d3f1a7c134886e96670f5c1f64b3186560d22537c32b074a2d041a44a6d874a2dc4534c3c10ada16e2532c0830445298e0ad822094bf020c127822294bb099443c4097899e2dda049c0970002024a52cc45d0a31295e15483f494ab0c2c2374a5180a20c9a2aac5550b0d293e28e85129497112c24b4a4980a200ea523c5590af20fac24f834694870cac51fc559068d28f61998354947305a41134a3788660fd2519c4eb06bd2886275823c943f14842894a1b8996144a50cc559074a285e2b883be8ad30cb45a385689423167427a4a0d82420f0a505c08b06a9281e1f083df001928161a4834700da0a6408082ff02320c3c1e14a0386660e1246ec12b024a01223abc08d044d167e2cf858685cb0c44172472d8b3e)) (q (ReplayFast.packedGroup 6 0x834107800c8a5714ac02a4b23899e2c8a6e3c04308e1153e267854e9b8b023466b4dc390fe09ec416496d874a26724b5c96b12d93706440825f0f7d335e5e68227041200323dcccd70f7136fe46b846111a136f604682289b7713ac19e820f0985203e28c880f0a2d287e1cb8a1e901f325413b88110746203a6dcc123022d36de01a8bb09b6b020c114497784ee09e4406461d84ea18724b6c96d074e25da6d9c86f04f6207a6d8c27904ee206a519c0d7071502960528a329b5f246c1d189249b5b017402f84c29093133c4244a6f80e629ba649c041008a04ba093c127192516861ce85a09b57142c07d4da987220e126d3c341070d369626889b49b471df413d87929b43116c49c4d9f883210743fe4449834e0b3c2244d9187b211126bcc4d91b21253e168894e93370cb4195899a863f35e418f4d9d84ca20126cdcd8d04412406196832b1201366614c8be09b2f115c2894d9589b2158c28b484989b2136c42443b980820ee20e2c41708b6071267ec43f19f9364e27384c316430f8c590425b889a0a9c12d4d4787ca351a6c8c561065e0e9c1ab4d8f89b22d142b1c56306ad16be26785ae9b1b05440b0800c9b1713a40bc8d8987c6103a6c3c4590819361614d8cd3183d0df619d837c9b0709943c4476d8eda099c4974d759aea089a0a1c29b183e050c6094b2b873a03b417b458f87b22caa0e2c1c50b1e15e42c28bad037f06fc6b74a1189aa28426c0c1fd064a1242594c4f116522eb26bdc5790ab22eb46bd83489aff20a4390c2670e4135f6133871e9a470b3c3344a6989c2080c252437f85a20dfa388cd230e21146e534851a9a330e7468c4d7b80da15560a38226838b0f6423f81bb038a15546b74d7984ca1c5218fc31f0f7515be26c845d0ade0f026bbc3a3074a266a6bac06d166135ce49882650ff50a1e1d182869ae3136426d87829a570e8c69545b78b6e35be1ec84469adb09944964d6b84ca0c7e135874a86270c4c18f4d6980da0d3a6b3c3a10781359624b818f059903f607d80fd002e02526b1c4dd06562eda6b0c041076d357e1888a0c96472c8c27a475f9212099c3af4d5d80ca02aa5fbcbf7077d356e02b812f008a0c9a6acc4391aa9355e133876899d715c42d98cea860f0c1c16e4d5582c60fe26a9c30105b9349e22e8d269aa302240b682269a9f0b0c0d04ceb89b20e946754c7d874a31f26a6c04d003603fa59cc32f07422ce26a5c17f081d07b60f6847e9a930ac41fc4d1f860e0b6a069c0d31a3d351e0b9840e9997112c6654d4588960ff25acc4d516b2304a4acc95909e9013607d80ff009a00ea00ac015033d350e21a8cfb82ca0ff2151c2a307f51c5e67d871694af10e452b4d41860e0eda5fac3a517e934fe20d8c0a9a7b133c26a84d110c534ee0b182269a730f6c22d84469a6f135426987829a6b099c382470d8e1a099c3d74d33881e10240bb846c8fb31f643f583a10fc51f661d283a30fb11c5638a82670f7534c626a84d3104134be09780fc996f03ec07f804d025d0bf665b82fc946f112c51b4d2d85a2126250bc3a1142e2c42695c3a5120134a61d38c069a4f2e3c5ba4c8b88a2322a692c1810819348e13582650e850dfe197837e9a4310b423c4d1f823203ea68ec28d05bd346e053835e8dfb1bf4134893c9a33113452749958746265268bc27916e13456426891b04f22742689c4e907ca130a4d4c3a7074626a2688c459081a061c2484d0f874e2682686c3e102a60fda676c3090921339613686ba96bf11846728b5f17352e5e5cb8bd88cb3196466fc26504da33b232cccdf0cb11c4e3db82670e25341e0df8c1e99d7145c67583be99f70994683471799f61c5a388c7110f65342e23084d70a2d284610185971421342614d8a469a0f09ac3a6471184ce1c42387c7b104ce1c3a38cc71904ca09ac3a747198e32099c3df4d0584ca2472681c265124d3406038860099ff129c2548408997f2dec65f4cfd88b2124267dc2670f79334e669857e99f30e9428b4b6f87ae13445b74b7b96f6125a5becb7d092d33de274823e99eb0f74679c4e919b133c628e8cf0971307f45c44cd799ae1efa21dc31d087533c6272843d19df093423c4ced84d6197a675c30f08b2123232cc65904ce19c25f6c29317d910862108ccb19d310340be849099cf10d42464ce587b611842224ce38646123266fc26919bd3386184804899bf09bc3844cdd803200e266dc1eb039933660bc840e997b07e465e4cd788c21eda66ac0510071334e2a6834e99a30694667c5ab03a5333613286bc99970f7421083f68ce719cc13487aa99930c041848492998f0c0416d4cc583f2125a661c29b12a933062738408997f0c242384cbd82be0732369c6d30f4532ee08f811b0c7d32e603e800c86ff0e9c1bf4cb785c20c0417f4cb58242047c2ed4a95952a1aea2efc11f0bbd26561d28994856b0e6415a8a0a942f159c50b4c6984be31a2659c009000a0252658c035195f281427b4cad84ba1e82633c79d04ba1eca3cbc79704be319a655c26504be21d2654c26504be21ca3cdc79b04ba1ec2653c26511f53296132892e9947080c10c4ca1899e326a64fc33b0019327613288f4993701cc5bb4c9983f2074a64bc30f1809325626d82790a31324e0918048940b0e742ce85a50ab215b45024c9185323012605c3db09a2) (q (ReplayFast.packedGroup 6 0x2c8a4a9c2991c0d204615e8e348ed313a4411825d1021133668187f30ed2139c4d584cd096a13d42ce85591a7601b40468b3112f51da6274885509ce26ac4eb8acf12f61da43f9832b13ba0f64508476989d2215458d89d7159e25ec4e284e71356133425a859d0af21da44ef841d12a62eb44ee4953883a0cac0a3822700da1e323b4c58509ce26ac4bd832b15be275c1c882990536254c226831d05ea30144ee82cf0ed219a40d488c095bf15641a3897a959f139c4d58b1d0b3a15e425984b51a061fcc0468227028e38d414c8b9113b927164e28d030fe52716567859d0ab2271449384b5044e056c6ab49c5938a01b40468ba912f52b3e2738b1d13552b360b3808f044d187622a8db68c0712fc258823a838f114c0af8c5e8383180c30e827904f6183a0dec1bd15be070456741bd838e06f45664ded8a160402245c1db0915157e17082db071e0e1a202c4051bd9030e06183ce848309042af4e7f889a2f3a5a0cdc104ba2d0273ec25f10dd39ee12e89288e9b1d3412e87389cf3113c0fc8e589c5f308c13082670f25218e71788d304ea218a42ec85d126209d44654de59bca209413d88769bcb09e413b88129bb738bc13c827710291c8e391871d0e4a09ec3a747239bca1c8c13a873a8c3b180c30e862e8c1b17cc13685d4826704cc0d246038c0618326d8cdb11bb5375e12e87288c77243c31d4d019b92288263bc3911bad308e132826b04be1c924f2c39d05e917c6611860f04ca17c24afc95f13c919f62ee86d100e619f2301c6030c09243e63b8d010d0520fe41f88a304ea23fa458c8b1109609d44874e7782f2068a73ac311078539ce1228b529ce314240e84e6f83f2123a597c455165d39b625a84bf081139ae0c4840e984f12d46134c31857e30c2734c4e91ccf05e4732c40f097e08ea731c44119dd398622883f49cbf056c6da4a4f889e293a715c009067e16c471583849cbb074472dc04f007139660ad81cc9caf12a42538cd89cab367c3fa841b0fed394e2bc83f29ca310fc0fc85769a0b34143f642ed85da29aa727c7db04ca240a4c3c41b0c9526064c08991082e261a726c41b083a25f2725c97f083226120bac1f502ea068a5e4c4e90485152e22d854b179139261958d7a99b7069c66d4e4783d614f2308c61104ba1892625ca47189539162178cc09c87057c720c45307ed33be2728cee99cf112c6734e3f833a067c015825498071d1c49981a910f12dc626485011805158e1d18c0680970cac26c8b71074a158a007c00f0095006600c8a489c7b294c14680549c7711742234e39861638b271bc45107f938d61cd83549c6709142c4458b8642162a718c4e71a8e36240064e2f927221e413d8826970f2e1c2414e2d83ce11b2715c10f01b9044e08980ac9c5306e40f74ad98dd2177409086bc8b272b2c1f48ad880a7014c2c94de187ba108c1fb4cb7996e1bbe08280fa80c301846f0464780220252311c053025d175e3118121023e175a311c623023a1ad22f1c5e3124e18bc08e86c48bc7178c377811b0c8d178e090811f0bc5317e1ee8c5e9c4f113c0e64e2580b602aa711c55917e5388604382288a5314a44aa4e1f84a2058c11084b5097e11e428483f69c37093c70d40799b96003403c82229c3b09e45914e1b8896058c68683b307ee0894148801f00f20032705c08d16a52ffe39e825d0e4d2ebe22f841b175d152e171847c8a7b0f6429e854b1c160fb2528c50117fd0b9e1738a509c0f381c5a54e1981ea144a60cc38d1831385e26c852516e1385627783789c270ab451b4b87970e13ca708c4bf096208fa707c20109fd1e363c684f09c1b081413a822c9c1735bc0a381a70399382601c81d29c0f290c2ce4c1188a630441fd4e05855a2eea701c1410369350e2158d428b4300d42d04d8b885e362a12dc39904b5315e22a8c5685f3099433741d5872207520abc45302ad0bde17c851105ed004e00981369c0307e40ad81a4902f20a412e88169bff0fd46868bc49bfb082c111469584d21a525bec69504d220a2246cb7d091937ee01f804108d937e6021804508d937de11e817f048537d604d823e9a8707d42328490856f112c15b8d428097012c01d4df387be0a941fa4df181f202bc0684239847205f41fb8def897e12c411e4ded880e130a301c2770c05045608a82829b8b0ae46e2415787c2055c1fb4135826a06d26f5c4650369319601f8c649387040c07049a9803e02524b6c9a912da270a6edcddb1289369619d82969837306c6d24de983a2074c0f981b48e0f09743834cc999920152627c44b189d379e5f8849099db0c546764bdd8a022f726f2c27904ee1c6a5eecdc917b90c0e18183b69bc7020c0974da784ea1e420eac0d91b4d06c60ea81b097bb0ce45ee4de1821602a26efc25d0e7526760858061014d253e4ce894f136d2c9600580070a020384592804514a7294c02a4ddd847e08ec6e8c11101510ee601e83b89a8335041c547799ba21de26edc8df04ea21aa6ecc3a310e5347e1c8834101b2376468f838a9bb30e441c380d90019375e06b83869993332416e413f899e04fc5a5488184c2099c4404dc389d237242614db19b62370a6eac881035224fa2cac59501a1374e1998da89ba327fc0d488de9b9f0fdc25f83df07c2089c6e6c07b0019372e104820b001937161528dc49b93) (ReplayFast.packedGroup 6 0x24c209dce9f0dea1a9c37386f308361bc46c584e902f21aec7528207048a277411f8663027608940d4812d0bb6048455a4ea584be19ea751c25f0f69089620a802b044a3a8a0f3c17909d2081c11d823f02220a0c0f38a849d473a8c04d800c9d4705c40a881a0844b05841124ea19252097457b4e9f84c63a326c9ce8d04be311a648c33b1b2516b608e8e748b2b3244523433799a638d200cc20b072e04a42d68469164e0064007859518d90cd60d485b682cf1174723415586aa369c19b833502ce05540064e9d9b6e072a18ac31501fd120e2418c04996f018465b4cc7933a32da4fbc08d1ce5076e0ed89f68713381c113433f87120cfc663427d828e2eb2086c10d04f93a6e0d381eb178d3a6620e8dcc9d2f0a6464b83c29d2b115401a81d09c8f149c723847e971b113c5c64dcd9a12316218ac9c302010b560448dcc83e700d44e781f303f60e745bf80ff18a60c5430e82d51a26001c4e14ce38a42338a179c2f318293a4e1958dd29b4f369c1134e91811a1d5c2608e34947b0e3451e41ed88b607b25c7c41b171d369e26083549a1f056c3ab4b8f89a2116c5c743ef893e0fba4e7c035139d0f361e6828a9717023471a84c104452ae61878b8695430f5c20b83ea88fb116c39c847c9437002473985811c6527c60ee81ca8fcb07740e647d98fb227c43f24a0181c203e24fdcabf08f62ae2425c4d3109527ce58a83548dd71404261834186820cfc00646af897a2a82098c45502610d262ac83488ce719cc13286ea827704ec5ae823a8b332e2c2cc86ae93e31fcc1d387da93af343c4eb473985c611122cfcc8d0b3e34e203ac9bf0bc201d42ff466b8e721ab4130866a8c7727ec500841713e10e564f98a1a85f714841ca8321092e0bec027863a82d7114c219816b02ae2f12669c4c1066a0cdc6c6875697030a6c6698ace8daf12d425f840a8c770bec5c082f485fb00d422a82fc81830304096455b8ab62ea20b5c16b07e901be487863b0dae01bc3eb4d01897e12f4051806a82d7281c0b583fc96c737245b14b8b8b322e2a362c14f02ba00322ccc5991b4e1b125b1c4eb16c634026d3c27b0d0d2cee13c82770ef52a966d387a8954301ac590489b913e106c44d469995522a841f48aa48b3309dc13a869881bb166459d80dc9d1f1fb433d811f0f693796090811b0d492e16496825d118d090e0c482428dd709b4358464383e22e122efc5df12421bac08d86428c8b1914316811f0bc131060af8c4090bb10d40af8d448927379442e42c9891e0b242494e8d90ee397e13486a69caf12d425684bb0982380a0a0c4bf096a12ec260814103ba2e0c205484b89aa133c4254e2f9092138443549d192da27425c6c43d171933e626c8cf89c5710bc72b4e1f85ae38aa1e4c109079132f60038cbc989b11546264a5188aa2942540c4e71501122e0db8e2e80b3016424540c3820a030a2c5c24f1cbd02fe226858a80a702fc0294d8989ce3622173c30105cd30de1848c369b0310fc6c04c1b89de306a09bc44d026d280e1c68a029bd310dc70f4d1f895e12dc176c40f08cd014602882ec9a27113c6f44cbd8002347a0b7c00102dd306e2678c1a8877114c65e420d841a344a09bc51d087504ce09981a2803b007409b44218632112c23184209897022c03e8b208bbf177c08e81210d7d177e2ef862a96af0a6c62545738ae62d5a631c28918c532e61958a04890707ac1878482980309d474442b588a20acc6f98c01097a0f8471a82b519712ece2638bb29813138c604817f17f10d5e19584d309ea166c2b083569d1709ec1028e169d1308141174c5f8872317a5c7cb8f09e53a1e185846c989b0aa45fec4391899163628c858d09011e36038878c96b7131c5fe49fd80e22d6a4fbc1e5034527ce4f989f708c227f24f9c45d08be27ca50dc9fb1402116c4ff40df81be0e221d7c3af18ed0bbe1778a1a9d0b142c1288479096a088a51bc2a9146d162622583f683c7078c0bd424984921622741c14716dd374e1028596880f0b3c6e9435d86ba018209ec179080e101409e8210892b12541664e8183ce045273fc35d022539be25f820f041a2f146004e3780de01cc3594b8d8a3a39ba32fc2a91c6d19765c6865f04ba19725c6c26717191ce613782630e71381e00180070121327e044807b164119f633e8c9f00e201d42fd4c9f8c6a01bc3e8438f85fe0e3c17082f680bf017c64f4dff940e05a41fd4cd5802e33526dbc017007136d62658dcb14a6130a6abc977104127864b689e09a930eac63b4d3b805610bc0d24d03889e39fa67dc24f1b69338650383f897b715e42a08bdb07d92c9e2268521164d3266227815d1931317e6ff8d0d140e2f1467d4bab9b96089a56fcbab07f12b3e14d83ea848f0f742128d48844b081c123808504492a160bc8c42950713dc05985330b492a061f18408942307e4227857a8693126c1a449dd82b638ca4e7c45503a51a8e134825d0d4526fe4df807100e61a024dfc6d500de1f520dec1e519c106e60de8a85150206e45414131863604c24dcc3a11371265e4cb83a5137d27064e08d77139d043e08780e0847b12cc260823c938b082c03d8a3887f7114c1fd4769849e3802266c06d016908ae2668769045609ec13c8874845713345a5859b0a8608ac3b449ab9172097448e413f84f6081409f497b84e6)))) (q (q (ReplayFast.packedGroup 6 0x99438947478e8e098443c4a8588b22f8a521c9dd07c9286e13486d09417097c43c466384d2099c3314a0384c61aea4ebc91d04d21b9a4dec25d11512696130887692f709a436d491184ba232a469cbd507c9020604088d291bb232c12e893091a7234c132825d0f3e2774133873091a721dc12f87b513ba3a9a45dc8bb04ba247a453ce0b07c9020645384190102099465689dd116709741338732914f1064040887904be1edc4ee82610e8d224613287de8fe709a436e47ed84de1d1a3acc93904ba234a30acdb703a517ae30a82610bd51c464eb89bc875f0ce41d746d98f9a1fb460f87c48daf00f46b0465d84d21a8231ec3a71221180625e8c4b1021160618c83250091158e52185b2880f0a644aa42878e32122c38882870a9d100e4b58c0687cb1974134826f04c61c921aac91d0ac6244a140c2670e5d08362018405011f1434283849680ff023c03f41e78a42113414040a9899e0e8c4ac40218a22142c247401d803a0d5200ac021002902060548081150a116410681e704830e7c2a78b4083cf2a14232841519e612f40bc809d18e602947188049171200941928581033d020620a80a9010228441068659015210540bc8081041a28441918d43013a1c640f383230a4204545f341e7882a05e404e83750646350c2908be711ba0e7c2a784590dae338c6c08bc900c2340a04ec4630819020620380a90102027410681e70f6508360bc84e9040e091411f82410475079e0bc841514061eba04ec081080e1efc12288908103101c27481790102180404e87db0c7a269410383e5048a277409686d904762d743ac88a7023606a455a409d880e0834300809d03ce31ba04ec09d07ca1fb43e68a8508b222ca300c09d080e083404086010fe6079c13486768fe72a1450d845912f51806595820c8103362c20a80a909d205e4040420d880e180410681e70fc518060f387f2841b101c5b2809d163a16942b6820d1796079e12281e6841b362c27483e50fae18042648a0b0242359c3f585010666083462584c296cb362c20a80a909d205e41258c9d005639dc0d081f91b1a1c62203c265013a2c5c5b28905120624244788b4b04da167435a8585150a11642a78d91073e101c6954b65962e099404e8b2b123a24844798b4b0b3a166c2c28c51150a11646bc854f1b2224441cf8406965710540bc8a02962f084c5a04a039696166c58f8d8719f122ce5a5859b163e16742c28b230a9e34a413b839f117a22cc6c882cf1405286e0bc8b4b0b362c7c6c58895150a282c22c8bc91646153c2b1806104ee0e7c60c88a4912b097444a49b38d7609bc3a2489183ce1efa120c11105061194542409d89de0d0c05483791b1605e427484150103092c0158c9d02ea39dc0d08d8d048202040fc8658810313a45b28283013a08fc06880811b911dce12f88708483092c27484151ccd02a612080a9083a106449a841d083209946cf89dd04ce1dca1a5c29f001909066fa834b01520904378c41d0de230f2120c24504811bc620e8c7e8bc309b4360434b8152106420e85e10de2367c4ee8773069609bc37c434b89de178405486f11b3e0914103841d083226cc58e859d0ab2316c5f28e731c16088450d8d9b00da02244c2815116ee0cac66189c9069622441a082d705320c6c59585b08de302a420e85e1083238e22f0c0a9083a17843788c47162e1f82623cc5b06da3ab437885e10152107458b8ea08de309b42f0c0a9083a1784370890b083a0f9437845e198b602a420e8ead188e178434089dd0ae9178620e85e118560db436a4c47815210741f28eb1188e1eea758cc5b1d6202a2759c2650c593ac61b6841d04ca18b461588fa9d5b0dd462dc0a9083a106462d8eb104da3ab2758c0a90832107462d89b30df224d4054841d08322c742ce855904ca367c739806d011a2cc44c24ead9b3e277413787729c73099449a4c5b9c7202a420e826d18b62c5e4ee8b169d431f544fe85fe9d3f0e941ab4a0b873613046e482af141538e671c80a9083a2d2c2cd8b1f150a116474f892319f2242a74fcb230a9e09dc45f83a5115938e6054841d0e0237d6054841d07ca1bd2653cca70fa91bd637a8d9d84ca311e12e87a48deb21f412f87ba8de309943f0458180420b3209dcd9d128502a60548365027501fe03f800c815302a4496858104d21bd2054c41b01521604378826d0fea277474f40a98b0204ec1ba80a9188e35b637986ba988f160409d83750152099462340a982f213a41038245047608fc08880a900b62d4a64ec20f1be916062c08c9d135e2c742ce85591ada1fdc73982451c1601b4598897e993b106c75047cf993a1f3a2c0c13b0b0238e41b688f49c7304ec2c0836d1c5b097444c4e2b84ca189a2c0c58107ca38ac3da8c2b120938ae1f28eac8b0304ec2c083750c4d16061f2858104ca17e22c0c375027704ec5c243e589d22f5410384151ce6286c1228e3302f2160411d823f1b123742106c4c90a020ccc1068e35055e0a9c14f8cbd001904ee09d8eaf083639cc4ee8e330b02362c3b5826115ed090620a81791b1213a47158cf3150a12dc25f83e50c0638e4716830518e6003401281a104820b32757cea31d5b099412e879e9d5701f44f94ea99d4e21da751cea310ed3a9e13087449d4b11645914e9f84de1daa379c26904da1ed2112c92b14b2) (ReplayFast.packedGroup 6 0xb546e582228e2b10545408e6d05aa088a389c8811bbe1d3a387c415081a12440bb85808aab221c44b88b9183e22f2296c3e50026322c245870b09aa13d42ce85790b0a1c3c133825d0e461cbc39a87310e7614b42aa872a8e1f0f94009870b09aa13d42ce85850af2322c38787230e861d143a4874f0a5a15543a0470f87ca004c38584d509ea16742c28579191622041308ea90d5621d443d85551d3e21c22aac41509ce351c3878299053a0aac5c88dcb05aa1552387c31d089a279416682cf1a223642385c70b04ce097438d470b900e098438e4707853a30ba245cc2309161c1c38446ab8e7e0984437464184c221b21c4c2090711162614d88ee82931c740a488248af7058c6e78589097e3542205c4d309aa210a1fac8e904ba222a027c44f009d0f8659581cc85cb118c024415982b22c52016c02d05a20b921dfc16319f50d565918c0706aa09e44ca884e867b09fc24984ef025a095455d869b1d1d0c7e4e383a113610bde412825d10250b7e16f825d04ce1cda16fc74b04c221f215fc92304ba22fa15bc82f04ca1e42143c34101b616c200cc24f0996297c0418cfb09760062141c4cb02b6093c73c8141044108f65a68267134907f66c1882483ef09743da418d9642102a020c04103fd05d6667819e822b1f6c59887cc804f07dc01381a481030acc7304013810204540ba82ad04ee025c15b81fd010204541568097002605d413b8714812f058c04b4175822a02040c6841b055a09dc15b8174831b004c08a8081055a09dc6b54115831a020411e841b022a0e3c15b87d0822b02041c7823d0836063408a808105ee0a0a11ec18d0026020411e838f0fa908f6040838f0102004c08a818d100a1f8411e871485071f7c4008713047b254c13b418d847a063420d81150026020414182871136106c12e88f6850f306c27a859d0ab209ac5a38bf305321d7413bc45317f908f60c6811504ca106c0408415056e306c314824b0e5a16d40ba845302be317c01d809b047224cc1398a59127106360098081082a08f4141827704d6097c132818d126909de00982831326262c63c8b2311f609dc44f42838102071c611423d80260994141823d11f50a0e00983750c5908f61328013022a02044a184151ad6114c721826518be18b4125809b1bde248c4858273009508661ea8c88822b0d9408a418d89a213d42ce855900e62d1c06c8299028e0ff42298736822b020400982b7022a058c0af818d0e2a07f620d8712831b020408a815f00260adc6b5841b02e90456009808106d60adc233818d022a106c0fe8e33082a197c1ef87a30fde1f1c400845d062234b43f3871308a60ff462f8cbd057a024c33e8a9a83fb020415b8415022a106c1b5826502ea114c1fe82990c5223dc5a3854d0b4a2d2c49c417584d6097c39941159c66004c04084150cbe06341ef81fd08a60ff462f8299022a1f543f8880504321fa40ba8b3e843332f46424115810207f42298c5f082a0ff414c80130cbe06341ef836b056e097c132826d0432045426884f50b3a156447d8c131231086665e86aa83fb004c18f418d8102105432f82b7098e390c1fc82b1054238cc5ee818d083607f413587ef0f461f1c3f38d2d100107f65ff87670eea1d8c6968770831b0204263841507ee14141fc82b1054236ec5e281710cbe2f7416f8e330026390c56d8d6b02eb1f243d182d10fd104563fe898513f22724650865081b313d42ce85590a82321c10c40a58ad626a41fc4097882a01fe1fc8adf07be0f8403f401d807e011c1934013882a004c5088081071e02042258415002615ec1918ce31cde14845bd801d098e148424683090a56287c32c401d83fa112c62f84e9199610840bc818d012e0122000c00105722ad420a8df3098e0fd425e84b70962007204bc09f047d01461a38c130d462402009c081089610546868c5f0002004c1568b1500a201ae03e8e348027020422584151a1a004c62081f902be073403582bf17061242035c41503ba067a01dc02b04960692009c4ef01b20de427780810026112c62f8051082a029406c8e6f048a0cf40518009000232f408a82bd18e6025c036806b01aa0ed45b580411926339c01d8dec812f122c6118b410e1e025c3854115814613ac6a28df7032230bc18c8c2518e5029620a8e6f0896317c0518a21001200045b1833d0506045405240d980a202042258c5f082a39bc015824b16ba026c03b817501a20dac091858116c208f411c806b0922036422c828680a30bdc27780810026112c20a83bf009f31040fc815f03a6014402743bf810219641c7c1631c650bfe3ce82770f650bde04082b7882a33d215acc1b09ea166c58f87a30fb2153c2d78d0b0f7209dc3d040a9877e02a43ec83a504be2292027ca6b009e379a154c4f50b3a15641a78c44806f2d2c2a7859d147e25aa009c2a908960c7420a8c8b0cbe0adc5fe8a3707be0bdc01b82b518be0724737837900263154639819115090bde22582f7071e0bfc184850b19cd07260158c54806f00dc0e48de680270de451b83df096212dc25e84c70146004c62a411f95b2046c08f864096bb10541038e1a965733740e74ab5882a0ff41fb82b9140d2a162758df716c604521f3c3e71b590bee0f3844d150a0bea4d9c66313650c8629081e7089a0c8465f82fa94172ad450587b6956b)) (q (ReplayFast.packedGroup 6 0x1f2c0a187fa801b003404c80a90832034665687b6815307dc3cf409981321064050c25f14b9026612f826510ed008671f8b130399003618c809d03f200540108037075e003201bc04908ca1c3a006c013013a09fc18c82dd00aa1054277844f03f2005406d81470042139c0a780511422010c0da81cf0152116424480370142003201bc30f073e00dc2a78098814310542548d4b14b500362898e1901de045c050800d04223242054c01309ce0c3c20a8cc1097a2c84050835f073e00dc267809989aa0ada01bc4f512b216742bc855504be1b643d1402186320084024846502ee30fa010c013013a212c20a84ef089e07e400a80db028e2844187804300420e4419c80d7073e042407d806d09ea16742bc855912b2155412f811480430b1c04e8015082a13bc009844f03f2036c0a78043036a073c18c82dd00421224508884b09ea16942b6827f00aa0ec41878051006e068c12a80d10a2603bc6dc80991642103c11580a91681034620a84a70952103a01bc09d002a10542778013089e07e406d814f008606d40e7831900420c3c508817f06f21164009827f05ba01541d88043024e03446dc809901b2143c09e832914ee124c5a0884b09ea16942b6859b163e100c054880f006e0a6c47240218632105450881f90042349461f83b1002609fc277817f06f2010c09380d901a3042c07680d081b303ec05e8db880a300c464c4015802a027420a81fb089e00a461a815b0bd5005600a801300a2011c04e844f082a0c640fc8e5119da124428582f508c60a7415580d903f2105473c815b17562c4c0ce824f1c0e06d206cc319082a02740fc849108c6116402782e0802b027420a80510632113c023801309de07e4508804f01b2125c24885af0056142c22c846306160c240bd87691a7a30bc71f836b0532005415d828f028e13d41c282a9179616742cd80370af22c7c6228bd106a9014620a809d009e01420bac1f9089e05d473c404f838e31340274051813a07e420a805101b20c7424882b51cf2056c1c48b82856b014406c831d013a07e420a849108b228445e58093002613bc12a812d1646153c2cc81c1073e09b417f8269152601c46d940db8fca38fa06cc415013a036c0fc844f00260f8406c81759626056c0ba40db813a07e4227841501b2132c73c815b0282185411340d9882a027427781f9089e004c12a8cd1028e2f2c2678b4b0b3a15e462286730cfe307c36786f301b219ea028c09d082a00ac3b48a1109de07e4227801306d6014435e84ed0bd616bc1f0815d143a06d424780210086140c28383b701b62f2c34d82b48d7b027402881f9089e16bc1f08deb03ba10542064051813a1054015876903f20c74248845900a20b865e580dd8d7a2c8a06dc34101ba0e1a028c31d06d6350c024802b050e105404e844f03f2394418e849108b2142c009884b0ed2284406d84f50b3a166c2ac8b1f05c20bd414c8bcb00a2100a143c31d0e0d036e04e8e5103f2105418e84910bd200cc227802b0bd6053c22c850b0ed2387c1a086c5050e036c2af839f0a9e2f2a2f5c7e5033d17a60fc844f03a6073c0a78dea8b5f000c0a78e088b4f376c43145518f5e102e12e879887eb22cc3a3428b89a2102a035c41505150006225839b1c260ab400084bd00d6281a04ec09d07ca112c20a857b09150a2e0b18dce8363265c1d189a2813b02741fa828b06da06c2145c09d05160fd646e84190eb10a2e1f281b10646148404e84150d7a17a45a58b230b5e16742d38459073e15642a8849117ae07ac08c836505161aac754841907ea330c48345e98d7a105475281e683631cb4009809d1a7a09fc35e85eb0bd22d2c591859b0b4a150c2b681b1061e1cc47548b9908c238344624731813a106445d83c302421d1a0d8c23d082a2c8c22c849103d62d2c2d385510b5e027420c88bb036204641458746836306c439983bd0e611cce0d881eb156e0a2c601473195ca2b140908c028bd7004c38545e98bd6106430982610bd11cb6009848b013a00ac12786bd04fe29da38dc24f0056020c1b58df08e270c7414e82cc8d7b004c24984191bb51a4e5f88d808ccb1a4c33282670d791a4e13487ec890f209c1348692813b02741b68713002602741f2848b011a0d8442584f50b362c7c243841519a6204471a82af053e335c6748d8d08b232f4591854f101e1c8c695858184c221d22bbc08d1716088c296c2af053e372a243c3e5013a0a9c2458337811a0cda210cdd50e9d0cfe398816102a21c6a19cc58101ae0cfc63b417d875e0ce40ea8d1a813b0f9429683970a420c8c20a809d098e112c2108ccb1496338c5bd8be702fa121c289409d80260f94296848b0aee0d9442583231a86148420a870b09ea16742cd85790ab2161458f87130e661cb422c839f09222f9c04e81850e6d1cb65aa8b450e591cde2318e6d19d208822bbc3231a86148420a844d03ce15dc208846304fe2f9c71e8487030e30ba296c52d1996058c245452d8e2613bc1f280130a5a1c2c26a84f50b36150c2ce85850ab215e4245873308b21c5439b8a5f06f11cde26a820112ae08b4396cea90d561cb43914731844208a40448dca8e2b10542738d470e2a10340bf87308e671c2c5918e1d0e46124c13d8db30c8221ec6838d6e8e631054397ca811cda0b54113472d84f6190466188708e37) (q (ReplayFast.packedGroup 6 0x105409e822700da197c0ba8097002607dc33282770532121c26a824106ca01ac58e859d0ab2255450d88f6848f09a42ee4241883613d42ce85a50ab215b41a789790c6a25242d686d083ef071c1f240b9800207dc37a80b906da0d94009800103ee2e1405c8be505be056c12082471055090600081f7002602e45f2825d1032235444f88ad16360f64195859d0b2e15641008d7483ef02e41b2841d00260bdc20e801309aa13d42cd85430456231443b81cf119502e605c8013000207dc415825d10310846000801317d507de009841d05ee02e605c81f70422000416f858b0de908460008b1883ef084405c841d03ee162c11e41f7883a04560fb8e8c817302e4120811508320004467841904b7097449a41158002090405c88c704ba0452120c0b915ee106c20e8e7a8173000405c86f50172084620e8eae83c705dc09ccdf91d0e346a05cc0010172078c16f821109aa2e1415f82410272091e43e893b121623ec58d83d90656374c2ce413989de2c6c12e859d0b4a227c30c88ad0ab215b4090895519860f0c14c8c97027109060ad84d50002004c20a84e70e2a351c22c8b831d2a090443e893b040a2c6c2ce859b0b0a150c6b782570459090658d825d0b3a169444f8619111e15642b68b4905360e7c609817d116908460468cd31c6a0abc14f8cd702b60b7a0f1c0b909aa004c20e823d02b6083427a859b0a8608440f184d509ea16942b6859b0a8616742ac822b10ee226430988a9024225541e18e7505320c3c6028888845709741028905092608ba0f1c1e31341084620e84d509de004c05c823d09ea16942b685a30a4e16742a98001082a139c38a8d47042211640ad8b831d2a00b412e86131abe04e2016c15b1d2a24ac4738311185a12041cf81eb02fa2f040168912842310744d5420d9a1e3a445e68209055e0d2a05cc001041a2c6426a841d03ee275c27a85a50a661a9c20e826911ea189c54a807101710836000820d07320a9c58c84d5083a275c27a85a50a6608ac2ed86bb02420844331422b89aa107427a85a50a6609a41378627152a1d14108c0b300da0552106c00109aa13d42d2856d1632107410686c904d2239a106c41d13ae39d465a8a9483ef097450141e3923a300445c4127824e1c6a0e7c45d1c3907060ab89c5178a37fa03cc079000e366a0bac163027a093c110416d93de10644fc4159811a3a4471a816d02b105962308e1c82871eec615890a827b12fc104820b178a355204bc2ad012d04564968419126904260b2824680bb042420d809900ba042e0e386588213000461e800118fd03760368a3c81b7004c42d841910c103664cd8346813b09a4348405d8002017204ccc8f04da3332035c7f3120d018e75985fe80bb1bc46c940158fba0994482400d860a11b2000c09d001a000400a8037873602340aa82af053e056c66b4015882a004c04e800d006e00040fc8e7902ea0c7406c825a8003027400081f9082a13bc0098037092202a422c8098800302740fc8037001a113c00984ef082a00540008021029e0dc412a82c70346078c0848a76802b027420a8013089e00dc0fc831d064a0f845898015058e068a00ac00d002613bc00a4037801a02742278e05002610540fc8a11006e0c741b08399054e12441b8884b180a1164096805d02b6369c036827f09ea169429980631646178c05c8ac315660fa43274063816a070202ec037063a02740fc8415001a096c22782a7092211641678c0500260d8442583711422381427a859d0b0a0cf46c8867e806f02740fc800d0992113c20a8037092217a402e815b1cf217ac0a08d0f0b55017604e803703f2105424885e908c6116422784970a16350c0068e05002613bc06d814702ba053c58a837104aa0d84425806b005e012402e820d03460b0c58a827f1c6a389407880ed0482045a02ec4ef06e2095413f821100ba018c4f9829909ea2a8c2ce84930af22e44369406b86e20d8466e85ab007a02b45384037813a105406b8415013a28442778319064a0c3c0fc800d0992113c009806b07360d84028860101b6212c0a78b15102201f43628211053e00dc14b80431aa60ce4375839f12b208aa035c013013a0c9420a84ef00d6337419281f9089e17a41f081dd187d01ae0fc844f01b500561b88254801b027420a8015001a01ac18e861d03f22f1c06cc49119da2872035c00d002a027418e8415006a07e42f48490801b027420a810b01b2003400a844f002607e40288e79092201ac0d384591a7a13d42ce858501ba237420c8d6f13e9042e06c800d013a004c20a81f902b639e458982c7033d042624984190b4d036604e841501b2003400a8a110b16014473c8d4303ba06d40038e311c290366006809d082a035e22781f902b6074c73c84cb03ba05042068227090a1224177400d813a0054227801309de10540fc80a9001a00fc01781d3039e053c0da40a983f2113c0e3815f0041003604e841503f2003424884590152026606e8099100210643fd40a9813a07e420a800d0922116422784970a1600540288a11002613bc6a184630092036c0a780a901ae0d041c58c7705b60a340848009185e00ac07e40a9828e004c06c87a30152133c5a58b230a9e166c17f8b1f0746203c3d840d98026051c5a084cf1696097c2a7859d0b3615e458f8555101e3762054c7eb0fae) (ReplayFast.packedGroup 6 0x1b4541427183f2113c5d6853d028e11640d28259858e124212bc2030461090601684ef04aa0004217836d02160e6c554823f9c4a331a0dfc26b0e39059e74a84490b41042e01684ef037e10bc1bc810b14221962085c02d037e13bc12a8093000210bc54b85fd021613dc2ce857909de09540498a970d9e2eb410b84f70b4613bc12a8093152e196461e8c451d3219cc22a8167121d08ae35d85db02421b9a0dfc02d000210bc277825506da04b455f869b035706ac33885f3023a1eca0d5c2690b9e19e20a5c6710d02073c341410d8ff61e243fb81cf0f69038e3e487ab0efe073c3e5401f803e160a06bce251bfa02aa042cc210cba100a016c02d000202141f28399077e2f5467d823d0e16051c2c74085805a093c26581c702b6162c1418bbf14c6388434f81151632021426084bf1d3207dc22a8079085e00ac1ba829d02820b3414b82e703a100b6016800102960e64112803301ae09141c78e3316a608f40a3806d175a2ca42bf849b1745035e016814b0732000c000842f01ae139c6a3870b09aa13c42ce858501c6084c5948147035608ac2c281bf021906ae0a384e71a8e084c133825d035608ae22c872e844b27dc0468cd30e1638d426a8299172e08f40b18dc4829700b41f240d7848208f2019c6ab04ce375a016c033047e27740e3800309ce104c0a5891d104a2c6c2ce85a30b4a154c293856d085e123c6a384591706035c016892c8297104c231803301c627740ad81b70006139c1098001085e123c6a3845905de089462c810d8af216145d68d6f029614dc138825904ae2b745578b0702ee0432112c001044a37341154413806608fc0ad81c70006139c000825d09ee16942b684131172184c090842f1a8e0bbc06b88891cea231a209c00104ba13dc2d2856d0b3a16142bc8463006608fc0db80030426104c5d6848f08b206aa247c4e7085e351c0ad872e835735bc0a585350a7606aa019c15b08c60e240198b190856035a231c36100050b86231826904ba174a019c69f035a071c08a80011d3207dc22a803305c213dc2d18e4708b2310a11fc36500070004001823e890b09bc2f244278d0e09bc38e40dd8e8209bc35a400393ba056c0e3800309de03741bc43d587b20f52209c25d000222f411286171b9a291c0908e97111903761068001109613c42cd85610b3a15e408a81ad17b20a6415484030826118c2328b39084e03742e24465900e098c34344638baa098c307442789e2169429980b488271ae413188748807308443842a984d2097435286850d42174c59c8de50d46037454140038002000c11fc3e507320aa4274820702f209145a9823b047e01ec6e842a987ca1c2c42584f10b3a166c2ac854307be08f421383dd02c6355414c8dc507c20aa4130886f12aa21c2154c2a912aa1d021f0c26704ba0aa44aa872a87bf212c278859b0a86167438583e5172e2ca41ec8299028e3a441ef83e104c221bc1ea887087c30aa43a08e930e490f7e1f2884b172e0a6459481471d220f64278859b0a861674385826704ba0aa439583d58656383c6bd439986aa1d24130887a86ab099c12e8734868f1cfc13786b2827f04fc3a4826f0d7d04fe13382690ccd000e09f8002867b0974406433983ee2d5c34f422b91d609744464225913a097447c41f7867221b413186b0835b0d2c0cbc87b04c61afa09fc42b1421000e1a389dd02b6071c1b6813f00663a544e782ef05c2065c001800b17560c6c0d6413f90960004278859b163e04fc0fb822504562d5c447825d11d908ae44f825d11f508961128b57067a097440481cf1125089611288ff053e207a112c25d1146073c405413f8002212c278859b0a8604fc1128b57118a08ac42c41f783ee2e12112c98f044a20e20fbc49303ee2964488413f92ca223409f8832868f277442581c7000204541aa836d0d3e10bc5088b1909e20d1c2ce85a308aa00cc0b382e10dc6309c724434796ae0d1a1aac34b127e21ec09f8828869709a412e86a8868f0ce419ec8ef053e207219cc26904ba1a720cdc17703e2066a141c42b05050cb60f58ab8863305cc0a242ff89ce12fc209403388aa056c5df8a6304120bbc2c180330fa50bbe74a89cf03e206d20d6c2ff035a0bba17fc1b51c0e187463d840c81af39e406b8d4303690bbe5c1840c85c3056c0ee818508510b6e2f18ac68483109c1ee8d550542058c09e822704820b52169c6410e790afe41f82b79b6609e412e880a84fb09f467d42b582c2007c11442ab851e0b32154c73f0e5230043a8429f89aa13c42ce858516520f6462e8d271c7609ec7144225913a25cc13d8e88842310bc73582cc83ef124c1124079849e372c03c40b985a634ca04bc52316e1017600e800c8003000404b86f5012e017405c8013082a106c0fb83710422282c0ab8e43189a09dc1ea83df05322f1465e829f04ca209c47b891509aa080c1968bb6853f1f443c58b590fcd08460e3848a83ef004c04b84ef04aa02e420a848b0383057c0ab81c704ee114c01081f102f6353a04bc0b90002105409e81f7012e35440e082de812f07dc05c8163082a04f4113806d012e0004108857509aa09dc14c8c6b0daa09a447d41f78172105409e841b03ee35440e083f5082a02e409e8163044e07dc03d8d5119c22f1450381c1048305cc0a28b2d081907de20d80b902c6))))) (q (q (q (ReplayFast.packedGroup 6 0xf920fac1af006e0114089889503ce2c6c2ce800109de07d44bd843f0b0a0f641bc83c905f507d613486db1a121b1a0f3c43f008a2c6c2cd85430b3a156401b81e7009e02bc14c83e083cf00dc0228113137a10fc58d859d0b0a135400084ef172e0a640fa844d063a0e7417a82cf1b2211640f3837883eb000458d859d1a12097444241af8226091c02240b782c602da0b5c6350c720f6c0f6859f171e179c0d381eb02b610a472c863108a611f45ec8632821704f408541139636166c2b084d506b22c6c2cd85430946135411840d78b36158460e40af88960eca022cd31000213c42ce8559006e011440f8605104202bc0168bf30ef902be0228d31000213c42d1853f104e0f6c05780dd105502be0008045104200dc40f832b104e302c10086051a6213c42ce8559177a1a1c21f80af01ae20940b1844b021735446e740d78b360f542ce40af808a1df404ec25f100d011601b8045021610bc01684ef000209541bc83971552019605680af1c4a1bba022cd31000213c42d1853f013a035c022809d1a620004278859d0ab200dc0328163022602dc47b414388fa2552089c3db1a6213c42d1853f0b3a156406e816311f602de09e8d7480cb0004278859d00ca23dc494832b07b2374c43c4065800213c42d1853f07b6037400084f10b3a23ec1958dd310f9011604e8d31000200dc2778255016e2aa405580ad015e044c003800900ca010c02281b50abe11ac22140b789e2168c29f8439016e035e483890b017f0f6c06e40b789e2168c29f80b7017e035c1ec85c701bb116c20040d791ea30ac3da40bf828623ea05bc6210be618b419582031a7e18a204ecd31000213c42ce8037087e02741e48323016e02fc0b1844b0766313c14c84b701ae03742ac8955068d035e2658a1e817f10fc04e83c9064602dc2908d31000213c42ce8585006e035c0d783db02d623c44828d09172e238c14c8c3b089a02fc17d81e703ea061420883090b5105ae01b8d31016e05ac0d7c00109e216742c288f7125234245cb82990a6905ae698800109e2167401b83db02d623d41958dd310ed05ae00083de81af035c55440b78a4200dc2778255000202dc2f9813f84d6179205bcaa9015a044c7128043008a2a5c5f38e37035d027601b8e14809f10fc02789c502d501fe21a8d44806f01fc05b813f006e1a5405b803710b2090442f813f16f2366419b4037827e02dc01b809d006e04fc120800107250896134825d0d09052613482670cb500de0a48001006e08920a4c149027e02dc11fc26504d219b20a4c13f04ca02dc141413f816e0904145800109e216742bc8605104e20a44108825093a2f6409f814906da208a0a4c299066e1a1c0008573074a20ba09fc4f10b3a15e44128bad028e2f642d185270b0a13bc3be814918e20a644138167103a11f44158021889e07e421f8020816f02dc09f82ad02b209dc24541af8f461c243c981a9155206bc571413f816e0904000836d027e0e3411f8225027e0e340008241016e0db4245823f87360a2c278859d0af213bc11f803704aa121475784f10b36150c2d185270b3a16142bc8bad07b22f640a381670b8e095c3d5847d155210fc3dd4271887e09c21c6c0b704820a2c00084f10b360e642a1803704ae1e8a09fc0b7027e0e3424580010449133614c8336871b0db405b839b09de08fc01b82550719121614c8bd91d5d0e360008aa9059629ca123c265081504fe1aa80b7006e2de205bc0b700ff10e415682770916058c03f40b784820a2c0008247016e04fc1c680dd136613c42d285330b3615842ce8579175a2f640a3829906da133424284f10b4a14cc2cd856109da15d2266c4cd0ba90e3609f80b7048200041c989b285c309a41338660827f04fc05bc24704820a2c00084f10b4a14cc2cd85610b3a15e41c680b70a6e2f6417082990aaa0db43068575899a09b405a87b300da2ce451e87b08aab1ebc2a9c26d0d6914de0008241048e0e3405b8d9285c313bc0008241048e0e3405b825504ca0db409681ab05532afc1658a74816f0a2c27885a50a660aa404282e10c4e0db411580b685c3056c14584f10b3a15e45ec829906da0b84276c4f10b4a14cc2cd8561099a02d40368227147a08046058263065e21ca266c6b916721adc2668a3c8553056c1458393179a02ac278859b0ac20db4096822b153e0b041544393851613c42cd85610b3a15e45ec829906da0aa21c6c67f04820a2c00084f10b3615840ad8bcd01560e341a5862b06da04b42ef8921153e2a0c59c82c100da28f448b438d8dbe09a448442478482026433282410b8e0004120828b09e216742cd85430aa6158429b8247071a0e4c13484ec848f056c2bc8bd90532369c036836d023e2a0c12345538dee09a4499454f8eb607b44d7415982c6056229dc59f1d362e3a29bc9ad1802230a0d7c0ab015a001c02181ae8a6b23a405f8c031a4513b637486dd16721b92247c6c102421bb2231cbcd1bfe0fec25f8acc845708ac65d8a95123905d621c8174827b10e409e401997aa0062224c4d31c5d0506256814082b337140ac43c9887e284202bc0570791104e0048cbc8193032407983510125100e2118c0885cf099447c862b1c462422141c00106da13dc2d2856d0f4634dc3be87830bde1e1c0908d670f0a0ccc1418e3505320ab45cb87888507) (ReplayFast.packedGroup 6 0x24cc1eb80dd02b6273c4758d0907d6133447c40dd89de3a0c0104037806e03741f24037826200dc08584d501ba114c21c8e43076612fc14c8a3900da31ac34f4131806e042c0b1846305720a941a98cd680eb01d44df863881bb00dc06e810b050600b40a540dd81ba00dc085802d05060b7c1fa859f171e10840dd8baf0e49042e24584ef04aa04f401b40dd806e112c21a857b09de00dc245806b886a057c0e3810b004100de01b806b047902de102879280d700dc0358001091600b41ec84d507ea0b7c27885a30a7e0372035c06b006e0f92035c03700d600b405b8ea904ce1dac0b2876e816f02dc01b806b005a135400084f116ae16742bc858517b20a64098814b84ba099c1fa81650e7504c6169844d063a27941678d910cd210842308c0281c72d5c06bc2d304ba099c393406b891600de06b803700d6097472f406b81c601ac01680d7006e000c1b2813104ba231c29d88c28263038c035802d01ae00dc00085cd163616942b68131051209744638e75117104c626a825d118e2e1c5c7831113a5038e035815b005a035c01b8e791626069c0fc8b1b0b362c7c2ce8585087e067c071845904b1038e64a844707b6279a035c0d7006e000403584ef04aa10fc57a40d7806e2c6c2d1853f016e135400083d916ae09a4071802d026204340a5845501ad052e36580dd0d9904c607184d516ae0f6458d859d0b0a079c0a1813112c2073c4ae41319636168c29f84d502ca03744b440e384ca2c6c2ce82690af2168c277825501c609c40a540e389de095413284d516ae2c6c2ce85850af2168c0f3827101c500de01b8eaf005a24a400084d509e2166c58f893108c2124c5cd4037816e13540008037005a04c40a1834309aa13c42d1833908aa2c6414f8da11c8d04c601b802d016e00040ad84d50262050e08684f082630f6426a84f116ae16742d185790b0a14fc5ec829902ce23b406e88e8806f02dc26a800109de0954278859d0af22f6401b81310686024c2178a9713b60d142f9878d0ce104c60008130806f000426a84f10b3a15e45d68147016e13bc098802109aa13c42d18b57013219cc22a8359006d04c626a84f10b3a15e45d6814717b20a642c28b5707b2059c3d5825f10d902de0228033008a1a7c00080b7005a01140988e2d000200b458d84d5021a16742c281e700060d940a1410d821a168a0a1c25d09aa2e5c1ec8b1b0b4a15b42d185270b3a16142bc816b0286227c23e8882828726144a48d5f12f104c60ad84d511ea23dc1ec84f10b3a168c2bc85850a4e2f6414c816711c2043423e88fa821b056c0fc8e79089e10fc29e8b1308b209640cf40d781ae073c37d8e4681af1c040b286f8816f122c0008003008a170c3e784d509e216942b6859d0b0a15e45ec82650bee31141ec84d503ce0d943e087cd024239d41e18ca7061e1ce40fc8cfc80d70994086404586c2000a01bc5e10f75000e0018045102d000e02281310ebe04c403580d70002000c145804509e216742ac8037016e1d4a098c06b01ae011409889090506050a098c037008a01ac0018001051613c42cd854301ae04c42ce8559080e09da0d7cc0f131d050e13486de8263050c47c40d7806e0114035800300020a2c278813101ae097445540d7806e0114035800300020a2c278813101ae000414584f10b36150c0a1c97318022272098c59d051623e4499890912560f5c1958dd310f501ae000804509ee16743d1803705cd0116022806b0466052411981af03da0114000813100060a2c27885a300d6050c22a81f504d2121c34b83590d21050e14584f10b46149c2ce85850ab209a4243868d0d2e1a241ed8142846701ac119870a83eb10e40fa4233826206bc0f680450002000c14584f10b3a1614035815b050608cc74a81e7034e216c69c885684670a2c12084f10b36167412e823284830a2c27885a30a7e1674120884084670f5440941af806e01ac0d7870a83eb058c32f41ed808a04c4001806b006e07b4134868a83db20dc1ed8001051613c42d185270b3a16140fa883b03da1c7c141853b106a20c423e8b9683eb35f40d7c4ef07920de2098c06b008a04c41328782826301ac02281af026207d42f78c610ba107d64fe82650cd904c6022806b046613bc12a806b008a04c409e81c184ca34d2098c1af0656134c000804500d6070424584f70b3a16142ac8455006a32bc0f38789109e01cc1a6813083cf2ca41ec8b9703af051c14c8166838313dc2ce8d831a1209943bf41af808a01ac01b82650f0104f621c81c08227075c0bd406b8226011458d85a30a4e16742c28579006e00040d7800303ce07d412b806b05c22c6c2ce855904ee04f414c8d69147101ae0018b1b0b46149c29f859d09aa00041a3838d00d609a437081ed0cc10e3622a82690dc21b7436d835988b6391a1a3c001048225ea12bc001006e011458d859d0af216142d18527022606bc00181e703ea095c14182fb84ce0974395428382c610e4085c4530215095e58d85a30a4e000412b8283135e26b429d854e85072c6c2ce858509aa000459483d9172e051c14c816707bd095e58d85a30a7e167426a8001048226bc0e789b084830f64684894d01ba252a0fac97512e20f6c0f6859f171e1d440d381eb02b610a472c894708a611f45ec896e83cf06bc0898045006e22540f381f5009e)) (q (ReplayFast.packedGroup 6 0x1a3a05bc15902d21154658849b016e0bda0acc81f04d2162c3454045808a05940864045821a008400084f70b3a16142bc81fd09160f645ec8bad0532051c0b38044806f00dc385410d804205a40ba8159021905d601081750b7d05a61128464821b065c0108001035a05a408641ad835a09a434486911b9a1a2a0d6c81d104a373440f4169810e05a20cbc0210e16000c2c5816982d200840bac26504ba1dea0b4c0210006000440e88251b9a0dc440f402180420e640108169035905ae13283bf0f4505a6001858b02d200845bc404f8af2291c02783ec82d300842e441498106045209ec02b050d04560b48455044e045425f82a2822b05a41138bab097e315a05bc4f30b3a16142bc80a8809f0a6402740a987b22e5c0eb8bac810b02dc12e8280806f020c09e402180420dac0014021800600dc0a4802102ea000408a84d509e6166c2ce869f07aa0212010c03700060efc0018021006e05242c584d5000213cc2cd859d006608f41ea82fa806f000c1ba80a9006e0596626848a8153122c01b80a902921354010800109e616742ac8277053209940b589550fb61f0c0b287e082d71f343e081650fa902a601b843309de02a424541658622052a01bc0e5004200dc0b2866e806f3abc0a484d500420004279859d04ca15445948147172e0a642c283d90b362c7c2458167006e345c3eb8b570b79059613280208297318c5c34021804203961ba8002810f000c043824f177d0266015843f0ed10086010809902ea000a010c0990042000c000808506e2045426a84f30b3a166c1ea869e81330084001800102d6052c0cb80e51916026433887bb0f6e09bc2cf8b8f04c607ba04cc203188a026413681af1815039626a84f30b4a15b42ce85590ce61964622845302ca19c43d987af0f762cc40728e7482cb10e40b24197800600840a582ad04ee19620a5c4d5000213cc2ce8371029505ae01080030002065c219837109aa13c42ce844b02ca1ebc3d685290532217432c416589aa080c0b581650aa5065e01084d500020524278859d0297052c619819719c9052e2ac8d6d07b2052c101826d0b2e31140d7c32b0d69065e2bc8217175905ae13686b282cb156419589550432165a027c147009d00860018375004102de2c08742804300840a480b702b30efc001413d82d2271451c84bf04122f141fd40b78002122c09e80b70ee61eba05bc45309aa13c42ce855912aa0cac14c8bbb02b20cac3db80b7181505662298bbb0406097c605887880430524010800109aa13c42ce88f31206247419583d91ba621d2010c4d50292008400084f10b3616740ac848b047a00cc1ea887104c21d020acc4f10b3a16140f3803508aa23d4482832b195d052e3d68b310f5d00860008149000600840a588f5120a0d5c1d2893082971354278859d0af209f2010c0011d5e1354278859d0ab215e45d68021042e097c43784f10b3a15645ab8b3111c505261b88002828709943e6413d9cfa1eb205bc203016d046e08d848e82631b3c546410b93b638dc31040dd811601f450340bf889e00fc0fd8e57039900de3e68b570f8900863d787ab19861eb2001c003006e20a434a8003006e008441480bf005a217c06e82830e4103762688865000213dc2d185270b3a15e442c8b331542051c14c833710722d5c4198721009f120c4e74021800600dc41484ef01ba1c840af81c7009e008206ec003006e20a442c8721000600dc414869503f2000c01b8001017e00b40ad885f139e13444198b5717c2133441c40bf800616e401bc003017e00dc08640bf8002000c08580dd005a056c05f8453026200dc24382690d2e167c66d8b8e8263209c4158c8d08b6167c2d181a70a4e2f0c0e640bf8006042c06e802d006e000405f8825104e20ac1ec84d1191a116c5cb859d0b46391c2c2852708aa11f440e410d8292109a05fc4f70b4614fc13484870d2e134405f410b81ba00b400180370002013c08584f704d20434348410b805a013c0008827104a04345ef40dd800600dc022c23f18e21df201bc0030e16042c0228003006e00b4000815b0506037412e88131016205440c8dcd0a76202206ec82b104e13442cf80dd034e3a52085c0030e16000c01b802d0002013c69e814305ed037640f882516ae207201bc003006e01ae0e081bf0ef900de0008003006e13dc2ce84ef04aa011409e85850af200046c183d917b22eb414c814702ce09943c08acf0efd00de2df8003806e000c1a58003006e0d5406e828301ba056c016810b000600dc035800109aa13c42cd8b1f0b3a04c40ac8b570296273c12e81eb11aa2e1c187859482b327a44f18c0f13d9052e4b1895b181e2592098c98b035e260a085c003006e0374016815904ba052a06ec10b000700dc0cb8037073201ac01b893b09aa000c06e828312550376016893302b60004278859d0af22a8414c833711f22d5c47589cf065a3012001c03709de09543d18003027a24aa001c0370c56000426a84f10b3a1504001804511f201cc64d8b571946245c4758147075e0eb432189ce80d700dc1cc806b006e06b2035c0dd03f2000426a803709de01ac098802d02b6273c12e814b113a23145ab888c82970cdc14c88c517c22332098c0dd021700dc5bc40dd806e06b401b80dd005a1b4a06ec03709de01ac49581f900021354278859d0af2) (q (ReplayFast.packedGroup 6 0x36c4291805708210166070839d05d62e946f1831480af12ec68f8a1303260882020c01f00b237a40208b4f096a298c1108223028e01b4046814a808301641bb80591bd209fc02b8055003e15dc2208127056a0aec0c5828f0522020c0ad816f058601020b7c15b0996138c2078c1703ca08742368dfb1bf23a1c6498a2f1b522802041c05908820da46f4801f0aee015c13f8127031602ac15a82bb051e0a6422c822900da0b0c0d081a503ca07ac7438da914ee0afc06f8aa7069e020c2ae85570ab2149c58f85710902066c0b783bd0345066e26c819a8347037c0b783c307820e844a8808283372dcc407863d0a2d05be460892704ea2152093c44102fa0884111816100f605bc09384b305da07940c0800d059905be590846682db324c4e18ba11b51016600f805914ca12fc2c5805700060efc260820106e20dac0e4816d02de1124195812705322edc1ec839882fb130425f8127852e0cfa02cc057003e0cfc005800900b2298c0ad84c1096a12fc6de829706f20b0c16081130336380409c405980ae007c02c843f0aee0de419d812705860a5c05784bf02d308840d68222824f007c091c27f000605a2071c06d0295016602c84668083076c237804102650166004801f0aee10bc1bc8d890676139c0f1405780b20ddc02b4059803e015c532858b077e0cfc1468b8b000a0c24015812701c610fc6178a4900b20c9438d81a3024606f2071c28d061209fc237801d059a105407182df047a00cc04281e701ad038e2498db1057e34f407141278056162c21781a9059a05dc524812680af015c00f833f00162e0c73c817d14c5015e00f833f051a2e2c02b82210373088c0b181ad80da051c0a5c23d00660e646c280d681bf052c4584057896a007c19f828d1716001406f8c0d037206b416382c51492015c02c81a5043a03e20dcc30906f20edc5a78df8835b037c606801f067e0a340be8c2f0052003c1838391075e34ba0bec30917d2119c25a842f1a65037e25a801f067e0a345c5830917d2037c1bc8b4f0882119c25a8d328297355c13d897710e1050613f81b90e462ab206fc4b5003e0c240be82dc804f136c29280268133264c4c4898e804f146428b8d151b5e0e8c64a8852803f007c1bb802706ea007a043c8d104ba24da03cce5d0399009e1f2801f0132007c0d683e5004e01e45318209097e12ec260815b04fe148c59a802b053a00840438db1035e0e5453f408788aa2e0c0e882e9052d009e00f83e502b6298c104827f035a00840438db10056009c1ca846714fd009e00f827f07ca056c0108a63041206b40438db100560dac2178d3b0336009c0d081411cb6074428881af1bf23a1c0de80df02961bf40eb81f705a22c2a0e4c0210ed906d67258990835b05845ce40b987c602e2089c1a5022606820b7c8af04c21d820b6cb930ea9007e00f81c906e60f940ad81ec82d336c453b40bf82de02aa027c16d0c7500fe20b8654803f2cdc00f403d808600f4099401f839208a41108389003e00fc25f8017004a0f9464c81ef034a06840f8817b036a35640d281eb06f239141668459061e013c6d881ad017e163426d8168809f09fc02781cf03f604b42a482da809f04b42cc8493009e07ee20e8b1883df11040e481ed807e009413f8a77004236c20f3c29b06222bfa0ebc6a31235073e13f812d04562aea0e4cb37044208a41b6836f06a20f940e4843f033b07e473c81dd0339072613f84bb0a462cd40108db114ee16ac56b81dd030e072a0e0c0210cd506fe6d8839515dd06d6531820902b6066c01b81b51ce106ee576816515d500f6021803d03fd06c608f8628835f10bc736416d82da106c20e89e682cb059404141ad8e06098c46f41a9897e12d445b419790d620f4426856910a505d66a0838680bf017c71884e703c62a020b5c29d06260b320b2c16502d6105c4ca831e82d706c44e583a1136905960b284170e2105960d889d882b3139c2068e8706bd052e4b689e113a20e844dd4149800a12fc25a84c11b4a0d7c60683b507220b5c02641158a023322086c4e71b122c846da40b789660a5a048c009000a024201fc583045100e601c803f1c05020e04180b681cf12fc14b40e583521d5205fc6ff04c6236a05bc9a713be0e9c4e040839aee26e44e0404f957e039c5434045939a27fa00fc01f045100de27182511a410086022802116fa000e07280210e1600dc0228021010620cc001814902e900de010804510a2000c05b884506c620e40418833006e219442c870b0002115427b8cb10b3a168c24f8527009d02de010804510a2000426984f1010620cc0018d7f08aa00d41b88cb91071020e0108045006e2194428882900060004041884506c620e46e6816b10b1020e188800109a6052a01bc045004200dc419800303920114010803710660c742268851000602dc1b18839000221640ba808310d22dd42ce85791afe00d460281f3140a0a640a383ee806f00840228001000602dc1b188391b9a216401b8174816f011401088450042011400180b706e220e205bc4d30042011400084f10b3a15644aa8299016e0c746028d7e816f0084022882916f2008402280011066373442c80370005021e05f80391a2501160018375008a04340108003010e1c2c08a808302d1021e022810d0042000c000870b010e02dc41182690b16) (ReplayFast.packedGroup 6 0x94412781911092284c0a38021085e132c1bc80570036116428c85b30b6a15e42a382cd05320fc45c884a110ce08bc4db401b82fe310a006c033000609440108db10016064413f8a1302fe058410f842f049e0d846c4840d1bf237ec1b28523025e00341668305064e10441788c14801b0aec17984108017000c1288021085e093c13f8db10066002c0b98185031205dc01b800d044e006c01483788037089c10584c11426132c1cb80571cda0b346fc8dfb037a3a1c6d48315003628bc0b58dca801b00846d8827f1426132c10d808d05aa0de4006805714fa29ec02a847b08ea2ba202bc3cb0636115a01bc42f0006093c273801d044e130410581391cd90076001824f011201ec02f82d48017000c1288047006600846d8842f049e06a4113806d011201ec00e800b1092103422c80370a31011e010804191be09744a240378b6a14c405a4033800609440e0400b801600cc4248656805314b419b401f803e097413186c2803f1ab4134887e803b10bc718401982e6067a007c8fd04ba2282005c6530caa117432b4005806e1d32001c01f000a007400183731b62003c0b1815b0032002c05f827f1545009e1a08386801f007c00283970996007429082290442130425d84b5041211a450f8b2717662d3c005843f004e1a4c08980410052003c07483c7070d003e191839718da2f3c1618383001d00a6001827f1b6200a40e44041867e007a014c2c3001e0b74023817b00ad009e21f8323099612ec234807b072e350c0208c6d004e0ea41d58049171200a40d240418646350c092812b05ca06ba013c39718da0ee40878bce803b0074002801f04fe000c2338373037d0076013801f0442001400e80031b6209fc53b818115a900de130826710fd00ce329861b0c9a195c19a85ec801b101400682aa804f007c19f842f1cda309c0f28c7b001e007c002801d0586048a00ec51f006d002e1b28005803e0cfc00280830016056c0ce400b800a020c00e801f004e15dc04c800a803b0a84057400b803e009c0418005001606cc05380330006360400e829d145e010413f8ae71512070c3a6401d803e009c0028083000615dc3b6827f014e002c0d98033003a0c743898491031e061c02bc593160d007613f876d00822c04573801d00ad00ce2bb8a81035e00ca053c01f004e001400185771b6237a404cc137169e12d40b44083887e0012020c04107e901666df88de80830e642308b94807b324c5d04005804e001400f800b008a00f4020827f00122bba02bc98d01ca2282027c09918f230e2020c01f000a000c6d88de90016011401e8040808b056c17740418926169c39182df038a0e6201ec005004e007c1f1842f053a013c02b8040803b0a6c06b400985be0e6422d83f4800b002c00e80590106029c004800b00b22f1400e801f004e020c0228369051e15dc00283770586044c01e8147016e038c11140b7896a087423c8e851a9a05b40708ded070a1b5c51740458012002c5e2800304fe36c41ca8b0f008a029e0ad80858586044a022c777008a1db2041c009001601645e2801f0aee009c0d78a6302d1016600f8005001e088453185770371013e1f180b70811007600f8003004e09fc220842f037d003e26080e6800b007c001800b004e09fc1098295051a0a4c5c5804f1bd2015c2208369003a0b1c00281b714c6056c5df8201096a01b423c85090a16020c00787d301da05d4021817b160e164c5778acb029a14e428a841f08ea2c0a007c307037500161468027052a013c02b8441003a003c6f48457001606cc00483690052007c5c5800504fe132c02c850107220b6404284f917da029c0c0818f043a07a40808c530099029e13f804f1bd2007c1468b8b004e0a5402b844106d2132c004801d005601642808457010a13e45f68201014e08f457e800f001606cc00480ab04fe02e40a083e915a102e60c38aed07d22b2a053c493057e169c06f83d706561374252854d1986035a00ec2cd06022e7c00e8132810b14045fd404f803e0a345c58295059e000c005802704fe132c6d88d59014e01041ca808516022c3c0ad895f009e2b4c5af83e913d501061468b8b052a0102053c01f004e000c6d8827f085e0e545844085800636c41ca82370a4609fc0d9877708ae2b9c2898779072202141cc84990ec9020e24982bf0b4e037c1eb832b09ba2ed45984059876209fc007805900da020c58381651609020e24982bf0b4e0f5c041841705bd020e5c080d680b33a1418a4057885a320a02ac94104ba236a022c41707e901060d78e45006729941bc402784fe007c020802700aa00cc2268411091201144f24033803e0cfc00f8041004e00cc233842d09c600dc284829d08ce0e7417a833f060a0f8c6994033804e119c019801f0082011614e833e8067007c019817d14c900ce00f8b8b067e0f8c6d28378804f010400f8057004e34642578b4e804f007c19f804100ae04f400f8041067e000c1468b8b05ae002c5c180571cf20a4c002800906120b3c1ce827f03ea0c7421f8c2f03920de4013806d0452088c6638181029204346e3402788b21d94004802708e2010c5b580a7154e01141ec84450066156c2c34027832e36240c08221040236c413f80270ef22b8202bc01f067e000c16b8009061211b42338dfb1bf2079402c8057085a138c05c405784fe)))) (q (q (ReplayFast.packedGroup 6 0x3861b080030092080c009828b09ea166c2a1823081bf06d47268980807f00fc3288649083a021a06ec51d089e10f466240d984ca319a06bc7a300022eb2068c54d14d102fe0758b67097616442828b250fa612bc6fb40278992009a05ece170946363a00ec15f189a007203fc15f086214740fc807e81330dbc04c4037887200da05dc3710173000c2f840b78c3e09942fa409f817a027a057c3a50add02060018782806f020415980368093395402440a791e6000c0a140958a3a10ac5dc401180b6004405d8094807f00fc4c3864c807f106401f409f80b6027a04ac003012900965168a2b0a25008e012802280f701ec3224083810606c2051c0cd025902361cd808d02a9028630486070622182a04fc353135101fe52582bd00fd012602487f881371edc2fd81210fdd02660018050812313bc009825481170dec1d8407789c601da044c12114dd020e0588ad9023e047448f407b891e047408d892280f30e941958d9480ef108c23c405f87462d0c5d4405180a231a43d34059873e07543ec40578f6a04842fc4045854e30142d0830f0089014612e825f0f7901060bc8003008215ac32381a0809f022c1578e348083083c02d80408093200c20b87fe808f158c67c4045859e285a020c17919ed00ee018815d004a0abc0458022807302840684033829e057475586c4805f016c07e402d84da1ae200dc0130035009e28083331b850076010801d003f13a41ee842519b1007600b8029003a0ab400f401d805209dc014801709de0074013852308a600841588033087239040ab802d140e1f4c07780f7005d00ce0148453002e008421c8c5f0076092c03b809b03e208e45b08c48805f34041bc4027805210cc03f8453004207e421d85eb004e00bc0f08c30803b0db40148277002e00a4229801d000213dc2cd8b1f0b46149c2ce855908ce0e5c010800305320ac41b284391c8200b450384131a3a0af416183d1078a17ac18681eb0c86035404f811704e600ca00ec01d002d00de25e80dd1c6900ce60d80331826255406c899f14b22662019c04f08fe329a017c1dd1c82055c0ef8602805b131c1fb84b70a2500a6001848a804f10e409a401f87360fec06e8c10803b112c2638a1f096e313a00bc0031869003e28981010252148a005c4c3028a2c52002c4bf0d5d000e00580050006081c26584e7048a05e411d8cf7046a0df40518d9a80130e7417e40058006001412884e30016081c0bc8cf716a6016c05e8ddc800700141b4800504a237a4001801d001627741038cf109ca2f547398249011201ec0a8801f1bba060c19f8cef08ce142400b800907622bec0b28af8800b003c002800a802f0e741a082d70b6236a451980ed06062ec2001c017000600747198e7313ba0e3c4fb81ac800b2774002401f89ca147c23c81831bb9007600b8a430005005e122800a801f003c4ee8020801f003c1c78020801f00b4010800f09d6007400f8207002e132c1f28e7300f608846cd844d087e0c7414e89e51aca140c5f7400f8042005c453801d003e113421f831d004e14840078321091a1044184852a804f009c70a401f8042005c4538021003e051c0718e72804f234c010401f9c66008200ec02d0042081c00b8221028e004c62c857905be08f459983f48037216c20d8856802f0914010400f887e338a005c00304a20084002800f02c6002c62784b70035003e005800f0792000c1288016801f002c0018251004236c401b80051cf2069c0ee800f04ba206c46488df09b616dc22c805908561032007c00b0006094401080051cf207740d3815b006e36c4497882d128a21fc49284db040a098c2db8e170d861164230890d00a224dc17f842b09ce089c03d818c80170084005800304a236c40078467072a08dc00b801b82c610e432f84cb08a60a0c13b8e4302ae0ac425e84b10fa600e403c400f8016000c1288021038e0012005c00304a2008402a800b0042000c128839504fe36c4233801d003e006c010800e803f008412e88c8803b094449b892f0037105c587819914fd005e0108004801f0974468400d84b6233a005c00304a20084020800304a2003421780170016056c106801d003e00a40108db11092003c2608201096a12fc0d48e6d1a6611646fc8dfb037a0c5c1858519042236a42d985b5053215642c28547006e3644116894f12aa20f2007c00d00060944424842f002e002c0ad820d003a007c0148397004236c413f822700da022464f800f006e0f6400d831905aa0d046a48033059e0b6432181cb01da00bc0138049073e05dc0f4845917a5003e42480211b620154014803714b211742d985590b0a36444a78b31001d00de49e825d11ad00ce6d4838b075203b43218bc080530084464825d125d007e0ad842f008a3a5418d861d02e630dc206401d8006094400b800b02b6093c106800d06f1006e0d381dd1b0e16da00bc00304a2008400f400d8016056c21784e71a8e005c113801d0019005e273842f0006093c260820b0352078c736400d8016056c1b28361085e000c1278091001a06140c481dd13e210a400b82bb19aa0b32006c00304a2148c2738d4702b6093c207840d097a37e46fd8b83146a0d7c0ac8b6b03e2294474e400b8042000c12884cb0392002c0c8827f1b62011c5098033001a006c1b683370736148c1538d968037) (q (ReplayFast.packedGroup 6 0x2552077c0a9008901a60288aa8806f00dc52a4067850a041a02ac06900ce0152076c0bd004b2a943df4001804a000203fc07f000101de03b8000812b025400040eb88060002072cb4f000103865c6800081bb398c00040d7949e000206ac3670001034e09b800081a313ec00040cf89ca0002063c4e30001031628e8000818311e4000407189fa0002036c00109c606145fc405f80022bc4126805f000602f202fc05f00da2aaa02fc05f00da000c0628071017a2bc458680c71cfd01c657883a3004e00aa02fc001018a0eec57880c104a6000c33a805f018a01c42f8406d80da0002038c0cf0ce204740388a90819f000c17c405f8002017c036caf1049a09fa02fc00115e2093400180cf0162024c03680c515e2017c01380bd00562aaa02fc05f01cd033e000800315e2094c2f840c5800602fe0548c66817b2cec6d1402b8002093412980ef1cfe00aa05dc5f101670ddc00040a986e6000203dc24d000101d603a807a806b117c01a409b886e000204cc0eb18cd01ee001812d00f6024c546408d8fc21eec40280330f1d01f64bf89af125a1fdc04489ee80a310b4000404f8882000201dc3a107461f8a01bc04316a100d626c8b6d166100c60bf81d2805703dc01840059642035401580048033054c00c4033874a09e405e4031870e00c2013c3910061008e280803080430574011401d86d20002009c36f0001003e21e800080170374000c00300a200a400e8000801309940744001821e005c01080ed0b4a15b42ce85670af2004c0078001066600c4198832900520e6c013814700120004260800f028e1d5c3694009804203b42ce8585001e00041998031098212f425c84b3001200a41ec8ba7034e00ec0054027975a0fcc14c808d01ae2f6c132806d06da009a005cb1502e2002a013c0e912420e8401b40018042003c00b804f001e005c01a8e3500da01f405d836d06c20004076859b00061b4c1ec80330132085413280e909a613fc197803100722c846c580268133319c2dd80ed0b4a14cc09080b28067004c076859d0af2000c019800f00520db43698bd9017616942b685a30a4e161400483ff0a96026463386f5089e07e4713853d034e1ee433482e31419026612f82650b8100d600980ed0b3a15e414c800317b21b4a019c021028e00a4007801707362dbc001801301da16742bc83f3053200cc71a83711b160db405d806d17b6026c54140018006003c000802101da16742bc83f3175a035c14c8bdb04ca01b41368e350d7d003e007802080130024070400f80060394004c0c501520084076859d002600a422a84ef073a00d40048b7f01fe02640a380bf001e0c7460282991ca502661ce803501fe11540f9800f164a2da2004c00901320084076859d01521564036836b04ca03a459880e6819701cc07340a9804203b42ce8585002600a4062809904be15e406584cf015218da065c099004203b42ce8029018a097c05c80090b0a15e400988a300e60d2405488d8818b1a6c04cc003004203b42ce857901ae051c2c287a300520f640098bd90532059c61a40118022191a04bc2650215004600883e6801f0044007400b8022002a048c011165d023e0088dac80ab0044261404989c208c201bc38101a60f02004c00900420262004c003186a0024153831d180a00a2004c03706da0024022c00300a900261b6804906de002404b8030801302641b080ed0b4a15b42ce85850af2004c153800306f6122c6028009008a0c3c6c580bb0202283426889090152241202dc42f19e501260018455091500ae08280f8804b139423c401b865603445f94011804a285408985070a1a0b240918a310056009450a8cff018a143c2638507098a13242868a6700360044024402b942a06245204025942a023c0c88a150596044c283850d058e125c01284c7098a023c06784a90586129c0934025811e00ac50a8a2909920044262802506f204a42554025804a023c0158a15058e143451484cb098a132400880930226016c07881d30e2d016e283812917ad00ae0678a14804b023c50a80250196045c50a808f0332062452240258992116428784cb02360e7c012806d0056259c08f806f01f60d74094402b811e2854009802b0af9009608d808f142a132426580cf05960094323805b02510096283850d0a1e132c04880248253023c50a84a7095a3a04121857c8237023c50a84c50992046c09480cf06f212ac0c48011144504a60478a150226131c25484a70a0e131428682c70586033c1658497024f08440c4801b1489049605385d918cd046e50a850f0a0e0b1c1e9408f942a044c2658a4d0246299c163808f02362982091c2cb1429047e0158a14823711ec37a4117802615f2089c113032a296a089ca09030a061c507410f80063aba070c00301c1039600987971b9a038607080e4821b114452b4101920e000c448407f80fe00a207ec9310b1223fa03bc0770a123782018cca901f9008e018802281fb000c3cd40f786b63572077c0c7133903b600984f681d701cc05340e990e2097c00187ae81cf000c3cb40e58f5609743ca40e384ca2072070c25f04ca21b206fc0030f25036e5b08a52810f2af455f83e9156101566558c66809328945138512807f117c03c401b8036000c0248ca5010e105c02a401b807e000c024807301be038406d841d0035) (ReplayFast.packedGroup 6 0x3843824017817e004c00887b501ce005c14d804f0f560004069801d08b21efc03c80e8802f1efc00e801301ce0364074401180fe026c000400b809e0002002c0230175000605980b90006004c00280cb00010016002801d001602a46338011081600cc07d40118026039c3df804b01d1002e054800d18ce1e443be812114da00743c140018152006c0008003000b003407640018002003413f40018026000400d80030042319c00680190162001c005801d011a0014008812114762b1c048801701ee2b2402e8ac4802f11dc23a80168023007c3df4005802632cc0028c65192603cc06d8b5b012200446ad84948003006c0018021003a0094013800115150096633803b01162a62010c01318ce02c4049812d151e048408e8670803f004c07380a918ce0074074807908ba1e8a00cc003003a006c00c800d00d6006c3868719003600cc05f401b84ca006c006809c803709942e5801b0aae004c13280e7166203ba00dc2650406150c00d80d5009203a200dc01304ca039c6558bf501dd0066384826101bd005e09083cd1419005600b801508be116400680031056038403540158006005423087a2802f116422f8003091603846ce401584ca00541eb820309ae01a400e80e90656165c2a28048802b09ac230845f08b2099400a892d01c21d1200ac07f12750006015800080170344000400780e20002002c0510002033400280a902590016054800309160004066801d002a001c0008017073a0054002800b019a000c009801d00f6046400c40058002000c066801701ea0e740648511018e0af41e78d5b004200140fc8031081d001e000807b0006001c3088c671c9e3414132892110460f6400d4017800200a400b807100f60334033801f089e035c0fc8114803f000400e80cd00f600a400b8003002a004c08c8d5b008a006605080e7078615c42ac80031682017c13280e917e602da00bc00100e2024400080cd1926319406384b716c2294c2078d3303120a1a00ac001019a031c03f83dd0006071c0548013021a042405180eb1ab614142888015014a013400b81030c45005e000806d00322f141664015811e0154026400d80f60002003c0a90026029a000c0a9001a001c0bc80511852001c006817900a2000473b801703b2005200bc051000e04447344015800e033c7324001801a005400380b3003a004c02880010a1601040bc805b196e384200ac00d012a001c00180b3003e00740098051058e0b0c096807501262bc400a80170356178c6288097152e11d4012401793f6063c04340158006024c0968076801b00740598015002e00340278699005e060456b402f94e2005600b803500c20054003801300060374285802f1b5500d60618053009e0b32012c26501d22dcc0734015800e033c0728013001a000c0498075002a105c012804f152d00960098007019e03940018075001a024c00a8417025a01bc1548003024a039c01f85d6802f001c06780e50026003400182c1058600042858085013e32dc03a8015082e29e200ac12d000619f4041400d808a005c00a807f00060094006806300fe004c001813b006a039c49d846100f100d61d2800304ba04841e085710ab2227c5f987a4804b004c0228017002a01fc0018025017200d409080af0f46099401ac0e700f211746404025800617c4003801501360004284804500fe000c58b87bf1002048423387a308b62b04096803d15f2016462f401781f203a200ac003002a010c0098007019e039400b8003073e00f401b8d73000600d40128c7d08be16cc560855900ae019401f863280cb2fcc073404380062bcc46e83a51a0900d6053863f013200d44ea402580fa192a00bc00302021fd44e9892913ce1924044801312f9001e00e80b3009e0094003850b00ca005a003c0250156001c05680430182031c0bd8ad681b3136419583a5167901de1158130804b009403b815f005101de012809b00ee142406084b107f202161618a7080ef009403b809b1a1a02141fe40258166009205ec70d04d2035c01386768177009c06b4025803a0092041c0831519009605480130176009400180b9017a036407480e701fe3a2c5fa80de81ff319c48f891d07ae006a06cc0030152036405d80bd006603e205ec0a9002602ec0128003017a03fc06c80a9004a02ec00980ff067a000c132878b0f0200fc04640ff81d220ac4138823007e039a05ec013017602a400180bd01d2208c073877d00f209ac22c80e10e3902f605d80a9000609946338783024202f453640f187ae0314074862501ce0cac6b18597053633ac226861e817702ec00180f101f709743d440f184ca02ee05d80ef803a03a205dc0bb016618ba05dc82f004a000c49c87bf12620f5c00d80698026039a012c00300d2370403480bb01de048405480b3153a019c551826500060092034c0bb00260074077806901e203e6001824681e3048453682b70006022405e40698176004c00e80ef012a000c073806901d220ac5fa808c80d3004c073801d01d201e419583a508ba01a41878bf7105101a6578847500d102ee00180ba816f03a4313861f053603c2050c0a1062202dc07bc31101ee03e413288ee81f3038c13280e917ea039a07bc7c30f961dfc01987aa8143023409d80f71056211c0508089107503de13280e901ce2fd431640f19432))) (q (ReplayFast.packedGroup 3 0x24fa006c013000e0074074800f1d4602a40738017053603f44728ceb016615645f9861e80130064006804f002e00240098001003a137c10180b304ca18bc07883c9027d002600e801700d200540044019802600440598017003a38ac00480e7002b01cc711852f01690036006801103fa004c073804f0002031400680151ca201aa00ac01704d6005c00c801b0536005200dc00d04ca20ba00ac04f0002005c00a8265003a003438e80e90792011c4114019801a038a00bc017009e000400e80a901f6005c05985f118ce04840068d710032020413c851b0746008c05e40198026005c633800d00661e0403c826708b2) (q (ReplayFast.packedGroup 2 0x4002848b000e3942004c0090071001600284730015001600480050002014449a4005802e001466f80050152005c227800d005a004c003801d01d2039c4aa8559001e33ac63a40058152122c2278005001a004c00e80e9001e039c4aa85570ab2159400a88e5124e0dfc4904015800e33ac58888ef05a2) (ReplayFast.packedGroup 0 0x30022005c132800900a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20499 : (runProg 6 (evenMask 217) (s20499,get4 s20499 0) p20499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h64 h69 h84 h93 h96 h99 h100 h108 h117 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s20499 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5411 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,(R Z5872 u127 127),Z1235,Z1235⟩,(R Z2635 u19 19),(R Z4798 u127 127)⟩,⟨⟨Z477,(R (R (R Z5520 u93 93) u96 96) u127 127),Z477,Z477⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z6957,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,(R (R Z2902 u54 54) u64 64),Z4949⟩,⟨⟨(R Z704 u94 94),(R Z5617 u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u71 Z2007 71),Z7775,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5055 u127 127)⟩,⟨⟨(R u84 Z999 84),Z5777,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2318 u46 46) u61 61),Z3789,Z5317⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5434 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1336 u94 94),Z6080,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2693,(R Z4828 u96 96)⟩,⟨⟨Z532,(R Z5549 u93 93),Z532,Z532⟩,⟨(R u100 Z1741 100),(R (R Z7205 u11 11) u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u57 Z2946 57),(R Z4970 u93 93)⟩,⟨⟨Z777,(R (R Z5634 u96 96) u117 117),Z777,Z777⟩,Z2070,(R u126 Z3304 126),(R Z5218 u117 117)⟩,⟨⟨(R u84 Z1020 84),Z5796,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z2402,Z3861,(R Z5335 u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5475,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,(R (R (R Z6422 u19 19) u35 35) u99 99),Z1392,Z1392⟩,(R u100 (R u84 Z2712 84) 100),Z4884⟩,⟨⟨Z578,(R (R Z5571 u93 93) u127 127),Z578,Z578⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z7452 u28 28),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u121 Z2963 121),(R Z4988 u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z5650 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2128 121),Z3564,(R Z5238 u96 96)⟩,⟨⟨Z1082,Z5820,Z1082,Z1082⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R u3 Z4369 3) u93 93) u96 96),Z5363⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5500,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6550 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2836,Z4928⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5598 u96 96),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7643 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u57 Z3034 57),Z5026⟩,⟨⟨(R u84 Z904 84),(R Z5746 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u108 (R u100 Z2270 100) 108),Z3716,Z5283⟩,⟨⟨(R u71 Z1171 71),(R Z5852 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2542 121),Z4748,Z5387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5420 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1270 121),(R (R Z5978 u4 4) u19 19),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2660 u99 99),Z4806⟩,⟨⟨Z483,(R Z5536 u93 93),Z483,Z483⟩,⟨(R u30 Z1620 30),Z7008,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2912,Z4955⟩,⟨⟨(R u71 Z740 71),(R (R Z5621 u96 96) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2019 71),(R (R Z7781 u35 35) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3201 126),(R Z5195 u96 96)⟩,⟨⟨(R u84 Z1004 84),(R Z5782 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2345,Z3806,Z5321⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z5439 u96 96) u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1340 u94 94),(R (R Z6142 u35 35) u99 99),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u100 Z2698 100),(R Z4833 u96 96)⟩,⟨⟨(R Z541 u67 67),(R Z5553 u93 93),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u100 Z1750 100),(R (R Z7255 u11 11) u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 Z2951 121),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z797,(R Z5638 u96 96),Z797,Z797⟩,Z2083,Z3337,(R Z5225 u93 93)⟩,⟨⟨Z1032,Z5800,Z1032,Z1032⟩,Z2429,Z3866,(R (R Z5339 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5479,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1424,(R Z6456 u28 28),Z1424,Z1424⟩,(R (R Z2744 u54 54) u61 61),Z4889⟩,⟨⟨(R u108 Z585 108),(R Z5575 u93 93),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u100 Z1863 100),Z7460,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u126 (R u121 Z2997 121) 126),Z5006⟩,⟨⟨Z882,Z5712,Z882,Z882⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3579,(R (R Z5243 u96 96) u117 117)⟩,⟨⟨Z1114,Z5829,Z1114,Z1114⟩,Z2489,(R (R (R u3 Z4453 3) u96 96) u117 117),Z5370⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z5505 u117 117) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6568 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2873 u117 117) u127 127),Z4934⟩,⟨⟨Z679,(R Z5603 u96 96),Z679,Z679⟩,⟨Z1959,Z7704,Z1959,Z1959⟩,(R u121 Z3059 121),Z5037⟩,⟨⟨Z908,(R Z5751 u127 127),Z908,Z908⟩,(R u108 (R u100 Z2276 100) 108),Z3737,(R Z5297 u127 127)⟩,⟨⟨Z1177,(R Z5857 u117 117),Z1177,Z1177⟩,Z2576,Z4778,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5424 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1282 u93 93),(R (R Z5992 u4 4) u28 28),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R Z2664 u99 99),(R Z4819 u93 93)⟩,⟨⟨Z488,(R Z5540 u93 93),Z488,Z488⟩,⟨(R u65 Z1695 65),Z7077,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2927,Z4960⟩,⟨⟨(R u71 Z748 71),(R Z5625 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2044,(R u126 Z3207 126),Z5201⟩,⟨⟨(R u84 Z1010 84),Z5786,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u126 Z2384 126),Z3829,(R Z5326 u127 127)⟩⟩,⟨⟨⟨Z290,Z5454,Z290,Z290⟩,⟨(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z6206 u11 11) u35 35) u99 99),(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28)⟩,Z2703,Z4849⟩,⟨⟨Z546,(R (R Z5558 u93 93) u127 127),Z546,Z546⟩,⟨(R u100 Z1754 100),(R Z7401 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2955 121),(R Z4980 u96 96)⟩,⟨⟨(R Z810 u96 96),(R (R Z5642 u96 96) u127 127),(R Z810 u96 96),(R Z810 u96 96)⟩,(R u121 Z2112 121),Z3434,(R Z5229 u93 93)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z5806 u127 127),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R Z2448 u127 127),Z3881,(R Z5344 u96 96)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5490 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1435 84),Z6512,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2815 126),Z4895⟩,⟨⟨Z593,(R Z5579 u93 93),Z593,Z593⟩,⟨Z1879,(R Z7522 u28 28),Z1879,Z1879⟩,(R u57 Z3020 57),Z5016⟩,⟨⟨(R u84 Z892 84),(R Z5731 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u108 Z2175 108),Z3619,Z5268⟩,⟨⟨(R Z1127 u94 94),(R Z5837 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u108 Z2499 108),Z4736,Z5377⟩⟩,⟨⟨⟨Z453,(R (R Z5512 u93 93) u96 96),Z453,Z453⟩,⟨(R u30 Z1521 30),(R (R (R Z6754 u4 4) u11 11) u28 28),(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R (R Z2877 u117 117) u127 127),(R Z4939 u96 96)⟩,⟨⟨Z689,(R Z5608 u96 96),Z689,Z689⟩,⟨Z1966,(R (R (R Z7749 u28 28) u35 35) u99 99),Z1966,Z1966⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z5042⟩,⟨⟨(R u84 Z945 84),Z5756,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u108 (R u100 Z2283 100) 108),Z3759,(R Z5303 u117 117)⟩,⟨⟨(R u84 Z1209 84),(R Z5862 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2585 u54 54) u58 58),(R Z4785 u93 93),Z5400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z5428 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6008 u4 4),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2668,(R Z4823 u93 93)⟩,⟨⟨Z520,(R Z5545 u93 93),Z520,Z520⟩,⟨Z1712,Z7142,Z1712,Z1712⟩,(R u57 Z2939 57),(R Z4965 u127 127)⟩,⟨⟨Z758,(R Z5629 u96 96),Z758,Z758⟩,(R u100 Z2062 100),(R (R Z3233 u61 61) u64 64),(R Z5207 u127 127)⟩,⟨⟨(R u84 Z1016 84),(R Z5792 u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u126 Z2391 126),Z3840,(R Z5331 u93 93)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5469 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1388,Z6308,Z1388,Z1388⟩,(R u100 (R u84 Z2708 84) 100),Z4865⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z5566 u93 93),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1758,(R Z7434 u28 28),Z1758,Z1758⟩,(R u121 Z2959 121),(R Z4984 u96 96)⟩,⟨⟨(R u65 Z847 65),(R (R Z5646 u96 96) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2121 121),Z3496,(R Z5233 u93 93)⟩,⟨⟨Z1077,(R Z5815 u127 127),Z1077,Z1077⟩,(R Z2453 u127 127),Z3885,(R (R Z5348 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5495 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u30 Z1455 30),(R Z6536 u28 28),(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2825,Z4921⟩,⟨⟨Z632,(R (R (R Z5583 u93 93) u117 117) u127 127),Z632,Z632⟩,⟨Z1908,(R Z7597 u19 19),Z1908,Z1908⟩,(R u57 Z3030 57),Z5022⟩,⟨⟨Z899,Z5741,Z899,Z899⟩,(R (R (R Z2213 u11 11) u35 35) u44 44),Z3708,Z5278⟩,⟨⟨(R u71 Z1163 71),(R Z5846 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2512 57),Z4744,Z5382⟩⟩,⟨⟨⟨Z469,(R (R Z5516 u93 93) u96 96),Z469,Z469⟩,⟨Z1560,(R (R Z6846 u4 4) u28 28),Z1560,Z1560⟩,Z2888,Z4945⟩,⟨⟨(R Z699 u94 94),(R (R Z5613 u96 96) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1973,(R Z7767 u28 28),Z1973,Z1973⟩,(R u108 Z3103 108),Z5048⟩,⟨⟨(R u84 Z952 84),Z5769,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u108 Z2291 108),Z3776,(R Z5312 u127 127)⟩,⟨⟨(R u84 Z1221 84),(R Z5867 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2610,Z4793,Z5406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1239 57),(R Z5968 u4 4),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2646,(R Z4799 u93 93)⟩,⟨⟨Z478,(R Z5532 u93 93),Z478,Z478⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6980,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,(R (R Z2904 u54 54) u64 64),(R Z4951 u127 127)⟩,⟨⟨(R u71 Z733 71),(R Z5618 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2012 71),(R (R Z7777 u35 35) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3195 126),(R Z5056 u127 127)⟩,⟨⟨(R u84 Z1000 84),(R Z5779 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z2336,Z3800,Z5318⟩⟩,⟨⟨⟨Z87,(R Z5436 u96 96),Z87,Z87⟩,⟨(R Z1337 u94 94),(R Z6118 u19 19),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2694,(R Z4829 u96 96)⟩,⟨⟨Z535,(R (R Z5550 u93 93) u127 127),Z535,Z535⟩,⟨Z1744,(R (R Z7248 u11 11) u28 28),Z1744,Z1744⟩,(R u57 Z2947 57),(R Z4971 u93 93)⟩,⟨⟨Z785,(R Z5635 u96 96),Z785,Z785⟩,(R u100 Z2073 100),(R (R Z3315 u96 96) u127 127),(R Z5221 u127 127)⟩,⟨⟨(R u84 Z1021 84),Z5797,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2404,Z3862,(R (R Z5336 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5476,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,(R (R (R Z6424 u19 19) u35 35) u99 99),Z1393,Z1393⟩,Z2735,(R Z4885 u117 117)⟩,⟨⟨(R u108 Z579 108),(R Z5572 u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7453,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u121 Z2964 121),(R Z4989 u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R Z5651 u96 96) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2136,Z3572,(R Z5240 u96 96)⟩,⟨⟨(R u30 Z1084 30),Z5821,(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R u3 Z4429 3) u96 96),Z5364⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5502 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6552 u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2857,Z4931⟩,⟨⟨Z652,(R Z5599 u96 96),Z652,Z652⟩,⟨Z1925,(R Z7650 u28 28),Z1925,Z1925⟩,(R u121 Z3046 121),(R Z5028 u127 127)⟩,⟨⟨(R u84 Z905 84),(R Z5747 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u108 Z2272 108),Z3722,Z5287⟩,⟨⟨(R u71 Z1172 71),(R Z5853 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2547 121),(R Z4750 u127 127),(R Z5389 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5421 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1271 121),(R Z5984 u4 4),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2661,Z4810⟩,⟨⟨Z484,(R Z5537 u93 93),Z484,Z484⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7044 u11 11),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2914,Z4956⟩,⟨⟨(R u71 Z742 71),(R Z5622 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2023 71),Z7784,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3202 126),Z5198⟩,⟨⟨(R u84 Z1006 84),(R Z5783 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2346,Z3823,Z5322⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5440 u96 96),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R (R Z1362 u11 11) u19 19) u28 28),Z6162,(R (R (R Z1362 u11 11) u19 19) u28 28),(R (R (R Z1362 u11 11) u19 19) u28 28)⟩,(R u84 Z2699 84),(R (R Z4834 u96 96) u117 117)⟩,⟨⟨(R Z543 u67 67),(R (R Z5555 u93 93) u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u100 Z1751 100),(R Z7260 u11 11),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2952 121),(R Z4976 u93 93)⟩,⟨⟨Z799,(R (R Z5639 u96 96) u117 117),Z799,Z799⟩,(R u57 Z2086 57),Z3339,(R Z5226 u93 93)⟩,⟨⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R Z5801 u127 127),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,Z2431,Z3868,(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5480 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1428 84),Z6472,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u126 Z2809 126),Z4891⟩,⟨⟨Z589,(R (R Z5576 u93 93) u127 127),Z589,Z589⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z7492 u19 19),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u126 (R u121 Z2998 121) 126),Z5007⟩,⟨⟨(R (R (R Z885 u2 2) u17 17) u20 20),Z5720,(R (R (R Z885 u2 2) u17 17) u20 20),(R (R (R Z885 u2 2) u17 17) u20 20)⟩,(R (R Z2160 u44 44) u58 58),Z3602,(R Z5244 u96 96)⟩,⟨⟨(R Z1123 u94 94),(R Z5831 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u108 Z2491 108),(R (R (R u3 Z4465 3) u96 96) u127 127),(R Z5372 u127 127)⟩⟩,⟨⟨⟨Z436,(R Z5508 u127 127),Z436,Z436⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6600,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R Z2874 u117 117),Z4935⟩,⟨⟨Z680,(R (R Z5604 u96 96) u117 117),Z680,Z680⟩,⟨Z1960,(R Z7738 u28 28),Z1960,Z1960⟩,(R u121 Z3060 121),(R Z5038 u117 117)⟩,⟨⟨Z909,Z5753,Z909,Z909⟩,(R u108 (R u100 Z2277 100) 108),Z3738,Z5298⟩,⟨⟨Z1182,(R Z5858 u117 117),Z1182,Z1182⟩,(R (R Z2581 u54 54) u58 58),Z4779,(R Z5396 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5425 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,(R Z5996 u4 4),Z1288,Z1288⟩,(R Z2665 u99 99),(R Z4820 u93 93)⟩,⟨⟨Z489,(R (R Z5541 u93 93) u127 127),Z489,Z489⟩,⟨(R u65 Z1703 65),(R Z7132 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2928,Z4961⟩,⟨⟨(R u71 Z749 71),(R Z5626 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z2057 100),(R u126 (R Z3210 u94 94) 126),Z5203⟩,⟨⟨(R u84 Z1012 84),(R Z5787 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u126 Z2386 126),Z3830,(R (R Z5327 u93 93) u96 96)⟩⟩,⟨⟨⟨Z292,(R Z5460 u117 117),Z292,Z292⟩,⟨(R (R (R Z1366 u11 11) u19 19) u28 28),(R (R (R Z6208 u11 11) u35 35) u99 99),(R (R (R Z1366 u11 11) u19 19) u28 28),(R (R (R Z1366 u11 11) u19 19) u28 28)⟩,(R u100 Z2704 100),Z4862⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R Z5559 u93 93),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z1755,Z7402,Z1755,Z1755⟩,(R u121 Z2956 121),(R Z4981 u96 96)⟩,⟨⟨(R u65 Z840 65),(R (R Z5643 u96 96) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2115 121),Z3437,(R Z5230 u93 93)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5808,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R Z2450 u127 127),Z3882,(R Z5345 u96 96)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z5492,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1440 84),Z6516,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u126 Z2816 126),(R Z4899 u117 117)⟩,⟨⟨Z599,(R (R Z5580 u93 93) u127 127),Z599,Z599⟩,⟨Z1898,Z7538,Z1898,Z1898⟩,(R u57 Z3021 57),(R Z5017 u117 117)⟩,⟨⟨(R u84 Z894 84),(R Z5737 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u108 Z2177 108),Z3620,(R Z5273 u117 117)⟩,⟨⟨(R Z1128 u94 94),Z5838,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2504,(R Z4737 u93 93),(R Z5378 u117 117)⟩⟩,⟨⟨⟨Z456,(R (R Z5513 u93 93) u96 96),Z456,Z456⟩,⟨Z1553,(R (R (R (R Z6757 u4 4) u11 11) u35 35) u99 99),Z1553,Z1553⟩,Z2878,Z4941⟩,⟨⟨Z691,(R Z5610 u96 96),Z691,Z691⟩,⟨Z1969,(R (R (R Z7751 u28 28) u35 35) u99 99),Z1969,Z1969⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5043 u117 117)⟩,⟨⟨(R u84 Z947 84),(R Z5757 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u108 (R u100 Z2285 100) 108),Z3760,Z5304⟩,⟨⟨Z1212,(R Z5864 u117 117),Z1212,Z1212⟩,(R (R Z2586 u54 54) u58 58),(R Z4786 u96 96),(R Z5402 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z5429 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,(R Z6012 u4 4),Z1317,Z1317⟩,Z2671,(R Z4824 u93 93)⟩,⟨⟨Z522,(R Z5546 u93 93),Z522,Z522⟩,⟨Z1729,Z7166,Z1729,Z1729⟩,(R u57 Z2940 57),(R (R Z4966 u93 93) u96 96)⟩,⟨⟨Z770,(R Z5630 u96 96),Z770,Z770⟩,(R u100 Z2067 100),(R (R Z3234 u61 61) u64 64),(R Z5208 u93 93)⟩,⟨⟨(R u84 Z1017 84),Z5793,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u126 Z2393 126),Z3858,(R Z5332 u93 93)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5470,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1389,Z6316,Z1389,Z1389⟩,(R u100 Z2709 100),(R Z4867 u127 127)⟩,⟨⟨Z574,(R Z5567 u93 93),Z574,Z574⟩,⟨Z1763,(R Z7444 u28 28),Z1763,Z1763⟩,(R u121 Z2960 121),(R Z4985 u96 96)⟩,⟨⟨(R u65 Z849 65),(R (R Z5647 u96 96) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2123 121),Z3517,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u30 Z1078 30),(R Z5816 u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2454,(R (R u3 Z4261 3) u96 96),(R Z5349 u96 96)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5496,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R (R (R Z6542 u28 28) u35 35) u99 99),Z1461,Z1461⟩,Z2826,Z4922⟩,⟨⟨Z638,(R Z5584 u93 93),Z638,Z638⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R Z7612 u19 19) u35 35) u99 99),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u57 Z3031 57),Z5023⟩,⟨⟨(R u84 Z901 84),(R Z5743 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u108 Z2219 108),Z3710,Z5279⟩,⟨⟨(R u71 Z1165 71),(R Z5848 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2518 57),Z4745,Z5383⟩⟩,⟨⟨⟨Z472,(R (R (R Z5517 u93 93) u96 96) u117 117),Z472,Z472⟩,⟨Z1566,(R Z6851 u4 4),Z1566,Z1566⟩,Z2897,Z4946⟩,⟨⟨(R Z701 u94 94),(R Z5614 u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1974,(R Z7768 u28 28),Z1974,Z1974⟩,(R u108 Z3107 108),(R Z5050 u127 127)⟩,⟨⟨(R Z969 u67 67),(R Z5773 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2295,Z3778,(R Z5313 u93 93)⟩,⟨⟨Z1224,(R Z5868 u127 127),Z1224,Z1224⟩,Z2611,Z4794,(R Z5407 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5416 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),(R Z5972 u4 4),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2652,(R Z4800 u96 96)⟩,⟨⟨Z480,(R Z5533 u93 93),Z480,Z480⟩,⟨(R (R Z1605 u93 93) u127 127),Z6990,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2910,(R Z4952 u93 93)⟩,⟨⟨(R u71 Z736 71),(R Z5619 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2013 71),(R (R Z7779 u35 35) u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3197 126),Z5193⟩,⟨⟨(R u84 Z1001 84),Z5780,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2342,Z3803,Z5319⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5437 u96 96),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1338,(R Z6130 u28 28),Z1338,Z1338⟩,(R u100 Z2695 100),(R Z4831 u96 96)⟩,⟨⟨Z538,(R Z5551 u93 93),Z538,Z538⟩,⟨Z1746,(R (R Z7249 u11 11) u28 28),Z1746,Z1746⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4972 u93 93)⟩,⟨⟨Z788,(R Z5636 u96 96),Z788,Z788⟩,(R u100 Z2075 100),Z3333,(R (R Z5222 u93 93) u96 96)⟩,⟨⟨(R u84 Z1022 84),(R Z5798 u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2407,Z3863,(R Z5337 u93 93)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5477 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1422 84),(R Z6442 u19 19),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2740 u54 54) u61 61),Z4886⟩,⟨⟨(R u108 Z581 108),(R (R Z5573 u93 93) u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7456,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨Z859,(R (R Z5652 u96 96) u127 127),Z859,Z859⟩,Z2145,Z3574,(R Z5241 u96 96)⟩,⟨⟨(R u30 Z1087 30),(R Z5822 u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u108 Z2486 108),(R (R u3 Z4437 3) u96 96),Z5366⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5503 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6560 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2858,Z4932⟩,⟨⟨(R u30 Z664 30),(R Z5601 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7655,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3048 121),Z5031⟩,⟨⟨(R u84 Z906 84),(R (R Z5749 u117 117) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u108 (R u100 Z2273 100) 108),Z3733,Z5290⟩,⟨⟨(R u71 Z1174 71),Z5855,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2548 121),(R Z4771 u96 96),Z5390⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5422 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1276 121),(R Z5988 u4 4),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2662 u99 99),(R Z4812 u127 127)⟩,⟨⟨Z485,(R (R Z5538 u93 93) u117 117),Z485,Z485⟩,⟨(R u65 Z1692 65),(R Z7072 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2925,Z4957⟩,⟨⟨(R u71 Z745 71),(R Z5623 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2024 u99 99),Z7788,(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u126 Z3204 126),Z5199⟩,⟨⟨(R u84 Z1007 84),(R Z5784 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u126 Z2380 126),Z3826,(R Z5323 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5441 u96 96),Z247,Z247⟩,⟨(R (R Z1363 u19 19) u28 28),Z6164,(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,(R u84 Z2701 84),(R Z4835 u96 96)⟩,⟨⟨(R Z544 u67 67),(R Z5556 u93 93),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u100 Z1752 100),(R Z7263 u11 11),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2953 121),(R Z4977 u93 93)⟩,⟨⟨(R Z807 u96 96),(R Z5640 u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,(R u57 Z2089 57),Z3341,(R Z5227 u93 93)⟩,⟨⟨Z1050,Z5802,Z1050,Z1050⟩,Z2438,Z3875,(R Z5342 u96 96)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5486,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1429 84),(R Z6494 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u126 Z2812 126),Z4892⟩,⟨⟨(R u108 Z591 108),(R (R Z5577 u93 93) u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u100 (R Z1867 u99 99) 100),Z7510,(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,Z3018,Z5009⟩,⟨⟨(R (R Z886 u17 17) u20 20),Z5722,(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,(R (R Z2161 u46 46) u58 58),Z3613,(R Z5245 u96 96)⟩,⟨⟨(R Z1124 u94 94),(R Z5833 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u108 Z2497 108),(R u3 Z4529 3),Z5375⟩⟩,⟨⟨⟨Z440,(R (R Z5510 u93 93) u96 96),Z440,Z440⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6664,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2875 u117 117) u127 127),Z4937⟩,⟨⟨Z683,(R Z5605 u96 96),Z683,Z683⟩,⟨Z1963,(R Z7739 u28 28),Z1963,Z1963⟩,(R Z3069 u127 127),Z5039⟩,⟨⟨Z910,Z5754,Z910,Z910⟩,(R u108 (R u100 Z2279 100) 108),Z3739,Z5301⟩,⟨⟨Z1197,(R (R Z5859 u117 117) u127 127),Z1197,Z1197⟩,(R (R Z2582 u54 54) u58 58),Z4782,Z5397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5426 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1293 30),(R (R (R Z6002 u4 4) u35 35) u99 99),(R u30 Z1293 30),(R u30 Z1293 30)⟩,Z2666,(R Z4821 u93 93)⟩,⟨⟨Z490,(R Z5542 u93 93),Z490,Z490⟩,⟨(R u65 Z1704 65),(R Z7134 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2929,(R Z4962 u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z5627 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2059,Z3231,Z5205⟩,⟨⟨(R u84 Z1013 84),Z5790,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u126 Z2388 126),Z3833,(R Z5329 u93 93)⟩⟩,⟨⟨⟨Z293,Z5467,Z293,Z293⟩,⟨Z1372,(R Z6232 u11 11),Z1372,Z1372⟩,(R u84 Z2705 84),Z4863⟩,⟨⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44),(R Z5563 u93 93),(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44),(R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44)⟩,⟨Z1756,(R Z7424 u28 28),Z1756,Z1756⟩,(R u121 Z2957 121),(R Z4982 u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z5644 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2117 121),Z3488,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5810 u127 127),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R Z2451 u127 127),Z3883,(R Z5346 u96 96)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z5493 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1443 u96 96),Z6528,(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u126 Z2818 126),Z4901⟩,⟨⟨Z626,(R (R Z5581 u93 93) u117 117),Z626,Z626⟩,⟨Z1899,(R (R Z7588 u19 19) u28 28),Z1899,Z1899⟩,(R u57 Z3022 57),Z5018⟩,⟨⟨Z895,Z5738,Z895,Z895⟩,Z2187,Z3672,Z5275⟩,⟨⟨(R u71 Z1158 71),Z5840,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2507,(R Z4738 u96 96),Z5379⟩⟩,⟨⟨⟨Z459,(R (R Z5514 u93 93) u96 96),Z459,Z459⟩,⟨Z1554,(R (R Z6783 u4 4) u28 28),Z1554,Z1554⟩,Z2884,Z4942⟩,⟨⟨Z693,(R Z5611 u96 96),Z693,Z693⟩,⟨Z1971,(R (R (R Z7752 u28 28) u35 35) u99 99),Z1971,Z1971⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5044⟩,⟨⟨(R u84 Z948 84),Z5758,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u108 (R u100 Z2286 100) 108),Z3762,(R Z5306 u127 127)⟩,⟨⟨(R u84 Z1215 84),(R (R Z5865 u117 117) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2607,Z4788,Z5403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z5432 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1322,(R Z6020 u4 4),Z1322,Z1322⟩,Z2677,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨Z525,(R (R Z5547 u93 93) u117 117),Z525,Z525⟩,⟨(R u100 Z1739 100),(R (R Z7192 u11 11) u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2941 57),(R Z4968 u93 93)⟩,⟨⟨Z771,(R Z5632 u96 96),Z771,Z771⟩,(R u100 Z2068 100),(R u126 Z3301 126),(R Z5209 u96 96)⟩,⟨⟨(R u84 Z1018 84),Z5794,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u126 Z2394 126),Z3859,(R Z5333 u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5471,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,Z6328,Z1390,Z1390⟩,(R u84 Z2710 84),Z4869⟩,⟨⟨(R u108 Z576 108),(R (R Z5568 u93 93) u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z7445 u28 28),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u121 Z2961 121),(R Z4986 u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z5648 u96 96) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2125 121),Z3519,(R Z5236 u96 96)⟩,⟨⟨Z1079,Z5817,Z1079,Z1079⟩,Z2463,(R u3 Z4269 3),(R Z5350 u96 96)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5498 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z6544 u28 28) u35 35) u99 99),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2827,(R Z4923 u93 93)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5585 u93 93) u127 127),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R (R Z7616 u19 19) u35 35) u99 99),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u57 Z3032 57),Z5024⟩,⟨⟨(R u84 Z902 84),Z5744,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u108 Z2222 108),Z3712,Z5280⟩,⟨⟨(R u71 Z1167 71),(R (R Z5849 u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2535 121),Z4746,Z5384⟩⟩,⟨⟨⟨Z473,(R (R Z5518 u93 93) u96 96),Z473,Z473⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z6854 u4 4),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,(R (R Z2899 u54 54) u64 64),Z4947⟩,⟨⟨(R Z702 u94 94),(R Z5615 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1975,(R (R Z7769 u35 35) u99 99),Z1975,Z1975⟩,(R u108 Z3116 108),(R Z5052 u117 117)⟩,⟨⟨(R u84 Z997 84),Z5774,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2310,Z3780,(R Z5314 u96 96)⟩,⟨⟨(R u84 Z1227 84),(R Z5869 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2612,(R Z4795 u117 117),Z5409⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5418 u93 93) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1265 121),(R Z5976 u4 4),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2657,Z4802⟩,⟨⟨Z482,(R Z5535 u93 93),Z482,Z482⟩,⟨Z1614,(R Z6999 u28 28),Z1614,Z1614⟩,Z2911,(R Z4953 u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z5620 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2018 71),(R (R Z7780 u35 35) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3200 126),(R Z5194 u93 93)⟩,⟨⟨(R u84 Z1002 84),Z5781,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2344,Z3805,Z5320⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5438 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1339 u94 94),(R Z6132 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u84 Z2696 84),(R Z4832 u96 96)⟩,⟨⟨(R Z540 u67 67),(R Z5552 u93 93),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u100 Z1749 100),(R (R Z7254 u11 11) u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2949 121),(R Z4973 u93 93)⟩,⟨⟨Z795,(R (R Z5637 u96 96) u127 127),Z795,Z795⟩,Z2080,Z3335,(R Z5224 u93 93)⟩,⟨⟨Z1023,Z5799,Z1023,Z1023⟩,Z2413,Z3864,(R Z5338 u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5478,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1423,Z6452,Z1423,Z1423⟩,(R (R Z2741 u54 54) u61 61),(R Z4888 u127 127)⟩,⟨⟨(R u108 Z582 108),(R Z5574 u93 93),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7459,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u126 (R u121 Z2996 121) 126),Z5003⟩,⟨⟨Z864,Z5708,Z864,Z864⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3575,(R Z5242 u96 96)⟩,⟨⟨Z1088,(R Z5827 u127 127),Z1088,Z1088⟩,(R u108 Z2487 108),(R (R u3 Z4449 3) u96 96),Z5368⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5504 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6562 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2872 u117 117) u127 127),(R Z4933 u117 117)⟩,⟨⟨(R u30 Z666 30),(R Z5602 u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1954,Z7659,Z1954,Z1954⟩,(R u121 Z3058 121),Z5036⟩,⟨⟨Z907,Z5750,Z907,Z907⟩,(R u108 Z2274 108),Z3735,Z5293⟩,⟨⟨(R u71 Z1175 71),(R Z5856 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2556 u117 117),Z4774,Z5392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5423 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1277 121),(R (R Z5990 u4 4) u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2663 u99 99),(R (R Z4813 u93 93) u96 96)⟩,⟨⟨Z486,(R Z5539 u93 93),Z486,Z486⟩,⟨(R u65 Z1694 65),Z7073,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2926,Z4959⟩,⟨⟨(R u71 Z746 71),(R (R Z5624 u96 96) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2030,Z7796,Z2030,Z2030⟩,(R u126 Z3205 126),Z5200⟩,⟨⟨(R u84 Z1008 84),(R (R Z5785 u117 117) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u126 Z2382 126),Z3827,Z5324⟩⟩,⟨⟨⟨Z287,(R (R Z5442 u96 96) u127 127),Z287,Z287⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z6196 u11 11) u28 28),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R u100 (R u84 Z2702 84) 100),(R (R Z4837 u96 96) u127 127)⟩,⟨⟨(R Z545 u67 67),(R Z5557 u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u100 Z1753 100),(R (R Z7381 u35 35) u99 99),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2954 121),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R Z809 u96 96),(R Z5641 u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u57 Z2095 57),Z3433,(R Z5228 u93 93)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z5804,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2440,Z3880,(R Z5343 u96 96)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5488,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1434 84),(R Z6496 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u126 Z2813 126),(R Z4893 u127 127)⟩,⟨⟨(R u108 Z592 108),(R Z5578 u93 93),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1871,Z7520,Z1871,Z1871⟩,(R u57 Z3019 57),Z5015⟩,⟨⟨(R u84 Z891 84),Z5723,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3618,(R (R Z5246 u96 96) u127 127)⟩,⟨⟨(R Z1126 u94 94),(R Z5836 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u108 Z2498 108),Z4735,Z5376⟩⟩,⟨⟨⟨Z452,(R (R Z5511 u93 93) u96 96),Z452,Z452⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6672,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R Z2876 u127 127),(R Z4938 u93 93)⟩,⟨⟨Z687,(R (R Z5607 u96 96) u127 127),Z687,Z687⟩,⟨Z1965,(R Z7740 u28 28),Z1965,Z1965⟩,Z3071,(R Z5041 u127 127)⟩,⟨⟨Z915,Z5755,Z915,Z915⟩,(R u108 (R u100 Z2282 100) 108),Z3758,(R Z5302 u127 127)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5861 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,(R Z2584 u58 58),Z4784,Z5398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z5427 u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1305 30),(R (R (R Z6004 u4 4) u35 35) u99 99),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2667,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z492,(R Z5544 u93 93),Z492,Z492⟩,⟨(R Z1706 u99 99),(R Z7135 u28 28),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2930,Z4963⟩,⟨⟨Z754,(R (R Z5628 u96 96) u117 117),Z754,Z754⟩,(R u100 Z2061 100),(R (R Z3232 u61 61) u64 64),Z5206⟩,⟨⟨(R u84 Z1014 84),Z5791,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u126 Z2390 126),Z3835,(R Z5330 u93 93)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5468,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1373,(R Z6256 u28 28),Z1373,Z1373⟩,(R u84 Z2707 84),(R Z4864 u117 117)⟩,⟨⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44),(R (R Z5565 u93 93) u127 127),(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44),(R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44)⟩,⟨Z1757,Z7425,Z1757,Z1757⟩,(R u121 Z2958 121),(R Z4983 u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z5645 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2119 121),Z3493,(R Z5232 u93 93)⟩,⟨⟨Z1076,(R Z5812 u117 117),Z1076,Z1076⟩,(R Z2452 u127 127),Z3884,(R Z5347 u96 96)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z5494,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 Z1449 30),Z6532,(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R Z2821 u117 117),(R Z4903 u127 127)⟩,⟨⟨Z629,(R (R Z5582 u93 93) u117 117),Z629,Z629⟩,⟨Z1902,(R (R (R (R Z7590 u19 19) u28 28) u35 35) u99 99),Z1902,Z1902⟩,(R u57 Z3029 57),(R Z5020 u127 127)⟩,⟨⟨Z897,Z5740,Z897,Z897⟩,(R (R Z2212 u11 11) u44 44),Z3707,Z5277⟩,⟨⟨(R u71 Z1161 71),(R Z5842 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2509 57),Z4742,(R Z5381 u127 127)⟩⟩,⟨⟨⟨Z467,(R (R Z5515 u93 93) u96 96),Z467,Z467⟩,⟨Z1557,(R (R Z6839 u4 4) u28 28),Z1557,Z1557⟩,Z2885,Z4943⟩,⟨⟨Z696,(R Z5612 u96 96),Z696,Z696⟩,⟨Z1972,(R Z7757 u28 28),Z1972,Z1972⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z5047 u117 117)⟩,⟨⟨(R u84 Z950 84),Z5761,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u108 (R u100 Z2288 100) 108),Z3763,Z5310⟩,⟨⟨(R u84 Z1220 84),Z5866,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2608,Z4789,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z5433 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1328,(R Z6028 u4 4),Z1328,Z1328⟩,(R (R Z2692 u20 20) u36 36),(R Z4827 u96 96)⟩,⟨⟨Z531,(R Z5548 u93 93),Z531,Z531⟩,⟨(R u100 Z1740 100),(R Z7200 u11 11),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u57 Z2945 57),(R Z4969 u93 93)⟩,⟨⟨Z774,(R Z5633 u96 96),Z774,Z774⟩,(R u100 Z2069 100),(R u126 Z3302 126),Z5212⟩,⟨⟨(R u84 Z1019 84),(R Z5795 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2401,Z3860,(R Z5334 u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5472 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R Z6364 u28 28),Z1391,Z1391⟩,(R u100 (R u84 Z2711 84) 100),Z4883⟩,⟨⟨Z577,(R Z5569 u93 93),Z577,Z577⟩,⟨(R u100 Z1857 100),(R Z7451 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2962 121),(R (R Z4987 u96 96) u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2126 121),Z3546,(R Z5237 u96 96)⟩,⟨⟨(R u30 Z1081 30),Z5818,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R u3 Z4317 3) u96 96),(R (R Z5351 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5499 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z6548 u28 28),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2830,(R Z4924 u96 96)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z5586 u93 93) u127 127),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7641,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u57 Z3033 57),(R Z5025 u117 117)⟩,⟨⟨(R u84 Z903 84),Z5745,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z2241 u99 99),Z3713,(R Z5281 u117 117)⟩,⟨⟨(R u71 Z1169 71),(R Z5851 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2541 121),(R Z4747 u117 117),Z5385⟩⟩,⟨⟨⟨Z476,(R (R Z5519 u93 93) u96 96),Z476,Z476⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z6855 u4 4),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,(R (R Z2900 u54 54) u64 64),(R Z4948 u117 117)⟩,⟨⟨(R Z703 u94 94),(R (R Z5616 u96 96) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1976,Z7771,Z1976,Z1976⟩,Z3119,Z5054⟩,⟨⟨(R u84 Z998 84),Z5776,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z2316 u46 46) u61 61),Z3782,Z5316⟩,⟨⟨(R Z1232 u96 96),(R (R Z5871 u117 117) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2613,Z4796,Z5410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20499 ok20499)
