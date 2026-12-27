import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25613 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855193843688383250456) (lf 155653) (lf 155653)) (node (lf 2751782921) (lf 8264952087519248678956) (lf 2751782921) (lf 2751782921)) (node (lf 1080987069898670224) (lf 963882477154910284) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3522845) (lf 7674728314962298044424) (lf 3522845) (lf 3522845))) (node (node (lf 42334217805837) (lf 8265123213309972791320) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 8634112148975479734316) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 1035951066443448416) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342687) (lf 7305649324896429572116) (lf 3342687) (lf 3342687))) (node (node (lf 99516339626117) (lf 1053928081825792028) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564735) (lf 1080962874132430900) (lf 1564735) (lf 1564735)) (node (lf 13208400242012120989734) (lf 137999044313114) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 954848891969896476) (lf 7674611236765148987428) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 120956816408724) (lf 864783492264230952) (lf 120956816408724) (lf 120956816408724)) (node (lf 1477220814650114056) (lf 8043735284817523802176) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507124760752) (lf 1130517869235929162) (lf 132507124760752) (lf 132507124760752)) (lf 9060515912))) (node (node (node (lf 1335435) (lf 810731500642664472) (lf 1335435) (lf 1335435)) (node (lf 792726454291169416) (lf 837764097147093036) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 46734814781461) (lf 963886875201421396) (lf 46734814781461) (lf 46734814781461)) (node (lf 3309873) (lf 7231790286609372577804) (lf 3309873) (lf 3309873))) (node (node (lf 1187979) (lf 6346436651858344083484) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 8265006135112823734324) (lf 12148170915) (lf 12148170915)) (node (lf 8265136760400524181660) (lf 1130484879457419272) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3457387) (lf 6125057705276382412822) (lf 3457387) (lf 3457387))) (node (node (lf 14429659287) (lf 8634058096983858167836) (lf 14429659287) (lf 14429659287)) (node (lf 1581246) (lf 864793391492759610) (lf 1581246) (lf 1581246)) (node (lf 7181262891) (lf 138001997414432) (lf 7181262891) (lf 7181262891)) (node (lf 963862688294420520) (lf 7453367402570055188518) (lf 963862688294420520) (lf 963862688294420520))) (node (node (lf 1297089471455658008) (lf 92365688209448) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 8043708269824413548682) (lf 8855419045659984740416) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056427) (lf 5682263782215928414216) (lf 2056427) (lf 2056427)) (lf 1035944471588290644))) (node (node (node (lf 9463472261) (lf 8855274908481676066840) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 7822338316140471222316) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672326) (lf 8855491114249139077204) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178821) (lf 738667307118886924) (lf 3178821) (lf 3178821))) (node (node (lf 936845489248239752) (lf 7895981168451274506268) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148048020) (lf 7822338320538517733428) (lf 12148048020) (lf 12148048020)) (node (lf 1004422578034032798) (lf 1130488178260787212) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3383707) (lf 747682203089240090) (lf 3383707) (lf 3383707))) (node (node (lf 84122774184073) (lf 774711499716657192) (lf 84122774184073) (lf 84122774184073)) (node (lf 8338874188302428700867) (lf 8855401027962940342330) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 925797) (lf 1130507971215212582) (lf 925797) (lf 925797)) (node (lf 94567060275244) (lf 7674737344151785357360) (lf 94567060275244) (lf 94567060275244))) (node (node (lf 55528894275619) (lf 8855392010868080934952) (lf 55528894275619) (lf 55528894275619)) (node (lf 936861435992506508) (lf 1008918473160097864) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3318163) (lf 747672307484590088) (lf 3318163) (lf 3318163)) (lf 126452897726564))) (node (node (node (lf 40134926082057) (lf 1053925882802536472) (lf 40134926082057) (lf 40134926082057)) (node (lf 401451) (lf 8855401020266358947884) (lf 401451) (lf 401451)) (node (lf 15101255833) (lf 1053959969005453398) (lf 15101255833) (lf 15101255833)) (node (lf 3375445) (lf 675621310113693716) (lf 3375445) (lf 3375445))) (node (node (lf 1220629) (lf 7527109337371195686940) (lf 1220629) (lf 1220629)) (node (lf 171528109326360) (lf 8486466143189543338036) (lf 171528109326360) (lf 171528109326360)) (node (lf 106993846205060452603936802) (lf 1130500273425743892) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 954846692946640920) (lf 999892582073188384) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 120409073868947) (lf 7896017203845363302440) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687899719) (lf 8855491099955487916090) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523735143) (lf 1130514568956166192) (lf 8523735143) (lf 8523735143)) (lf 1080962875944468532)) (node (node (lf 6641602578041397330052) (lf 8855446054063609479208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 53331750395977) (lf 119855223881800) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195157) (lf 7305658325498614562824) (lf 3195157) (lf 3195157)) (lf 702645111464624152)))) (node (node (node (node (lf 548899) (lf 7084324427007554584600) (lf 548899) (lf 548899)) (node (lf 3288670217) (lf 8855247897879028072492) (lf 3288670217) (lf 3288670217)) (node (lf 6107603027) (lf 8855419052257054507084) (lf 6107603027) (lf 6107603027)) (node (lf 3277089) (lf 7674755336560062316552) (lf 3277089) (lf 3277089))) (node (node (lf 112709673787525) (lf 1008889886126374936) (lf 112709673787525) (lf 112709673787525)) (node (lf 132504104607913) (lf 7084387492795500675124) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224362949183415074970) (lf 8855473106447699329120) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490145) (lf 6494019607249497178132) (lf 3490145) (lf 3490145))) (node (node (lf 7822122132367603810436) (lf 8486421093999130017820) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953575611) (lf 1035926878798266420) (lf 12953575611) (lf 12953575611)) (node (lf 16040911015) (lf 1130500273828397082) (lf 16040911015) (lf 16040911015)) (node (lf 1080949681804935196) (lf 7674638258362913259556) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 10671579287) (lf 8043645199630836695080) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 8634031095177303195712) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 1130534362313244752) (lf 679987) (lf 679987)) (lf 131950455947336))) (node (node (node (lf 1597603) (lf 8043591147639215128600) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 7896071249239915102252) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531270608053633044) (lf 8634058127770183745620) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3506485) (lf 8191020978444014092300) (lf 3506485) (lf 3506485))) (node (node (lf 1302667) (lf 7527028272577902870556) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 8855301945472603127860) (lf 1466515) (lf 1466515)) (node (lf 69825498701911) (lf 1130493675550572552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359091) (lf 7453232285785140805654) (lf 3359091) (lf 3359091))) (node (node (lf 7895918115861830975622) (lf 1008892086894460956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4765294659) (lf 1080966172667084858) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 138004682096672) (lf 131407411962027) (lf 131407411962027)) (node (lf 1008898684836642856) (lf 8191246172719034187814) (lf 1008898684836642856) (lf 1008898684836642856))) (node (node (lf 2885984291) (lf 92367433039912) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 8634085138372831739968) (lf 1679437) (lf 1679437)) (node (lf 2048220) (lf 7231790284410349322248) (lf 2048220) (lf 2048220)) (lf 117656804687958))) (node (node (node (lf 10000375941) (lf 7896071238244798824472) (lf 10000375941) (lf 10000375941)) (node (lf 3020251149) (lf 8855355984270085161004) (lf 3020251149) (lf 3020251149)) (node (lf 14967038163) (lf 981902373222563926) (lf 14967038163) (lf 14967038163)) (node (lf 3260743) (lf 6125057699778824273932) (lf 3260743) (lf 3260743))) (node (node (lf 1812127763) (lf 8633850931400998748188) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 8855355988668131672116) (lf 12819161239) (lf 12819161239)) (node (lf 193520556818464) (lf 1130496974353940492) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506559) (lf 6272631660065350516762) (lf 3506559) (lf 3506559))) (node (node (lf 84122707067016) (lf 8043555127638289121320) (lf 84122707067016) (lf 84122707067016)) (node (lf 46734412161093) (lf 8634058113476532584506) (lf 46734412161093) (lf 46734412161093)) (node (lf 827437) (lf 1130525563401519142) (lf 827437) (lf 827437)) (node (lf 1035922481355735084) (lf 8191291225207982391364) (lf 1035922481355735084) (lf 1035922481355735084))) (node (node (lf 55528894341157) (lf 963862685945610280) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448523) (lf 1008922871206674504) (lf 14027448523) (lf 14027448523)) (node (lf 3178761) (lf 999873890375434248) (lf 3178761) (lf 3178761)) (lf 131950724382820))) (node (node (node (lf 9740205152083657170948) (lf 918817893578801176) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 352295) (lf 8486484153190006341676) (lf 352295) (lf 352295)) (node (lf 1843353) (lf 8855446081551400173658) (lf 1843353) (lf 1843353)) (node (lf 3490133) (lf 6125012668180596998164) (lf 3490133) (lf 3490133))) (node (node (lf 46732801155093) (lf 8633913981795782049820) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371814629418) (lf 8265123228703135580212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442819) (lf 1130488178931875862) (lf 15772442819) (lf 15772442819)) (node (lf 1008889888475185176) (lf 999906875724562464) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 8043618171440365453450) (lf 8486313014205142695976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468229559387742274) (lf 954868679756546112) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1080995317913796814) (lf 1130512370872401982) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 105562176553024)) (node (node (lf 810742502000967812) (lf 92367433269288) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1513262256791060552) (lf 123153758814280) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 3211543) (lf 8781397851398063046664) (lf 3211543) (lf 3211543)) (lf 6641584554839210524696)))) (node (node (node (node (lf 1204357) (lf 8043555118842196099096) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 7822257251347178405932) (lf 11342766245) (lf 11342766245)) (node (lf 14295916691) (lf 1035940071327170636) (lf 14295916691) (lf 14295916691)) (node (lf 3162407) (lf 5534689831825006821388) (lf 3162407) (lf 3162407))) (node (node (lf 95118293049477) (lf 1035911484024848408) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080961228892078224) (lf 837768493448773684) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14832853197) (lf 1080990361923141732) (lf 14832853197) (lf 14832853197)) (node (lf 3391845) (lf 7674728321559367811092) (lf 3391845) (lf 3391845))) (node (node (lf 7822230220957885309060) (lf 8634031075386093895708) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105565935583390) (lf 864793387868880954) (lf 105565935583390) (lf 105565935583390)) (node (lf 1071983720075411622) (lf 1130514567479771162) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 810740301231980584) (lf 8191237164420267802660) (lf 810740301231980584) (lf 810740301231980584))) (node (node (lf 14966579351) (lf 8633941009990616088616) (lf 14966579351) (lf 14966579351)) (node (lf 1486246157188948034) (lf 8265105220901695832128) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2056371) (lf 630578716770140168) (lf 2056371) (lf 2056371)) (lf 112159514984524))) (node (node (node (lf 1409359877) (lf 8633886957998994522136) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 8633941012189639344172) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832804037) (lf 8855446078252865290324) (lf 14832804037) (lf 14832804037)) (node (lf 3277113) (lf 6493929530858903093260) (lf 3277113) (lf 3277113))) (node (node (lf 1695903) (lf 8264898035527627112476) (lf 1695903) (lf 1695903)) (node (lf 3557187621) (lf 963869282075738164) (lf 3557187621) (lf 3557187621)) (node (lf 123710025195679) (lf 1130507969201946632) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506547) (lf 7305793441184017317910) (lf 3506547) (lf 3506547))) (node (node (lf 1677910037) (lf 85770363502620) (lf 1677910037) (lf 1677910037)) (node (lf 13624713411) (lf 8633995063081749282874) (lf 13624713411) (lf 13624713411)) (node (lf 1126030764498763946) (lf 1130511269615927332) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 1035920282600914984) (lf 8191291208715307974694) (lf 1035920282600914984) (lf 1035920282600914984))) (node (node (lf 12013838499) (lf 8633995053186144632872) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 1080969471202197568) (lf 44535388872717) (lf 44535388872717)) (node (lf 1720444884563509310) (lf 675614713043927048) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1008926172627337306))) (node (node (node (lf 13221666949) (lf 8486367048604578218008) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 8486457131592242069548) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038103) (lf 1008923970986836054) (lf 14967038103) (lf 14967038103)) (node (lf 3457353) (lf 7453232280287582666764) (lf 3457353) (lf 3457353))) (node (node (lf 12013707411) (lf 810733699665920028) (lf 12013707411) (lf 12013707411)) (node (lf 12752044182) (lf 954862083760619572) (lf 12752044182) (lf 12752044182)) (node (lf 15101321425) (lf 1130517865075179532) (lf 15101321425) (lf 15101321425)) (node (lf 756688309610414104) (lf 7453250302382673575962) (lf 756688309610414104) (lf 756688309610414104))) (node (node (lf 50031738724379) (lf 8633850937998068514856) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 1008908579568877626) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929895) (lf 1130511270018580522) (lf 62129856929895) (lf 62129856929895)) (node (lf 954862086109429812) (lf 8781650092559614853200) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 88255274414891845003001860) (lf 963862687690440744) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893198023) (lf 981902372551442504) (lf 13893198023) (lf 13893198023)) (node (lf 3293449) (lf 7231862342004387381256) (lf 3293449) (lf 3293449)) (lf 1080992562758418538))) (node (node (node (lf 756683911430455428) (lf 954846690597830680) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 909351) (lf 1008900881242652716) (lf 909351) (lf 909351)) (node (lf 1558297154224275530) (lf 1080983764853358682) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424599) (lf 747678904554356756) (lf 3424599) (lf 3424599))) (node (node (lf 83418980840614172431630340) (lf 8043645193033766928412) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276715) (lf 981883683269722164) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603336999258325028) (lf 1130496975025029142) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 1053925884748972056) (lf 1071978764487606304) (lf 1053925884748972056) (lf 1053925884748972056))) (node (node (lf 18143888236557) (lf 7084387486198430908456) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035945575395639430) (lf 1053947873035092032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974385) (lf 1130534361105285182) (lf 1974385) (lf 1974385)) (lf 105562176782400)) (node (node (lf 11342766243) (lf 1080956278002286632) (lf 11342766243) (lf 11342766243)) (node (lf 132505178595533) (lf 8456536136) (lf 132505178595533) (lf 132505178595533)) (node (lf 3326231) (lf 7674611221371986198536) (lf 3326231) (lf 3326231)) (lf 7527028270378879615000)))) (node (node (node (node (lf 1204359) (lf 8633850929201975492632) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 837764095402262572) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698569923) (lf 8855473095452583051340) (lf 14698569923) (lf 14698569923)) (node (lf 3506473) (lf 6124985642184786214924) (lf 3506473) (lf 3506473))) (node (node (lf 7526974222789667537028) (lf 8855473066865280729112) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 7527136372163099492404) (lf 3959857203) (lf 3959857203)) (node (lf 15101304989) (lf 131949851967588) (lf 15101304989) (lf 15101304989)) (node (lf 3408231) (lf 8191291198819703324692) (lf 3408231) (lf 3408231))) (node (node (lf 152837887819799) (lf 8855401011470265925660) (lf 152837887819799) (lf 152837887819799)) (node (lf 35738356162593) (lf 8265006138411358617658) (lf 35738356162593) (lf 35738356162593)) (node (lf 1974441) (lf 137999849668640) (lf 1974441) (lf 1974441)) (node (lf 92368037019688) (lf 7453277330577507614758) (lf 92368037019688) (lf 92368037019688))) (node (node (lf 53328528777241) (lf 954855485617012776) (lf 53328528777241) (lf 53328528777241)) (node (lf 120410282221763) (lf 963875881829974080) (lf 120410282221763) (lf 120410282221763)) (node (lf 137454121795762) (lf 7231754255613330292744) (lf 137454121795762) (lf 137454121795762)) (lf 963886877550231636))) (node (node (node (lf 2483134469) (lf 7527109335172172431384) (lf 2483134469) (lf 2483134469)) (node (lf 1053936882281627786) (lf 954857684640268332) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1761367) (lf 116556689080404) (lf 1761367) (lf 1761367)) (node (lf 3473723) (lf 6051225687487578062860) (lf 3473723) (lf 3473723))) (node (node (lf 14026940557) (lf 756690507761254428) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 1035926877187407924) (lf 99517816152213) (lf 99517816152213)) (node (lf 8265145767599913156766) (lf 1130517864806744072) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3187075) (lf 8191246163922941165590) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 1080949680932519964) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 8855392020763685584954) (lf 14161600707) (lf 14161600707)) (node (lf 925803) (lf 1130525563267301412) (lf 925803) (lf 925803)) (node (lf 1080956278874701864) (lf 8781541985277836836906) (lf 1080956278874701864) (lf 1080956278874701864))) (node (node (lf 15235080355) (lf 8265096200508301541416) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849485) (lf 1035933475868033088) (lf 121509793849485) (lf 121509793849485)) (node (lf 3195139) (lf 7674521149379438624776) (lf 3195139) (lf 3195139)) (lf 123154631262304))) (node (node (node (lf 1237127) (lf 918817891968155672) (lf 1237127) (lf 1237127)) (node (lf 96768634470564) (lf 8043744281021662281772) (lf 96768634470564) (lf 96768634470564)) (node (lf 122609976533143) (lf 1080981565830103126) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178833) (lf 7453376395475658784780) (lf 3178833) (lf 3178833))) (node (node (lf 14161207443) (lf 8264952078723155656732) (lf 14161207443) (lf 14161207443)) (node (lf 3557105689) (lf 954862085505450036) (lf 3557105689) (lf 3557105689)) (node (lf 6913040483) (lf 1130488178797658132) (lf 6913040483) (lf 6913040483)) (node (lf 864774700399067160) (lf 999889283538255904) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 1270064576834265106) (lf 7084360464600666636328) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 112163408068740) (lf 102263037919290) (lf 112163408068740) (lf 112163408068740)) (node (lf 8523751535) (lf 1130525563669954602) (lf 8523751535) (lf 8523751535)) (lf 98965107015732)) (node (node (lf 99517413531813) (lf 8855419032465845207080) (lf 99517413531813) (lf 99517413531813)) (node (lf 16040714439) (lf 1053959967663112264) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 8781388844198808289288) (lf 3244301) (lf 3244301)) (lf 6346382606463792283672))) (node (node (node (lf 1269899) (lf 8265105198911463276568) (lf 1269899) (lf 1269899)) (node (lf 11216124835161333661736) (lf 1035922479141126188) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 121510733373595) (lf 1035947769519194202) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391835) (lf 1071938082556870676) (lf 3391835) (lf 3391835))) (node (node (lf 86321931657349) (lf 8633941003393546321948) (lf 86321931657349) (lf 86321931657349)) (node (lf 1126004372998078634) (lf 8855446060660679245876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 65427854647335) (lf 1130514567211335702) (lf 65427854647335) (lf 65427854647335)) (node (lf 756690508633669660) (lf 7674593222366639472676) (lf 756690508633669660) (lf 756690508633669660))) (node (node (lf 86322065875085) (lf 8264979106917989695528) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 918839883811356736) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194321) (lf 1130514570432561222) (lf 16175194321) (lf 16175194321)) (lf 112159514787912)) (node (node (lf 1384489) (lf 7527082324569524437036) (lf 1384489) (lf 1384489)) (node (lf 132506252353681) (lf 131949851967560) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326235) (lf 8191147077034557440008) (lf 3326235) (lf 3326235)) (lf 8264898033328603856920))))) (node (node (node (node (node (lf 286725) (lf 756688308737998872) (lf 286725) (lf 286725)) (node (lf 3288670245) (lf 810742497637990444) (lf 3288670245) (lf 3288670245)) (node (lf 1080987069898653840) (lf 8634040108973627719756) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3178785) (lf 8191237149027105013768) (lf 3178785) (lf 3178785))) (node (node (lf 1206988891270258692) (lf 981868288362102808) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132504104607917) (lf 8855473077860397006892) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675210) (lf 1053965465221365856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375457) (lf 7674584206371291693076) (lf 3375457) (lf 3375457))) (node (node (lf 117110136348821) (lf 1080949679992668188) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592315) (lf 98964503035956) (lf 4362592315) (lf 4362592315)) (node (lf 15504007367) (lf 1130493676758532122) (lf 15504007367) (lf 15504007367)) (node (lf 954848892238331932) (lf 8191120070829955956772) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 120956816408716) (lf 7527136365566029725736) (lf 120956816408716) (lf 120956816408716)) (node (lf 1477224663142137864) (lf 8265096213702441074752) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 974947) (lf 1130525565817438282) (lf 974947) (lf 974947)) (lf 9328951368))) (node (node (node (lf 1597579) (lf 7527082313574408159256) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 864785691287486508) (lf 1400875) (lf 1400875)) (node (lf 186922681647172) (lf 8486466160781729382484) (lf 186922681647172) (lf 186922681647172)) (node (lf 3375413) (lf 7305577262904345001996) (lf 3375413) (lf 3375413))) (node (node (lf 1187975) (lf 6641584557038233780252) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 864790091213045812) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 1130485978969063432) (lf 1826911) (lf 1826911)) (node (lf 3178861) (lf 6272631657866327261206) (lf 3178861) (lf 3178861))) (node (node (lf 10671546515) (lf 1008892085149630492) (lf 10671546515) (lf 10671546515)) (node (lf 12953567408) (lf 981886979388538938) (lf 12953567408) (lf 12953567408)) (node (lf 61030076604459) (lf 138002265882656) (lf 61030076604459) (lf 61030076604459)) (node (lf 963862688562855976) (lf 7674728331454972461094) (lf 963862688562855976) (lf 963862688562855976))) (node (node (lf 1297089473536073752) (lf 1035920280117641256) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 8634058124478226456714) (lf 981890280339488832) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2056411) (lf 666607513789169672) (lf 2056411) (lf 2056411)) (lf 1080980467862077524))) (node (node (node (lf 10000343173) (lf 864774696171208728) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 8265060173910305767468) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672278) (lf 1053958869493825620) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162439) (lf 747674506507845644) (lf 3162439) (lf 3162439))) (node (node (lf 1204243) (lf 8264916049926136627228) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 7896125296833490157620) (lf 12819259559) (lf 12819259559)) (node (lf 1843297) (lf 137998104789004) (lf 1843297) (lf 1843297)) (node (lf 3408255) (lf 882790193923620890) (lf 3408255) (lf 3408255))) (node (node (lf 10268893333) (lf 7527046293573482151976) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 963872583295090746) (lf 1613893) (lf 1613893)) (node (lf 925773) (lf 1130512369261789222) (lf 925773) (lf 925773)) (node (lf 954857688062918700) (lf 8781650082664010203198) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 29140078370853) (lf 954855488435683368) (lf 29140078370853) (lf 29140078370853)) (node (lf 990906280989769868) (lf 112156897542216) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3416479) (lf 882780298318970888) (lf 3416479) (lf 3416479)) (lf 126453166162020))) (node (node (node (lf 1188972293469052932) (lf 1080947480969412632) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 401447) (lf 963864886713696300) (lf 401447) (lf 401447)) (node (lf 1761433) (lf 1080981566769725526) (lf 1761433) (lf 1761433)) (node (lf 3391829) (lf 7305586274501646270484) (lf 3391829) (lf 3391829))) (node (node (lf 46732801122323) (lf 8043618171436002656284) (lf 46732801122323) (lf 46732801122323)) (node (lf 171528109228056) (lf 8634040095779488186420) (lf 171528109228056) (lf 171528109228056)) (node (lf 15772475619) (lf 1130507970007253012) (lf 15772475619) (lf 15772475619)) (node (lf 954846693215076376) (lf 999903577189629984) (lf 954846693215076376) (lf 954846693215076376))) (node (node (lf 6862900449933387776138) (lf 8043591156435308150824) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1468220762355195970) (lf 1053944575842664506) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 132507192090855) (lf 1130517867491098672) (lf 132507192090855) (lf 132507192090855)) (lf 98965107228724)) (node (node (lf 810742502202319010) (lf 1035920280117870632) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 62127843418185) (lf 123152013983816) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227925) (lf 7453232278088559411208) (lf 3227925) (lf 3227925)) (lf 8633778871607937433624)))) (node (node (node (node (lf 1161964990027153412) (lf 774702703623634968) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 10920688686960707141640) (lf 810742499382820908) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6107619411) (lf 1008918473428697164) (lf 6107619411) (lf 6107619411)) (node (lf 3178789) (lf 8781559980984648679432) (lf 3178789) (lf 3178789))) (node (node (lf 95118293082253) (lf 8634085116382599184408) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030800529) (lf 837768491569725492) (lf 132503030800529) (lf 132503030800529)) (node (lf 9224371956382669815962) (lf 8855491120846208843872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 7453250299084138692628) (lf 3514795) (lf 3514795))) (node (node (lf 7822230220957885309074) (lf 8633995046589074866204) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115691405471) (lf 8855491096656953032756) (lf 106115691405471) (lf 106115691405471)) (node (lf 15503777959) (lf 1130507970409906202) (lf 15503777959) (lf 15503777959)) (node (lf 85771236130844) (lf 8191147092427720228900) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 12819095707) (lf 8265006128515753967656) (lf 12819095707) (lf 12819095707)) (node (lf 58829979607107) (lf 8855392024062220468288) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 1130534363252768862) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060728904))) (node (node (node (lf 7158066364012550996100) (lf 8264952076524132401176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181131819) (lf 8265006130714777223212) (lf 7181131819) (lf 7181131819)) (node (lf 186922681532436) (lf 8855419056655101018196) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522869) (lf 8781316788803793485836) (lf 3522869) (lf 3522869))) (node (node (lf 1695883) (lf 7822176177757792567324) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 864790092957876276) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 1130494775062216712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391859) (lf 8191102048734865047574) (lf 3391859) (lf 3391859))) (node (node (lf 1253401) (lf 1035913683048103964) (lf 1253401) (lf 1253401)) (node (lf 5033730115) (lf 102263037689914) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 1130494776941264932) (lf 131407411765419) (lf 131407411765419)) (node (lf 92368037249064) (lf 7674755353052736733222) (lf 92368037249064) (lf 92368037249064))) (node (node (lf 6644080675) (lf 7822338313941447966760) (lf 6644080675) (lf 6644080675)) (node (lf 44535388921925) (lf 8855446067257749012544) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438225983) (lf 7305577260705321746440) (lf 69826438225983) (lf 69826438225983)) (lf 117657073123414))) (node (node (node (lf 11074117765) (lf 8043645190834743672856) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 7896161321232462676012) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134471) (lf 8634058128869695373398) (lf 14430134471) (lf 14430134471)) (node (lf 3342663) (lf 7231862344203410636812) (lf 3342663) (lf 3342663))) (node (node (lf 82814444134824463330082835) (lf 8855211860285916020764) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12752142502) (lf 7896161325630509187124) (lf 12752142502) (lf 12752142502)) (node (lf 1585320401457250336) (lf 1130500272888872972) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 702645113813434392) (lf 6493992588950267789338) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 1269787) (lf 8264916056523206393896) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 981886981804605498) (lf 55530505183301) (lf 55530505183301)) (node (lf 630829) (lf 1130534359494672422) (lf 630829) (lf 630829)) (node (lf 1053936880133685292) (lf 8781650085962545086532) (lf 1053936880133685292) (lf 1053936880133685292))) (node (node (lf 55528894275589) (lf 8486466136592473571368) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027448519) (lf 116554944118856) (lf 14027448519) (lf 14027448519)) (node (lf 3211529) (lf 6125057697579801018376) (lf 3211529) (lf 3211529)) (lf 9060728932))) (node (node (node (lf 1188989886728962057) (lf 8633995044390051610648) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 516139) (lf 8634058105779951190060) (lf 516139) (lf 516139)) (node (lf 123159665344664) (lf 1008926171754922074) (lf 123159665344664) (lf 123159665344664)) (node (lf 3539285) (lf 7231817312605183361044) (lf 3539285) (lf 3539285))) (node (node (lf 46732801187861) (lf 864776895194464284) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 981883681524891700) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442787) (lf 137998775877654) (lf 15772442787) (lf 15772442787)) (node (lf 83571944226840) (lf 1071964470836232224) (lf 83571944226840) (lf 83571944226840))) (node (node (lf 8043618172539877081226) (lf 8633886966795087544360) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127008023044291) (lf 963875879145504832) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957436268750) (lf 1130514569895690302) (lf 131957436268750) (lf 131957436268750)) (lf 954868683179196480)) (node (node (lf 810742502202318980) (lf 1035920281728499752) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1513271052884082760) (lf 126450683117640) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 3227927) (lf 6494019600652427411464) (lf 3227927) (lf 3227927)) (lf 6862945483724127797272)))) (node (node (node (node (lf 1335429) (lf 8264916047727113371672) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 7896044227642150830124) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698602707) (lf 1053954470105088076) (lf 14698602707) (lf 14698602707)) (node (lf 3260711) (lf 5682263784414951669772) (lf 3260711) (lf 3260711))) (node (node (lf 112710479093893) (lf 1053925882802765848) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080969475564863632) (lf 8633913994989921583156) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832853149) (lf 126452293746788) (lf 14832853149) (lf 14832853149)) (node (lf 3457381) (lf 8191237155624174780436) (lf 3457381) (lf 3457381))) (node (node (lf 1237015) (lf 8855392004271011168284) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 1974503) (lf 1130517866014703642) (lf 1974503) (lf 1974503)) (node (lf 837761898996252712) (lf 8191246171619522560036) (lf 837761898996252712) (lf 837761898996252712))) (node (node (lf 14966841503) (lf 8855301938875533361192) (lf 14966841503) (lf 14966841503)) (node (lf 113813212455107) (lf 963875880085143616) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 6051162634893771505672) (lf 1859795) (lf 1859795)) (lf 1053954472319729740))) (node (node (node (lf 2483101701) (lf 8855247886883911794712) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 8855301941074556616748) (lf 129205167022243) (lf 129205167022243)) (node (lf 14832803989) (lf 1035944469373681748) (lf 14832803989) (lf 14832803989)) (node (lf 3309881) (lf 7231799293808627335180) (lf 3309881) (lf 3309881))) (node (node (lf 927828394321723526) (lf 756690506016423964) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3557187605) (lf 981883680853655604) (lf 3557187605) (lf 3557187605)) (node (lf 123710025162959) (lf 1130511267736879112) (lf 123710025162959) (lf 123710025162959)) (node (lf 3539315) (lf 7453367393773962166294) (lf 3539315) (lf 3539315))) (node (node (lf 18143619768329) (lf 8634112140179386712092) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 918836587021303866) (lf 14161584323) (lf 14161584323)) (node (lf 1126030764498567338) (lf 1130512369127571492) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 1053934680841994280) (lf 7453277332776530870314) (lf 1053934680841994280) (lf 1053934680841994280))) (node (node (lf 15235063971) (lf 8855355982071061905448) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 105561572802624) (lf 114912724082885) (lf 114912724082885)) (node (lf 1720444884026638398) (lf 6051207670890045292552) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1053962168901124186))) (node (node (node (lf 13221798021) (lf 8633941001194523066392) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 8634031084182186917932) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430036119) (lf 8855446079352376918102) (lf 14430036119) (lf 14430036119)) (node (lf 3162443) (lf 7453250294686092181516) (lf 3162443) (lf 3162443))) (node (node (lf 14161191059) (lf 7822230220953321111580) (lf 14161191059) (lf 14161191059)) (node (lf 104465551376534) (lf 8486457135990288580660) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101305041) (lf 1130525561656688652) (lf 15101305041) (lf 15101305041)) (node (lf 774702707851493400) (lf 747687700647411744) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 50031738707987) (lf 8855211866882985787432) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 1035930175722520634) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574827) (lf 1130512369530224682) (lf 69826572574827) (lf 69826572574827)) (lf 954862086377865268)) (node (node (lf 95119098552483) (lf 8265123222106065813544) (lf 95119098552483) (lf 95119098552483)) (node (lf 14966972619) (lf 1008923970718318664) (lf 14966972619) (lf 14966972619)) (node (lf 3326217) (lf 7305649318299359805448) (lf 3326217) (lf 3326217)) (lf 128652189614186))) (node (node (node (lf 756688309476966532) (lf 8634031073187070640152) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 909375) (lf 8634085127377715462188) (lf 909375) (lf 909375)) (node (lf 1558297154224275482) (lf 119855223963738) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473751) (lf 882786895388737556) (lf 3473751) (lf 3473751))) (node (node (lf 99516071190675) (lf 8265006121918684200988) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015911276699) (lf 1008905279289163828) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 1130500273559961622) (lf 1892455) (lf 1892455)) (node (lf 1053925885017407512) (lf 6494001601647080685604) (lf 1053925885017407512) (lf 1053925885017407512))) (node (node (lf 15944730714125) (lf 837761894499958824) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575865442438) (lf 1080969471201968192) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584211025) (lf 1130517868833275972) (lf 7584211025) (lf 7584211025)) (lf 105562445217856)) (node (node (lf 15503532199) (lf 6862999537914772619308) (lf 15503532199) (lf 15503532199)) (node (lf 132506252353741) (lf 1080990361923141704) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162395) (lf 7231916385199915925512) (lf 3162395) (lf 3162395)) (lf 7822176175558769311768)))) (node (node (node (node (lf 1335431) (lf 8855211858086892765208) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 8486340038001930223660) (lf 11879653541) (lf 11879653541)) (node (lf 14698569875) (lf 8855491109851092566092) (lf 14698569875) (lf 14698569875)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 7527046280383705464964) (lf 8855491081263790243864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840787) (lf 7822284277342989189172) (lf 3959840787) (lf 3959840787)) (node (lf 14832804045) (lf 1080990362862747750) (lf 14832804045) (lf 14832804045)) (node (lf 3424615) (lf 882787994900365334) (lf 3424615) (lf 3424615))) (node (node (lf 152837887811602) (lf 8265123215508996046876) (lf 152837887811602) (lf 152837887811602)) (node (lf 4362477601) (lf 8486367067296275890234) (lf 4362477601) (lf 4362477601)) (node (lf 16108011688) (lf 138000118136864) (lf 16108011688) (lf 16108011688)) (node (lf 92368305455144) (lf 8191147093527231856678) (lf 92368305455144) (lf 92368305455144))) (node (node (lf 53330676293661) (lf 963862685005971496) (lf 53330676293661) (lf 53330676293661)) (node (lf 129206375243971) (lf 8265123235300205346880) (lf 129206375243971) (lf 129206375243971)) (node (lf 8523800679) (lf 7453115184498247565320) (lf 8523800679) (lf 8523800679)) (lf 1008922873824018516))) (node (node (node (lf 4630618117) (lf 8043618169236979400728) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578930204810) (lf 963864884029227052) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 52232641470535) (lf 8634112170965712289876) (lf 52232641470535) (lf 52232641470535)) (node (lf 3506491) (lf 6125012663782550487052) (lf 3506491) (lf 3506491))) (node (node (lf 11879456905) (lf 6641602571436743295004) (lf 11879456905) (lf 11879456905)) (node (lf 12148162724) (lf 1053941275965325364) (lf 12148162724) (lf 12148162724)) (node (lf 1008928926708973726) (lf 1130525561388253192) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3219847) (lf 7674755344256643710998) (lf 3219847) (lf 3219847))) (node (node (lf 2214797333) (lf 6641602578033813061672) (lf 2214797333) (lf 2214797333)) (node (lf 15235342531) (lf 8043744288718243676218) (lf 15235342531) (lf 15235342531)) (node (lf 876645) (lf 1130534359360454692) (lf 876645) (lf 876645)) (node (lf 92368037462056) (lf 8191291210914331230250) (lf 92368037462056) (lf 92368037462056))) (node (node (lf 12013887651) (lf 954855486690852904) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 8855491103254022799424) (lf 114912724033677) (lf 114912724033677)) (node (lf 3219847) (lf 8191029983444245594120) (lf 3219847) (lf 3219847)) (lf 1035951068658057312))) (node (node (node (lf 1368199) (lf 954846689523990552) (lf 1368199) (lf 1368199)) (node (lf 96768634470540) (lf 8265105209906579554348) (lf 96768634470540) (lf 96768634470540)) (node (lf 999917328870719638) (lf 117656200708182) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211601) (lf 7674737324360576057356) (lf 3211601) (lf 3211601))) (node (node (lf 12013756563) (lf 810733701544968220) (lf 12013756563) (lf 12013756563)) (node (lf 4362412057) (lf 8043744285419708792884) (lf 4362412057) (lf 4362412057)) (node (lf 7181492323) (lf 137998641659924) (lf 7181492323) (lf 7181492323)) (node (lf 83571943997464) (lf 882796790993436704) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 120407194837147) (lf 810740296735686696) (lf 120407194837147) (lf 120407194837147)) (node (lf 116561454579844) (lf 8634112156672061128762) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438324327) (lf 1130534359763107882) (lf 69826438324327) (lf 69826438324327)) (lf 98965375451188)) (node (node (lf 95119098552453) (lf 1008898682219397160) (lf 95119098552453) (lf 95119098552453)) (node (lf 16040845519) (lf 1080981565829988424) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 6272640657369000624136) (lf 3260685) (lf 3260685)) (lf 6641530511643681980440))) (node (node (node (lf 1400971) (lf 963853889852588056) (lf 1400971) (lf 1400971)) (node (lf 106114751766697) (lf 1053936877919043628) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610245066955) (lf 8855491117547673960538) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440987) (lf 6272631656766815633428) (lf 3440987) (lf 3440987))) (node (node (lf 99516339658901) (lf 8855301932278463594524) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004372998078618) (lf 1008905281033994292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13208400242012121219142) (lf 1130517865746268182) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 810733703893778460) (lf 8191102056431446442020) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 121506572230805) (lf 837761896379007016) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120453641) (lf 8633995066380284166208) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194289) (lf 1130517868967493702) (lf 16175194289) (lf 16175194289)) (lf 116557292929096)) (node (node (lf 2751782949) (lf 7822230229749414133804) (lf 2751782949) (lf 2751782949)) (node (lf 1080987069898670284) (lf 954875277900152908) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3375389) (lf 8781442887394336833544) (lf 3375389) (lf 3375389)) (lf 756688306993168408))))) (node (node (node (node (node (lf 548869) (lf 6641602569237720039448) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 8486313016404165951532) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 8855401037858544992332) (lf 1728595) (lf 1728595)) (node (lf 3211553) (lf 8781532959386884407304) (lf 3211553) (lf 3211553))) (node (node (lf 1207006483456303108) (lf 8855419023669752184856) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 132503030833297) (lf 8855491092258906521644) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675162) (lf 1080987063388242016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408225) (lf 8191093040436098662420) (lf 3408225) (lf 3408225))) (node (node (lf 117110136283269) (lf 8265060165114212745244) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956091) (lf 8634112153373526245428) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007335) (lf 1130494776270176282) (lf 15504007335) (lf 15504007335)) (node (lf 1035913685531148316) (lf 7231916400593078714404) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 990878240020267148) (lf 7822284270745919422504) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 954868680830386240) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 1130534361910591562) (lf 974931) (lf 974931)) (lf 126452897726536))) (node (node (node (lf 1335443) (lf 7822230218754297856024) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 7527136367765052981292) (lf 3959791659) (lf 3959791659)) (node (lf 186922681647124) (lf 8855401042256591503444) (lf 186922681647124) (lf 186922681647124)) (node (lf 3391797) (lf 7453151215494289850380) (lf 3391797) (lf 3391797))) (node (node (lf 1302673) (lf 6862945485923151052828) (lf 1302673) (lf 1302673)) (node (lf 1532083) (lf 8486367063997741006900) (lf 1532083) (lf 1532083)) (node (lf 53332690034775) (lf 1130488177992351752) (lf 53332690034775) (lf 53332690034775)) (node (lf 3285391) (lf 6493992586751244533782) (lf 3285391) (lf 3285391))) (node (node (lf 14429642899) (lf 8634085118581622439964) (lf 14429642899) (lf 14429642899)) (node (lf 1581232) (lf 1008908577555415098) (lf 1581232) (lf 1581232)) (node (lf 13355938164155175485482) (lf 138002668584992) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 981877087072370728) (lf 7453376409769309945894) (lf 981877087072370728) (lf 981877087072370728))) (node (node (lf 1335331) (lf 1053934678895558696) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 1008911876358930496) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056379) (lf 6051198663690790535176) (lf 2056379) (lf 2056379)) (lf 981902375571374166))) (node (node (node (lf 11074084997) (lf 7527136356769936703512) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 918828888695078956) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419007622332438) (lf 1080980467258097748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211591) (lf 882782497342226444) (lf 3211591) (lf 3211591))) (node (node (lf 1543675923) (lf 774704904525938716) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 918833286741590068) (lf 12819259543) (lf 12819259543)) (node (lf 53332689952801) (lf 1130493675819008012) (lf 53332689952801) (lf 53332689952801)) (node (lf 3441023) (lf 891797393312579610) (lf 3441023) (lf 3441023))) (node (node (lf 10268893321) (lf 7822194198753371848744) (lf 10268893321) (lf 10268893321)) (node (lf 46734143692867) (lf 8265123232001670463546) (lf 46734143692867) (lf 46734143692867)) (node (lf 925741) (lf 1130514568285077542) (lf 925741) (lf 925741)) (node (lf 963864887317676076) (lf 7674737355146901635140) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 55528357437477) (lf 8043744278822639026216) (lf 55528357437477) (lf 55528357437477)) (node (lf 990904631520952460) (lf 1053954470104891464) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3449251) (lf 891787497707929608) (lf 3449251) (lf 3449251)) (lf 128652189450340))) (node (node (node (lf 1188989885655097348) (lf 7822338305145354944536) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 516145) (lf 8265123224305089069100) (lf 516145) (lf 516145)) (node (lf 1843413) (lf 1008926170010091610) (lf 1843413) (lf 1843413)) (node (lf 3424597) (lf 8191029990041315360788) (lf 3424597) (lf 3424597))) (node (node (lf 29139004497941) (lf 8264979100320919928860) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 8855401024664405458996) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 1130514567077117972) (lf 15504007363) (lf 15504007363)) (node (lf 963853892201398296) (lf 891820483057057824) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 8043492070650799079562) (lf 8264952085320225423400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1468229558448218178) (lf 1080966173606936634) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131407411994831) (lf 1130525564072607792) (lf 131407411994831) (lf 131407411994831)) (lf 1008908580441292858)) (node (node (lf 774711505958748292) (lf 1053934678895788072) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 62128917192781) (lf 1053965465221333064) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293461) (lf 7674593206973476683784) (lf 3293461) (lf 3293461)) (lf 8855139800492854706200)))) (node (node (node (node (lf 1106053) (lf 7527046284777389129752) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 7084387488397454164012) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698586323) (lf 8634085144969901506636) (lf 14698586323) (lf 14698586323)) (node (lf 3195173) (lf 8191291192222633558024) (lf 3195173) (lf 3195173))) (node (node (lf 112710479126669) (lf 8855446045267516456984) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607889) (lf 7822257255745224917044) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305051) (lf 1080987064327864416) (lf 15101305051) (lf 15101305051)) (node (lf 3309923) (lf 7305793440084505690132) (lf 3309923) (lf 3309923))) (node (node (lf 7822230218758660702340) (lf 8043735265026314502172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953575583) (lf 1053941277307781172) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526567) (lf 1130511268944838682) (lf 131407143526567) (lf 131407143526567)) (node (lf 774711504212951080) (lf 7305793448880598712356) (lf 774711504212951080) (lf 774711504212951080))) (node (node (lf 14966579355) (lf 864783494143279144) (lf 14966579355) (lf 14966579355)) (node (lf 1486237360156401730) (lf 954868682575216704) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2056419) (lf 5460866824533992112136) (lf 2056419) (lf 2056419)) (lf 963882479503720524))) (node (node (node (lf 1089541) (lf 810731502521712664) (lf 1089541) (lf 1089541)) (node (lf 10994736881380184383522) (lf 864785693166534700) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 14832804051) (lf 1008922871475208276) (lf 14832804051) (lf 14832804051)) (node (lf 3178809) (lf 6051207673089068548108) (lf 3178809) (lf 3178809))) (node (node (lf 1302663) (lf 7895963154052764991516) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 918833285130944564) (lf 12550824083) (lf 12550824083)) (node (lf 1576312652513886294) (lf 1130496974085505032) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3424627) (lf 6494019608349008805910) (lf 3424627) (lf 3424627))) (node (node (lf 18143619768341) (lf 1053928081826021404) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033746499) (lf 8265060181606887161914) (lf 5033746499) (lf 5033746499)) (node (lf 129207851638955) (lf 1130496975964553252) (lf 129207851638955) (lf 129207851638955)) (node (lf 92368305684520) (lf 8191264187117543702566) (lf 92368305684520) (lf 92368305684520))) (node (node (lf 11208532131) (lf 7896125290236420390952) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 1035933474257403968) (lf 44535388921869) (lf 44535388921869)) (node (lf 1720444884563640414) (lf 7674512142180183867400) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1080981567373705302))) (node (node (node (lf 13221601413) (lf 8265006119719660945432) (lf 13221601413) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 8265096202707324796972) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134423) (lf 8855419057754612645974) (lf 14430134423) (lf 14430134423)) (node (lf 3375433) (lf 7453223273088327909388) (lf 3375433) (lf 3375433))) (node (node (lf 10134659219) (lf 774704906270769180) (lf 10134659219) (lf 10134659219)) (node (lf 12752142486) (lf 8043735278220454035508) (lf 12752142486) (lf 12752142486)) (node (lf 193520556703776) (lf 1130507969470382092) (lf 193520556703776) (lf 193520556703776)) (node (lf 702645114081869848) (lf 8191093043734633545754) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 32437539397651) (lf 774711501595705384) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042054213) (lf 1008908577824047162) (lf 55531042054213) (lf 55531042054213)) (node (lf 13429734147099646853164) (lf 1130500274902138922) (lf 13429734147099646853164) (lf 13429734147099646853164)) (node (lf 864790093561856052) (lf 7674755370644922777670) (lf 864790093561856052) (lf 864790093561856052))) (node (node (lf 88253503491431971867082756) (lf 8634040089182418419752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966989007) (lf 1053958868151468104) (lf 14966989007) (lf 14966989007)) (node (lf 3227913) (lf 6272631650169745866760) (lf 3227913) (lf 3227913)) (lf 9329164388))) (node (node (node (lf 6198790635083801870468) (lf 8855355973274968883224) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 909355) (lf 8855419034664868462636) (lf 909355) (lf 909355)) (node (lf 1794139) (lf 1035947767908565082) (lf 1794139) (lf 1794139)) (node (lf 3359063) (lf 7305604288900155785236) (lf 3359063) (lf 3359063))) (node (node (lf 46732801122309) (lf 7822284264148849655836) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814563866) (lf 8634058110177997701172) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1053968771877191842) (lf 1130493676490096662) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 83572212662296) (lf 936857579513495584) (lf 83572212662296) (lf 83572212662296))) (node (node (lf 1286173) (lf 8855247895680004816936) (lf 1286173) (lf 1286173)) (node (lf 963883583311200390) (lf 1008911876090298432) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957436235982) (lf 1130517868430622782) (lf 131957436235982) (lf 131957436235982)) (lf 963875882433953856)) (node (node (lf 1368103) (lf 8855491090059883266088) (lf 1368103) (lf 1368103)) (node (lf 1513271053890756680) (lf 128649974808648) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 3277079) (lf 7231889363602151653384) (lf 3277079) (lf 3277079)) (lf 7084306412609045069848)))) (node (node (node (node (lf 1597573) (lf 774702705502683160) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 8043618180232095678508) (lf 11879653543) (lf 11879653543)) (node (lf 14430134467) (lf 1080976068271964236) (lf 14430134467) (lf 14430134467)) (node (lf 3309863) (lf 666609712812425228) (lf 3309863) (lf 3309863))) (node (node (lf 112711552966797) (lf 1080947480969642008) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564830864) (lf 8855274923874838855732) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101305045) (lf 1080992560946430052) (lf 15101305045) (lf 15101305045)) (node (lf 3506533) (lf 7674737328758622568468) (lf 3506533) (lf 3506533))) (node (node (lf 152833727062034) (lf 8265105201110486532124) (lf 152833727062034) (lf 152833727062034)) (node (lf 4362592305) (lf 7896071256936496496698) (lf 4362592305) (lf 4362592305)) (node (lf 16175128745) (lf 1130525562596212762) (lf 16175128745) (lf 16175128745)) (node (lf 864783496492089384) (lf 8781650068370359042084) (lf 864783496492089384) (lf 864783496492089384))) (node (node (lf 999903581552459926) (lf 864783495888109608) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 120410416455883) (lf 8486466149786613104704) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 6272523563778688778248) (lf 1859763) (lf 1859763)) (lf 1080976069815566412))) (node (node (node (lf 4630585349) (lf 810731504266543128) (lf 4630585349) (lf 4630585349)) (node (lf 837764100167843978) (lf 864785694911365164) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295802005) (lf 1053958868151599188) (lf 14295802005) (lf 14295802005)) (node (lf 3359035) (lf 7453160222693544607756) (lf 3359035) (lf 3359035))) (node (node (lf 9731940489) (lf 8633832917002489233436) (lf 9731940489) (lf 9731940489)) (node (lf 3557072917) (lf 1008905279020531764) (lf 3557072917) (lf 3557072917)) (node (lf 122610245099727) (lf 1130512367248523272) (lf 122610245099727) (lf 122610245099727)) (node (lf 3252619) (lf 7674728322658879438870) (lf 3252619) (lf 3252619))) (node (node (lf 2214797335) (lf 8855491083462813499420) (lf 2214797335) (lf 2214797335)) (node (lf 15235326147) (lf 954865382295502906) (lf 15235326147) (lf 15235326147)) (node (lf 1126029114627145898) (lf 1130514568150859812) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 1053934681110429736) (lf 7453340383171314171946) (lf 1053934681110429736) (lf 1053934681110429736))) (node (node (lf 11476983971) (lf 7896161319033439420456) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 8634112159970596012096) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162371) (lf 7231799291609604079624) (lf 3162371) (lf 3162371)) (lf 119855828156506))) (node (node (node (lf 7231862348606289805445) (lf 8855301930079440338968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 8855392013067104190508) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 1035945568885309526) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195211) (lf 8191120057635816423436) (lf 3195211) (lf 3195211))) (node (node (lf 10403111059) (lf 7896017197248293535772) (lf 10403111059) (lf 10403111059)) (node (lf 4362510377) (lf 8634031088580233429044) (lf 4362510377) (lf 4362510377)) (node (lf 123709958095056) (lf 1130534357749841932) (lf 123709958095056) (lf 123709958095056)) (node (lf 810731504870522904) (lf 882795691481792544) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 1270046982634954770) (lf 774711503340535848) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 117111747289221) (lf 1053944574500438074) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584211051) (lf 1130514568553513002) (lf 7584211051) (lf 7584211051)) (lf 963869285364187188)) (node (node (lf 99517145063587) (lf 981877084455125032) (lf 99517145063587) (lf 99517145063587)) (node (lf 16040714443) (lf 117654455763016) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 7674584199774221926408) (lf 3178765) (lf 3178765)) (lf 131950456062064))) (node (node (node (lf 756688309946753158) (lf 8855392002071987912728) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1450033) (lf 8855446056262632734764) (lf 1450033) (lf 1450033)) (node (lf 1558297154224209946) (lf 8634112174264247173210) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490135) (lf 891794094777696276) (lf 3490135) (lf 3490135))) (node (node (lf 99516339626131) (lf 864776897073512476) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911211163) (lf 8486511179185817124916) (lf 105015911211163) (lf 105015911211163)) (node (lf 56631493189671) (lf 1130507970141470742) (lf 56631493189671) (lf 56631493189671)) (node (lf 1080947482513244184) (lf 7231871364596804927524) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 18143888187405) (lf 7822257249148155150376) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 105561572573248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210993) (lf 1130525565414785092) (lf 7584210993) (lf 7584210993)) (lf 1035933476472012864)) (node (node (lf 15503515811) (lf 7084360466799689891884) (lf 15503515811) (lf 15503515811)) (node (lf 123709085556881) (lf 1080992560946430024) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195163) (lf 7305703361494888349704) (lf 3195163) (lf 3195163)) (lf 7895963151853741735960)))) (node (node (node (node (lf 1597575) (lf 6862999526919656341528) (lf 1597575) (lf 1597575)) (node (lf 11342749833) (lf 8633913990591875072044) (lf 11342749833) (lf 11342749833)) (node (lf 8043744303020015894674) (lf 1053954471447314508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3375405) (lf 6493920523659648335884) (lf 3375405) (lf 3375405))) (node (node (lf 7527046286980976582794) (lf 1053925884144992280) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482931) (lf 7896071253637961613364) (lf 1482931) (lf 1482931)) (node (lf 14832803997) (lf 1080992561886003306) (lf 14832803997) (lf 14832803997)) (node (lf 3457383) (lf 936831191234117654) (lf 3457383) (lf 3457383))) (node (node (lf 10268893331) (lf 981870487385358364) (lf 10268893331) (lf 10268893331)) (node (lf 12953567408) (lf 8633941019886220738618) (lf 12953567408) (lf 12953567408)) (node (lf 1925227) (lf 138000520839200) (lf 1925227) (lf 1925227)) (node (lf 954855489039663144) (lf 7453340380972290916390) (lf 954855489039663144) (lf 954855489039663144))) (node (node (lf 53330676293657) (lf 981877083783888936) (lf 53330676293657) (lf 53330676293657)) (node (lf 129207314784459) (lf 981890278594658368) (lf 129207314784459) (lf 129207314784459)) (node (lf 8523800663) (lf 7674476113383164837896) (lf 8523800663) (lf 8523800663)) (lf 116557293060180))) (node (node (node (lf 2483200005) (lf 8264979098121896673304) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 94564711465004) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 52232641470487) (lf 8855473099850629562452) (lf 52232641470487) (lf 52232641470487)) (node (lf 3350935) (lf 7231817308207136849932) (lf 3350935) (lf 3350935))) (node (node (lf 14026940553) (lf 774704902646890524) (lf 14026940553) (lf 14026940553)) (node (lf 12148162708) (lf 1080962874132201524) (lf 12148162708) (lf 12148162708)) (node (lf 1008928926708908190) (lf 1130534357481406472) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3416479) (lf 8191291199919214952470) (lf 3416479) (lf 3416479))) (node (node (lf 1677893641) (lf 6862963506918730334248) (lf 1677893641) (lf 1677893641)) (node (lf 14161633475) (lf 8265105217603160948794) (lf 14161633475) (lf 14161633475)) (node (lf 876621) (lf 1130496976098770982) (lf 876621) (lf 876621)) (node (lf 92368305897512) (lf 7305793455477668479024) (lf 92368305897512) (lf 92368305897512))) (node (node (lf 15235113123) (lf 8486457129393218813992) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 1080969472141819968) (lf 121509793800333) (lf 121509793800333)) (node (lf 3227907) (lf 693629111553441800) (lf 3227907) (lf 3227907)) (lf 1080987064931844192))) (node (node (node (lf 1630343) (lf 1008889885857742872) (lf 1630343) (lf 1630343)) (node (lf 95119165653132) (lf 963864884968865836) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761493) (lf 8855473100950141190230) (lf 1761493) (lf 1761493)) (node (lf 3244369) (lf 8191264172823892541452) (lf 3244369) (lf 3244369))) (node (node (lf 14161240211) (lf 8633886960198017777692) (lf 14161240211) (lf 14161240211)) (node (lf 1405158271601672216) (lf 8265105214304626065460) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 6913024067) (lf 1130494775867523092) (lf 6913024067) (lf 6913024067)) (node (lf 83572212432920) (lf 909818389160312864) (lf 83572212432920) (lf 83572212432920))) (node (node (lf 102814874558611) (lf 7527082322370501181480) (lf 102814874558611) (lf 102814874558611)) (node (lf 116561924366468) (lf 8855473085556978401338) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449960551) (lf 1130507971886301232) (lf 7449960551) (lf 7449960551)) (lf 1035926879402246196)) (node (node (lf 99517145063557) (lf 8486511172588747358248) (lf 99517145063557) (lf 99517145063557)) (node (lf 8781650092566125297862) (lf 117656200593480) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3522835) (lf 6494001586253917896712) (lf 3522835) (lf 3522835)) (lf 7084252369413516525592))) (node (node (node (lf 1663115) (lf 8855401009271242670104) (lf 1663115) (lf 1663115)) (node (lf 97318390276241) (lf 1080958476085919788) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610245066907) (lf 1053962168028708954) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490139) (lf 6493992585651732906004) (lf 3490139) (lf 3490139))) (node (node (lf 99516071190661) (lf 864776898818342940) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998013082) (lf 1035926877187637300) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13208400242012121219110) (lf 1130525562327777302) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 810733704162213916) (lf 7231889378995314442276) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 121506572181645) (lf 8633913988392851816488) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120437257) (lf 8855355995265201438784) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507191877809) (lf 1130525565549002822) (lf 132507191877809) (lf 132507191877809)) (lf 117656804573256)) (node (node (lf 22542605918217) (lf 7896017206044386557996) (lf 22542605918217) (lf 22542605918217)) (node (lf 1008921229322190992) (lf 8634031101774372962380) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3391773) (lf 7305793433487435923464) (lf 3391773) (lf 3391773)) (lf 8486258962213521129496))))) (node (node (node (node (node (lf 548883) (lf 6862963498122637312024) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 8633886968994110799916) (lf 2751766537) (lf 2751766537)) (node (lf 5839167571) (lf 981896875664425036) (lf 5839167571) (lf 5839167571)) (node (lf 3244321) (lf 8191246156226359771144) (lf 3244321) (lf 3244321))) (node (node (lf 1207006484530044932) (lf 981868290106933272) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 106114751733905) (lf 1053936879261270060) (lf 106114751733905) (lf 106114751733905)) (node (lf 9224371956933029609626) (lf 123153758847072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440993) (lf 7453232284685629177876) (lf 3440993) (lf 3440993))) (node (node (lf 6641530511650192507012) (lf 918820092602056732) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8523341883) (lf 8855473082258443518004) (lf 8523341883) (lf 8523341883)) (node (lf 16040911047) (lf 1130496975293464602) (lf 16040911047) (lf 16040911047)) (node (lf 1053928084040663068) (lf 7453277329477995986980) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 120956816359564) (lf 7896071247040891846696) (lf 120956816359564) (lf 120956816359564)) (node (lf 50032947060803) (lf 8486457142587358347328) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 1130525566220091472) (lf 811091) (lf 811091)) (lf 128652189450312))) (node (node (node (lf 1597587) (lf 7896017195049270280216) (lf 1597587) (lf 1597587)) (node (lf 7181017131) (lf 7822284272944942678060) (lf 7181017131) (lf 7181017131)) (node (lf 1531270608053633044) (lf 981901273710936148) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3424565) (lf 7674512144379207122956) (lf 3424565) (lf 3424565))) (node (node (lf 1695889) (lf 7084306414808068325404) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 8633941016587685855284) (lf 1466531) (lf 1466531)) (node (lf 69825498701915) (lf 137997836353544) (lf 69825498701915) (lf 69825498701915)) (node (lf 3482023) (lf 7231862349700968775702) (lf 3482023) (lf 3482023))) (node (node (lf 14429708439) (lf 8855446047466539712540) (lf 14429708439) (lf 14429708439)) (node (lf 1597507) (lf 1053944574500208698) (lf 1597507) (lf 1597507)) (node (lf 131407411962059) (lf 138003608223776) (lf 131407411962059) (lf 131407411962059)) (node (lf 1008898684568207400) (lf 7674737338654227218470) (lf 1008898684568207400) (lf 1008898684568207400))) (node (node (lf 2617548835) (lf 1080956277062434856) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 8486511185782886891584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056413) (lf 6493920521460625080328) (lf 2056413) (lf 2056413)) (lf 1008923973335646294))) (node (node (node (lf 13221568645) (lf 7822284261949826400280) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 8633995055385167888428) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248573974) (lf 8265123247394833252438) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227975) (lf 891789696731185164) (lf 3227975) (lf 3227975))) (node (node (lf 1812111379) (lf 8486276978811053899804) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 8633995059783214399540) (lf 12013854871) (lf 12013854871)) (node (lf 193520556818512) (lf 1130494775330652172) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473791) (lf 6125057707475405668378) (lf 3473791) (lf 3473791))) (node (node (lf 10268876937) (lf 7895981175048344272936) (lf 10268876937) (lf 10268876937)) (node (lf 55531042021443) (lf 981886980059775034) (lf 55531042021443) (lf 55531042021443)) (node (lf 827469) (lf 1130517866820010022) (lf 827469) (lf 827469)) (node (lf 94567328940076) (lf 8191246189211708604484) (lf 94567328940076) (lf 94567328940076))) (node (node (lf 55528894308389) (lf 8265105207707556298792) (lf 55528894308389) (lf 55528894308389)) (node (lf 990906280989720716) (lf 1080976068271767624) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3383707) (lf 936823494652723208) (lf 3383707) (lf 3383707)) (lf 131950455947364))) (node (node (node (lf 1188989886728839172) (lf 8265060162915189489688) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 909361) (lf 981879283478380588) (lf 909361) (lf 909361)) (node (lf 1745049) (lf 8634085152666482901082) (lf 1745049) (lf 1745049)) (node (lf 3473749) (lf 6051225691885624573972) (lf 3473749) (lf 3473749))) (node (node (lf 46731190542357) (lf 837755299309240348) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 963869284760207412) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (node (lf 981868290710913048) (lf 936856480001851424) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 8043618172539944263818) (lf 810740298614734888) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1468229559387750471) (lf 918839882200711232) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 131957436268774) (lf 1130534360165761072) (lf 131957436268774) (lf 131957436268774)) (lf 1053944576715079738)) (node (node (lf 810740302977712260) (lf 1080956277062664232) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 62128917192777) (lf 1080987063388209224) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162391) (lf 8191102041038283653128) (lf 3162391) (lf 3162391)) (lf 6346436649659320827928)))) (node (node (node (node (lf 1138821) (lf 7822194189957278826520) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 837764093523214380) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295916739) (lf 8855446073854818779212) (lf 14295916739) (lf 14295916739)) (node (lf 3309861) (lf 8781587002582412951560) (lf 3309861) (lf 3309861))) (node (node (lf 112711552868493) (lf 1008889887871205400) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446778294416) (lf 7896044232040197341236) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14832853205) (lf 1053968763756265572) (lf 14832853205) (lf 14832853205)) (node (lf 3375461) (lf 7453367392674450538516) (lf 3375461) (lf 3375461))) (node (node (lf 7822230220957683957892) (lf 954848889621086236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325087) (lf 1080962875072053300) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 1130512368456482842) (lf 131407143297191) (lf 131407143297191)) (node (lf 810740300963545128) (lf 7674728330355460833316) (lf 810740300963545128) (lf 810740300963545128))) (node (node (lf 12819095703) (lf 8486367057400671240232) (lf 12819095703) (lf 12819095703)) (node (lf 1486246156249423938) (lf 8043744292016778559552) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2056403) (lf 5682227753418909384712) (lf 2056403) (lf 2056403)) (lf 1008918476045942860))) (node (node (node (lf 872488965) (lf 8486313005409049673752) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 8486367059599694495788) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916693) (lf 8634085149367948017748) (lf 14295916693) (lf 14295916693)) (node (lf 3211577) (lf 6272568601973985820684) (lf 3211577) (lf 3211577))) (node (node (lf 1695879) (lf 8043537106642709839900) (lf 1695879) (lf 1695879)) (node (lf 1482805) (lf 954862082686779444) (lf 1482805) (lf 1482805)) (node (lf 123710025195727) (lf 1130500272620437512) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473779) (lf 7453250300183650320406) (lf 3473779) (lf 3473779))) (node (node (lf 13745439023113) (lf 1080949679992897564) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 8486421110491804434490) (lf 13356277955) (lf 13356277955)) (node (lf 1126030764498763978) (lf 1130500274499485732) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 1035920282332479528) (lf 8781559997477323096102) (lf 1035920282332479528) (lf 1035920282332479528))) (node (node (lf 11476967587) (lf 918826689671823400) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 1053947873035321408) (lf 42336231399437) (lf 42336231399437)) (node (lf 1720444884563640382) (lf 8191020976244990836744) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 117656804900950))) (node (node (node (lf 11074183301) (lf 864774698050256920) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 954857685714108460) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967038151) (lf 981902374967394390) (lf 14967038151) (lf 14967038151)) (node (lf 3408201) (lf 7674584201973245181964) (lf 3408201) (lf 3408201))) (node (node (lf 10403094675) (lf 7084360458003596869660) (lf 10403094675) (lf 10403094675)) (node (lf 11946737814) (lf 8265096207105371308084) (lf 11946737814) (lf 11946737814)) (node (lf 15101321437) (lf 1130514566540247052) (lf 15101321437) (lf 15101321437)) (node (lf 756688309341978648) (lf 7453232287984164061210) (lf 756688309341978648) (lf 756688309341978648))) (node (node (lf 50029725442067) (lf 8486276985408123666472) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042086981) (lf 8855446063959214129210) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 1130507971483648042) (lf 1957999) (lf 1957999)) (node (lf 98965106786356) (lf 8191291226307494019142) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 88255274378863047984037892) (lf 8855401018067335692328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040730831) (lf 1080980466318344264) (lf 16040730831) (lf 16040730831)) (node (lf 3260681) (lf 6493992579054663139336) (lf 3260681) (lf 3260681)) (lf 1080990363466727526))) (node (node (node (lf 684626317392527492) (lf 8043735262827291246616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 516135) (lf 981879285223211052) (lf 516135) (lf 516135)) (node (lf 52232909840411) (lf 1053962166686482522) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408215) (lf 738671705165398036) (lf 3408215) (lf 3408215))) (node (node (lf 83417800140907063963435012) (lf 7896071240443822080028) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1414162721943142426) (lf 8855419039062914973748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778560549) (lf 1130494776001740822) (lf 6778560549) (lf 6778560549)) (node (lf 1035911486239457304) (lf 999913472794427424) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 18143888236565) (lf 810740300359565352) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035941177349128326) (lf 105559827742784) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407344877774) (lf 1130525565012131902) (lf 131407344877774) (lf 131407344877774)) (lf 1008911878707740736)) (node (node (lf 1324114368224616482) (lf 1053934680238014504) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 123709085573325) (lf 131948912345160) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293463) (lf 7453250292487068925960) (lf 3293463) (lf 3293463)) (lf 756688305114120216)))) (node (node (node (node (lf 1138823) (lf 8486276976612030644248) (lf 1138823) (lf 1138823)) (node (lf 11342766217) (lf 8264979109117012951084) (lf 11342766217) (lf 11342766217)) (node (lf 14430134419) (lf 112158642569292) (lf 14430134419) (lf 14430134419)) (node (lf 3408169) (lf 6051198665889813790732) (lf 3408169) (lf 3408169))) (node (node (lf 6346382602072256233604) (lf 83571340247064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 864790089333997620) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 128651317035108) (lf 15101305037) (lf 15101305037)) (node (lf 3359079) (lf 7674755343157132083220) (lf 3359079) (lf 3359079))) (node (node (lf 1252047977019793426) (lf 963856088875843612) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 4362592289) (lf 8043645209526441345082) (lf 4362592289) (lf 4362592289)) (node (lf 1892521) (lf 1130534358689366042) (lf 1892521) (lf 1892521)) (node (lf 864783496760524840) (lf 7453250308979743342630) (lf 864783496760524840) (lf 864783496760524840))) (node (node (lf 35736342732825) (lf 918826688061177896) (lf 35736342732825) (lf 35736342732825)) (node (lf 129206509478091) (lf 8855401031261475225664) (lf 129206509478091) (lf 129206509478091)) (node (lf 1728691) (lf 6493884492663606050824) (lf 1728691) (lf 1728691)) (lf 112159246762060))) (node (node (node (lf 1409392645) (lf 7084387477402337886232) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578930204834) (lf 918828887084433452) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 990909030104334484) (lf 1080980466318475348) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3391803) (lf 7674521151578461880332) (lf 3391803) (lf 3391803))) (node (node (lf 11879456909) (lf 8855193845887406506012) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 98962757976116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008928926708973774) (lf 1130514566271811592) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3449251) (lf 7674737329858134196246) (lf 3449251) (lf 3449251))) (node (node (lf 1677910025) (lf 1053928083168247836) (lf 1677910025) (lf 1677910025)) (node (lf 13624729795) (lf 8634031091878768312378) (lf 13624729795) (lf 13624729795)) (node (lf 9224444022773874507946) (lf 1130517866685792292) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 1080956278606266408) (lf 7453367404769078444074) (lf 1080956278606266408) (lf 1080956278606266408))) (node (node (lf 12013854883) (lf 8043735271623384268840) (lf 12013854883) (lf 12013854883)) (node (lf 121509793849541) (lf 8855473088855513284672) (lf 121509793849541) (lf 121509793849541)) (node (lf 3187075) (lf 7305586267904576503816) (lf 3187075) (lf 3187075)) (lf 123154362826848))) (node (node (node (lf 1122439) (lf 864774699795087384) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 954857687458938924) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118211661586583) (lf 1053959967663226966) (lf 118211661586583) (lf 118211661586583)) (node (lf 3342667) (lf 7453367388276404027404) (lf 3342667) (lf 3342667))) (node (node (lf 12013723795) (lf 8043591149838238384156) (lf 12013723795) (lf 12013723795)) (node (lf 4362510361) (lf 8855392017465150701620) (lf 4362510361) (lf 4362510361)) (node (lf 1859683) (lf 1130485979774369812) (lf 1859683) (lf 1859683)) (node (lf 810731505138958360) (lf 891802890870751264) (lf 810731505138958360) (lf 810731505138958360))) (node (node (lf 1270064574820999186) (lf 6862999535715749363752) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 116561924366530) (lf 1080966172667314234) (lf 116561924366530) (lf 116561924366530)) (node (lf 69826572574823) (lf 1130517867088445482) (lf 69826572574823) (lf 69826572574823)) (lf 1008905281637974068)) (node (node (lf 99517413499043) (lf 8634058103580927934504) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966972615) (lf 1035945568885194824) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 8191093033839028895752) (lf 3195149) (lf 3195149)) (lf 6198808653873847435288))) (node (node (node (lf 1155211) (lf 8043744270026546003992) (lf 1155211) (lf 1155211)) (node (lf 62125695672361) (lf 1008900882987483180) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558295504352788506) (lf 8855473103149164445786) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359067) (lf 999880487445200916) (lf 3359067) (lf 3359067))) (node (node (lf 117110136283283) (lf 8486367050803601473564) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816351084699) (lf 8634085131775761973300) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029808136231) (lf 1130512368188047382) (lf 61029808136231) (lf 61029808136231)) (node (lf 83571944439832) (lf 7453232293481722200100) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 1279039888305635348) (lf 7896044225443127574568) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 44535120453701) (lf 7822338327135587500096) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856716849) (lf 1130534361507938372) (lf 62129856716849) (lf 62129856716849)) (lf 1080969472745799744)) (node (node (lf 1035920284480454790) (lf 810742495758942252) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 132505178579089) (lf 128651317035080) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244315) (lf 7674638242969750470664) (lf 3244315) (lf 3244315)) (lf 8043537104443686584344)))) (node (node (node (node (lf 1204363) (lf 7084360455804573614104) (lf 1204363) (lf 1204363)) (node (lf 11879653513) (lf 8855274919476792344620) (lf 11879653513) (lf 11879653513)) (node (lf 1744981) (lf 1080976069211586636) (lf 1744981) (lf 1744981)) (node (lf 3244337) (lf 7010429357724455305228) (lf 3244337) (lf 3244337))) (node (node (lf 7527046286980775231620) (lf 1080947481909264408) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550840499) (lf 8043645206227906461748) (lf 12550840499) (lf 12550840499)) (node (lf 14832738461) (lf 1130480481410842632) (lf 14832738461) (lf 14832738461)) (node (lf 3441003) (lf 999881586956828694) (lf 3441003) (lf 3441003))) (node (node (lf 10671562903) (lf 8486484144393913319452) (lf 10671562903) (lf 10671562903)) (node (lf 12953567408) (lf 8855301948771138011194) (lf 12953567408) (lf 12953567408)) (node (lf 7449960523) (lf 138001460477984) (lf 7449960523) (lf 7449960523)) (node (lf 954855489308098600) (lf 7305793449980110340134) (lf 954855489308098600) (lf 954855489308098600))) (node (node (lf 1297071879269613592) (lf 1008898681950765096) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 129207314800843) (lf 8634058116775067467840) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986798679) (lf 5534689829625983565832) (lf 7986798679) (lf 7986798679)) (lf 116557561495636))) (node (node (node (lf 4630814725) (lf 8633913979596758794264) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 1080958476085690412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 52232641372183) (lf 1035944470984310868) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 7305604284502109274124) (lf 3547567) (lf 3547567))) (node (node (lf 14027202705) (lf 7822194192156302082076) (lf 14027202705) (lf 14027202705)) (node (lf 99517749035156) (lf 98964502806580) (lf 99517749035156) (lf 99517749035156)) (node (lf 1008928926440472734) (lf 1130484879725854732) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359103) (lf 738675003700281370) (lf 3359103) (lf 3359103))) (node (node (lf 2214797321) (lf 7084324435803647606824) (lf 2214797321) (lf 2214797321)) (node (lf 15235375299) (lf 8634040099078023069754) (lf 15235375299) (lf 15235375299)) (node (lf 876589) (lf 1130500274633703462) (lf 876589) (lf 876589)) (node (lf 837764098019508268) (lf 7674728336952530599984) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 1351717) (lf 8634031081983163662376) (lf 1351717) (lf 1351717)) (node (lf 990906280989769924) (lf 981896874993221704) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3285391) (lf 738665108095631368) (lf 3285391) (lf 3285391)) (lf 123154363039840))) (node (node (node (lf 1122313) (lf 83569595187224) (lf 1122313) (lf 1122313)) (node (lf 96768634421388) (lf 8634040091381441675308) (lf 96768634421388) (lf 96768634421388)) (node (lf 1843415) (lf 8855491115348650704982) (lf 1843415) (lf 1843415)) (node (lf 3342673) (lf 8781650055176219508748) (lf 3342673) (lf 3342673))) (node (node (lf 7748434236364146507923) (lf 8855247889082935050268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171528109326376) (lf 963869283015376948) (lf 171528109326376) (lf 171528109326376)) (node (lf 6913024035) (lf 1130496974890811412) (lf 6913024035) (lf 6913024035)) (node (lf 918817895927611416) (lf 909820588183601184) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 120409073885339) (lf 7822230227550390878248) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 1035930177333149754) (lf 1630279) (lf 1630279)) (node (lf 8523735147) (lf 1130512369932877872) (lf 8523735147) (lf 8523735147)) (lf 1080962875676033076)) (node (node (lf 99517413499013) (lf 8634085125178692206632) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712209) (lf 1008926169741606984) (lf 1712209) (lf 1712209)) (node (lf 3178773) (lf 7231871349203642138632) (lf 3178773) (lf 3178773)) (lf 8043483061248158040088))) (node (node (node (lf 1155085) (lf 963853891597418520) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 94566456524844) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610245001371) (lf 1080983765792981082) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 7231862348601457147924) (lf 3318163) (lf 3318163))) (node (node (lf 117110136316053) (lf 85768618442780) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126002723126591642) (lf 1053941275965554740) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13208400238163494748198) (lf 1130534358420930582) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 85770967253020) (lf 7453250307880231714852) (lf 85770967253020) (lf 85770967253020))) (node (node (lf 86321998758028) (lf 8855274917277769089064) (lf 86321998758028) (lf 86321998758028)) (node (lf 1477224663142154308) (lf 7896161332227578953792) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16174948529) (lf 1130534361642156102) (lf 16174948529) (lf 16174948529)) (lf 123154362794056)) (node (node (lf 3288670247) (lf 8043591158634331406380) (lf 3288670247) (lf 3288670247)) (node (lf 1080978823360118928) (lf 8855392030659290234956) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3440925) (lf 7453367386077380771848) (lf 3440925) (lf 3440925)) (lf 8633832914803465977880))))))
set_option maxRecDepth 524288 in
private def p25613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x362c67f8d17026a297c06485a50b461684112822716c605545a485f3094e16dc30181a083d316947e841cb846e356c0f481ca9f9706040a0806e839734a42d28cff026a0c441898325039604542f385b70c063f2c0cf4fdb808201c27e5c16d1ef6345c52f8171016e33527bdc5a50b4629ae03c816694bf3f6c0b8807719a927ce2c8805900b60b3a2f0c18b1f91111e35c85c887171aec2f041c1838207e422382371ab616942d0838b03c634ec0e389f30456281a1c5c1c103f2164415d82bd009e07940d6838b1a9524f60a08f8c87170b3c0ff8201197a05047c68d668383168c0e082371ab6169450a85a1045629aa1c3c6c10d51070611b8d5b0382111c2d0853b150d08de2d285a103d701ec11d41c1838207a616482691a9507067f285a503820c420e5c0c301923f2a0e0c31303d6362c67f8fe5127a111c2d285a30b421644167805b03e208dc6ad8a5f1a2e03240e581c1064e07a46c282df80fa3dea0f4c5a107161d2c1c341c18bd216ec2dc85e70b6e175406481c1005a002c0d48d3b009e012c6738cd502e6020a0e5c115026a34a20e0c3130bce17a42db85bb0c5a16e47f381e905be072c69d81c100153f9e1898591055e0aec16e820f026e32f20e5c1e905be072c69d43879a2e16942d0838b065a0e1c50e8d7f148e05441eb88c91f2a02ca52fc5a50b46164403c816b0022030c0678ce7057a04c40f481151a76179c15a85b70c5a0b720f5ccff1fca16942d185910956297c2378d1700f205ac0f58011004a030c0678d5b19ce046c15e85e703d216dc69d860b03520ad401e81cc8c2b170430a4a5f8956128c22385a30b42163c6c28f8908b614ec52f4fe58b4e168c2d0858f014a02a40588193031e062c6c58d171a5212ac253846f1fb636147c483a308b6230452d8183076a13527f1c1150bce16dc301819e927b16844a885a5127a1c340f5822b1ab53f7e2d285a31fbd07ae2d285a10475078e0f1801303d53f8603c8fdf81aa05aa7eec21b06493f6e0b6816f02e2339c66a8fd98092025a7ebc05700e53f5602d81ad03ed3f4e2d28071014a3f4605d8fcf864a0c427e6c0471ec13f2e68b8fc98b4a168c7e3c07902d53f161eb84c08b8b16441674447888e168c5338a7f06023f142d986bf0d8a171c2e286610ce2117c234846514ba20545278d290b3a102c221812d08493f162d18a6714fe12ac22f8a5c888f168c5338a7f14e2129c2238d8a9f8716942d0856f01620c427e0c1b7037216627cac49f1f293efe0cc84c89f770484167462582a205da2e1c6bd0c49161607d8f9a888f161452e81930602128c2e18a7f097e12dc2ce80a707a60f6c2d185b10d8a1714338869b147a29fc2238a790a26145c1488324888f16741b08fa9088e161c08984fb09fe156c0f68a7b059e165429745c38b863e4a7dcc519051d3ea62cf836108813e6e14e82bc9f27064c1884f5385aa280a2c2c5c3060229c4251846308ba20545278f5314f23e6c7dc85850cc2171c35f8a7f0b3616c22c2c45d149e28f423188150892128c212842b081216141a48a670d7e29142d185c70b321a0c26481991f2623122c2c4a30b0a16c453f4f9b88c620543a385910b2a0a9c14e823514063ea47cd8a7d0a7214c453d4f9b9f3620527d4c3db0ada3e6e28c82d912993d4e538844f09463d4c2ca82c30a223e6c28986bf14fa171c3418fa89ea728f4224819314e2128c53f8fbf0b3216842d18a7b097a3eec1e683db1b120f9c7a94fbf947a118c40a830109c629ec7dd85b30d7e171c34184c9098e06641f088c51f2629127ddc5531ea7144c53e45c3860229c42518309145a29fc2e18f530b8e1afc2d8858508ba293c2318815033a3eec7decfaf09913eee15284251f73038407482bd14053d4e53885c3061228b425186830992067423188148b8729fc1848a2d0b4a064c1808a710946297425f84b70b3a0f4c2d886bf0d86171c2e186610d0619e47a98a4f081a123c244815f118a3ede0cd84c89f6b19942124fb3853e0af27d8c4c71f5f198c35e86849ea7101c21284230992131c070819b118a3d4c0c0814b02be11cc5334f538926127c5338a4507563d4a7d6c40908493eae24885a89f53131c1f38a3c8d5b1ab42c54fa787ee16022ffc5ff0ccb1adc3324fa58cfa1a2c31d4fa38cc219de36086769f4311047cfc6610cdb1b0433646278d6e189a7cec28d01653e6e2a784a3060216cc53f4f99804a009c2764f97837a08e27cac08d03053e4e2c68f5e880712441ce83be87f70fec05384029f23101c21141b1836206bc17f4f8f85fe01ec0d782389f1b015c05d821900d93e2e02b821d00e53e2603e83d1066e0e9a17fc5a505fd3e1e3248f858d4a17b27c1c29f05753e0605580af00553dfe0d881b30b313df602e83d106d93dee1e983a69ef30f6c0594f77892e0f0a7bac02706660cd408782b90b31132e25384ca9ee703340844f71892e0f1a7b7c3cd08013db62d085a516c53dae02b80bb043201c27b4c057043a01c27b3c6430d7219627b2c0f303ae00aa7b1ccb708de32ea1d9c07d06620eca25dc05d065e0dba25bc4bb016212da7b0c057017a01c21d9c3b307920e827afc49f0b513d760da82348d231af43484f5b892e16a27acc5970312062c1664f578d821afa7aac0dd02c91046207841100553d4e252840b08e1) (q (ReplayFast.packedGroup 6 0x16842d2803f1eda28745438305063e28c27b6c21104b133360f68ccc8e97168403d807704b61d2a666c2ed1503164416542ed8c3a0bb48058d088c3b09342c885a10b4a333430e8f6d0c16062c18882cf04f60a240f98a850ace408c5404f6d9eda09ec11b8d07042a40827b6cccd0b221694188818f059e169418880a9200e00fc01b876784da341a30ecccd0b2216842d28a8704f60c440c78215059d09362c885a10b4a09347b6861d0ece3f3c305818b06220b3c14481f316c22d6c2b390229f9f090411b861d049a341c7e7902184d234127e7c5910b4216941068d0305763f3c54947678c3a093481385a1048216943b3823b1a0e1644815820d059533362c890288c3b18748138ccc9f9f07245aa4ccd849a18742d085a51a16342418f8315163918d62b885668c3b3f7c2c885a5064a0c44803818f059d0bb62d2818b1f9d09362c885a505da18d4360861d199a40c4305818b059e0c4419280790b4616940c5816703e60c4481090030b4e168414481870ace01fc01b9035204a09340e48c8f0aae3252126c225049940d62d08545193940ce2ce84a90b6140c61208237044a341a817c211059d3336666902da04e342a176c2ed199b0c046669027048216842d281eb1a0d33361808ccd2056164410882caa057164468182431a1240a610a82ca999b182c1808ccca04f182c666c59105990bb611282ec8c170624305417980f2168c2d2802f0062333467180cf02f205a2812c5a503160c440c5860b200616442d0832505120af416781f31616159c58290238aae00da810c18b0b4a09d47e7501f826604bc66d501d8b42406e1e785790ad53f4e2d0900b1fa6254429d894ca02b341c2918d109fa709d480a85bb201627cc0ff8203041234ac65580451fa507a605281e8a02b09d42d290151f9d40667b18ca4a02f0f941c48d80a02b1684058818f0ade14242e2500ba01609d42c885a5059e063c7e750138b4215bc28a856aa0230f3c059500f84c240361318d3ca01709d47ef8325200d40266ac8d531aee16fa803c1f31f8540160218fd69fdf02d47f75003819e17827fecffd200632fc0b78cc0a00705d40b88cd89ffb336c68081731985186e35c861a9fe73ff47f98cc8a00302d40364f8b808a3e2a7ffc5a30b4235547c48d529ffb092c1228d2c9ff7181c7fcc6b50b993fde2d185a1196e3e2465a4ff58d8218d27f9c24319891afe6a284f71af11a3e35d85d68b8f171c35f85b0870f162c1c3868e9fe3012c04b4fcb9f963fba22cc3d708b131e62a98c789fdf01dc020809696bf16942d08b5f0aa62d6a7e5c0590b4e3f2c7f6c5a70082010c0c24feb8d6a191a7efcfdf031e04b27efc5bb0b893f6e196843f06d111662d184589ed3009411f445988b21302305c0791fbd16ee3058fe5046e16ea7b0c5eb022935de06180c90bc2341a69dc26d006d34c603180010229339e0228f6894bf01f41e480b2934b1ad42f5462180b601c22e0c5c10c4125e61048ca485bb0b7408a862d0c231ae42f3460b80ee00fc2ddc03704da16ea2dfc43f023516ee1338d4c8b6f16940528fce838334c465483791a6500fe2d285a10b6d00de2d285a1038200dc03b86111fce00fc12c85b7836a08fa01fcfeb1fce34a43088d3b059233fc09a8fdb022a179c2db85c9007e084c65e83bb8066018a01fc1c1048200dc3088d3b04a2356c0d48fe71fd60b2467f8d29026a3f6c08a85e70b6e182c1dd85e90b7616e403b85bf1b1200fc4bc80331ec232f24bcc5a30b42002c19383a51b0a0cac1ac8d76877700b402481cd056a339a01fc1a907760ed46bb8d85007e0cac00545bf9a523fac0e0803704a2356c2d385a50b420f7c2df83130622064c6c584d5098a277c11589788b7f3f9c69482c919fe04d47ed81150bce16dc3018fed1a2e00dc52f861100b63fac4d28d77009a17b42df86490b220aec2d181a3033e130c262816d02de362c6738435032612f425b83d707a6043c21c8d7f1b0a009419681f709e60da27f6c5a503163dec188816d0626067a7edc0c30192178468b49a59fb6168465e837d134a14ec4d04feb8c223f9c02d8d3b006e297c0fc82071fb632f27f3cd4b006e07047f38d6704a209a46ad4fe984f601c27f3c2631a95184601b81c104a6356c12a82611acd111e223861099ab015c037493d8d721842096c5a51f9d041e02b806c806f0704083807b015200dc12e410799aa07047f28d290b4e041c6ad825d006e064c0c7818b1b1633fc68b818302e224f40958133025a3f9a49ec0c90b4204542f385e90b6e16ec30185f50342055c0aa84a7045624da01bc1c11fca34a466a82410b4a0c441898fe9006e05b40b88f7b1a2d00de0cf86030c0a16dc2dd85e70bae020c000802d006e00bc08a8ce7197a24f467f4fe9825604ec09f8fe799ce32f40278f8c8bab1aec2fa410799aa07047f28d29048216942d185a1049e08fc69d8013004a00a40da80391a96178468b8171010617542db85f3020e0c440588193031e0e9c6c58cff1b0a03242378156820f178469d81c11fca09042c8831304f60aec0fd8cd5007234a42d38d17030605c404188a30bae0ad42dd8ce70c0a041c095819e9fcb16942d0825b04be3f4603d81af047d297e0e085a5014a0c44140832483971ae432141c1838208dc6ad8d29039602940c9818f0316) (ReplayFast.packedGroup 6 0x65401b826d1aa203246785055a0a6352c0a7904b03263542826d053208e352c80585c519ae415c82a835f0b4616842c7845b032a413401b5057a0a6411c6a585c519ae054c6a89055832641226a8c5c519ae402c05880a90b4616840ca803704da346c6788d59087e11bc8218d550bda0e9c3528327066219241b183791aa1414e8238d4b0b8a335c0c79048a0a309b46a7504f9a96412c01b818f06be171466b85a30b42163c22d904d84da33c46ac8c4f887e312c2af8c4ea097411c6a585c519ae41266a7826d1ae1411e6a585c5208b335c8004cdf9a3605bc66f50438266045a820c58f09460d7c22d85a30b4a2d2c5a1846f087e33e281fc5c519ae402c81ec167202b405468b500184d640022f5c1330bd540ee1358d1aa073168c2d0865d0d6a191c1b28327065a09ac81bc3a71aa940d67fc865ca05704cc81b4fd18b8a40ac81a8d5d1fa216ea81bc43f022e3e1c1b350078b42401a81ac5c519ae40ac1358d4c99df335c6774f618266032435a8f60a06304cc7f1502d82661d2a506c31905ce2832815c5c519ae352c2dd8cee9a973f442e24cefa04209946a745c599de17140c78d4b04de098c8158d5c9a9733bc2e2818f1a8209948158d3e99ff05c426288b099df17140c78ced99da09c41398d4099db352c1378d7099d704fc1dd45c58b8a33bc675827119fd33ae2e2900b19d240b467e80a90162168c2d085a5206233c411f8029074e33e42378cef035e33b40fe823b0b4e15ac1318cf30afa09fc6758cfb09aa13144e950318b8a09a4677502d8b22064c0c882d2a05702c4814c5a119b140960c98d1e8d571af4355858a8beb15fc14a43bb83fa0eea2f5c0c902aa168c2fb85f50d6a1aec2f58605022e0684811c439098612da2e2c1130b89408613582611ab9407e262843f1679402e0c59026a00f143c2b7500184e6356a7fdc4c507d93fc618982949fa302c47e7c5a11f9314242b74d318ba217bc6984f8b8e9626942fb4f6d8af6159a697c5a10b4a34bc7e88d4c847b06bc11e464b8c7a192a686c0770b421694128823a99b315ec2b54cd780f600fa11ec5a10b4a01ec127823c98c33fec0cf4979814a0a3a44ec08300ca20fe7fc85d88e97032408a46f19f92033c0c3416782ce018402f86378c1616440a490030599093635e86368383269430341399f92033c305813882cf1bc4030860b00f209340fc85a70b4616442d28325059a400c0c582bd02ce1d2c0c381c10273407c66b813919d5070605b859100c2182c16689f3059e09340fc85e1004a07dc013801100f2168c2d2818b02ce400c15e805f0b4220c4289850b10c2224c14881c7012a0d640e046f180c2182c2c885a5059a062c1884061849a01846848979107e1bc466c824d03f2401241fc6f119b220fc0a38ca4907f093403082091a1101863788cd9049a07e40308057008602ec0384061849a07e42d185a10b1e32940308313107e0c344f98d01040e080409f8d031a0a06b416481f719d213cc28585091a1e345c44e8d0d1a2a116c21f81191896179c35c860318c2129c0d14d0d8b46343421c8461023212f42f683cd0d4a344c324837b06cd34362d184b70982130c26883d30346344c688860706f60cb435a864706c922762d086f3007e1d9a41fc32100c3018444e883f049a168416d8b70913b018412681f90b4616842d28d01062222740c7819319d2345409980650b921ae42f386530232045421f80071a1e3e24688839109562fda030c24d03f21694030883f062202b4052818f052a07e42c882cf040e340c0d6857f03ee344c285837b1a1d20fe3788cd90b22342c41f8143059920fe2d085a5107d227601780331982340c05b8255051d1bc637880e1049a169c2d0889d05aa0604686832511f2119c0758b889a1b169c07086f1113a060415a8d030b4616842318469096e345466d8ffd126e2484253892499b701dc05b82551fe122760708591057a1bc42d185a115da2c34231846915c612dc2558d14907f227441f830510a5333666680e501d22442666c87301d61f8a378c0e1199a09340fc85a119b60b6415a86f11a063e2c65282011a0a06b40fb850b03ce343c430805306f2343266dc5a1106204ec6804ccd8b220af2543c301064128762be856a8e9701e42d185a502d6059c2d380250022033c0f08255030d1cce23986c30cf31af433c429b9a16182c67a424d8b421694126897d13de0a6c18083050e950a6e2d085a5049a25f439a85a70b461644816829b1a02182c801818b0bc2059c6758cdb0022061c3998a1d057a1b0c4b586bd053218dc17547338b421ccc3ff9001025e329a14dd02d0b42093466687ff053616944be8591143a1b0c35e86370cf22a1c07082bd05da25aa543c5a30b4209344eb89ef150e04844e6840b095611ca666c29b205a16841268733025604ec09f8a870c163364652804303d201b2543cce92006335a331c6750d161b2214dc5a1049a0a6c09a87fe85bb1af4331429ba05a169414d83130622168c2d0824d13ae27bc0c58193150e345214dc5a1049a04d43ff8a1d0d861af431b85a10b4a09344be82eb05360a6416e4a87894e12ac4ef8461139928762d089ef08c611a44e6903313bd1d2e190899085db0a64175424d85da409c126461d8b42169411f424d85da1874126874b199a34123a5cd0b0e96))) (q (ReplayFast.packedGroup 6 0x343467c4647807e005c1ed8d3504e2331a0a7c03f002e0f6c69a83d3029d175e017832d075a02142ec85d70d6a1aec323865b1a6d35d602d80b299a333446868d56807f09ac01f4d7380fa168c2d083a7066200741d1857d016602dc7b84d7186322c726a8c4c307d934de2d1837b06c6408c1f44b2b907e021a01fc273002e34dc6ad807b007e2caa69bc5a107b63f243b3826504de34fa699c5a10a0e15ba67fc4d11aad1d9e1ed90288abf09b46c54017802e157c6c5876716a309b46ac476780f600fc1388d488abf157c00b876704da34d25a1c13f03452cfe0ab85a51a820c441898d19027e067a2bec07d0b4616842be476784d6157a2bec3c9017e34dc1d3455f8b42168c2be8f89002e055c2d2858f16a234d467f8cd70ece353c18882c9062633c422d8d1b019210fc8188151167e157c5a14cff9a66005c5a88d350afa01f40a581570b4e168c2d085a5047608fc01481af074e0f24676826704e20c4469f8d2b1a8e09ec6868cc709aa060c68c820719fd352e2d085530aae2d7c0a889329a6b00dc6b84d33802e356c67cc2711a792d4600b9045002e2cae1808cec915300bc043457d88de005c6c2857d0bd51d966c085a70b4a135469184c516a115f603d857c8bd709b46aa457d807e053e1388d44802f055c2d185a1002e053c03e8f8907aa0e8c1d38d7d07520c9c1988d7506f217ac6c3807d07aa168c2d083a7003a15f42b545eb8b4215ac2b7857109e60fac7b388a4829f407400b8d87029e17ac6ac85a10ade13cc00b8d8304d635bc3b288a9164b0cb445248a98a0e35f2452c37b06c917ae2d0856b002e055c2d2807b007e08ec11f8d49003602cc142904e829f005c6c18d8701560f646be832d06f617ac6b7814f1ab20dec00b8d83065a16843b2836509e6159c130857b1ac91d9632486a50bda09a46a482c91a4e40b467c414f82ae169418885a1007e08fc6a481a5035e34e40fe803300ce172435c85b50016053c45445eb802e02ac81f85c584d6356200bc5a12036171400b81570b4e168c2d085eb114a1d9403e8f8907460e9c014801d002a0cc405983c7011e02dc80984d503ca34cc592837b06f235ca592c5a51656129c59247658b4222942b580170b8a17ac23781570b4e16946b58d81062234d466784d51a4613143b24d3584c23582667c9f31f39229600b85c50bd611bc2d385a50b1e0f641ea8d79208e116c67c9041087e129c26a8b3c8bd711bc0ab85a30b4216942f5856b0ade229403e8d77074e353c00e83111f3a3534284900e914b055c2d085a51ad63554188807b007e08ec6a2828304c635822f5c14b02ae169c2d085a501560f546b58d55062200fc11d823f1a8a06bc69a81fd04c63584686827b199e348c0c1817111491716135846f0b4616842e285eb00fa0f5400e83a699cb333c12d8a0d848a28322bec5a30b4201f480583a282a705b405380ab02de05c46728fd9199d005e0a881530afa005c67e81570b4a412c6b78311062640c46934017802e0f3c0ab85a30b4215ac6a5807d07460e9c1fb8d37803a02ca00bc5a11a9601f42d183d50746169c1d38331078e005400e80291aee3e2400b846f0afa054c0ab856f016613cc04780b7011a404c0f28fd11a66412469b8d6d1fa6358a699cd511a66357c7e9c2431fa53f4668d8fff1aae33c41bd902a9a97005c237857d02a605440ab85a519f235ac18883132062348a00bc46f0b4616842d282e71a96006c00b801d015e08fc81b457d82a2168402c8fd1209635bc1648d490b6e0f3c2b5857d209f098c6b245b78402055c2d283110b4222a42db8d82915322a4826c2691ab122a66c383850296169c2d085a500f608ec1318d651a1a09ec66983c303060eb4454504b85ce356403d903f807e09bc6a44fd1a03a169402c8d4b207e35440ab831108de16847e890470b6f01f41ea80b30ad60a342db4fd180b2352c23781511fa140fe80e815108de01646a5903f0b4211bc823807d0b460f541d185a7074e0cc41e3805902ae02cc05b808d209216dc6b6504982a20dec1158900a08f35ac16482691a8940fe80e8fd0a0170fdc0594fd180b2055c2d385a30b423e2c03e83d5074635dc1d38d4f06620f1c05980b70b6d3e2e0a581570b4e16842d28d551ad6360403d803f04760c446a2820104c63584686828304f6060c1e188b709aa22c41f288a89aef169403d85a1047e00a42d183d5074d352e17385eba03a11bc0ab85a70b4616842e2807d07aa0e8c1d3802906620f1c2d085a504ca02cc11f80b71a9917166aa807b007e09bc6a241958b4215ac8038d5f0afa35ea0abc5c5201602c42d185a10bd6055c6878f89200e40fa0abc1950bd6171466b80b11a9633d40c7803704da346c6788d7702663f447c581569fa3171466b8d4b016217ac67a803704da346c0c78cf102663f440b681711992336c6968033040e400603185c90d72179c3a54cf999fa11bc67c4cf599ea09ac1368d69200e35c267accd71a9e354c8039000832b33d40ca5025a00241220cac5eb2016171466b8767204a06546a58d3aa04b17142f58cd70ece063c1358d518b4616846b48d6f1f1211bc6b547679ffe11bc6ac45eba016171466b8d4b0bd61d9c68b45eb8bd633d60c9904a8bd7413c8269053208e41546a88193204a17ac67a4d51a0a6352c80585c519ae) (q (ReplayFast.packedGroup 6 0xc1c814902487af0f6c1e78d86860f053c0968cd7002e40942d185a10b4a0f541e78d811ada19646ab414f860e04b466b81570b46053c1eb85591f9e00dc5a8844f098115661eb814f025a055c2d282c906220c4c180830707be335c00b85a70b46168425187b309aa34d4803856b1a42333c26287b087af053c183837b0bce40a469d414f860e04b467a8307025a335c1eb902506f604b466b8559029e35ba2acc37b02ae168c26084bd0872130c2f6414f802e168c2d2814f1ab10f5e0968cd7204a04b466b801707ae347c251815287af04b418385a10ade13cc2b5857119ae128c1bd83df002e169c2d185a509aa0f5c0a78d1a87af168c2628ffb0f6240e2183c12d19ae055c2d2830706220c4c16485590caa00dc3d9826d07ad1ece1368b2f1a3633c47b086068cab0f6c1ec8d7d19ee348409b84c50e9607060e081a28ab30c1c1bd8559006e09b42f3c12d02ae169416483110626335c68d8cf1026603243a58fe30bce05b40b886b91992172466d806b040e34b22afc55f1ab115661bd8307025a055c2d282c906220c4c1ed85591a4e33f409980c90e963f8c2f3816d02e21ae466985c919b601ac1038d388ab3163c183812d05920d7c1ed845b07be169c26a8cd7002e168c2d085590b6e08ac2e2cc7d18ce12a462545b78b4616945a58b4509522cea2acc58f06be116c1ef85a709aa168c68d8cf1098a10fc62343d79ab20f5c6a94307825a335c81283db025a335c18383db025a335c00b855902a70f7c2d384c509aa054a2acd03b1a3d0c1e2e28d6e82a7168c2d085a5168a31ac633822b060e353a096ca8102ae27cc00b85a30b4204b42ac81531a8e02fc2be8a1d0166351401b807b0f66148c69e41539502005c09681530b4a055c18885a30b4216da2acc12d0b4a2a040ab8311002e169c2d185a107be156426a86551a3235242628c6b18ce1ec4667856b18d2154c01b46558b4a055c1888301002e168c2d082711a6a16de2b58ccf05120804392412d950204b401b80ab0b4a055c18880170296169c2d185a10b6e34641368d3d047a343411d8d2b198e060c13d820702e222ba2dbc12d1502054e1388036825b02ac0ab8a810b4a0c4400b814b0b4e168c2d083cf025a351c692820104d233446ab807f02e208ec0c1827b115d04b654083db079e169c26a83d9015616940ab8311002e168c2d0812d1afa350c69084c504022d1463389d304f608ec53282291aa504b61bd83cf1502169c1ed84d50b2216940ab8311059e0c4c00b85a3025a352468c84c5027e22040d186070d6a1734032814300623372096c3cf07b62a044f9812d1a4e16dc0b88cd31a1a4132096c3cf1502169c1ed84d507aa16940ab83110602005c2d18269025a19546918f8b098a054c100827b13a519561968b250b4a055c1888313002e190c32286b90d7617243018655071a0eb4597823d1a1a33146758cc2965f346c591c4c5168528762d08a1c8fa702fc1d1465985ce14845a4412d8b4204b2323c6bb0ca90e8e03d80b286cf01f41d14285850a02ca0a7c2e7164504b62798f6c807f055c0964017807e053c00b85a302ae13041b386471f9e34d466b844f889e2cca323c01702ae053c2acc5a30982164422882ce86cf005c2d18157029e12f401f83670ab2191c7e785bb0cb1191e1b3803f0c8e15641b3814f0b4215ac2bc8d4704c6358a32cc4d11ad915661b385a3002e055c0a784bd0986130421c803f06f6156466b85ed1a6a16ec828455986ce168c00b8157029e12f426184c1087200fc323837b0bd90d9e00b8157029e00fc1b38559205234d42f5c26d19ae168c67f84bc8ab30d9c0ab85a3002e053c25e8d7319ae130c2608439007e0dec2f68d350bd600fc0a780170b46055c2608439097a130c1b3837b0bda34d419683630c861ae432c83ed07d20eb41c48cd70b4209b42ac8cc90fa602dc6ba45ed8b4215ac2b7857109e62cfa1b3c14f007e055c8148d3506ce17b235fc5a30b420e9e03e83a68bdb09b41388d3d1a8e01ec05f89f301650d9e01f814f205234d42f6836704da1afa1b3c14f002e168c0ab84c1087212f4261803f06be40a469a837b0b1a14441b38b5d0c86054435c8603165d1afe1af85a30b42169435f84f700fa0e9c69e8029047d2d765af8b3f86ce3d9c1f645ed86f600fc1af814f205234d42c685110b46005c0ab84bd0986130421c832d06c6190c35c86030cb20fb41f483890bda0544597c271167d17b62b885a10b4a2d8c2ab85ec829f00fc00b83d7029e0f6c69a8b2f19ae2cce1368d52965f005c1eb814f007e0f6c69a82711a85053e01f8017079a053c1ed8d35165e335c598c26d1aad2cbe0a78017079a00fc1ed8d3504e2351a32dc5ed16c6155c5b0414f807e005c1ed8d3504da005c1ed803f029e196c66b85bb1a9d196e00b83db029e00fc323c5d71a6917b62d28b5f16b9175e13382711a7d053e00b83d3014e02ac01f81570b4a053c66b8d551a9e0cb418882c90626346c6788137019240c408a816d02e2337c2f385ed1992012435c86a50132196432483a91a6d053e01f801707b634d41e983d7079a02ac0ab858d0a22053c32d86470b4e01fc1d683c30bad196e2d085a51aaa1afc6b5823b16be0c441418b5c8baf16842d28b311666156c597414f807e005c1ed8d3502a2053c2eb86478c8e) (ReplayFast.packedGroup 6 0x3fb40238ffd078a238c474838911c116de5408153064600fc66b805b1f9e029c1ed85e70b57010410b8070807f335c00b8caf007e182c2afc3db1f9d0f5e2bf855e82a72a040a983d68abf02ec10983210529054e3b38a8119ae157c6b58d6f08de40946b78d1f19ae0c1c0a98d6c80db0514036455f9502335c2d2855f1a46360c6aa82e70b6e36142d58321062e2c822dbc017196e02ec1098d831a46016c2d385a30b4a163c183863709aa36043b284c5168a12ac59e845b028a01b402180411fda3ff4472455f9502335c2db83210abe349c6ac82e7062e18d22afc46f0c860b9c2af8635062e34a2321c5a31ab6346c2d58317174516de5408cd7060e16dc05d8213064204ba31bc3d9200d16de00b8cad05ce16da31ac5a30b42169458b8b1d08de148c6c5461f82e2147c47c460b802e16842d28cbd195a329c29182e71ae117b628a807080df168c2d28b171642005c65b80571b0612ac2538b1500de2c622f5cd551ac2169467245e78b4e169412d81830bce0b9c2f585ed08de349c5068cd28bdb168c2d28b17142a0c641228cc28bd7168c2d28d1d199635940b8846f11c5179e2d18d4d1992346c6ac8171063211bc478403f802e168c2d28cad195e329c80c82e7007d01be230806e8baf02d47e545cd8b4e13542d18d4d1a3635646ab831908de13145cd416788de157c0b345b78b4e135400b85a30b4a406465d8cb9194e13145a2457d8176006c009823a829f02fc0a74559817e0a6e1e680b28477087c03842279a22341c290806082f335bc68f85a70b46168426a8d6d098a319a0b3cd8b0b4e13540b38d8882d7405403041678b461694173855f168a13146944157828201b209cc1f9025f15ec14a4017825e04e40bc8017047616ea00bc12f027205e40ab85a505920c441898cd700fa168c00b8f7b02d616dc0b680c307aa34ec14d401782ae04e409781790afa1694164831119ae016c2d0807d002e059c683826d0456345c2e68f9d0ad505e609c80170b220b3c3058d0504d209c46838d771a2d04e6097817902ae1694164831119ae0c942d185a50ab201e40ab816b01863dec0b6812f20060c44189801702ce017c2d385b7027218dc14d818704da08ac11380371076201c18383db012a0a0c26a88391082405c41e45598b4a04bc0ab8311002e059c2d085591a0e098411582271a120c1c2e6856b199e0a0c39f45cd9a26340467485a70b4a163c1ed83d91a2a116c26a901f1a1d05e62c88179032b182c1674179802e3444682826304d209c46848d071a2e08f46868237060e34046818cc10482344c09f803307760eb4595412f82f204bc2e681951a811736097817904c635720caccd7032908ee1ea8fce82f304bc8138178832b40840ca4179802e0994684412f825e05e469a826d02f208ea2dbc5a70b4616942e64559802e40f214dccf12062346a0bcc12f204e005c1398d16825f005c0ab85a70b46169418385d71a1635b403c8f7b02d6006406785b7002e0a6c68585a30b4a01e40ab816b019e338c097817907aa0f6c1ec8d6b1ade35a419685588baf168466c90270bae335c00b826b1a0d175e05581570b4616842d285d702d6009411f826b04de34f22ebc01704de34122e6c0791ef605ac00c80cf0b6f02cc05b81868ab30dec21f844f80ca0d8c1afc1cb0b910c1e1e78a1c8477005c0ab85a30b4216946858d4f00f23da40b5414f879602ca096c5d50c8900fe18c8b16802f04b401f8017025a33bc5404017802e04b401f4017825a35740a7812d002e40746b14017825a005c7ef801707ae005c676414f84e6359a00bc017025a053c11d8cd71f9e0f641308d52847704b40a7823b04c634cc6a1423b87b2098c6a1414f9abe0f64699401787be04b400b85a30b1a16841af814f0b020c1c2dd8fe70a2208ec0d28d3f09ee31e463a4307829e0c1c1ebccd720490c1e0a78cec847715dc0d2414f829e0dec09680170b463f3c809899d0412080469f414f825a053c66b823b0b76409211dc3d507b6053c66b837b06be04b400b85a30b4216942c7823b0592116c183826107ae312c1158b3a87af359421f8cf2860f0d7c6ac8d5519e20cb4804843f0be2192c1b1423b825a40840a78cd7025a06566a782651a99053e096814f032906962d185a118fe31ec2ad8c76832b33b42eb8fe6829f0f6c096814f209e35220a7c12d029e088c80782691a7d053e2d2815715020c4418983d501560dec09685a1029e08fc11d8025034a06bc120819504c635146958033040a019c2e485cd0d721ad4321861f164a09e42798634832b02bc09681571a7e3584697832d006607f403385c90d72190c2da8363001610e421f80c719e633840a18128829f40346a6412d829e04b466b805b04ea055c2d283d7060e0c4418982c9089e065401b826d02ae355c68d8cf1017e04cc06480b31fc601dc0b88cc8889f1564136844e8abf168c2d282e70b562d2a227c44f1b120f2c6bf45599aae0f2c6a9444f879e0f646bd43d7829e04b466b801702ae0c1c16483d7205200dc2ac844f0bd6157a1ebc307025a0b240a78cd7002e0f5c01b8559089e157c1e68b30889f0d7c2c784a308b6113a2acc307025a0b2466b826d19e1113e2d185a1189d0f5e1af85a70b4616842c783db079e0f5c26a845b1aae33ec2db843f0456312a183c12d19ae)))) (q (q (ReplayFast.packedGroup 6 0x6cc15e81e6807b3b3c78b8edd02a6394435885df0e7e05c401c8247010600f42ec8e87134a050419a45df9dba39447678171017608f477b803d0d363a1a0a9c6b11d9e3c5c76e86a91a8a20f477b8839100e00f60d480c7007a0ad407785df0bca054c3078155044a073241ec0410176336c41dc2551ebe026a41cc16f100f051c74347b383263de23d8c1090222034415d476789c614d23b2c32906c51cfe0398ef68d5302ec35446b18d623ccc1348f188e0b063c02c901081df00f415a80ee8d8337bc09f8ede8d7b0ccc1ad46bb87b615b235cc32f06d916e6042854b01050746162859881e300b4024804b009a018c7458eff1e6e172c06381a7056a0e2c30685b901e20d1c0e846b184c61ac235bd03507d11ad60be85a88d670a6417446b184c23c5a357cf7f03c91ab619483648d53010466a46a78cea196205ac0b500e11a961bd8f25086a0cbc1ad43358e963aa2199c33506661662351c689098d1a860228cd48d3b01447ba469b8086335234bc0fd1ec908ee02e823a829f01740a74017802e4062349c0171ec5055e02c81568d171adc35646718d6e1a6a329c6b70ce117f635e85fc80171ad400545e38d6a178a2dac6b90b6918fe35c8652819718fc065462b8c7e18aa300c63f0c011a2634586888cfb1a2c33e46758d1619d2334c68b0cd11a3635386a08d031a9c34e46518d4e194233fc6a70d2516f636085bc8cbf1b0434b463d8c7a1a0232dc63d0cbd138633f84e08c6719fc319460f8cfe183a318c6a50c61182635286088b731aec2dc460d8d7618322c5c6b30b151966358858a8bbb1abc2c545bd8d52162a2a6c6a30a99138634684e081971774065400b8b7a002a2dcc5b9001516d62da800a8caf00c40b783188cab02d402081068c8701ec7cb43a180fa0e8204fc077013d026e03b809a874b01f41d245318b4214c20fbc05b03ed08fe03d823e846b01ec11a423980f608e231bc07b1eb90bee2d282fa890b168c24245358b4214d2243c5a3090d12262d184888907168c241436f80ba0dba03ac05700e9026603b8098812f01dc04b409d80ee0272094c059025114ce2d085328a6f168429b452f8b4214ba17ec5a505f90be62d282f88c6b01e47aa416580f205920b1c07902c505a603c81688917168c245437180ba0dc21b9c05d06e50db602e836c80db0e140364621802e3fda30fc3371ef9187605e8ce68c17005c65e45f3802e32ea2f6c017197117ae00b8cb68bcf005c65a45d7802e32ca2e6c017195d16de00b8cac8b57005c6554577802e32a22afc017194d148600b8ca28a3f005c6504459802e327a1c4c01719490dd602080b519a90c66630806282ab031c0b78154860f13a401542278d4a18c417141a5898a3cb20cac1711db905e602e837482d712f425f8413091101b62c8819500d9059e2548a5880db00fc2c885a513e60b3c0c7831102ce02ec0b5807b046e187413d801300d905ae0b380bb0b4a00fc2c882cf031e0c444f985a70b1a1684113818302d601840bc84590ece144401b81a50512055c7fe87070ab20f0c18341a58b4616840d283190b42054449b8d4b12690c662d085a50cb50c1e03085a7030602ec2d185a102ae3ff449089371216352c49a82830a9623220bcc21f02f1069663e81a50aae31d20bcc0610b4e060c05d89f30b4616840ab8ffd02f22482113c591059e27cc2eb803f031e02ec02085a51fd20c420b5c03f0b220b3c0c789f30b4e168c2c68183044e11643b38511006e05ac2918d3d1a3633246a9817109ee1c1448f855907120f0c48442278b4e00fc0c18167017616942c882cf031e0c444f982271a023454683816b19820c1c1e18d1309aa13141d68b2d120a08a47fe8a4304f6055a113c2271a3209a468d42e78c7a195a113c16702f2087c2c882cf13e6059c05d85a70306168c2d2822702ae3ff411588e2847b01147c641578086055a113c5a31a7a33240b888af03f6339c696417988de41346a441678b4a00fc2c882cf031e0c444f980170b4e168c6528ca7195605e403d823d1a1a08dc6548183193e059c13d8283050207ec0b880b3117222bc45b90190aa60f6c65e4179802e32ac1348cac82cf005c6538ca50b4e16840c18c9f02ce05c480c87070ab232e41e183ad1215059e00b8ca700c2169c2d185a10306327c0b8892082a71ae42f9403fa04e00fa038c05700e101ce0228f6a807f2a0466b803f044d01be1ed8d74807f2a0466b805b002e16840a9803f196235ac6ae8d4f00de34d42918073017a059c0388043008a01047f682591fe63ff44644167802e085c6584073807e35ac5408cd71a9e054c0378d350a46347c6ae83230b4216046b6857706362eea037c5a12036335c6a78fcf07b635bc237852102f100fe0a983231502335c02d80170b42169401f8cb71ac2348c6aa85eb06320b9c02080b516422c74037855f1b0a154c2ad8b1f0bda2c6a01fca8102a60c8c01f85b700e6059c17385e7042e02f43104461835a07920b3c0bd0646335c02d8d4d1ab6346c18c85ab1a36169c2d081830c3e3322039ca8102a60c8c01f82171502054c191803f19ae16dc28f82e70bce059c02d80710b46029405384c1097a1184039451f8b0216846a68d5b1a36355c18c85770a3e2eea0b3c5cd02ce0b9c6b28d27063218d22f3c5a70b4616842d280430082) (q (ReplayFast.packedGroup 6 0x7fc1008df49997017402b87190f0a07fc1008dfb09ee37d2664c789198f15043c046a78b3e1a9c7d44cc5880e3ea42638cc38cda1a0a3b4c7190ed20b543a74c67815e028c6334cc1843e01d265ec5cf0c920dec1b1800500c932ee0da8b3d04fe08e265cc23f054a0bea65bc493030d32d67c0836e9967142c5964cb1814e15ba0acc46f02b103160628131022908f62488395047932be29e853b182932b60c1833b019e3f1a60ccc190a8e3242175c14b05d51c063808cad0fc203a44874cad81ca03ac4384701905a236c0738ad08d971b2c37080eb0da91bee65686fb01d21c02656c0e701ca1d42655c0590252007c0594ca980b607dc01080b2994f16942d44ca589321352651c1830302012404d4ca1873a0f1264fc4a708e131e609f84cc98ef025412d476780fa01ec3b34c7583b2095a635cc6b1c6e0eac7194c6b875a0ebc75a4c678af210025aec49716b92e8e03e80770046003c5d14c618cb219a42114c4f893e0f0a623c359086d2e8e1ad83c48e0701dc03c8702973739bc0b88e1696c72d8c0e181c90e592d8e38881c50eb52d7603e807707e60f0a381c49903051bf603e8079091e2d7236bc6fd0e061b5c07586e28e07039c07287528dfb1b3437e80e90e0518ae315866a96bf01dc03d80791c723b241228eca96bb10342444b5180ee01ec141825a8fa32d442a0853b0fa12d463e285390f912d2e31985d0968b01cc1924b43894e11ca59fc07d00f2104c2444b3d836a07da59dc20d08c12cce0d6820d03ed2cc64dd89ab069626622c1c5830b0e11020ddc1bb037a1662597c68509912cb60d6821103ed2cae0d385b4839b07f40d381cc9643062c17a81628b5f166c2d74b1f87b20dca58ec24f035e08d258cc02714ca10440844b17875a0eac7104b15809e0432064c0c50192384a540c05300552996272859894b3029c2b54a1d814e28560fb801300e10cde1e88336941b0bd411a49d3816e026a48fc309054a0be2484c49f012a061a482cf570b5923c6543866491cb101c2124665880e1992471c40709523ef421248e189522326819889d899220fe34486c88ccb40cc21286650d8920f624a85a88223033c0b1410b8222004408545fd8bfa1a1241dca87206520e62d1835d892616a219bc33706dd0d5e1ab801506b9201e25384c88e7f0a7c17f4705880e0b7421146c18b4616a235ac5a10b511ac6090845a8d530a7409082cc8d4b08c417f469b89220e74241467b85ba12a432bc685098d11d625384748c371024303cfb50cf5181614483248bf7076419a45f587be131a2f2c28306490c8e14183228bc73fd42fd45df846214c22edc23105f10bbe14c82ee8bb309ec18f4477881211da2eac49f1f2a02cc2dcc077030512d6248848888fb0d9c1d383311ee10eee347864486bf0d941af8066823710fc7ed8f8702350d1e271852e867712640c34307806a0de41b2835f00c908f625a8413090508b60c480d502c5069623e8634832b15ec14940318176011c018415583c6079415082bc810f00ec1d880868073058c53580dd090500be358802f0072055436041578b92019a0aac12b01763b7c09d869b1d15054e2758306807309a401c4141893a16a201cc02f0072378c09f8edc81e30cec19c859880731ac4017812b01761a6c01c40c7892e0efa01cc02f1d0e04ec76e4031843e01c2017c0390d62055406381410402054c0188e53005e018c2e5868f0b7100c60188e8b1aaa1ad407841539da205b407881571ca503c60188e8b04023b446aa80b701e2336c04b80991dfe09040d38033077617242e586110c1a1d2c0e68eaf055e03340d4810e80633b44100803100c61724308874b1d5e063c76f81950cad05060aa803904de3cd2063c15500721ac46f7822d1bde02ec0a9821f018e0a3c12e823d028e01147688e530282055e0b88ede818f3b44729821f01760c4c76f8171033e181c2f189a50e963abc0ab81a51d16031c77f424987b20dba0a9c24902a637ba19ac29d0575092610f8dee845b07ec0398efe818f031c0774225817e17d2042c02f06fa0ec4032883f0109086624c85a8834b08640228157028305fc0a088b48343003c038419586260cd20aac269007105362bd856c8273127c1df40838af60a4201cc6b11d9e3c5c01c8de3029a394401781951dba020c1368f2f0272029c05f8f2b02aa092444e415586fa0dec7908f25065e141c1b7413984da3cbc01781a50271020e0ca802f06260c640cf81f90c0e18141038ff90d1e175477b80650106090413682251e5e05542bd8e870522068405f8f2a827304e403141a58b961a3c12480828343013c1be86a51e41053601c8de31a8a1ac405b814d040e3bdc66d804b1075053635880b700ee00e46f18ecf1a8a3c5c76e814d04d63c740d0803300623bdc74386b519b5068603185c90b9e184430481a10bb201640c7826d1e5e1c147bc81a51e5506a624d85a8829b02dc0b6816f19b63a1c77b8049035200cc04b809900c609042e485cb0c22186c306826b045a073c78e82e502a205342da83470622063c2ecd02d1d510d1e6a2827b0b52126c24883bd136e0d1c7904335862200f615282fe80731ac478b80bb007a0cd47288ecf1dba05c439f81f90072091c041826d0bb63cbc304857b1fe2067a19ac03d03f21ac40a9c0bb008201c20a0c5350b2a) (ReplayFast.packedGroup 6 0x1e8e05d82948f430bfc1278f8e8f3b2adc5e580eb11fd1e6607586648f2b0d3c1a6899688ab11547e247898436093c0d7c1af03c91e062068484871b139c015432b86560eac1c64777836a08e2240c0dd09023f1a3bac13f00c51dc63b887751176071c46247758386071446d4771914222cc0e488a28edf16342c982150edb3f040fb476b809a025a3b4c0bb19811d7e24f81868e6f016439b837906f63ad23aec49b086d1d661bb8e0c8ea31024211474d85ba1a14266474988fe0592269c4d30b510da67c383688e8b12441e1474384e209a479c47419b86371c1bb8dc48e6f016402b8db506ee36e2397c55709f51cae0cd84cc8e3b3f4c2db45eb886a2412036c06d0bd51c3e70483af1b39160e2c184fa8dff3b941bd8ee68ddf1bbc76281731c8d1bbe0ba816f1c7d1b8630881148dbf0e742974303812a0f1a174c30305d11b66087814886bf0d7c6d18d8d02e236821afc35f1b2205cc6de435f82ea05bc6c7406980d21b7c1af86d90a321bbc38a86e10e9a0b5c3af83e70ead1b8623184670db2145c1af805b00b20b3c38e82970dc21e6c3d387b70f76101c37f46e188c6119c034835f0db2146428b83e70f461f1c3e787ad0dc233ac1a684d90d2a1bd615a84f08ddf1dbc1f387768db30d7c36f806900ba0074006801b0dea1b6423384630dde1cac3b7876b0eda0f9c38a87770a260d6c3b881e70e1e1dd41a683611e191cae36f86d905aa1c76231846706be01a402d80590e2a0b3c3ab87510eaa0a5c1f384070ebe144c3ac875d0dff136435346f582561b6638a86d88ddf0d7c03486cf0e4e1c7423187370e561c84397834d080e33947d4435f8e2a1b7c3b480098a323322001c00900060d7a370c05900ae19a447280e102911b7e37f806900ba015c370845d08ce1ba436d83e10dea1b7c24d851319be338a370c6e100320034377871502191bbe37f86e101c201a46638ced003a00341ad80af015a017402b84630dde144c3c487a30f8e0f841a687950bae16a424884b91c060dec7a346ef88c61b8407087410f021f043d486ef0f391d0666387430f1217942a487408e871b8423180e100d2331c00e800d06b6017402b801b0e8a1e843cc87a306c214642f2871d03ca1d0c0e28f0d06fa374a3a2cceb069a10ac330866d0bca1d242a4874519df101c7d447498a921d22676c6e90efe1e6c3db87bd08c60d3428987a70f76101c7d48f9f084d331e0348cc70a821eda663c3e7198d33ae3e787ad0ddf101c7d48f9f11c91b8602c80570dc2052437f80690e9a1b3c10086ee8e9b146437a86da8ddf01a402e805b003a003436d837b06fa0d6c78f46e18dfe016402b86e102921b6a370c6ff00d2017402d8057003a00343a686e10dea146428986cf0dde0d6c375834d1bfa377c0ff84f71be615ec702474d88c61d3405780ad00ae007400684bf06b6380a3a6c069015e02b402e805706ee12fc70346ff80d2017402c80570032003409587150dfe04343a6890519a604f46758377026236da675c05900ae04c46da4cd380ba334c674c37b06fa3a32669c05d00ae333e6d583771b511dee02c805719a51d3600c812b001a043402c80570ef61d3c0748c6719a2333a37fc05900b60b444f9830100d202bc056845d097e1d343bf877d0f1640cc36486891f7e050437f474d8e9a016402b837b06ee36ec7018131086a36ba671c5e70b511cde28b85130e6d33666da81351b85241600e800d06b51d3602e805900ae381c09b8eb88deb1ba41f386f48e6f1c641f38736860f0ca4183470f8e9a071c3b8406980d224143874cd398ce333c09d8cd1826a367a667c05918ce015c665cdb10262368a633c13f027a04dc7304905815e02b448284bc9697168c05780a319a124162d180af0146334466e4785886616a2387c70f00ae17cc03480af0146338c02c80570f091c3e034812b08d6016402e845b00b6164c48280af0146337463384010afe144428c83250e1e080402c80571b7604d46e4490580b6016402b8de7026e3aaa3c2cebd026e3832034c06900b601643c284630dd21bdc2cd84c70d063d5c2d8830105a11e1603480af015a017402d8057097e1e1428c89051e62379c794857f1e360824669490580d202b405784bf0f0a1464279890518ce15fc5a58ccf1996119c3674b4b89e6337c2338cca920b017402b8e0d1e9e0804669478589e602bc051805d00b610042b68f311e9e13dc7a8406980d21bbc2898cd880d302bc05680a300ba016c02c8057003a00342338463097e1e142008e0d1e623d3c10082d1059e0a941ad83111e920c4c01a837905c62d2c0344785803a003400d85190a261cbc3c287a10f820d6c38a834d03ce1d740e38f108df7241434146a38b621a8c36446cb8df61b2a672cf9f0845338e0d483fc99c3123c2d44cdf8dde1b6c1b086e48e2b016c02c829d059d1c3e00e800d06b6017402d87270e321c74395872f0e2a0d340ce8eeb1db613dc77246d98db2337c38a82d70e1d337e16d82d90e991b6636a86cf05aa1b6266ec05900ae33746dc81351b8d337609f81371d39336637a85410dd5334e39083610e3133467d583fc99970074006835b00ae332c66887a10f821cbc1a681ff040237ca668c05719a213dc1b0872103fe08046fd4cd1999e1c8438e872b080e0d347d4837f0ca219ca667c05d00ae))) (q (q (ReplayFast.packedGroup 6 0xf2468d405580aa0a0c184831e80ab01541c382fd04fe01540d888e70a76117c1ab8463021633342a3890b16f62f14606834d11d1239e17e827f00aa06c422f835708c6042c38088e70a7a2ebc4968bed19060d24474c19b1ce5239e5bc82d710d10bf602a82fd070f0e1c29d854717f90e1e5fd853d18690bf613f8055036216942d4848d05fa14ec473838711d1239e2a3890a870f14ec2a38c03181a0e1c60e42fd85fa2ebc62b8c97190624b41c3c407033612a41c38b2e85fb239c17e80eb0a7a302c6008c170336238a474c54716f5239e29e8b7884ff015413f84fd95fe0ee62a38ac6870f0b74212842301d60bf4496834f12150bf629d853d120d09fe29e853b158906c62498ca680ab124402a8ce3007b01543e38ca70772096c12e827f198e0bf401e80b103160e9c0d884fc807b059401e42fd85f20bf4155838703cd22d615287e3861e0be23e3c491194d1a7e1e484008d1b066c0cb88888d17126c653467d9a0223d231cc19b0fc5189e2548c48870f004400a816501620e9a02ac6c100aa127c04a83870c4e18e431dcfc7030518e6012823e8c4f02c43e34623804e005408645258ab631b227ec01503cd11de5fa854117d911d620a802a870f094402a42ef87be0c0a128c49f194d0156360805504460e14128838705de11d429d8539186e24bc49a8b5688eb14ec29c8c7085df1b0402a8251070e11d4681838704460e145b0815105de18ec33e847719d911d6360805504a20e1c6938c7a870f088c1c283870a7611d427e8b351872243c0a882ef0c721a342928513186513f61c38385044614ec23a840909fa24c447382990c46144c495462389b6166c34544fd870a088c29d80eb126a10245ac8223070a144c5a98d150a4911d6613891d18e603ac5a3829904460e1428c851313aa31b426d859b0ab6149434f86270ce20adc0fd84fc870f088c1c28623070e2cdc621891102a20bbc31d867d08ea30bc214c49707e613521c3c6230812088c1c285190a2610a445a8901125a24dc4748933038e0d3414c84d90b360e1c2784429881203ac214893582a211dc7d282ee88532d5428c851312fa2d6c59381c709b20d342788429124319a434a462384462d244908c2918de31f40758299126a188c7fa86b306020c141918b9e926b0adc0e3851913ad094602a86c11616339411f801300520e9c05883f107aa1604289825105060d6c1888f711a6633cc695853b19762a445758afd060a129c2ad8f428f8f08fc01483a68c370b342c4c18901aa05921dbc5890849015669083c90d8201542d283850b52125c1db87c70c3633c45858cf50a763494686461b99da2c2c6858d09126a3504693822f8c3608ba693c54118dd24d649a8bbb192a2fd46948c7a8f8f34841e486c100aa1f1a68acfb50d3d33ae2cd85570b591f1e2d285a9092e0e143e38ceb1a2a33c467a8d258a7214ec638892f045e10246924ceb8a7214ec5804cbb8a762c0a3e3c5a50b52125c58583b71a7e145c6848d0b1a4e331c3e38cbb1a8633ac6a0c0eb1a81349e6858ced1a8a0384085846306420c0433289cd18ae349c5ec4d45997635040758d438a822fb463783e7094e3a626a0c921125a240425383e7069a3d2269fc51b1a7b09ec1924c3b98763102690c6c1199132ee64a8bf5188231ec65d8d2099930e9c19fc33f067a327a61dc557187532ee49a80eb1881327e2d282a50b310bde2a9855b1879015636082f707e20e4c1ea8ca707720edc02a8580845f102464f405584fe093c05380af045e01f428984ed197601546644d3b884611041bb84c6999333242d282f10b320b3c06c841c80ab1694231810b00ea015469bc02b055a34d620b85989a672a7c5538aa315422a5c5558aa5094e0d342ad8f4a9a5f327c7d184229a5b105c092845a9a572bb446e8af715fe2c3455d8d29894e066c1a68ee89a3b03ac07487dc85ef1b0417b8d1c9a4f0d340e38f111daa13147874d1d874e0cf419f85a51a3a08bc65c42f78d820bda692c0eb0c0d348e33b86829a43129c1a68e9285ef0bdc2d28d1f874e0cfc19e85989a3b0bc42cc4d1b87aa160261fcbb105aa279a5b0cb610a822d52345c68b0a4915462a88c3e9a330d8427d452589b6156c2924d17860a2d0268ac53b1a1923260cd88c89a270d347c84d1186da14423a6c0eb03361d344724d0f8a7230da686c5391931342e64b854119391a2e345869e8b5f155c2d74d09990615046454d078a822be2682c24f0639340e4968541126934060cc884e99ff066c0bb4cfd8a762e2267dc19d0fb513360cd84cd0bfa05da67cc1b5047d33de29c853b125d1b0624886c099eb14e429d8c8499e72bcc29d8af699e314e429d8c3699db3104675c54118693396568853b15a92c2e5858aff0a722c02585c5410a762c2a656c49919591cbe2cd872e9943124465041cd806607320afc49302bd1e2602987888e9306343a44303893e0c0a5d1c497174508ee05d823a8edf168c2d28169004e168453580b1074e062c01f40b58a0a1dba020c041016906960c681a48c8714a4321415f82be121a671c15f090a165c17f4cc9854a0b2a663c0250022079a001c00303dd33062cb82ce995f02e404e4c1b87aa14ac2b448a387b61f3e0c984bc8f8f013c08747c18f821f1c2a1854118251f1e3e08c950a8e306a3e0c539195d) (ReplayFast.packedGroup 6 0x98470d47af81760c920e0c1c102291eb606a8d5a8f4f078c23087a5853a013c15e479b873a12d23c5c4a509911e06151802b01e60af23bfc0e708551d8e14e8d651a9d1d5e0818f9a8eab0c3418e46c78d021b1a0f0c1e11f6608d214dc0bd00ae064c14d4363865a0d8a0dec1eb046a06f4297473b8a5615aa390c48f0f011ba616e864e86bb0074034868b0e761d5c0348727003a1d541ae86e905b21c845a585190efe1eb21aec9f3003200341ae47578ef61d5a39dc757003a01a439384a90ec61a2c16c873b0a322d2c3ea877f87ce33723abc0690bba1d5c4f98019001a1c9c1aec46706ba043a3abc5dd00b2015c0a445dd803a1ba4034447d80b6177464f847c8e4f00743d784a9094e1e92374c6f709521b92345c77d09521e2a2f5c0eb0855177602d8059087b1654167415780662cac0ab401d80d2128c345872700ba016c02c801d0a320b3c3de85170b2e0a5c3dd87b70efe116c26c87a70b3e0d8421e85dd0d021cbc3df401d8bd61ba43458727015e028c02e805900ae007400685190eae1dfc2008eb71b6e0df4758846706b517ae3458727015e028c02e805900ae14643bf84010eae3adc6db837d027a3ac42f58e628eaf1a2c3938519015e028c200877f0a2e1eec00e800d0e6e0d841ad845d0f4d1a2e03484a303f2017402d8059003a003400d87150eae079c3db82cf038e0b643bf85970dd2116c23387a70f360d6c1a6868a9af710fc2274d798bbe08c459a4d77837632e26b9cf9b03cd34a604a8d288bc316942f04b1980522c6265ec37d006a0192227c133197a0dec7c29043000e00042274d7183b20aea239c15108e535be0ec8f828bff102407384250bfe18926b6c23f04b9341648f83091a0935ae29886370a2116e603c85b8824b0494167411d823a0b3a58ac1870306033c58a4d6980a204321fec0a3015e0ff26b3c415068135960d68fba9ac3061c0c180f51ac1299614e8a649ac7128c2d845638ac614c26b0c07900551c767268f07048a3bfa35fc07d0e3917362e6803f0d7e15da1e6c3cd097d357e050828e9abb104c2cc46f18b521bc40c1416b82d6121a6adc189025135660c58fc69aaf27cc0c1818700f21784067900300a200fc38ec33100551afe2d081eb0e39178601480250b463f1c2f080b10d7e00fa6aac5970579354e16782cb031e04a21fac0a507e9353e0fb8fba978b2f142444d4d853a0b2a6a5c29d0b3135266fb8f3f06f23d023dac7b50b31351e1678d4581b216626a1c0a50621350611a85349a7f03d401542a385420a8c01547b5854e1ed253bc44d0b3129be53b8a6f094a298a3dac2a90055056e0ad81808f5f1efc3da84a50f5d34ee20b82a90b31339620584ab1f51313e04a8c4e910f129c4b1488185ae25ba43ccce5110212ac43c487f910e129443f4d338952129c4e24d2f81a2034c2cc4d2b85520b2a42bc2d505b2215a694c49f0789349e2d08f5e9a4b0c142d7447d80b202b418882d087273ddc23e839305bd348675a8db506f63ac2626c409080e313268fc4071389346e2048407171d16b62ce8d0d0b590fd605384c087df0fd41f780b29a3315244fd44e58b320e36272838c89cf139c0154d158a922802686c6630885342e2a489fe946310545324a2b8a9228aa48ec549123a28c2404c5491011291e0e48a469a130d3c1a68bc697830d3c5e04d0385aa276a5e0c34d17811cce2ce840b09561ccc2d8409381261d7a680c66f088525260e38948913b22742d84a47948e282a679c04f08c106c60d885390a7e14ec53e46fb8df61322676c4a7095231320b3c4a702cd339625384a910ed338e5ce82d7110533365d982d7112d332616b87e6998f09441c34cbb838a1fa264ac2d7112931f61ea8d1e98f700a420e4c6d970a26ec16d887098932dbc42f82db134130be0788178985306040c180490219309e05384be86cf0f4c1b34c1d882a1662609c3c906cd19ee33d8f90981b0d241f08fb10ea1300e2548cea97af166c5eb4bfd86923e422dac5b50c820d425f6c40908e52d0e2048b42978b0f4c25f4b5b96b60f1a5cfc12905a12dee1f283e715592bc65b08af1094a2b9a5b0c4a9094e2b6a5adc39308010ab605b829085570aac156802a830b01e403b8184950b0f641b64a7b881234ba345cf0d087e3a9a19fc309064106c60d885450a8229ea0d8cc950a922a1201ec03d03621a2c19f4627894e189a5aac1c9038e252a273c4e70b312d2602480b7012d22d624e8ca685ff0a9445a80cf05fd2d1e0e3894e929307244a44b378956314259ac59505f106c601e848f194d0156247840d00a6013c21b403d966a0154128803d12fa06c46644b3580aa0cfa597c1c9038e24fa593c0e908492a461a68422923b14ec48e4a538a92281a19fc33f074922d615282ff116a059213fc27f0d29291e0e3895492fb0a9448f83090eee0b2a49bc4a90b59136e26d855b1a31202629d8a528ceb1a2433a86690b3a101c2548d3a876f0edc15b47c785b2202202ac7c700a924d616a894c92673e74192491d8a7e28b2474c8e91223281c2a48afe91d314ec474490b8336065c41541b1814e06c2474c53f1405015602a8387870e23a2480c2a506120bea474c8e90a92151c52348e994f6152c60948e7891a16a20d8cfb903610e1e29e853b0a7e291217ec3c909a909fe334842a8363)) (q (ReplayFast.packedGroup 6 0x35168168e129a5b093c14849979a6a0db2322c509036a386c0d68e17087200a4010801b02f2388c21f8e290f66064c25f8645018105e61ec81788f4709b471582611c3a142425f457d8592387c65c82130afa07da309c2071c2d0da610a8e1c833f38540cf84f309ee38ac1f583691c4912061318e1c86d309a470d8263183638720cfc1a71c2a04d402b81ef0c263e140cf8119022a0c6c21f80c904e2387471480791c5602ec3d9429b890201bc70f8e15026a0a6c70c83690c263e1408c8115087210fc4cb80c886d3069c13881ef1c56098c1e7814d1c390a6e70a8135042e02f605e81a11f9a01c414d8e21002638a419481f7087e13cc1b4448180de387c70a813503f207ec10181a11c32387401880bb00e23884009832903ee13cc1478e27053638a421f836986d20462147c0b5197e0b0c2cc80311c420ca405d8e15034204d402b83eb06ee38941b286491f0a046408a8481087e03243d1828f1c5206341e9828480df09bc70c806f03f2080c70e80bb00e2004c0fb8cb98a1231f61398e2a80df385409a826f1c320c5c03785ef0c6718cc171406f8232045421f80c91c5201e40c6826504e6387471580bb00dd067e70a81351f0a182408c8115033e10fc06180c902da38a43a48c2f87d63892540c26f1c31265e714818d09a20f321ebc30107ae099470e48a39c221f4e1648e1e81af035c6a24447888e019a25fc0bb1b1a38541348e19026600cc0538cbf097e388c3e981f703f2018c2e4826b0c22387c08c82c3087230ba25fce150176363409980bf1c4e029c052837b089e10fc6b284391c52174c32d826d1c561aec2b88d51097d1f4e01480a706dd158e1ea8e2b0987085472840db997e036c2cc8027004a01e402d8cbf0a1a130c70d82491a5a1ecc35d8cb10ac6399a261c18b058606d417a823f0a52357469a8fc688f7064c2958ddb098111e62858a1d06dd11b61bd8003029b13cc0a643e980ae02ec059406585923984708405f80be0524090812b017e389c05383150d72388c592837b0c96174c0358d6500ca07e41008e17005a11ec70c4315817e389c70a80a7014a388458b8cbd06fa17242e9863f0cb60cac1f4846d0986131425c8e28844f0b2470f82c7197e09ac70d81b50a5631f423c8cb8840b082418a8205044e173a32ec26304d238743e98e1a8c8b0f3c26884be8aab187c712433386662a02102c05b197e08140318e17005a06b401a802b066638821f5ce711cde3a1c7148031162e388405d821f065a265c1b286451fd6191c32e832b071e0fa41f5846d098615c42aa82951c56228c190499787be0e1401883c1162e02ec10f84f319ce01c44cb8e17002607ec0fb8e189d0f00c458b84c507d219747f58363087e38440a287689ce30ddc71080311cdf3874736c26104c6099c70d8e191c5606d410b8d4e9cd332fc0098029037206dc123836d014e01c2733c2611c39398e3b48e1c88f706b46b9447988f2329c11f403d846200f41e9847a9cc304d43a54481861a0c2470a8481026a032408a4e53997e16a2728c2671c39393604581869c8f0aec7cd8e45809e0422718cbad15fa0b5c4484e2d902a22fe2a58868901b151c406444b93860c144ba424788961662121c8bf048e090c71848bf9c5a091475248bb9c8a391c45f80e91175391e07280e713f5391640787d901d62012721c13f026e3a6a720cb171d2138fe71f8e97075e389a71fc3b10756389271ec20100d50fae1d583ea808f011c0384e3b967a2ccc12e4e37967a0972719ce371c65181e204860708e138de71b819d0332229a71bc98b032e22c2719c7f90fda066c3eb4ccb81b6058a511c5491445319e4ac8b2f13192f5e2ce8bd68f7b319c3de8cca899f133c2d44e0d88d2118c25b4185820612740c24dfd8ece1f426fdc07700f609726fbc129059905ae2d180ab015201f403c816a9bd7091c1228e7c97372e6c73341739c823afc0b98e6e9bd302ac05486fd08ca117425c4d9782e6390a6c0c6ef1b0136566ca8de91b26090c6cb4de9848a091c6e74ddb897e123424441a1814206826e6c07d00f614d26e3cddb0a4637a26e2c25d05251cfe03d80790e7d04b67ed812d02b136566ca8dcd049637aa3dfc1351b8912d60138419096a1efc2414dc3812a0a0c7f28f5e9b3f3e0c7d9804f1b3d36f659e80b50a6136e6288861f0a5d36d62a48a609b63152449d4da98a8e208a6d1c13d040e0ad43f44c01834e07f40f74b5592ca2bcc0e28a00876b2d5453881c313b502e61da80b907920ffa447c54110e919060e5864090ff15042a18c0090f321e443f888e9b43138c2984d9f846208cc0f24d9d89361ad26c8c27d04bd363e28882c30b3111ee19e847b074d2c6e2a0888c82bf0e740af4229945e2ed41148b1a9b17168c6704d0d8b3a34342d84d899f22101c7d044cb9f5a3ebc2654563851607dc2718562983715ec60d4437893a10da063c3f3018d361e0ba816f1c75345e5cb8d1718c536166c2817302de39126c2ce3d02ea3b0a6c0cd811c4535fe6bf8e189b0739ac0b88e729b0339d40b88e6c9aff39a40b88e709afb148c3c34205806608126b2c03300c9356e0c582f50071353e28481f699a306ec11a4205840a018a5a5c5450a8228f2595c0a501620ffa3eac51f0b511efe0c681628f7b04ec6338cd08f770b2418e47b79c3a) (ReplayFast.packedGroup 6 0x38941e8803d04da386c2968027197e0aa44cb40d9807a002c1c282a901b2387c16480db1c56099c70e80b50a5d036e013850f02f2105c06d80de81b30aa401e800b004e32fc139826b1c56386c287852901ab34d40bc403d80160354715826d1c3633e41398e1f05ea384c013801f0032004415582e50186011c16480df083600f471184551f1238a471281590bee26940328e14807b009c00f80190022002c06a8e2b04da386c67c82ab04e6387c17a82c901be106c18482671c3a1ddc12782bf01b238941d3803d014e158c14a40d9804e007c00c801100160354715826d1c3633e415582731c3e0bd416480df082e106c7088e13018632fc06c8e29099e12da06cc46f087e046c2ae8c4a81ab030c09683cf07b20f6c1ea8e271c4638a4712828501aa384421f85bf1f0e0d8a06ac00b197e035406c82c91c3e35dc197428586f639c46c6423982363842096c00b0032007c0128047016604b411f8e1b04c238742848569051607da096c01f0032002c0138011197e0aac096856f0a1a1662096c02705ca002c061804701b2106c06e84171c220e9c7098e250ade13cc2878e23025a1304714400b8032007c01280471c3209c413182691c56387470d800b05ce08e4142856a85cf38641348e1b04de387c19582f5004e007c00c8011001609c47158025008e32fc29482e71c5234dc23d841b09810b9e70c82691c3609c4715852b1c4a14741378e1f06560bd470982e5003238540dc8e270186009c262846f02b217e4173863d072212b41968439150a388a195ce1904c63874023801f001609bc70f8019016609a470d8025046a0a04188400b9c3209a470d82711c56009465f800b047e0aa42948d46801709c471583d51c4a0f64711832d07b638a400c81b91c4e09a470d82631c3a09bc70f80c3004e004400f82e505560bd4709846f02b217dc2fc82e707220cac28e8e210f42385c0d3800b006600c46c641b984e238ac02383cf0cb906de1b28cbf036e06e4123436580520dc2197c26b1c3502f61358e1b0b92072c003826f04ca386470e832f1b1a0d9459e81f91c2a173c318813301790d96279850f114a388a197c2130a122cf2002c005000200cc08a8e170be22ccc32584f3114a388c2878c7c8477093c30941ef87b2011c1f4800f0475070605f821f008e015c0d090111c560ce405f821f00e2005430e8e1708f215f4711829b1c21068e10a8291032607041e98e25164a192c2e9837b049e385c01981a2838309b470d4193808e13cc0c98e19042a2cf46548e1b07b606ee1368e2a8347081c033419389e613dc35d8e2a8193099c7154047808e38641b280c91b1a011c70c81930256098c7314193808e38640c983d6833f0c5c0d14193808e38640c9818b04f1064e0238e19019236341318e1d00e6385c0d38e130376389c70a84c5033e388c058874b03f617bc2f886150c7a07bc2798373066e10e4712846f0959032606481bb1c4e067c71180471c3202c41be8e210976141c091c2711c5503260dd8e27065e38540918d8d089e387c0c78e11026a064c71484c50316032470980471c321d2c0e085ef0636185470e80731c2e069c0fd81ee889f011c54041239c2a06ec713819f1c46011c70c80b1089e38ac28384bb1c4209bc13482631c3e386c70e81930246306c7148cbd1c7e131435b444f808e0ce61388e18865f13cc0cf8e230376389c0238e1901620dbc19b832f067238941e08b1704de387c0c581931c26122c714846f177d067e0238e19033e0f5e708818f04f10da61bb8764833f011c70c819f087e0d96714819304f309bc70f419f808e38641318e1d04f2387c0dd8e271c2a113c6c680471c3201cc70b81fb033d09e60dd8e271c2a113c6c680a519ce01bc70b41bb808e386465f8481016202942bf84011eb62caa091c18f1ccd02b60dd823e808f38540238e37027e02b208cc0b1014a100208bc7751c2902b60238211008e385c1b480ad1b1a00cc1b280630b92184403a818f031638546a28e10815b011c0f98213041e02b470a8e171c22130c71581170bde1d2c08c8e130872062c58f8e1f00de388a08bc047098638ac70e831b03e607c41b285c100ea3874058830f0ada15c413c87b7048208d2056c047042638740c7807584ca387a023c047015a363408f80a500e902b670a813f015a0d9403185cf0c62011c70a818f1c3e0d9405ec31705c502b602380ad015232fc01980351c2e38840d682c702460cca023c117014a02f41eb8e2b1c2202946598e23008e13cc50a4cb39cd2191628581f687af353c052801300e2045e70a8e111b1a0d9409983d71c56353c0d68e170066018c2e48611022e387c1328d50822f062c32280c9022d0f5e6c6813307ae00cc6598e1687af39841b290011c2609cc0c58e1e86cb07e41eb8d5d06ca3844052811f020e011470b82030afa38721ebc1f9014a04ac7308d8d020e011470b82031cc50d961b28d8d026e35721b2ce8709e607e405285090a1638ac7118047017b04ac03a4047814a011c71083651c4e02f41eb8e1e86cb0ca41bb827306ca387c324818b03263e1406485bf1c513a1e0fc80a5142935466a88e1c9ccf04dc7084e61827e385271bc2171b19376e1398e1e9abb07e46c68cb30c25354605285091c6e020a659cd8d035a32cc5968e2309e60c1c71080531ae5))))) (q (q (q (ReplayFast.packedGroup 6 0x38ac03185c9017a1b82035c2f5164228347e384931c9900d6005804704de09a470f8e1b006a384c17a806f164100d60018e1104d2386c1318e1d00ce01946c68e150266400401a80331c421e2470b406780ca363406a80651b1a019c70f826504e638740e08e2a80cf01946c68613000206b40fc80a3014201946c6800b197e017e161805f01b6388202fc1ad0665000e0328d8d1c2a04fc033893d0002017c05f8e270006029c0328d8d197e01ac70c807503f20a1c13e82690186386c15282711c56190c2cc846d08ae388a03ac06b1c3201946c6820100d638641348e1b00ea0c4c06182790006048470a82f502fe117c71940c380d63864000826f1a86387a03ac06b1c3209a470d80030242000402f8cbf0fda0a0403a844d19a101d60358e19061209e2035c00100be05641648cb91c3d019e000805f017e389c70a800308a238a426280671c32180c0328d8d059204fc0cf8e1e80cf17240328d8d0402000402f8e15017e389c00180651b1a114c711837b027e01aa02fce1d0236387416480748007000405080651b1a002c02381290256000c70e805f1c320b2416382051c3d017e240800380ce388c0058047025204ac00080651b1a02fc713837b00be387c1648e19040201ac2e4893d0006000405384f7029a38aa02fca81000201946c6800b008e04a40ac84f300be38941138c7c80cf002c02381290256000405380651b1a1ae403380c1062a1552033c0470002029c05180bf1c3a197413287d31c31000600080670235020e08a80c880cf000413a80651b1a05e470a40019c3a00040338e190a1606da033ce1d00020174023826904e2386c71583d90745000665f800100ce15fc06f40678002388c06580471c4e019c71280831c3601ec1d18d751c3201946c68b250c96174c1bd877b1c79020e11180671c4a388c0328d8d1c4e0dec000804704d2386410a80b5025a35d429b8d7d1c55019e0338001008e01f46ba8e1904e238ac134873b1c35019e000804700fa35d40f98e188003388c06580dd00ce000409782951c5609c470c85131c75000606580651b1a0c4c0008e191c2a030c71382711c560f6c0418e2902461922061c0af0371020e0328d8d022a0f5406c8e268003019c06580dd1c761424715800100ce01946c6826d0476386a000c5091c56019c14180cb00ca36340008e27034638a41398e1f059238446bd8e14800302bc05580470ab20f247148e250002045a033c0cb01ba01946c68083052238ac2b8857f1c4e0dec06182711c321e9c70b803300ce17242e981cb0cb62c941f68e2507a638a42628e14818701946c680c31c321e9c30940c380ca030a091c6091645045e08b85c903963f6c70882c91bb5045e03281171b1903760fc821b042a385c70c80dd0245019e1bd806681bb01946c681151c4e0dec0d040cb9ca606ec70c84f3008e032c06e8e23032a07ba06ec1bb1c32073c0a78e2705120c4c0328d8d0436385c01981f906f6064c0338e290b9e18245918e14819701946c681cf0436385c01981f90376386406e814f1c4e07cc1498241032a388c27b84f909ea0dec0c98e2b00ce069c71483d50b92172c71281cb0c7e18341968363039a055c21d843f0562162c065853b08de0e420cac3d9024503760dd8e1909e6011c06e857b1c5607bc27b8e2281bb073c10d804701ba388c02e83a31b89037606e8e2700ca36340e7821b1c2e00cc0fc81bb1c3213cc02384f706f6064c71580671c5206542e4825d03960e8c60d80591c4a384421f836281bb15fc06e41cf837638640e781f38af6048a0e7c4f30a35069e0fe81a70066019c0e7860f0ba107be02e81ef0165053e2798047022a38ac27b8e230796053c0f7c02306dd06ee2798215167a386c0dd82151c76020a0d0cc010066111a000c0651b1a002c65f8001006a00cc7108e17035a0ccc163823880df32dc7e3406580ca087c73740659cde068405d81ef1c5601c400a80651c4611e419c406580ca389c037833883df01947138e15008e07bc0f98c2f1c450196736806483e70f541f4407386ee1ab2037c1f3028a384410b8e1507d6389403e804704ce38741f48073143a385c279806f051e387a0f9c7691ca106de10a81b70c8907061038e170a122cca0bcce1d00ea0c6c104813f059238443198d3082b32ccc70b8215167a386c13584bf114504b62848ca8822b0f3c2bc812d1c320454240412d8a1215b208dc2631c3104562bc83cf197e02fc06fc5a901bb0ffc24b840081b70b2470881370c8a388c0fb84f3060d03665928e2481ab080470c40c384023632032c1c11c3900f617d823e8017030c715800b0a120aa40618e2b01aa388c01e851d0016009c0088019003e009465f81f703f2085470e826104ca386c70f85290a560b242cc8e251c22104406e832d1c2603646c6820f1c2a385c03285e90c8e0a6c1ad838f162e389a06cc137200200cc5968e16818700f400580250a9e099c70e80c3068e08540fb40c3807a09b470d852d04ce38741398e1f01aa388c00580c3004a32fc15482c90b32384420d80dd1c26036427981f301b636340e0828f1c4d036e09b8307022a38847c283b30f12173c7138e1706f6359206cc1f7166607e41098e171b1a00cc09b900081ab00f40058cbf01b2389406a80db1c550356013850f0a4e0aa406a40db81b2) (q (ReplayFast.packedGroup 6 0x36b2267c20704023bea00dc00d0036079a261c3791dd912fe1be8db68977181423e443780ba016c02c8cc108b5040e0818d55086d11f602c805b198211f225ac46508ba0d72256c19b11c1122e0ff8dce8913016402b84839c86336213fc4d904fe13c2240c6df0b261a6a131c4dd04c511ee53e854b182911e66688534870313641c043b5876a2d520b9c17317350fa648d8915095624a21a8c54115ad05d62a08abc82e705cc0ba816f1c710ca657883e915d1083e1868320835b12842d440738bd603ac15b403b876200ec1bb832900e619041a84045841e011408a81ad028e35ca1d7ce5b1e9a0ebc7a2412d80f23d6422a812c88eb1c1c38485530e1511ce054873f062111c614e82cc88db102c5c0421780fa113c10b44558b46166420dc41b083200aa227c33d14c9064e63581931c6a0ec475d443f88d223cc23188ef08ce23b4475843f11ee144c47d83e7089e19ec47e443f88c623bc23388ed11d6167c1b0845511f6146445388f5087e0d3422bc4d90cce0e0633f86510d0213c41c081fd09fd115623488f308c623bc23388ed11d60d841f383a3089f0d3447a44478cea1b24601443f91da118c4758d1311dd0fe61fc85808877321462c84a91931105e1b08d8087772c0464a8bb086d308c412d408786d20eec04343ed80f63de2179c18b05e6332a122cf011c9e091478443eb89b2071c27843e995f612ac56e43d9966e321a1ebc4a7094a2f721eac26f12de0f460e281c714150f2e06487e501d620ca1e4cdeb00010ee624684af090d063e0c7832112f10ece0bf81870926356205fc0bf08010eb61e1876b077d0e8e7c886e906fd0e4620584a50d4d0dce2cd84a70b610dbe0cc85fe86cb3ebc403436397da348c7db433980ee095a0edc5430a82305a087c027002a043a0e9c1d303b600aa061c0c310de03ac41443338a822b22197c9af0a8226ca195c8710a7621ca173c3230a820b9617382e486470c8c4c98aa905b22152191c32310020b5c4b6432385aa0b6c41943198632225429d889a8633150429c8892862b21a412ec54110d9065e12e8ba9124a065c4454307885618ac10642ed860a358a15bc62b056d0b9e173896705ae1fea173c2db05aa20b2172caa3109e0b644c642ab99fe178c18282ec815b16442cb80ac8537068c24442938b3a24da147c39909690a2e2d28d568513168410c418983123f82142c023163109e61548d4684df0abc52342678b4a17320adc49302b509965e88be109522f7a12ec25d0332067447c425d8c72214a09cc4c708e20f7c1c28138848712a43514227844e13f2119c1311d3d089e1138ad51616119c119422795762bfc121849f044e2bdc1a68549140e025441c8aed161a1d4453d84a705ba0e1434285f50785090e585825d046720c41198aa705b6090a12ec8dd08c62b8c55d8513160a167c1b08ae3044e2bdc1198aa7161a12a47db86870ca60974220840b15d9098e26c84df0b690986143832484672c2c1198afe848714644b5423384660c2412142338a262c14119859b161908ce58283b915762a4c1138af704662b541a682631062118c57183611b1212a4586423384c208cc0d44263844e2bdc13088dd033208cc2ff8fab15d909864888dc309f909762d18aff0a8e3eac56342438646294a11dc1ed09fd08e62348128844f2c2c27e822707e6125c65285a9046723742d285a30ede0184549815115d9089e22f851315c6119456a84071576128c5828fa90cde0b746898afe8447136427d40558b46103402a86ae82ef03ac0bb404d86ae0d6c0268f76842f1e0407e8f9a842715b4297407f80fe090c717420d85320ada102c5a500cf0a941848067120107ce3b682ce83df18942fe878a83c312ac23941cf8ec60cd20e6cf9b066a03f423041cb928e146453041c188c6211a0ddc305206506e60a98534836f34245e7834b17fd06d60c18187200616a2099c1330631069e2cf866d0cbe160a0d1c16302d2063424141a19c020eb46ff419398d63aca0abc157032626ba0cfc0510c460d6a03fc07f04863a8c1258eac81e303c41b641958026009408441939662055c1a489a082f3040407a838c82cb014435e41598496091477e41578f2a2cc20a7c04d0d7905360698474825f0a7453284e6825b033c0b2412381e20dc2090c4a70df5046e0148234822f009400881e4822b01147eb40e78462097206ecc730a4a31ba06dcd0b15d503661aa875c81ab1e9419a40d1853a3eea065c29d066a3e6c18f82cb009e2cea064c0c901ce03a446f40c99226039456b40c3818224340728acc8183039c07488d6817b30242a38c7081331294631408398d233b463f407580ea3a7c09b8dc880eb04fc09a8dba80df165c166406b86c21402033c2cb059a0c7c05a8a770f59019610a831e80c708f42b6405f846214d2024c02b09d608cc023c39d0a6900d60ef8105057d00ce15d82c101a201240be809909360422005c44d1f8100162b3856d07aa14d2001c397068d000603280010006387404180c0800700d470c80031c22000405180a100ca36340058cbf000a387c0198e1b0f46385c0d6820d00bd00ce0028e1f006a386403380031c2201946c68e15026600040058047036a01ac7099001005a00cc70b820d049e0782002c001017e389c01a8e1900ce000c70880651b1a38540998273000a) (ReplayFast.packedGroup 6 0x11546ba85390a761f2222ac0ab08aa12dc25083a90d16185c35188a90a72020c72e8e5f0a463952351c20b0c811a2e16e853b084a343a320c5390c81197632e868b0ca20ddc3a14149857a0b140a446a183b2146a34bc20109bf137c1be837b1e3d137e26f8f268d1b37cc1bb8df48d17371c6f1467d8582010c3d8465d9bda38142918dfe8cb7014402982c08caf051c16046519c1e38242918df083b307640d843538bda175c1bb85e6820b1a8466a81050581036621a835301b1026680281150581020e04c80828c970cd414e830d1faa0f0a324cf9b1a5e186a321c0bf0649020e6298c8d0956020a04ccced0132020a320c53b13cd18fe15d82bd009e3dca31ecbd9179a2fdc3328be48c7334f40d846339916317c6208665193918ae23183e70a821f0461a8c570d82239463782dd094a195a065c29d01aa0cd406581e5061a08441e142e9925e0544638422b84560ba2313c07b00ee028414a825a84bf15045dd4031808200c412f46258a822e2a236cd1b08d9036606c82bc8c4727942a089ec89eb0c0c27a8c4e87972cbc63381c513e903261e580c910e918761f38c0a8697242c1a5437586ea1a3433e8ba481b3165c06c44b1891a12c230ac2830c290bc61f98f70851f1244147428b8b4e0a2a056c2f10159186e14e8e468c2b086c3d34613842a36f211bc23719a10dd647a87e1033a248a1a5ccfb11b108866b7827b044107666b88d6f03b209ec0568258811f023c6c8422183b2096467c8d7103b208841ba80ad18e90a8e1a6834b10c9036615083bf01b20a8a236c46d16fd183e20586aa8097012c306c25513a5182629c8c8e8c07189c2c544e5853e13947d941dd9afe361c6cb8ec083170bcc0c58111057907562fe81dd03aa17e22fec2bb0582040415141339daa37440998ea68bf30a8c00e82bc8bef0aec15e85f1822e391227ec2a109f917a615183bf0579178e3a88aee8537123414d45dd853201ca2eac5910431174e1a48c148ba3279429f894c830f34bc084404b8096013c0c344d58b2a07ca052c0a5052112c625884d487ef0c3408f43f187ee0fc405940818fc221a404088148b9b0c1444e45cb880e12a4686866501c2044c0a445c9862e13222e0c0290b7f00540f245b58022026a037c06f0ed9162e1ec8c64837b06f429945898a7625422c1c94912c515f60528c268acf09bc4b744f98b4610342cc4411882213e221bc7050d85047e08f82d0858f165c163845a850b005414243c3859e0a7409480cd05790efe082856685f70a9421b82fa829f0efc0a783c28ad30a94184861b1201159e07b802a8ac712ac20582cb059e0c040898d0c823b0aa408e436382a2129c1b1427984f2354a2aec3050952227215bc40701d60adc2124559853a3e6c272c4b50575105620a84e48aab15244a045538b46239a29bc265094e12ac5e9452f8b423d6a17cc56501650b4e152814105f20bec6c58b3d0b120b4a296c2d9108514ae16d82d5104114a616b87ee8a4f0b6c410452585aa2ada287c28d1f4d14362a4880a850f0a1c05943b181fe3e6a0e1c1c3038a2ada1d5c05b0a6d064e0c98137001b003438783ab0762366a280c50112b5095e14a82568a0307244a044fd832a0afa1f6c0b70139002600483ec825b002409644558012115220dc0090835085e004821683a700240e9414d801205321c6c0090719139600484e482f300240bc412f801204ba27dc00914bd13e600487b489eb002435f44eb80123582151c00905450fbe00483ee89cf0024499428580120a1226ec0090ba912fe00487b2897700247ce44b580121a5a059c009016500ae004802a88230024208447d8a8e21621a7c34f10b110de3d682cc87fb14ec3c34369995e027405b858086bb052c2434359873a121a01cc039090d0d562a38b6681e30a7407842f5881203a415b8b2685bf15244fb41b9802a0b7a0d0c4e31ad5057e0af81618a82152451f415f96962fba0a9c54116e5035e0128c7a80930d4c1aa8048811300243cd81610d360e7417a81b90a661ecc1fb80890e8902be1188b3500bd013602684028147028c17a879a81470e74023853309c61aea045c69b02be164c034c491073a011c6ad8486809300241ac879b02c2012202ec59900b700240a940599f5e3eda02bc08b06d1007600481011a7d006e06681288033035c094400d83423662004c71500b2117c02c89f300320034234801b08ca0024268810d120a137410c86ca80370164234801b00b6015c00c800d08ca04343bd86d50dca007402e86cf099e36bc15a8dd680bb0164234801b08fa017402d80570442145c13d8cdf0dd61b4c0e48f12803b016423489f30dee12ac47386e68013016423480088037007438a84b500b2117c051801b0ef9016638a8069086e0d7200ec4bb015e10e4232801d00d20ff402c868a897710e425f85dd015e27cc41e40af8e2a10e425f835d0012006c051c9f30431006e482800d097e006408689f3015e028c36584dd003612ec06f40098db61d3c16c80090e31137e1bc8f22897f11a4034801d08c61c9c25f84a90f96151c3608796897f118c23480690e4e1ea42a386c10f19122609b8ea080b31dec21a848900ba015c66e805906ee0df43df43fd93e606a41fe405980ba016402b87371a4212fc75b4437894610da26ec05d00ae334c74a8e9106f2))) (q (q (ReplayFast.packedGroup 6 0x141453b82e10326187c3c942e18dda14ec379400d815601f403b807b059e1a5c228800d05c21d042b5878f0f26131432843898e5a14ec39a4377853a00cc0c3831d0bf60a0c518851a863b035414e80331f360cd418e821d843a11842c9833d94ee0b3a18ecfdd06690b061c7802e8573179428d42a180fa01dc36e81930ef10a0e2fe81d703be17e213acbc1179109862e98c36830f00cc0c38591057a0aec231845d032a18fc16682cf042207dc284868b0b75061e019846308ba0cd47cd80d5053a061a12cc76702e102fe05380be849f19043114187830e18fc16782110a0a3f520fec1fd040e080477c422186be08040ee41fd9baa07ec6f241b5912a0d3443a40a7814e0a42021c04306bd0616281824682e316842718148809736041af83791b0a000402581711cd5052669a8415005504166748e9106f23a52081c37d06f63cf207dcccf1b59036671f8e411d1d012e73983791ce900ce019804b168a0b02019c04b006603ec080900504c23352025c0330292012c08280d908d60884192810304aa02dc10d8290820700cc025849f036a0c8206cc18501b2040a025c03303fa093c19284990582012c19d424f806604040fe8321064a1264110860d036908862ea82ba83fb00cc08281558eae11aa05cc11907f6009c1cc80b90c75052601981050a2618143258320820b03ec0a440cb90c621641f2885c808705cc0fe81dc8067010c2338033020a098404c408596560ae2029c24f111a0f8c43340338066010c7cd84330d6900ce0218053092a00cc1d282ba8067010c7cd84350442014c019808505e20e1a042ccdb0649014e02982bb0b22010c0d48033070d0156103820109120212029c2210a32088428980330b820dc4110803304b2010c02a8053096e09942f980ca80a7014c1a980cb8196004c7bf842f02a9032e23380ca84b315fc1924221806606c20ffc0a1052105a60c581ff0d2e37d46a483771be5014e029843502a900ce0218169006502b634b852280670aec1508f831ada00cc12c80ad063900ce15d859108ce0a0401985a882d317940b4804308ce088428d4169808611940b4804303ae077c03e85e906620c941418cdb1f360a040eb807d077e09d41fd8385086616a46c586210bae17b41b3837704ca17ca13ac49b16b5093e1f083e710d905a6192804302d210d421885be82d3336c02184670442093c0eb8d8b0506119c7cd827505fe03dc219842f016a191428481690b520d041c4855f08b2182c1df817108e9010e021833485730ffc1e784fb01560eaa021cfdd0086026432b8043867a0f5c27e82b90086179419282bb1f0615ec11a83c287af0cf415c80430bca0c942bd85f11f660af458e83c38b2a14c219ec04305720cf415d8f830b2a0a8419285e50af608d4298433d864a05242f2857b009e03cc0d782c4864f150443142b985720cd2185c1fb1bcd0016002853085730ae40218d9f123d0b8670187591c0d0b16298853300fa016a15cc2b90086168428d84e30c910ae61928b1d008616840a4851b0572138c2cc82e109c61d9c25a833d0a69010e021833480a301441ad406188fa217a021cf9b0086181403082b90bca17da0a4c14906410186021851900c1087602786ae80c3018419a421787820e1a030c2e10bca010e10b80610086087433e42178cae0182021c06100862d14030418b89be0f5a030c639066a01840c5851a83b3224c2a3886a83170f0c14e8275059a142434582c480c3018416080e103b2062c2348321060218f20c5c3210602076423480e10c6615043158c8280c3062c32d81d90a360d5c1ad8029004e079410b86c102d20a741ad833108d21af40308e0d0d2617142f9418b83b211dc0c581b085c33e6c14e87a7055f050c167421783be16947d9873f053e03cc19084e5071a1664192830b083218d43d0418b8a3611a40ef81d704820abc0ec831302563e6c14e82e102860c84317862d059e3414192818b0c8e1a3c30885090a1633e466d821708aa018210bcf9b01e6076410b832707821f02193c3fb0c860ea47c08327071e19746f7826d1c1519764548e5706f2396200ac027002a04221e1c29d0c7d09d614e82cb061a0a741e140438582010c3d7807083b3076413a80990caf2d1432b45378412081c1008ef28077374c6ec8d931b9637546e884f70075021610382011da6392477c8ef51d8e05c404245239ba637541bb8dd087af148c6f2427584ea0cd2132c53704ca0f5c5f4427584ea0c9230fc53b0f2116fe15e83a58b2216a2162c5050b76192213ac1d90d4209d41628509053a187a162c3210d1616fc1d2865d057a0b143de853910c5197615c861f8c7e0b3a2dfc2910bee029c2ca82a10b7e34421d2c46b074a0af42c882c51eb61ef429c886d0a23151c44a43a5849e077c3458109004e0d6c1d2861f0a0601b469743a588d614442c685a909a63d6c24683a50cba1a5c320468b8a0a3e6c30d87a71a5e093c305861784da16da13ac321064a052407e80f30d42076413a80a1014e0a041c6846103ca00a452c8d108a47377c1bb8de084eb1a840a48143057209d428482ce84eb0c940ec829103be075c696831302921a840a182b901c2336c09581bf055e3414167830d05c2062c282862f0c5a1a3c3088275071211563a5852084eb07b4120827508d216a410b8599080a) (ReplayFast.packedGroup 6 0x2af45ed840706d1056e26c82eb15ca317c15a84f10d2a19a454885eb08561014626891901c20e7434d815b079a313a15ac2eb18be166c26c82b1056a31840b58c4c85d7166c1b084a91b110ad62cd84d90a220ad4158866f085631842c38661080a313462f8d1716823fd4175879a86ff1364587837f18c5160662e8bb70b02198416e8f570d0a153c64d435989220d622a7c4a90b9240ca0e5c4630a8206140fc8549015e0f1c0e5847989b20dfe203859f06d33e44198c6670cd219fc2c440518a06119c28b842f0a822e2c6188463188a2f3c1b48c2505ee12a4326868306fe3edc1ef89130606313c198805085ef30f4622859b0cbe3d5c1b48c25044606ec819854f05ee11e459c458989e20ac432c450388ce140c2c443e187c219ea2c4c0cb0a82151c5e3846717fe061419984950a2e3064288866f0b0e118c6024587880e12a47d4458198ba3e4461e437b9e1a3c3c1bd8522872b123c2c0404785320e52004c69b0dbe011c3cd857d031a00222c0c40d01bd15ae0e48cba8aa30e5c0de45358a761ffa066c2cf019a354a0e6c1850399144634882dd084610ac2c386f4825f168c097450f934e0d344e045038a8206da27ec29d003e02a42398df681a70a7430d863f01a60b3c16685090a1614146c785a50b76350c14a44fb8b42113c1a344f583ce37ea15dc29d057618fc210cfd5059d065e2af853b032d0c2607a84f485f70c2417d41e78042003c0f3438398f20e0a12fc53b04bd0ede16e85c30d2213c41db82b308421aaa19cc07b067107c601282a703e2354a049c4d90a823062028c35b00a2024a067c095093e2424067818280070be400140cf819e35a207cc0f90125130e26283b4898313042618fc68963152449f44038a8215243b0805f14110e5626c839080931034024840282d712440b5805e815f15042a48a08809b0e74026408987e612c45ae84970a1e16041d683950975017e1ce805f015e164c04444f98a76089a276c53d112513ae2a08b7c88f30c046bc40cb8a82032a1a7c33308f10a8e151834e89cb15242a389f888f32c042a18ac485a707ec0ab41a585320ada0d1c1a5034502660c28098825b165c09640a38b4a0b4a045c5a108f1022604480a30115090e2ce824289bf008403b8d6c8667151c19944958a8e150460f4231893a1ad2002c2310bbe1f8c17c80048913071c5044315892a1222061ce2d062a2032060c42b0ea2030406187de89ab164c2c684d48967103424784b309f1130e2da8cac8983126465144bf83221c8225ac5e315ad12ce66580de87b70e7436f849100be084c1ed80b10071126e1fa842886d330f46128361179d027604e8cb106d112562a38549128512264a6854b135d059e0b38a6e80bb168402e448580ee05fa0e7c185039d11f6539853b14e111ee2a4858888370b3c0a18f9a825f106c097425780f601dc050825688ef008401184ec88eb33dc496445989c636e220ac0f301fa00aa1ffc0cb0a86302a1f7c5430a822de21c4c5450a82253218dc4091a3d07560ea831a865f15044e0431b93ce150c4d7429f806a0aec0eb85e883ab151c197418587fe0fbc18d849f0b7207540c285a5053e0e220c2c31b07fe14642fd8185036102e61cd80b886370fbc2318335082a11741f7410382060c6c1be442f8a8210662a48a5487df0fbc14e85851f360cd407a845887df3e6c21783ef083110be7cd8475085e11aa23ac29d01ee03fc1f78d52885f1194234842e82073524081868c882f1f84448841710f511661088d5287c70f8c30e44558a320352217c4150669106614e82ae882b0a7431f902e87ff14642fd80d487fb164c2748c4687f336146c18000819732142a38c0e80a7014c06543ef84220cd21d3c097016e0e9a1ebc04b0d990d261a4834d120d047e1fa84c1097e047a1e3c5410a922a0a0c2c49f0b7206121e2c3c50a82152450f43c5943215145ab40b9990a15145384033806602e21e1c3c30a8a15245d843c39466150451643ab8a8e152452143a799620fe21d2c5470a9228921bec7410dfe0df42614337847a0e741094015886a005218ec337043a00a418e434f90b60d3c42f4015802a01421cdc5490a8229d20d1c749034500ce019854110290e662a0854911950e3e34f83c4871335c466384e918390bde1c482f7187506160ea811b89d2046c0c24389988a1544621437786ee151c2a48a4083b7076c64c4377949e152c5fd431d89d2350218ac549117d0b862a0889e84ab0c542a18510826f365409b807e84930f1c1c3421d84920cdc0de421b8a1214c20c9c5450a82205450c8a4f14ce29c41b788c4830f08d40024185873614d206fcbc50909035606a85450a86150452240d588f6151c2a48a48817300cc40d406d800a06c2019c5450a922252006c00d168a0cd2006c033030e0cd406a800d0e0612641928321061a1bc405b860d01660fbc2598ca4801b0cd4006832500da15ec30a860b04e216aa036c3350066061c006832501aa086c2d3851b00da09040eb825509d611641b5828b0bce169c2c685a50872175c6b38087017217b2036c5a30b42029c2e08461074e01b2006c00d0bca00347cd8033053a035419a85190439003601981870eae161414e80d5063a17ec35e837700fa02840558d2901be146c3b38389001a0ff43c1400d853a061403e8077001a)) (q (ReplayFast.packedGroup 6 0x12ec1cb839f0359039e186812705a102de78282091ba1024e10182071b4d021602985130b42019c18e804903c611ac192857b0afe1da4309814f19a214c435a8d8b035213542188433096e0fb4116808503fa010c3b88231012213141f44091899e375a042c4b703c602140488173012622c445c84a7115d024625b83b50ee20774025819904e20994778408583c621e404387d71db23a140b78ecc80ff024407340538b42019c02481e3062601fc0b68d2707f601942718085048a11740d083250ed20c840e98291016e0ecc086802d027604cc0fe8231031a014a099c35702ae04ca09dc35703c60ed409d848302ae06dc0fe81c716f50686032850b0b42019c28481a080c30d5c151837b00c109162d0807f028211aa118ced3040236fa0c6c135027e36ca073c5370916372a048c20303f6081c6ee40878ad6063203fc5a100ca138c073808700ca1684271808500fe039c22e810b00ce012405281630ed202fc053823501223684283832103a6330422d87cf0f3608c203fc06509c61684073807f010f0a9c0fa833c80ff039c22e810b0872168403284e3010a019c02481e3063e0c3411a8163012236842b2850703a6330422d87cf0f360fec1ab82310caa08cc04388bb00fe09140988052810f000473d8e811d0639fc1e4808684670d5c3b883f905a60772118c35703c61ef402982a302763c3a0e9c44d03a106363f381c71009057645d8da31b2904ee0f180530ad607f43f340e788d6367406a409189c6086a042c0250022009c69d841108d50196024851a80a3003c011835b003e043405080a90156117c655805105121b5a02bc211042a0ce2028c0a1001e335400f807b1746021403282a08093012428c87d100921464055851700fa01ec2b68532800b0a943528051000a09f402b405189d2057402d81d30122039a024c519009234f40288129836214bc22a40518a32014469e804880a306c428c804900a2349c69e8454824b014c78741058f361a6c116818d19960b32028c0491a7a014207dc2a902490146028845509221ad2032c10501f501460328051009234f419f803307360e640cc85410a9200cc1cc83c5083217fc5364069873a124434d84870b26165c3d68069059904461fd825c817b02f409d8232817b399409a8e76803300647cc812880cb019402485190c71019602480510b42019c6ce806481273a1409e8dd680cb08c42d080510092117428c851700ca0c340888093030a146412f84b70a82151c60c80cb092a0ccc05e8bc7081a301212fc5410105044624784b3072a04440b1801107f909760298f3b04d23cc20c3c13f027636ba06fc3fb1dde39dc6e4813d00a502c624780df09650196032845d0a32145c0da82d102d60c342ec80b10ada06f41d0802909d2061a0dacd2b173d037e2c9843d0f5a037a0a7c5930b2e09e2024c14f0a3201240c2825f05ae2c2a0b5c7ad097e0e520a7c51900a20c64024c5190092117c0c2816b0a2e117412e8541029d05d61f38382829f0c9c0a78abd05ae2dca0a7c17509b20f342cd834d0a8e053c5548ac9033a06d45778365096906d620984030d362a5425185cc829f168416b851102a62df43428ba108260e7419b84910d36165425185f5029d05ae28c804908be01440c2851708ba0da42a0888f09b2218c44f883310aa06d42cd8511006609543618153110a104c0b5869b05da21020a9c4090561012628c8051030a01240a9851705fa0d442a084d9079a166c1bf8ae5080e2af41b0834d0b36136420f85a10a8e2b2424b8c611b120e8c14b84ab07be2bbc1ce814e86ff0b5c0748b73172e0d342038331084d0d461bf82fd86d2150426c841f10c606d444f883310fa166c203854710da125c6308299194e21020a9c0490a32145c0a942b198c21d4415886670cfe13c20a9c051030a054c1bf8541079a0bf4193caf905ae2eaa17ec2fd05ae2dcc1708b9685fb2af457282e1869a0baa0bacbb705ae2c1a0a9c36905c2150420f8863036a2234175887c8093146402881850092119417e40498a2e14642d0818506a2012419383b902ea0b5c0a943b9864e061428c83b9078e15045d543b9830a014428c83b9064e136425b842f0a82020c23c8ba1172e1034554447985ae06745778ae50f1610de6618ce4885f15041e6cb0f05ae2ef2193c18500a214641dc84b710f20c9c58d84d90a3201440c282e1079a1504419887d081b0d841c882970562048c2b182111e250f362a08884878f0b5c68343b986d20dfe1bf8541176d0dfe16b8541160d0da62a0889886a301440c282fd911e09761a882d70c4901260288519030a01242a384eb04ba0b5c1994049881a002434d879b0b2a15f43d68f6f059a01247c942f78a2a37f2106c48d095e0bf41dc405188d21464028416181d60832028c46300a234f423381850a2e10bc1cd8541078e05841a6837f05d636d2177c4370525014628c8050856b3e4433082dd1eae1a142a7415b854a176a028c4630a82145c028818502b60d345f98bdb17ce2dcc55e8bf909b2167c27783b703971a14361854e82b7140c0ad851700a20d0c2338b8b1862309417b8c450d0612a47db84c705de244a0adc46700a2150420c834d02c10146231854100a2145c0c2815b18a6322423c8af882b7061423380510a06145c0e5858109b214ec1bf859b02b6) (ReplayFast.packedGroup 6 0xb640e3854110ea218c420834d060e0c640648d2704a900d613680350a8225b2051c54113e100d609f85411382143c4bf80e90a7610ac4f681d50cd6349c3608601116e27640cc815102ed002600e804900120a747cd829f005200d414e845d0a26058201ac0090eae003400e8099053a00d414f840f1f3603dc02e80490a36065c1424047831a0b6c4174009803a0124114845d0a2600242d282a50146329c187842d03e61eb435280188013011c02485e5038a0924289845d001206546c5816a832b209c16d8a9c82d716740b582db031a065454f84d906c233941c88673052e1a0411d856282d7207c410882f103a20a40dd866319c9002602481c504920b6416a88431092214441b8547095214ec26c8299108a214c3538391080a212c004816b09a9011e02485e5038a0924289845d04f2011c05188b51b160c04719827c808f012422e85130bca071413c8249008e1fa44ac896112ae06742ae40478092117428982790546362c02342a38fea0b5c4c3404785460b5c4c7898112e2011c4c442a38fda1ff43f587f70396136414c860e85432d8444e859b0b3a2b8213ecd33113909e62cd859d139507160e2827590ae20d416d8aaa838b07144ca425f8fde260416b895a8453012412f822884df223416c8af884bf092c16c8b0b1b3a0cca125c2551b3a0c62122c20f012a1bc2114c1d51b3a093a0e2c881100506463fe82d712d1063642882d91549014e5a38a04803b0074029829d039a106a029c053038a0074057851308c601240c6819114560b5468a41918322288c16a82de832308a416a85490322282a114c549144e28bc51a82e11451063613a8555031a0d342a4824512a906362a48944815f0124057818c83932af416a8b72815f0f0c16a80ae838b119c00e41b3836612244a941b3838a07244b641af8b0625240e289fe82cf0a740438167057e045c061cfd51aa5021e14e83351f36040407a84611aa50076043805304be09bc00e8a2b05b61524409401d80a6021c125825f04de144c0248279003a0b6c286853b0a92030c407881710320d3426c85a109e23d7c34a87d90cd21a247db8a910ea2128c202869b102100762358513053a17dc14e83351f36170408a8101003a06bc23081b305960b3c2298a770b4a16847e185b70b56179c01b84f7045109e6043825f04de09e416d80c30a7615246ce881884f3014c48e8d9d074909d62a4894a84df144c024826f0a76152418a8941128a1f9c4a78951069a13642d084f11ebe1a5445086690efd09be024853b0a920c546ce895084db15044f0426b80920632132c5411325097e0298049031a0f0c16d80328497014c125854904bb097416d82d5100909763e389f4849701242588549199224ea124c24904960b6c16a882a84972a8416c884c84931fe44b282d71315082610482db05aa1f6a104c7dd05b2233a101c52b032b14b454b4087837e0cd402980490796021c16b82db1b61059e0ca816183ee03320a7c38f07f5014e024805308c6119c00681e302c2053c41c81670a920eac693847c82cf12dc2a485470406059c69c8f5f06ae28dc1a68f10831f06c469380d4829f014c0b0800d08ce118c02483b5031e144c1ea854909de080c0a782450a01053e0e3814f1a4e1392101c8091a4e0dda0d0c59b0b3a308a0b0c04900a6068419f800d08ce118c10181610a92280452d88c3149a069450b41618a260cfc024800d03c6119c2318549041205844668a0b14c628840d28a56841328ec45e89f71472069450741618a9200342318209069a05844fe82eb140905861a685110cde058450985dd1181058633a85870c52231c0b08a1a848b253c175894684131524006846708c620245258a5106ee27ec50885a1063a12a41b084d905323c4c3538e0d0afa1014248839d075a33442bc8532840700340d6c5410a9202bc1cc83c514aa069453041a1801a119c23183b5031e144c0d085010ace15242778947129e0bac4a2418f831e06320d0c3b507a207140e38191940a27dc4fd82e113f9063e0e380ae831b15042a4895280a70034029416f83c611ac25b81410abe17b42bb84c30be505b61da83d1038a080c10381c713fe129c6fc413d827a04c46d9415d844e07244a8413f8a822002029c053009211ec0ac80530a76152440c406f80de0b42005c57708a2002c04881fd098a08c2005c00b03ed00564be857b0a261da40f5804903c6117400a814f0aee05b416c815d0aee00640b58191065204fc76c416d8ed215dc22e8ce1096e21e4781826d1e29053e0e388e8802b1da402481e3002a15dc29a814f02bb1e143de414f80921da40f180150aee1174289818f003104fe09f8dd6802b11742bf85130ed225f40f58087029e1ef42198b49002a09220a7c087076a1dc40cc855f003205ac18681910b06053c771826b1dc104961ab82a30249056616c84f8829f0ed419484a704dd04ee024810b03c601fc3dd87bd0a92150440d413381621414259408586ae055c78281591c95019e085815d00020f241258e8880c339f41048da480a701240f185a100ce014c289831d010a349c107814106ae0c942bd857f0ed2184c25d81bd07a604cc0fe813b04620244030813f098a148c13a8dd0827707140fd81c7031627da099c0490629021602985130b42019c042845d064a15ec30981bd01ce)))) (q (q (ReplayFast.packedGroup 6 0x50c0a3847100be0c04097803500b215046228c4d084a0b74342893901063eda02cc00d0a822ef201ac463001a0ec42c28e0d006a150467685f314ca10140518065084a016448c40a39226232461240358a8200d45c540738286017a032c665062e238a02fc29d084101762cd813e8073002400e804900ba019428984630072179402f807301462ad416a8b6c81470d340518add15ea344c1b0859f08ad028e1a682d5174e2e441f589211a2501ce4ee89c712ca267c26c859f080e344c1a6833080bf05344dc403980ca0024231801d0a2601cc05180cb0072077c203805f157e2a5c55c8bd7039613642a386ab0a762ab414b82270b423d7c468819b11c20c0418285db1515017e23181df038e0b545ba805f0b4a0a940ec843f0f3214ec18085db16e1017e588853b0a8e0a645b88b67056e168409140398196028c03980650012118c00e8513020a056c5738a9d00721694152805f11aa20e47af8af115b63034561405f833614ec2a382271586017c2ed8301054100e6570859b151e0c1429d8547044e2b0c2d08f5f11aa066c44e82a109460e74248869b090e3d6401c415b869a344c333866105ba19b40ad8b0906c2167c1c0415b8b0e072c5524105869a118c28982d5020a2e545cc84d90b360fac0a98695171e19a42f58839087d048e7af843e820b0d3428886c305aa344c333867f07d62ee40c882ee8197028c0398065001201740d284630196144c0e081a1095204145698a9b0a8e2b040918ca704a212444698acd086e3eda091ca9b151a0c1429d889d044e066c2d08f5f11a5041623180cb038212a40d285130092071c16a8b8706c2151c5bb81050b4a0a946538123092238345c08f131faa158a082c4d9162614ec14c8b890d4e1684202846d1ebe04147c9869a814701942f2801c80e7019400484630a26017400e80490bca01cc051895b1352266c4c089a317ae04fe0e584d9076e13bc28840a3803a002402e80650a26118c2f2807300920d34051896112de0bac4b440a3869a144434c80a313a227ac1b0859f09b2088c13884fe81470d34288866f04f2028c0e589cb09b2054c4e2834d0a22072c342853b0a8e27344d685a11ebe22b41ce805f092203ac7db89770556128c1ae40a3931e161c4c34073809226144da89bd0a8e167c4d58049138612a429d89bf0b423d7c455819b113a0c040ad844a80cb0024231805d009201cc032826d0a8205c2032c0a300ca15040f981c9037e04fa0f9cb9705aa2b920efcab105aa2daa0eccf5f06a90196051854100c9070656c82d51719069655782d516d1032e56582d516fd028e02480cb014615042878993056a273a065c049065d01ce02e8049067e01cc13681510a82314c57c8b4f0a76071c14c8c8b056e16840658f5f124d05462a08c3080e70cfc0d281510a8201cc5878c6316ca071c29d8299193a125415b8d27127101ce0398ae5157a06fe1a6867505de1b240c84073838e06fc5ed8b41069a0a6429d807318be24642a38d27180906fe29d8547037e2f1c5fa8b291a4e0a6415b8902837f19d4364883a82a30cfc2a08c25188a2ce429d854718822ffc3608d271856244c0a88a870e650696024854112da27c44e0850f139e144417786c3032309cc819417197560b5457c414d959e0b545c1413f961e0b545de406595ae0b545c5405d88ce002201acb970cca2ef2004c13f0092007400480351f360cd40eb800d03be06fc070829d08d605340328513057603d402e8171034a0b6c0c8853b069a09fc5da41a5813206940c8c53b0321069629d834d03b23d7c04a828b0bad05c619582db19f9019600e8035001204fc2358065066a075c0ef829d02e200340cec5410a76226c16d8bba83232dc416d8860827f012400e8009006a04fc19a81d703be3e6c14e853b13be11ac0a6825900ba03d415d413f809200d400e8f9b066a075c00681df053a0024235814d027e144c15d883901ea01740c88535034a151c0ce853b13dd06760ce80e10a76275c4d884cb07be0c220d2c53b132106464c287f3138626f44db89bf033a166c2ad8120827f007401a8049001211ac00682651f360cd40ef81d7029a026428d80d302f204fc6a5819d0abd06360c8898e82ef21f442081a50fc900d60048049006a11ac0c6824903e607040bb818d006a144c00e800908d6012412481f30382011c0b5834d04520b6c2a38a990a76089c2d086c104763d7c54f8a8901820a942ed866106023d5c1b981c4847716843608f5f153e0dbc4674229831a00d4004846b009209240f981c102d6071440f834d0452329c6d4825109220d2c0608365105108a640f881d0a76151c11388230b421b047af882906c61f6a0e0c51305b20b5442181c110a20d341f586950cd210ac3a88d1d1072212a0f9c513009207cc4ad8969038a257c3f489590a8e25740ce834d0452329c4af8251092203041b289628453166c4ac89570a8e0c144ae889d0d82221a0f9c513009208a40cb81f3038908a6294898083e70d342a381f305ae263c4c184d90b361b040a9898883e71ff43f884d90b361b040a987f6832f261416b87f2831b00742f28035809200d417341778a4e2a5a0b5ca9b05b6209201ac0090092081401a816b0a8209ba0b5c049040a00d40b582050a822b5c4198a950a76089c19986c11a4e2bbc1b788de82d7) (q (ReplayFast.packedGroup 6 0x87c11a818f00d9006e0c4801b030101b6190830d08d608140588321061a11ac1028009096e00d4049843d00d9024e2f980190036367406f8187022102460e18a3c8097268402588b280f30244267830a80df01bc0fb4075846605cc4878907126223fc48b834907c101be06b876c80d327a44b388b313b627243cc89ba80c3024c030405f95e6276c16c888880bb27a425389d4809b225c026887080a3014411082d911b5014e4f2853d135d014620b885e809b08bc44140498c060ca449880eb1871011e0c38e76806b180c1948879126203944988b59190e31cc44b8c5b033207ba00bc0a50ea900561a18ca0801301240048021001e005400b829d009a144c0fb82cf028635cc15f40178012028400780210092079c01a8017008e144c03881f700fe37ec6af40178012005423180490e46002401a80490e2e00542348729002e1c7c38880470a261cc402e873c808f00d4024800903ce095c0574035802e012400481e7014201f403b8023003e003c03d802100e20d6c01a804716a2144c0fb807f0af615fc1628216808f002402484f5001201240ff8324806b152427a870c802f119c00ac0090092005401a801f001e008419a81e51f360424006829d00fa01dc03d85b90c4e169c12d8513002e15ec59985331a9a0b3c23b81d2806b117400bc00d09f9005600480a10092003c08380ab015201dc011801f00f2011c00a845f047211941b6835b021a005c01a8203069a014428984d51b9a05640bf83d680a3079c050800f020e095c14a825d16c602da01ac009008e0054232801708be02a400f823900fa008402482050e0600d45a8851300a607dc660829a806b002400a846508be02ac011836d00a21f4200ac047009200240f380a1001e041c03b801f00f200540868035090a08240b9820706bd00d6004800f002a011c02481e70142041c03e8077004601ec010835b006a2d4428981f700fe15ec2bf8533042d00d601a8015008e00240508049001e041c02f8b3f092613d40ff813a80bf0024024851b040a079c02f876709bd017e004807d002a003c011803506b601dc05080ab08020f04024851b003e043402381e7020e02a40ff826700fe141428584bd02da0b1c092806114ee04f201ac01508d5005e37182d90ea5005622e804900121bf400a8035008e02840078107015602a403e802100f232ac25c801700be144c0fb84d500de330464f831080bf079c050807d00ee01ec12b8323052a09745b18b5f04ee1c742378f0a802b011c024800903ce02840078107015602a400f802108ba32ac0268b510a2607dc26a8d5300fe37342c881410029013600480491bfa146a023c009014201240078107015601dc0118079008e117c38184650df2042c38d836d06b6012a023c00900921c4436882d70e2e08143898729008e1c7c074871b069a1444183864f0d0a2d8c0ba870d16a21ce2023c7290da202840078107015602a437e8de908ba1c943918cab094a01d200ec28f00d2134402640098012154c004846508be11a4024805f0a26020c00e80a300a6011c2f28202808f04141a684230cce198433f866d0bca00d413a80c1032a339402340c185b20b541f5885080a711a422f804908ca144c041810500a603241a680c11565032621186670cfe152406d83eb14d1014e02982df01830b642864053869a108c33386610cfe19b42a4805309e2136440b82d91409014e1ea81c700a633944fe40a380920024234845f08ca017c2898083003a048c2f28d1905b215244074083853a059c7cd816103ae0cd200ec00908be012402f8513003a0c6c2348083006a097c0c681c5069a136413c842302a619844b0866d19c9020e23482050bca117c289846503c6028c29d808309320c943b486b50b5205742bb40a38a0226743f7895b12e60a6417a4083869a030433386610cfe19b404184d909e215241ea894719ca06ba041c549129d0076232845f08d2012400e89b712be26644da89bd040a102c26c897505321a9c25589c280bf002423480490a36017c041800d1f36028c144819c8107002402f808308ca117c23480490196150419182050192083c1928cad04321da404a8357036e175a064c105019210943308677027e04cc577413f85b2071c0bb413395ca2c3c54a81e111bd0416204840715b60b6443b40cb8012119423485410195020e024846508be11a4082829d010504162348049020a0164173412382d60b6416a8846820b012423482e70092119422f8469040a15040d981ac819721d416c8ad680bf0024024851b00be3e6c0518289049d028e006846508d2034a041c0870bed017e0048469009209ac02f8289010614ec113899105ae1ffa041c46508d208141078325195a08643b4809502ae0d5c2eb405f8012012423482e70012119422f8469009208142a0880112da27044ec88b712fe143c4e789f1189a17fc288859d095604d4680405988d208141078325055a32b201cc20f026500d601a803905b20b544254039953e0b6c41440358fee262416b8962803b065c4af4009803a012400480391f360cd402c80351f360cd402c8559005203f407983b108c6050c238805f060204bc04185411919020e0a8854118a62f9c0418d130b3a171c33040598a2601ca01ac01d0072002419a855900523e6c07e80f301c20ec42c2804908c6) (ReplayFast.packedGroup 6 0x32640488c90806714e462b401d993214e464b40138012001c009801c804f002400ec3bb0a8600ca009c01303e211940008497194e00741448095162a35b200ec0070012004c24b8ca70a2e00ec004804308ca028c2038701084a19847ab8e31077633ac29c84ab005e007418c8b0b05ae2eba009c013004e11ac24e86b50f81009e00480010026006400b8043077600ec25485171c62009c601855701461b0c364840705ba19d42d684250262217a013c0091c6200240218017007612a41dd80010026025402683df0ebe10d41814019893e025413d8fe50b51004e003800906ea0024021803b002e12a41dd84c90d063d5c60185171c61001e69e8001800e117c000800700ea004428980d50a26001c232846900260c9402c820f014e168c269829109ba3294046847f0676067c1e04013800e002423484650e02042c2348497064a1da43ea4001800e01d40008011801211a4172400180ea146c013800708d208140008325041e20e414684c08003001c232846900121c040858011013a0004040820f064a1da428f80190f790046107800708d2081418e84650012042c1ab8011097615ec3b4861307da024c53580508023001c232846900121c0408580a5040a078c0088163047200dc7eb804100260f240fb8235046639ea01bc7bd00c21fea008c1e3004a00440fb82351fae027c03f80670109009e03a851b000e11a41028027064a0c846938f5f0af61da40f58617006d009e003846508d208141f98497004e14bc21481a301120fd41c983ad03720e9a044c089041a15ba013c011004e0d6c17880c7074e025c1ce849a815f26ec56882d910e102964a68a0305b22052051c871170a0b5c56840758a3204a4003406d8d8e136a02ec4a50812167c7d483610cde194c6c486790d0e0d0c09c40498cea1b240dd400b95a20b545c24007800e002c0248009008f26842928b6e80170124003800900f2001c036800b0092011c004808b0a26118c037809b00ea152c02582d5135e1b0402e404b96062b4457e86750096161a02ec9e912ce278c4d789d500ba26ec18d827903960d846728d8900ca19e4329834301d61a1c09c88b281372ecc5d68b85012319d436485610525022e61f8b0080f32bcc6818ba480eb24d4501406d8012001c024806c80df2b7c5c982d5139101b62b883c3071215147a940698b3e0d8420384a5181a33bc6c48c150cde194c1a186790d0e3edc09c892e80ab098c355404d898e20fc67540498016118c0038519008e02e428c815f0a32002428b80491922316464c8bb1087630dc33a8cef00971b2432986870a9d0126004854514fe293c53c844714b9011e233800a805f338c575400b8012001c017800a80872b7c5c982d710f500ee6668b02806721a456282d716f100be004851905c9005e5798ba505ae2222005c3c300660b5c01d4007800e144c0c7800b067e0024003851308ce145c00b846303c6010c0d880d5005e11643608565023e0be419280bf01760122021c9e912ce276c45989c9137603ac478400b8012001c2898517001600cc16c803b94061514580402f89c618dc10d400b8712279a003c00703c63f74003c009000e1464005820f0076118c233833f064a0c84273828d0afe15ec41c8e0d0086011c08e802f0082051c1d9402f805e01242e8404783ee01bc00985e10b4e026c0c1402f8c2600bc02489da8087118c7af8d2701f200dc03880dd0bda157c2f984c507b100ee005820f000e1464004820500be0c94273857f0af61da441c816f08ba00ec1c3802f8c2606f41c283d3008600bc0fe84c500f1010e4f489bb02ae29ec4ea403b9ebe349c24f85770ba207ec2d581f7004a1784614400b800e1464004800b08c6119c19f808b06ae0c84192830d0afe15ec25d83ed0076051c0a28a1d059e0bcc119807502e6248a01dc009060201a4026809300da012c08e81630086050c087805506e200ec023818b0121024e1cf81bc809b3834026408b800e00240058467067e118c28c8321064a0c342bf857b0976154403686c100120c040348e0d14d601347f78147143a05cc0fd81dc809b002418080690092012e0fb82c90026009436c4049805e07f403c84c50b15002e003851900120814190805f0092042c2358701009a0d5c192857f0ed20fb400080810f7a0b2411684530466002c025404d800e0024024870108d6042c28c8321061a017c10283f1064a139c2bd8769047a15442e8804d005e01b40cc88150a7e224a036c8c50a7e24b2026c7690a3e002416182c9016a1db412387bd08920f741c2804c8093001c28c8321061a002402f820508ba012419283ed1b1629ac1c387690af61ad418e8613086610c4028c0510095012622e8321061a06a41f885a3096e0c943b485ed0be613142af404783f6080401d402f846207ec1038dc0805b07ec0c540078a36063c0368047064a08541fb833f023a058c143821f03f20c4c09582e30c62173c317838b0c8e002423384631c1a11540d8815f07521ad408d83970a3a087420e81bd011608dc1e7843d00b600bc1608143005a001c19680930eea36ac0248e0681270df473a8ed7077a1bbc077406d8d821152023c18f040a0c94036821501ce0a1c10f845d0012011c11e8454808f1c0408580330f7a114402380b9032632642538c7080db08140f88325042a))) (q (q (ReplayFast.packedGroup 6 0xdcc44b4007800200140c2800b08ba2cf400385a905760cd40be8b3304b5001e000818519e60042002c0070a260004002800b053a0abc00280070002002c07980fd00261564014812f071a000c19a8045001211a42c280ff005203f4070829d0a1213ec00d85a5193e0bfc34e844f080a04b4129803d0602005c65384a107820f7c00e84250cc20b747ab8685004a24c43958c86804b180c26385b10b3a314200ecc211872090c616401b866a142c2848045001211a407f8585030a050c23883011a860c4414a81190b761a7400b810311fe2fc45ea84ad17c5005e5d98b93170a172c5d2401380020014005829d055e00040e68005800e000414e80131f36033407a8335030a021c0eb804f025e0a0c0bc87570006005c144850b0036163c2d28005003a0d5c1a08c1306ce329200ec1850612089463b401b802e08640094019973a0b6c441401780020554009c001030a000c003800b01a6001c000829d019a07d40048003077e119414283750132157a008c3350001002e7cd8000800f000400381851f3601cc19a4007853a06140418f9b01ee030c19a4003801a000600184690006117c0008006800b164466b823f004a354a000c003000a00040048513006600bc0048465001600441028553003a004c24c828904320c941078769003600d42af8521002e04d42764013895602bc2ce84070e02109430385430cc20e1400b8f57092e16a42d88301007d001e002800100120ae41724003800e00140048031000e000c00280010012118c15c85130066004c2a1801790d226bc16c8ac48027127c12240078032000c0028001001200b4172806f0a26119c04580070026101c03c804701160f9c04a849f002e12a433d84c706861a1418182dd029e10940708e4c805b00640018001005a0024289820f06420c0401a83ff006e21fc62c403783b640cc12186c3006e0b7460a8c3717fa2fba01ac095093e1bc2016c003093a000400c85130d6a00b43e0403393ce2c0416c8894805b12741224019800a002400c807905ca01bc023801708ce001c04d804b05aa02444f14019800a0ae40004015805a02b2001c0050012000c00c82e50a26119c231804700de001c03c80170136012c16a80148033000c2f28000800700140048003003200c623182e4802f27a400b8b02804f129c7d88fac8033000c002801908c61b041a7825505b2075200cc009000a000c0188019004d00c6231805e804f00242b484630e0202bc00e8fad0cc219dc0178b43004e0ba45ab402f93d22c0c16c8896803b00745754027894e3eb433082dd1eae1a1419084c7060215cc2d9401d93aa0b64441401988ba000a00bc2d5176500564c688b301d60192009c1d507de0b541a7400b93922b7c16c887a80070024002800300f2022c02383e700de146c27982e508ce018400384a90b3a090c20386750cf6131c29c83010d9218641a286850d0e1a0c14982dd0ca615d447284430882031408983790bde0b4416681ed052e0a942de84e10356082c4c6804912f5001e00589ba80070014000851b00061b043e0832506420a0418682f901660e7c1a34003800e119c002851b0002002400986b500061282009c05906420c04009801d08ea2c2c3cc803318b1004e6788c3480070c941908281061a000c0594007800a146c00082fb08d600e400482fb08d6001c25b803504961f0428d85a10d6a138c21684330642074405e40078352362c2c784b7006a17cc802811500621d72002c519000a117c0038013000a118c0134013800e0004002845d08c60024009849f012a033c58a8303011e053a009c10b0e0200ec1ba80170a2e0eec71885570b3639e40908063005d001628c800508d2004a002c01500120104021801900820054002887f00120ffc28b800917e20f8c2a1883918222fec60384a51989001600a887f001200541ff85170952002400a80370002006469e8041000a01345f540198082005400480190087321462c8bef182a098461b83e11931006602080150012001c03080090a2e006201bc3e307ca2f0a00cc3ff008621fa00ac01308d2004c0048015190a31645f784670a2e00dc61b401580a200040048517002a314462d8bd518aa0f9c02684a30c0614e462b869b073a12042c98c4f079e084a00ac00100a2006428b8009002a2bcc5f18c8719022e9402a8251169901562ab859d1a4a0c1436186c5049a19c4359826900d5005600080510012004c00c84670a2e02541d4805517e20f9c6498c390a720d8402e8c97074600546394055801216740028b6f156e2fac5e585571806101c03282ef0d86038c07682b300a90016254800900020f9c0268067000a1822033c3e709520134121809b060a2d4a028c009000e0ea4009812b00020904020851700a2321462c8c3717de2c044978c911762101c075859f06c201a42128c710cc219ac2488ff50cda1804653844519fe2d5c3a582990c2208ac2a6405180120004028806197e2321c4988c5b16062ecc61c83e70e9901460288059008600ca02cccf5190501460288c511726308456f891717aa315407583e7099a01340a584a306b2180a028c04315e62f8c4918c2d190203ac203855706c2109433386610d02069c397860309ae0f6a021c04316de2f2c3ce8064808712a41f3804d013630cc495874d15f901062338012806f) (ReplayFast.packedGroup 4 0x3c010800908d2118c23385190f721f0c3c18cb50f560d6c3e4840107ce0d841e083af0f21000e00080090dda00143b98003000e00343ad400785b2145c396400585ae0b6c3ad81850e59000e006800900021bb405580a100fa01dc011801f001e1d6c16c872d0a32000c22f845d08021e7c086835b078203a406c87908007000400780a100121bb416c872d19aa1e0c28c87c90f8602ac05487ab1956167c00181b5087a0c046e687cd0f8a01b42d7400380ee01ec02b8211042a04dc3a3400180020a7400280070016163c2d282bd0006003435480d103ea3e4c20a836b0d61000e000800b066a001414e82bd009e169c00381850012004c001845f0a26117462480d30022075c141836b002e0c2404a81190de1005e1ab83fb06a5004600580070a2616840d8400b800a000414e800714620044005804f002e075c01581490a0a03ea00bc001030a001c002829d00160044027811708c20e3419e4013820e01140f482ca800f0014000829d030a001c2d2833500063f5416782cb024e0c42003c0050002073c0028001053a0614004800b01c2003422f845d200a31240b28c6d000e03ec16782cb024e29dc22983010b520aec7af8335107205ec080805b06221e84029801902d23eb41ef86611eae004c16d8bb3004e2e92009c8911112)) (q (ReplayFast.packedGroup 2 0xec42898295080201c4078800f0ee61af408187828017000405580a9000a001c239829d030a028465482ca800f0034002c003000a000405580a90142008c00780090e5a079c231846706b61e0c038836d000e144c6fe40079952146c03f857f0029001600282f70001001600080ab014201f403b8023003e) (ReplayFast.packedGroup 1 0x403e80a90006169401f80070621000e0018463000611a400580070002000c002829d030a02ac050800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25613 : (runProg 6 (evenMask 217) (s25613,get4 s25613 0) p25613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h23 h28 h46 h54 h64 h80 h87 h91 h94 h100 h114 h124 h127 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u91 Z3048 91) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s25613 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z978 28),Z5201,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2081 u100 100),(R Z5719 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3458,Z6858,Z3458,Z3458⟩⟩,⟨⟨Z267,Z4876,Z267,Z267⟩,⟨Z1222,Z5303,Z1222,Z1222⟩,⟨Z2339,(R Z5838 u114 114),Z2339,Z2339⟩,⟨Z3757,Z7088,Z3757,Z3757⟩⟩,⟨⟨Z483,(R Z4998 u100 100),Z483,Z483⟩,⟨Z1553,(R Z5405 u114 114),Z1553,Z1553⟩,⟨(R Z2638 u52 52),(R Z6236 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z4082,Z7507,Z4082,Z4082⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5115 u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5609,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6656,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4787 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1017 u92 92),(R Z5234 u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2145,(R Z5755 u114 114),Z2145,Z2145⟩,⟨Z3550,Z6893,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z318 71),Z4904,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),Z5345,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2396,Z5960,Z2396,Z2396⟩,⟨Z3806,Z7202,Z3806,Z3806⟩⟩,⟨⟨(R u91 Z529 91),Z5032,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5520 u127 127),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u54 Z2729 54),(R Z6324 u80 80),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z4154,Z7606,Z4154,Z4154⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R (R Z5132 u100 100) u114 114),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1919,Z5629,Z1919,Z1919⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6732,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z5258,Z1076,Z1076⟩,⟨(R Z2210 u44 44),Z5783,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3632,(R Z6932 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R Z386 u80 80),Z4928,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5363,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2453 u127 127),Z6040,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3881,(R Z7294 u80 80),Z3881,Z3881⟩⟩,⟨⟨Z574,(R Z5061 u100 100),Z574,Z574⟩,⟨Z1706,Z5556,Z1706,Z1706⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6416,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨(R Z4206 u100 100),Z7713,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩,⟨⟨Z873,Z5154,Z873,Z873⟩,⟨(R Z1973 u118 118),(R Z5656 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3326,(R Z6780 u80 80),Z3326,Z3326⟩,(R Z4674 u114 114)⟩⟩,⟨⟨⟨Z161,(R Z4845 u100 100),Z161,Z161⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5282,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u108 Z2275 108),(R Z5813 u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3707,(R Z7038 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z440,Z4968,Z440,Z440⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u60 60),Z5385,(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R u28 (R Z1417 u27 27) 28) u60 60)⟩,⟨Z2530,Z6128,Z2530,Z2530⟩,⟨Z4010,(R Z7431 u80 80),Z4010,Z4010⟩⟩,⟨⟨Z644,Z5079,Z644,Z644⟩,⟨Z1773,Z5581,Z1773,Z1773⟩,⟨(R u23 Z2843 23),Z6512,(R u23 Z2843 23),(R u23 Z2843 23)⟩,Z4304⟩,⟨⟨Z911,Z5175,Z911,Z911⟩,⟨Z2041,(R (R Z5686 u100 100) u127 127),Z2041,Z2041⟩,⟨Z3413,Z6811,Z3413,Z3413⟩,(R Z4745 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4771,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z987 28),Z5205,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u57 Z2089 57),Z5729,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3472,Z6869,Z3472,Z3472⟩⟩,⟨⟨Z286,(R Z4883 u114 114),Z286,Z286⟩,⟨Z1226,Z5327,Z1226,Z1226⟩,⟨Z2346,Z5844,Z2346,Z2346⟩,⟨Z3762,Z7107,Z3762,Z3762⟩⟩,⟨⟨Z488,Z5007,Z488,Z488⟩,⟨(R u91 Z1580 91),(R Z5411 u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2646 116),Z6252,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4112,Z7517,Z4112,Z4112⟩⟩,⟨⟨(R u71 Z742 71),Z5119,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z5613,Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z6688,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4791,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z5238,Z1032,Z1032⟩,⟨(R (R Z2161 u46 46) u58 58),Z5764,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3569,Z6898,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z324 71),Z4910,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5349,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2407,Z5976,Z2407,Z2407⟩,⟨Z3833,Z7221,Z3833,Z3833⟩⟩,⟨⟨Z541,(R Z5041 u127 127),Z541,Z541⟩,⟨(R u1 Z1663 1),(R Z5529 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,(R Z6348 u80 80),Z2758,Z2758⟩,⟨Z4164,Z7615,Z4164,Z4164⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5137 u100 100) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z5634,Z1924,Z1924⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6740,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩,(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1086 54),Z5265,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u108 Z2216 108),(R Z5790 u114 114),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3647,Z6946,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z398 1),Z4933,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),Z5370,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6056,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3885,Z7308,Z3885,Z3885⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5065,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1723,Z5562,Z1723,Z1723⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6440,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4234,Z7809,Z4234,Z4234⟩⟩,⟨⟨Z882,(R Z5159 u114 114),Z882,Z882⟩,⟨(R u71 Z2007 71),(R Z5665 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3351,(R Z6790 u80 80),Z3351,Z3351⟩,(R Z4684 u114 114)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z4853 u114 114),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5287,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5820,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3713,Z7055,Z3713,Z3713⟩⟩,⟨⟨Z456,Z4975,Z456,Z456⟩,⟨(R (R Z1469 u30 30) u61 61),Z5390,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z6172,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z4022,(R Z7465 u80 80),Z4022,Z4022⟩⟩,⟨⟨Z650,Z5083,Z650,Z650⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5588 u100 100),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R Z2874 u87 87),Z6576,(R Z2874 u87 87),(R Z2874 u87 87)⟩,(R Z4422 u100 100)⟩,⟨⟨(R Z915 u114 114),(R (R Z5182 u114 114) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5692 u100 100) u127 127),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3424,Z6817,Z3424,Z3424⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1000 116),Z5225,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u121 Z2119 121),(R Z5738 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3498,Z6884,Z3498,Z3498⟩⟩,⟨⟨Z290,(R Z4889 u114 114),Z290,Z290⟩,⟨(R Z1231 u87 87),(R Z5334 u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u126 Z2382 126),(R Z5854 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3776,Z7147,Z3776,Z3776⟩⟩,⟨⟨Z492,Z5017,Z492,Z492⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5509 u100 100),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2665 u123 123),Z6272,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z4128,Z7543,Z4128,Z4128⟩⟩,⟨⟨(R u71 Z749 71),Z5123,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1897 u5 5) u39 39),Z5618,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2960 121),(R Z6716 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4532 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1058,Z5243,Z1058,Z1058⟩,⟨(R u108 Z2173 108),Z5771,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3585,Z6906,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z331 71),Z4914,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1290 28),(R Z5354 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2431,Z5996,Z2431,Z2431⟩,⟨Z3840,Z7265,Z3840,Z3840⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z5046 u114 114) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1692 65),Z5538,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2767 u118 118),Z6372,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z4172,Z7624,Z4172,Z4172⟩⟩,⟨⟨(R u65 Z845 65),Z5144,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z5640 u114 114),Z1937,Z1937⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6749 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z5272,Z1105,Z1105⟩,⟨(R u108 Z2222 108),(R Z5796 u114 114),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3656,Z6965,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z421 65),(R Z4940 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z5376 u114 114),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨(R u108 Z2485 108),Z6084,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3980,Z7337,Z3980,Z3980⟩⟩,⟨⟨Z609,Z5069,Z609,Z609⟩,⟨Z1735,(R Z5571 u127 127),Z1735,Z1735⟩,⟨Z2826,Z6464,Z2826,Z2826⟩,⟨Z4274,Z7847,Z4274,Z4274⟩⟩,⟨⟨Z888,(R Z5164 u127 127),Z888,Z888⟩,⟨(R u71 Z2016 71),(R Z5672 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3357,Z6798,Z3357,Z3357⟩,Z4712⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4862 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5292 u114 114),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5825 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3719,(R Z7069 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z464,Z4983,Z464,Z464⟩,⟨Z1484,(R Z5396 u127 127),Z1484,Z1484⟩,⟨(R (R Z2584 u52 52) u58 58),Z6188,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z4034,(R Z7487 u80 80),Z4034,Z4034⟩⟩,⟨⟨Z654,Z5102,Z654,Z654⟩,⟨(R Z1815 u100 100),(R Z5594 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2878,Z6600,Z2878,Z2878⟩,(R Z4446 u114 114)⟩,⟨⟨(R u91 Z945 91),(R Z5191 u127 127),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z2059,(R (R (R Z5697 u100 100) u114 114) u127 127),Z2059,Z2059⟩,⟨Z3430,Z6824,Z3430,Z3430⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,(R Z5229 u114 114),Z1008,Z1008⟩,⟨(R u121 Z2126 121),Z5744,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3514,Z6888,Z3514,Z3514⟩⟩,⟨⟨Z295,Z4895,Z295,Z295⟩,⟨(R u57 Z1242 57),Z5341,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2390 126),(R (R Z5861 u114 114) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3786,Z7164,Z3786,Z3786⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),Z5026,(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨Z1614,Z5514,Z1614,Z1614⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z6300 u80 80),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,⟨(R Z4142 u100 100),Z7582,(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩,⟨⟨Z771,(R Z5128 u100 100),Z771,Z771⟩,⟨Z1902,(R Z5624 u127 127),Z1902,Z1902⟩,⟨(R (R (R u121 Z2964 121) u122 122) u123 123),Z6723,(R (R (R u121 Z2964 121) u122 122) u123 123),(R (R (R u121 Z2964 121) u122 122) u123 123)⟩,Z4554⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4815,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u87 87),(R Z5248 u100 100),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2189,(R (R Z5778 u114 114) u127 127),Z2189,Z2189⟩,⟨Z3594,Z6918,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z364 71),(R Z4920 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,(R Z5358 u100 100),Z1322,Z1322⟩,⟨Z2449,Z6012,Z2449,Z2449⟩,⟨Z3866,Z7275,Z3866,Z3866⟩⟩,⟨⟨Z557,(R Z5055 u127 127),Z557,Z557⟩,⟨(R u65 Z1700 65),Z5548,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6392,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4180,Z7672,Z4180,Z4180⟩⟩,⟨⟨(R u65 Z853 65),Z5150,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1959,(R Z5646 u127 127),Z1959,Z1959⟩,⟨Z3319,Z6759,Z3319,Z3319⟩,(R Z4652 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4838 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5277,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2233,(R Z5804 u114 114),Z2233,Z2233⟩,⟨Z3689,Z7016,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z428 65),Z4945,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1408 28),(R Z5381 u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u57 Z2509 57),Z6108,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3998,(R Z7408 u80 80),Z3998,Z3998⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5075,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5576 u114 114) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u23 Z2834 23),Z6484,(R u23 Z2834 23),(R u23 Z2834 23)⟩,(R Z4290 u114 114)⟩,⟨⟨Z901,Z5169,Z901,Z901⟩,⟨(R u71 Z2022 71),(R Z5676 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,Z6805,Z3375,Z3375⟩,Z4734⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4869,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1208 u8 8),(R Z5298 u114 114),(R Z1208 u8 8),(R Z1208 u8 8)⟩,⟨Z2330,(R Z5831 u127 127),Z2330,Z2330⟩,⟨Z3735,(R Z7081 u80 80),Z3735,Z3735⟩⟩,⟨⟨Z477,Z4987,Z477,Z477⟩,⟨(R Z1495 u94 94),Z5400,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2633,Z6212,Z2633,Z2633⟩,⟨Z4052,Z7496,Z4052,Z4052⟩⟩,⟨⟨Z683,Z5108,Z683,Z683⟩,⟨Z1822,(R Z5602 u114 114),Z1822,Z1822⟩,⟨(R u116 Z2910 116),Z6632,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4472 u100 100)⟩,⟨⟨Z970,Z5197,Z970,Z970⟩,⟨Z2076,(R (R Z5706 u100 100) u127 127),Z2076,Z2076⟩,⟨Z3449,Z6836,Z3449,Z3449⟩,Z4761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4767 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z981 28),(R Z5202 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2082 u100 100),Z5721,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3469,Z6860,Z3469,Z3469⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R Z4877 u114 114),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1223,Z5304,Z1223,Z1223⟩,⟨Z2342,(R Z5839 u114 114),Z2342,Z2342⟩,⟨Z3758,Z7090,Z3758,Z3758⟩⟩,⟨⟨Z485,(R Z4999 u100 100),Z485,Z485⟩,⟨(R u23 Z1555 23),(R (R Z5407 u114 114) u127 127),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u116 Z2642 116),Z6240,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4084,Z7509,Z4084,Z4084⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5116,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5610,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2939 57),Z6664,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4788,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5235 u100 100),Z1023,Z1023⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5756,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3563,Z6894,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z319 71),Z4905,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),(R Z5346 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z5964,Z2401,Z2401⟩,⟨Z3810,Z7203,Z3810,Z3810⟩⟩,⟨⟨(R u91 Z531 91),(R Z5036 u114 114),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5524 u100 100),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2735,(R Z6328 u80 80),Z2735,Z2735⟩,⟨Z4156,Z7607,Z4156,Z4156⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5133 u100 100),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1921,(R Z5631 u127 127),Z1921,Z1921⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6733 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4578⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4826 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,Z5261,Z1077,Z1077⟩,⟨(R Z2212 u44 44),(R Z5785 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3642,(R Z6933 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z387,Z4930,Z387,Z387⟩,⟨(R u91 Z1378 91),Z5364,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2454,(R Z6044 u80 80),Z2454,Z2454⟩,⟨Z3882,(R Z7299 u80 80),Z3882,Z3882⟩⟩,⟨⟨(R u108 Z576 108),Z5062,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1712,(R Z5558 u127 127),Z1712,Z1712⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6424,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4214,Z7795,Z4214,Z4214⟩⟩,⟨⟨Z875,(R Z5156 u127 127),Z875,Z875⟩,⟨(R Z1974 u118 118),(R (R Z5657 u100 100) u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3331,(R Z6785 u80 80),Z3331,Z3331⟩,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),(R Z4846 u100 100),(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5284 u127 127),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z5815 u127 127),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3708,Z7046,Z3708,Z3708⟩⟩,⟨⟨Z450,Z4971,Z450,Z450⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),Z5386,(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩,⟨(R u121 Z2544 121),Z6136,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z4012,(R Z7458 u80 80),Z4012,Z4012⟩⟩,⟨⟨Z646,Z5080,Z646,Z646⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5583 u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2852,Z6516,Z2852,Z2852⟩,(R Z4310 u127 127)⟩,⟨⟨(R Z912 u114 114),(R Z5178 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z2042,(R (R Z5687 u100 100) u114 114),Z2042,Z2042⟩,⟨Z3415,Z6812,Z3415,Z3415⟩,Z4747⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4772 u100 100),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z993 u52 52),(R Z5207 u127 127),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u57 Z2095 57),(R Z5732 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3488,Z6873,Z3488,Z3488⟩⟩,⟨⟨Z287,Z4885,Z287,Z287⟩,⟨Z1227,(R Z5328 u100 100),Z1227,Z1227⟩,⟨Z2347,Z5847,Z2347,Z2347⟩,⟨Z3763,Z7112,Z3763,Z3763⟩⟩,⟨⟨Z489,Z5008,Z489,Z489⟩,⟨Z1582,Z5412,Z1582,Z1582⟩,⟨(R u116 Z2649 116),Z6260,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4120 u127 127),Z7519,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨(R u71 Z745 71),Z5120,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1888,Z5614,Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6708,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4792,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1038 23),Z5240,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5765,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3570,Z6900,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z326 71),Z4911,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z5351 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,Z5980,Z2413,Z2413⟩,⟨Z3835,Z7224,Z3835,Z3835⟩⟩,⟨⟨Z546,(R Z5042 u114 114),Z546,Z546⟩,⟨(R u1 Z1666 1),(R (R Z5531 u100 100) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,Z6352,Z2761,Z2761⟩,⟨(R Z4166 u114 114),Z7618,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩,⟨⟨(R u1 Z821 1),Z5138,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1925,Z5635,Z1925,Z1925⟩,⟨Z3231,Z6741,Z3231,Z3231⟩,(R Z4600 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z5268,Z1088,Z1088⟩,⟨(R u108 Z2217 108),Z5792,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3651,Z6951,Z3651,Z3651⟩⟩,⟨⟨Z410,Z4934,Z410,Z410⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5373,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6060,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3974,Z7309,Z3974,Z3974⟩⟩,⟨⟨Z599,Z5066,Z599,Z599⟩,⟨Z1724,(R Z5565 u127 127),Z1724,Z1724⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6448,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4240,Z7816,Z4240,Z4240⟩⟩,⟨⟨Z884,Z5160,Z884,Z884⟩,⟨(R u71 Z2010 71),(R (R Z5666 u100 100) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3352,Z6793,Z3352,Z3352⟩,(R (R Z4690 u114 114) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),Z4855,(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5288,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z5822 u127 127),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3715,Z7060,Z3715,Z3715⟩⟩,⟨⟨Z459,(R Z4979 u100 100),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5391 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R Z6176 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R Z4026 u114 114),(R Z7467 u80 80),(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩,⟨⟨Z651,Z5084,Z651,Z651⟩,⟨Z1805,(R Z5589 u100 100),Z1805,Z1805⟩,⟨(R (R Z2875 u87 87) u127 127),Z6580,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,Z4430⟩,⟨⟨(R Z916 u114 114),(R Z5186 u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5693 u100 100) u114 114),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z3425,Z6818,Z3425,Z3425⟩,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4777,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z5226,Z1002,Z1002⟩,⟨(R u121 Z2121 121),(R Z5739 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3503,Z6885,Z3503,Z3503⟩⟩,⟨⟨Z291,(R Z4890 u114 114),Z291,Z291⟩,⟨(R Z1232 u87 87),Z5336,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u126 Z2384 126),(R (R Z5856 u114 114) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3780,Z7149,Z3780,Z3780⟩⟩,⟨⟨Z493,Z5018,Z493,Z493⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6276,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,⟨Z4136,Z7549,Z4136,Z4136⟩⟩,⟨⟨(R u71 Z751 71),Z5124,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1898,(R Z5619 u114 114),Z1898,Z1898⟩,⟨(R u121 Z2961 121),Z6717,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4540⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4796,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,Z5244,Z1067,Z1067⟩,⟨(R u108 Z2175 108),(R Z5774 u114 114),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3586,Z6909,Z3586,Z3586⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4915 u114 114),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u28 Z1291 28),(R Z5355 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2432,Z6000,Z2432,Z2432⟩,⟨Z3841,Z7266,Z3841,Z3841⟩⟩,⟨⟨Z551,Z5047,Z551,Z551⟩,⟨(R u65 Z1694 65),(R Z5541 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2769 u118 118),Z6376,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z4174,Z7637,Z4174,Z4174⟩⟩,⟨⟨(R u65 Z847 65),Z5145,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,(R (R Z5642 u114 114) u127 127),Z1951,Z1951⟩,⟨(R (R Z3235 u61 61) u64 64),Z6750,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4636⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4834,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5273,Z1108,Z1108⟩,⟨(R u108 Z2224 108),Z5799,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3661,Z6976,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z422 65),Z4942,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5377,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u108 Z2491 108),Z6092,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3982,(R Z7398 u80 80),Z3982,Z3982⟩⟩,⟨⟨Z618,Z5070,Z618,Z618⟩,⟨Z1743,(R Z5572 u114 114),Z1743,Z1743⟩,⟨Z2827,Z6468,Z2827,Z2827⟩,Z4276⟩,⟨⟨Z891,Z5165,Z891,Z891⟩,⟨(R u71 Z2018 71),(R Z5673 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3359,Z6799,Z3359,Z3359⟩,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4864,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5294,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5827 u114 114) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3721,(R Z7074 u80 80),Z3721,Z3721⟩⟩,⟨⟨Z469,Z4984,Z469,Z469⟩,⟨Z1485,(R Z5397 u114 114),Z1485,Z1485⟩,⟨Z2613,Z6192,Z2613,Z2613⟩,⟨Z4036,Z7490,Z4036,Z4036⟩⟩,⟨⟨Z657,(R Z5103 u100 100),Z657,Z657⟩,⟨(R Z1816 u100 100),(R Z5595 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u54 Z2881 54),Z6612,(R u54 Z2881 54),(R u54 Z2881 54)⟩,(R Z4448 u114 114)⟩,⟨⟨(R u91 Z952 91),Z5194,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2070,(R Z5699 u100 100),Z2070,Z2070⟩,⟨Z3441,Z6831,Z3441,Z3441⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4781,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1009 116),Z5230,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u121 Z2128 121),Z5747,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨Z296,Z4898,Z296,Z296⟩,⟨(R u57 Z1254 57),Z5342,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2391 126),(R Z5867 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3787,(R Z7194 u80 80),Z3787,Z3787⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u27 27),Z5029,(R (R (R Z519 u3 3) u15 15) u27 27),(R (R (R Z519 u3 3) u15 15) u27 27)⟩,⟨(R u28 Z1623 28),Z5516,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),(R Z6304 u80 80),(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩,⟨(R Z4144 u100 100),Z7585,(R Z4144 u100 100),(R Z4144 u100 100)⟩⟩,⟨⟨Z774,(R Z5129 u100 100),Z774,Z774⟩,⟨Z1903,Z5625,Z1903,Z1903⟩,⟨(R u57 Z3029 57),Z6725,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1073 u87 87),(R Z5249 u100 100),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2200,Z5779,Z2200,Z2200⟩,⟨Z3595,Z6919,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z366 71),Z4921,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5359 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2450 u127 127),Z6020,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3868,Z7278,Z3868,Z3868⟩⟩,⟨⟨(R u28 Z558 28),Z5057,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1701 65),Z5551,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6400,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4186 u127 127),Z7679,(R Z4186 u127 127),(R Z4186 u127 127)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5151 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,Z5647,Z1963,Z1963⟩,⟨Z3320,Z6761,Z3320,Z3320⟩,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4839 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5278,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2241 u123 123),(R (R Z5806 u114 114) u127 127),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3690,Z7017,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z430 65),(R Z4946 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1411 28),Z5382,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u57 Z2518 57),(R Z6112 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4002 u100 100),(R Z7415 u80 80),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨Z629,(R Z5076 u100 100),Z629,Z629⟩,⟨(R (R Z1762 u100 100) u114 114),Z5577,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2836,Z6492,Z2836,Z2836⟩,(R Z4292 u114 114)⟩,⟨⟨Z902,(R Z5172 u114 114),Z902,Z902⟩,⟨(R u71 Z2023 71),(R Z5677 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,Z6806,Z3376,Z3376⟩,Z4735⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4870 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1219,(R Z5299 u114 114),Z1219,Z1219⟩,⟨Z2332,Z5832,Z2332,Z2332⟩,⟨Z3737,Z7083,Z3737,Z3737⟩⟩,⟨⟨Z478,Z4988,Z478,Z478⟩,⟨(R Z1496 u94 94),(R Z5402 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2634 u52 52),Z6216,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z4058,Z7498,Z4058,Z4058⟩⟩,⟨⟨Z685,(R Z5109 u114 114),Z685,Z685⟩,⟨Z1825,Z5604,Z1825,Z1825⟩,⟨(R u116 Z2911 116),Z6636,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u28 Z972 28),Z5198,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2077 u100 100),(R Z5711 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3451,Z6838,Z3451,Z3451⟩,(R Z4762 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4768,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z982,Z5203,Z982,Z982⟩,⟨Z2083,Z5722,Z2083,Z2083⟩,⟨Z3470,Z6862,Z3470,Z3470⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),Z4880,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1224,Z5307,Z1224,Z1224⟩,⟨Z2344,(R Z5840 u114 114),Z2344,Z2344⟩,⟨Z3759,Z7092,Z3759,Z3759⟩⟩,⟨⟨Z486,Z5005,Z486,Z486⟩,⟨Z1557,Z5408,Z1557,Z1557⟩,⟨(R u116 Z2643 116),Z6244,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z4104,Z7514,Z4104,Z4104⟩⟩,⟨⟨(R Z703 u94 94),Z5117,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,(R Z5611 u114 114),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6672,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1025 23),Z5236,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5758,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3564,Z6895,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z320 71),Z4907,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5347,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2402,Z5968,Z2402,Z2402⟩,⟨Z3823,Z7204,Z3823,Z3823⟩⟩,⟨⟨(R u91 Z535 91),Z5038,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5525 u100 100),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R Z2745 u61 61),(R Z6332 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4160,Z7612,Z4160,Z4160⟩⟩,⟨⟨Z811,(R Z5134 u100 100),Z811,Z811⟩,⟨Z1922,(R Z5632 u114 114),Z1922,Z1922⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6734,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z5262 u114 114),Z1079,Z1079⟩,⟨(R Z2213 u44 44),(R Z5787 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3644,(R Z6938 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z389 1),(R Z4931 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),(R Z5367 u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2463,Z6048,Z2463,Z2463⟩,⟨Z3883,(R Z7300 u80 80),Z3883,Z3883⟩⟩,⟨⟨(R u108 Z581 108),Z5063,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1714,Z5559,Z1714,Z1714⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6428,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z4218,Z7798,Z4218,Z4218⟩⟩,⟨⟨Z877,Z5157,Z877,Z877⟩,⟨(R Z1975 u118 118),(R Z5659 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3333,(R Z6786 u80 80),Z3333,Z3333⟩,(R Z4680 u114 114)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4849,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5285,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z5817 u114 114),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3710,Z7050,Z3710,Z3710⟩⟩,⟨⟨Z452,Z4972,Z452,Z452⟩,⟨Z1447,Z5387,Z1447,Z1447⟩,⟨(R u121 Z2547 121),Z6148,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4014,(R Z7461 u80 80),Z4014,Z4014⟩⟩,⟨⟨Z647,Z5081,Z647,Z647⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5585 u127 127),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2863,Z6524,Z2863,Z2863⟩,Z4396⟩,⟨⟨(R Z913 u114 114),(R Z5179 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2044,(R Z5689 u100 100),Z2044,Z2044⟩,⟨Z3418,Z6813,Z3418,Z3418⟩,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z5222,Z997,Z997⟩,⟨(R u121 Z2115 121),Z5734,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3489,Z6875,Z3489,Z3489⟩⟩,⟨⟨Z288,Z4886,Z288,Z288⟩,⟨Z1228,Z5330,Z1228,Z1228⟩,⟨(R u126 Z2377 126),(R Z5851 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3773,Z7145,Z3773,Z3773⟩⟩,⟨⟨Z490,Z5013,Z490,Z490⟩,⟨(R u91 Z1585 91),(R Z5414 u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2652,Z6264,Z2652,Z2652⟩,⟨Z4124,Z7539,Z4124,Z4124⟩⟩,⟨⟨(R u71 Z746 71),(R Z5121 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5616 u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2958 121),Z6713,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4518⟩⟩,⟨⟨⟨Z35,(R Z4793 u114 114),Z35,Z35⟩,⟨(R Z1048 u5 5),(R Z5241 u114 114),(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨(R u108 Z2163 108),(R Z5768 u114 114),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3581,Z6903,Z3581,Z3581⟩⟩,⟨⟨(R u71 Z327 71),Z4912,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z5352 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2423 u15 15) u39 39),Z5984,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3837,Z7227,Z3837,Z3837⟩⟩,⟨⟨Z547,(R Z5043 u114 114),Z547,Z547⟩,⟨(R u1 Z1672 1),Z5535,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2764,Z6356,Z2764,Z2764⟩,⟨(R Z4168 u114 114),Z7620,(R Z4168 u114 114),(R Z4168 u114 114)⟩⟩,⟨⟨(R u65 Z840 65),Z5139,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z5638 u114 114),Z1928,Z1928⟩,⟨(R (R Z3232 u61 61) u64 64),Z6743,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4831,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1097 u30 30),Z5270,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 Z2219 108),Z5793,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3652,Z6953,Z3652,Z3652⟩⟩,⟨⟨(R u65 Z415 65),(R Z4936 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5374,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6068,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3976,Z7317,Z3976,Z3976⟩⟩,⟨⟨Z605,(R Z5067 u114 114),Z605,Z605⟩,⟨Z1726,(R Z5566 u114 114),Z1726,Z1726⟩,⟨(R u54 Z2795 54),Z6452,(R u54 Z2795 54),(R u54 Z2795 54)⟩,⟨Z4262,Z7818,Z4262,Z4262⟩⟩,⟨⟨Z885,Z5161,Z885,Z885⟩,⟨(R u71 Z2012 71),(R Z5668 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3353,Z6794,Z3353,Z3353⟩,(R (R Z4692 u114 114) u127 127)⟩⟩,⟨⟨⟨Z188,Z4856,Z188,Z188⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5289,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2295,(R Z5823 u114 114),Z2295,Z2295⟩,⟨Z3716,Z7061,Z3716,Z3716⟩⟩,⟨⟨Z460,Z4981,Z460,Z460⟩,⟨(R (R Z1471 u30 30) u61 61),Z5393,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2556 u114 114),Z6180,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨(R Z4028 u114 114),(R Z7469 u80 80),(R Z4028 u114 114),(R Z4028 u114 114)⟩⟩,⟨⟨Z652,Z5085,Z652,Z652⟩,⟨(R Z1813 u100 100),(R Z5591 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6584,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4434⟩,⟨⟨Z917,Z5187,Z917,Z917⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5694 u100 100) u114 114),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3427,Z6821,Z3427,Z3427⟩,Z4755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4778 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1003 116),Z5227,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u121 Z2123 121),(R Z5740 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3505,(R Z6886 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z293,(R Z4891 u114 114),Z293,Z293⟩,⟨(R Z1233 u87 87),Z5337,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u126 Z2386 126),(R Z5857 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3782,Z7153,Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),Z5022,(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R u28 Z1611 28),Z5512,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u116 Z2699 116),Z6284,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z4138,Z7565,Z4138,Z4138⟩⟩,⟨⟨(R Z754 u80 80),(R Z5126 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1899,Z5620,Z1899,Z1899⟩,⟨(R u121 Z2962 121),Z6719,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4798 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u87 87),(R Z5246 u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u108 Z2177 108),(R Z5775 u114 114),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3589,Z6911,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z361 71),Z4917,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1302 28),(R Z5356 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2438,Z6004,Z2438,Z2438⟩,⟨Z3854,Z7267,Z3854,Z3854⟩⟩,⟨⟨(R u28 Z552 28),Z5051,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1695 65),(R Z5545 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2770 u118 118),Z6380,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z4176,Z7654,Z4176,Z4176⟩⟩,⟨⟨(R u65 Z849 65),Z5148,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,Z5643,Z1954,Z1954⟩,⟨Z3317,Z6756,Z3317,Z3317⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨Z87,Z4835,Z87,Z87⟩,⟨Z1114,Z5274,Z1114,Z1114⟩,⟨Z2226,(R Z5802 u114 114),Z2226,Z2226⟩,⟨Z3663,Z6979,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z424 65),Z4943,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1405 28),Z5378,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6100,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3986,(R Z7403 u80 80),Z3986,Z3986⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5072 u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1756,(R Z5573 u114 114),Z1756,Z1756⟩,⟨(R u23 Z2829 23),Z6472,(R u23 Z2829 23),(R u23 Z2829 23)⟩,Z4278⟩,⟨⟨Z892,(R Z5166 u114 114),Z892,Z892⟩,⟨(R u71 Z2019 71),(R (R Z5674 u100 100) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,Z6801,Z3372,Z3372⟩,(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4865,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1182,Z5295,Z1182,Z1182⟩,⟨(R (R Z2319 u46 46) u61 61),Z5828,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3722,(R Z7075 u80 80),Z3722,Z3722⟩⟩,⟨⟨Z472,(R Z4985 u114 114),Z472,Z472⟩,⟨Z1487,Z5398,Z1487,Z1487⟩,⟨Z2629,Z6200,Z2629,Z2629⟩,⟨Z4038,Z7493,Z4038,Z4038⟩⟩,⟨⟨Z663,Z5105,Z663,Z663⟩,⟨Z1817,(R (R Z5597 u100 100) u127 127),Z1817,Z1817⟩,⟨(R u54 Z2882 54),Z6620,(R u54 Z2882 54),(R u54 Z2882 54)⟩,Z4450⟩,⟨⟨(R u91 Z958 91),Z5195,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2071,(R Z5702 u100 100),Z2071,Z2071⟩,⟨Z3443,Z6832,Z3443,Z3443⟩,Z4759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4785,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1012 116),Z5231,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2131,(R Z5749 u127 127),Z2131,Z2131⟩,⟨Z3527,Z6890,Z3527,Z3527⟩⟩,⟨⟨Z297,(R Z4900 u127 127),Z297,Z297⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5343,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u126 Z2393 126),(R Z5870 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3789,(R Z7197 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R u91 Z522 91),(R Z5030 u114 114),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5517,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2719,(R Z6308 u80 80),Z2719,Z2719⟩,⟨Z4150,Z7599,Z4150,Z4150⟩⟩,⟨⟨Z777,(R Z5130 u100 100),Z777,Z777⟩,⟨Z1905,(R Z5626 u114 114),Z1905,Z1905⟩,⟨(R u57 Z3030 57),Z6726,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4819,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1074,(R (R Z5252 u100 100) u114 114),Z1074,Z1074⟩,⟨Z2202,Z5780,Z2202,Z2202⟩,⟨Z3613,Z6924,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z367 71),(R Z4925 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5360 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2451 u127 127),Z6028,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3875,Z7284,Z3875,Z3875⟩⟩,⟨⟨(R u28 Z560 28),Z5059,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1703 65),Z5552,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6404,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4188 u127 127),Z7705,(R Z4188 u127 127),(R Z4188 u127 127)⟩⟩,⟨⟨(R u65 Z856 65),Z5152,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,(R Z5651 u127 127),Z1968,Z1968⟩,⟨Z3321,(R Z6764 u80 80),Z3321,Z3321⟩,Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4842 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5279 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5808,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3691,Z7024,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z431 65),Z4948,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R Z1415 u27 27) 28),Z5383,(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨(R u57 Z2521 57),Z6120,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R Z4004 u100 100),(R Z7417 u80 80),(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩,⟨⟨Z631,Z5077,Z631,Z631⟩,⟨(R (R Z1764 u100 100) u114 114),Z5578,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u23 Z2838 23),Z6500,(R u23 Z2838 23),(R u23 Z2838 23)⟩,Z4294⟩,⟨⟨Z904,Z5173,Z904,Z904⟩,⟨Z2024,(R (R Z5679 u100 100) u127 127),Z2024,Z2024⟩,⟨Z3410,Z6807,Z3410,Z3410⟩,Z4738⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4873,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1220,(R Z5300 u114 114),Z1220,Z1220⟩,⟨Z2334,(R Z5834 u127 127),Z2334,Z2334⟩,⟨Z3739,Z7084,Z3739,Z3739⟩⟩,⟨⟨Z480,(R Z4990 u127 127),Z480,Z480⟩,⟨(R Z1497 u94 94),(R Z5403 u114 114),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2635 u52 52),Z6224,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z4060,Z7504,Z4060,Z4060⟩⟩,⟨⟨Z696,Z5111,Z696,Z696⟩,⟨Z1831,Z5605,Z1831,Z1831⟩,⟨Z2914,Z6644,Z2914,Z2914⟩,(R Z4478 u100 100)⟩,⟨⟨Z973,Z5199,Z973,Z973⟩,⟨(R Z2078 u100 100),Z5713,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3452,Z6856,Z3452,Z3452⟩,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4770,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z984 28),Z5204,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u57 Z2086 57),(R Z5726 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3471,Z6866,Z3471,Z3471⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z4882 u127 127),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1225,(R Z5309 u127 127),Z1225,Z1225⟩,⟨Z2345,(R (R Z5842 u114 114) u127 127),Z2345,Z2345⟩,⟨Z3760,Z7101,Z3760,Z3760⟩⟩,⟨⟨Z487,(R Z5006 u114 114),Z487,Z487⟩,⟨(R u23 Z1568 23),Z5409,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u116 Z2645 116),Z6248,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4108,Z7516,Z4108,Z4108⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5118,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1876,Z5612,Z1876,Z1876⟩,⟨(R u57 Z2945 57),Z6680,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4790,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1027 23),Z5237,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5762 u114 114),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3566,Z6896,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z322 71),Z4908,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5348,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2404,(R Z5972 u80 80),Z2404,Z2404⟩,⟨Z3830,Z7207,Z3830,Z3830⟩⟩,⟨⟨(R u91 Z538 91),Z5039,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1659,(R Z5528 u100 100),Z1659,Z1659⟩,⟨Z2757,(R Z6340 u80 80),Z2757,Z2757⟩,⟨Z4162,Z7613,Z4162,Z4162⟩⟩,⟨⟨(R u1 Z814 1),(R Z5135 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,Z5633,Z1923,Z1923⟩,⟨(R u126 Z3198 126),Z6737,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z5264,Z1082,Z1082⟩,⟨(R Z2214 u44 44),Z5789,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3645,(R Z6939 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z392 1),Z4932,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),Z5369,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6052,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3884,Z7307,Z3884,Z3884⟩⟩,⟨⟨(R u108 Z587 108),Z5064,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1720,(R Z5560 u114 114),Z1720,Z1720⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6432,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R Z4232 u114 114),Z7800,(R Z4232 u114 114),(R Z4232 u114 114)⟩⟩,⟨⟨Z879,Z5158,Z879,Z879⟩,⟨(R Z1976 u118 118),(R Z5660 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3341,(R Z6788 u80 80),Z3341,Z3341⟩,(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4852,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5286 u114 114),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5819,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3712,Z7054,Z3712,Z3712⟩⟩,⟨⟨Z453,(R Z4973 u114 114),Z453,Z453⟩,⟨Z1461,(R Z5389 u127 127),Z1461,Z1461⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4018,(R Z7463 u80 80),Z4018,Z4018⟩⟩,⟨⟨Z649,(R Z5082 u114 114),Z649,Z649⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5587 u100 100),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6532,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z4408⟩,⟨⟨(R Z914 u114 114),(R Z5180 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2047,(R Z5690 u100 100),Z2047,Z2047⟩,⟨Z3422,Z6815,Z3422,Z3422⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R Z5223 u100 100),Z999,Z999⟩,⟨(R u121 Z2117 121),Z5735,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3495,Z6877,Z3495,Z3495⟩⟩,⟨⟨Z289,(R Z4888 u127 127),Z289,Z289⟩,⟨(R Z1229 u87 87),Z5331,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u126 Z2380 126),(R Z5853 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3775,Z7146,Z3775,Z3775⟩⟩,⟨⟨Z491,(R Z5015 u114 114),Z491,Z491⟩,⟨(R u91 Z1591 91),(R Z5416 u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2658,Z6268,Z2658,Z2658⟩,⟨Z4126,Z7541,Z4126,Z4126⟩⟩,⟨⟨(R u71 Z748 71),Z5122,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1894 u5 5) u39 39),Z5617,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2959 121),Z6715,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4528⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,Z5242,Z1054,Z1054⟩,⟨(R u108 Z2166 108),Z5770,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3582,Z6905,Z3582,Z3582⟩⟩,⟨⟨(R u71 Z329 71),Z4913,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1288,(R Z5353 u100 100),Z1288,Z1288⟩,⟨Z2429,Z5988,Z2429,Z2429⟩,⟨Z3839,Z7232,Z3839,Z3839⟩⟩,⟨⟨Z548,(R Z5044 u114 114),Z548,Z548⟩,⟨(R u65 Z1689 65),Z5537,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2766 u118 118),Z6360,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z4170,Z7622,Z4170,Z4170⟩⟩,⟨⟨(R u65 Z843 65),(R Z5142 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R Z5639 u114 114),Z1931,Z1931⟩,⟨(R (R Z3233 u61 61) u64 64),Z6745,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4832 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z5271 u114 114),Z1103,Z1103⟩,⟨(R u108 Z2220 108),(R Z5795 u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3653,Z6954,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z418 65),Z4939,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5375,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R u108 Z2481 108),Z6080,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3978,Z7326,Z3978,Z3978⟩⟩,⟨⟨Z606,Z5068,Z606,Z606⟩,⟨Z1729,Z5569,Z1729,Z1729⟩,⟨Z2825,Z6460,Z2825,Z2825⟩,⟨(R Z4266 u100 100),Z7824,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨Z887,Z5162,Z887,Z887⟩,⟨(R u71 Z2013 71),(R Z5669 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3355,Z6795,Z3355,Z3355⟩,Z4698⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4860,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5291 u127 127),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2310,(R Z5824 u114 114),Z2310,Z2310⟩,⟨Z3718,(R Z7068 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z461,Z4982,Z461,Z461⟩,⟨(R (R Z1472 u30 30) u61 61),Z5394,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u54 Z2579 54),Z6184,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z4030,(R Z7480 u80 80),Z4030,Z4030⟩⟩,⟨⟨Z653,(R Z5087 u127 127),Z653,Z653⟩,⟨(R Z1814 u100 100),(R (R Z5592 u100 100) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6592,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,Z4442⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R Z5189 u127 127),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z2058,(R (R Z5695 u100 100) u114 114),Z2058,Z2058⟩,⟨Z3428,Z6823,Z3428,Z3428⟩,(R Z4756 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4779,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1006 116),Z5228,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u121 Z2125 121),(R (R Z5742 u114 114) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3509,Z6887,Z3509,Z3509⟩⟩,⟨⟨Z294,(R (R Z4893 u114 114) u127 127),Z294,Z294⟩,⟨Z1235,(R Z5340 u100 100),Z1235,Z1235⟩,⟨(R u126 Z2388 126),(R (R Z5859 u114 114) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3784,Z7158,Z3784,Z3784⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5023 u114 114),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u28 Z1612 28),Z5513,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6292,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,⟨Z4140,Z7572,Z4140,Z4140⟩⟩,⟨⟨Z770,(R Z5127 u100 100),Z770,Z770⟩,⟨Z1900,Z5622,Z1900,Z1900⟩,⟨(R u121 Z2963 121),Z6720,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1071 u87 87),(R Z5247 u100 100),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R Z2187 u122 122),(R Z5776 u114 114),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3591,Z6912,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z363 71),Z4918,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5357 u100 100) u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2448 u127 127),Z6008,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3861,Z7273,Z3861,Z3861⟩⟩,⟨⟨(R u28 Z554 28),(R Z5053 u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1698 65),Z5547,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2771,Z6384,Z2771,Z2771⟩,⟨Z4178,Z7661,Z4178,Z4178⟩⟩,⟨⟨(R u65 Z851 65),Z5149,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1955,Z5644,Z1955,Z1955⟩,⟨Z3318,Z6757,Z3318,Z3318⟩,(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4837 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5276 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2230,(R Z5803 u114 114),Z2230,Z2230⟩,⟨Z3670,Z7010,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z427 65),Z4944,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1406 28),Z5379,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2507,Z6104,Z2507,Z2507⟩,⟨Z3988,(R Z7404 u80 80),Z3988,Z3988⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5074,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5574 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2830,Z6476,Z2830,Z2830⟩,Z4286⟩,⟨⟨Z895,Z5168,Z895,Z895⟩,⟨(R u71 Z2021 71),(R Z5675 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,Z6803,Z3373,Z3373⟩,Z4733⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4868,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1195,(R Z5297 u127 127),Z1195,Z1195⟩,⟨(R (R Z2320 u46 46) u61 61),Z5829,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3733,(R Z7079 u80 80),Z3733,Z3733⟩⟩,⟨⟨Z476,Z4986,Z476,Z476⟩,⟨Z1490,Z5399,Z1490,Z1490⟩,⟨Z2632,Z6208,Z2632,Z2632⟩,⟨(R Z4046 u127 127),Z7495,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5106,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1819,Z5598,Z1819,Z1819⟩,⟨Z2888,Z6628,Z2888,Z2888⟩,Z4458⟩,⟨⟨(R Z966 u87 87),(R Z5196 u100 100),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2072,(R (R Z5704 u100 100) u127 127),Z2072,Z2072⟩,⟨Z3445,Z6834,Z3445,Z3445⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4786,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1015 116),Z5232,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2136,(R Z5751 u127 127),Z2136,Z2136⟩,⟨Z3547,Z6892,Z3547,Z3547⟩⟩,⟨⟨Z298,(R Z4902 u127 127),Z298,Z298⟩,⟨(R u121 Z1268 121),Z5344,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2394 126),Z5956,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3805,(R Z7199 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u91 Z525 91),Z5031,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5518,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u54 Z2722 54),(R Z6316 u80 80),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z4152,Z7605,Z4152,Z4152⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5131 u100 100),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1911,Z5628,Z1911,Z1911⟩,⟨(R u57 Z3032 57),Z6731,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4568 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4822,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u87 87),(R Z5255 u100 100),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2207,(R Z5782 u127 127),Z2207,Z2207⟩,⟨Z3620,Z6925,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z370 71),Z4927,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5362 u100 100) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2452 u127 127),Z6032,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3880,(R Z7293 u80 80),Z3880,Z3880⟩⟩,⟨⟨(R u28 Z563 28),Z5060,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1704 65),Z5555,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6408,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4200,Z7707,Z4200,Z4200⟩⟩,⟨⟨Z864,Z5153,Z864,Z864⟩,⟨(R Z1971 u118 118),(R Z5655 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3324,(R Z6779 u80 80),Z3324,Z3324⟩,(R Z4670 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4843 u100 100) u114 114),Z141,Z141⟩,⟨(R (R Z1128 u94 94) u118 118),Z5281,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5811,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3696,Z7035,Z3696,Z3696⟩⟩,⟨⟨Z436,Z4949,Z436,Z436⟩,⟨(R (R u28 (R Z1416 u27 27) 28) u60 60),(R Z5384 u114 114),(R (R u28 (R Z1416 u27 27) 28) u60 60),(R (R u28 (R Z1416 u27 27) 28) u60 60)⟩,⟨(R u57 Z2522 57),Z6124,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z4006,(R Z7428 u80 80),Z4006,Z4006⟩⟩,⟨⟨Z635,Z5078,Z635,Z635⟩,⟨Z1765,(R Z5580 u127 127),Z1765,Z1765⟩,⟨(R u23 Z2840 23),Z6508,(R u23 Z2840 23),(R u23 Z2840 23)⟩,Z4302⟩,⟨⟨Z907,Z5174,Z907,Z907⟩,⟨Z2030,(R Z5680 u100 100),Z2030,Z2030⟩,⟨Z3412,Z6810,Z3412,Z3412⟩,Z4743⟩⟩,⟨⟨⟨Z247,(R Z4875 u127 127),Z247,Z247⟩,⟨Z1221,(R (R Z5302 u114 114) u127 127),Z1221,Z1221⟩,⟨Z2336,(R Z5836 u127 127),Z2336,Z2336⟩,⟨Z3756,Z7087,Z3756,Z3756⟩⟩,⟨⟨Z482,(R (R Z4996 u100 100) u114 114),Z482,Z482⟩,⟨(R Z1498 u94 94),(R Z5404 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2637 u52 52),Z6232,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z4074 u100 100),Z7506,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5112,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5608,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2923 116),Z6652,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4486 u100 100)⟩,⟨⟨(R u28 Z975 28),Z5200,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2079 u100 100),Z5714,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3454,Z6857,Z3454,Z3454⟩,Z4764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25613 ok25613)
